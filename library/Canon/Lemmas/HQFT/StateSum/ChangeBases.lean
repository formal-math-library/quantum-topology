/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Restrict
import Canon.Lemmas.HQFT.StateSum.StateBases
import Canon.Lemmas.StateSum.Graded.ChangeBases

/-!
# Representatives with other dual pairs

The weights of the tetrahedra depend on the dual pairs of morphisms chosen with the representatives.
On a manifold with boundary a state sum with frozen states on the boundary is in other dual pairs
the sum weighted by the coordinates of the frozen vectors and covectors.

## Main definitions

* `HQFT.StateSum.Reps.rebase`: the same representatives with other dual pairs.
* `HQFT.StateSum.Reps.coeff`: the coordinates of a new vector, resp. covector, in the old ones.

## Main results

* `HQFT.StateSum.Reps.sum_coeff_mul`: the two matrices of coordinates are inverse transposes.
* `HQFT.StateSum.Reps.positionalSum_rebase`: the state sum in other dual pairs.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex
open _root_.StateSum (tracePairing sphericalTrace scalarTraceForm)

universe w w' v₁ u₁

noncomputable section

/-- The pairing of a vector and a covector in their coordinates for a dual pair. -/
theorem TensorNetwork.IsDualPair.sum_mul {k X Y ι : Type*} [CommRing k] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k} {b : ι → X}
    {b' : ι → Y} (h : IsDualPair p b b') (x : X) (y : Y) :
    ∑ i, p x (b' i) * p (b i) y = p x y := by
  conv_rhs => rw [← h.1 x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

namespace HQFT.StateSum.Reps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {B : ∀ a b c : R.Label, ℕ → (R.obj b ⟶ R.obj a ⊗ R.obj c)}
  {B' : ∀ a b c : R.Label, ℕ → (R.obj a ⊗ R.obj c ⟶ R.obj b)}
  (hB : ∀ a b c, IsDualPair (tracePairing (sphericalTrace k) (R.obj b) (R.obj a ⊗ R.obj c))
    (fun i : Fin (R.rank a b c) => B a b c i) (fun i => B' a b c i))
  (h0 : ∀ a b c i, R.rank a b c ≤ i → B a b c i = 0)
  (h0' : ∀ a b c i, R.rank a b c ≤ i → B' a b c i = 0)

/-- The same representatives with other dual pairs of families. -/
abbrev rebase : Reps k γ :=
  { R with
    B := B
    B' := B'
    isDualPair := hB
    B_eq_zero := h0
    B'_eq_zero := h0' }

variable (B B') in
open Classical in
/-- The coordinate at `j` of the `i`-th vector of `B` in the vectors of `R`, or of the `i`-th
covector of `B'` in the covectors of `R`. -/
def coeff (s : Prop) (a b c : R.Label) (i j : ℕ) : k :=
  if s then tracePairing (sphericalTrace k) _ _ (B a b c i) (R.B' a b c j)
  else tracePairing (sphericalTrace k) _ _ (R.B a b c j) (B' a b c i)

include hB in
/-- **The matrix of the coordinates of the vectors and that of the covectors are inverse
transposes.** -/
theorem sum_coeff_mul (s : Prop) (a b c : R.Label) (i i' : Fin (R.rank a b c)) :
    ∑ j : Fin (R.rank a b c), R.coeff B B' s a b c i j * R.coeff B B' (¬ s) a b c i' j =
      if i = i' then 1 else 0 := by
  have key : ∀ i i' : Fin (R.rank a b c),
      ∑ j : Fin (R.rank a b c), R.coeff B B' True a b c i j * R.coeff B B' False a b c i' j =
        if i = i' then 1 else 0 := fun i i' => by
    simp only [coeff, if_true, if_false]
    exact ((R.isDualPair a b c).sum_mul (B a b c i) (B' a b c i')).trans
      (apply_eq_ite_of_isDualPair (hB a b c) (Fintype.card_fin _) i i')
  by_cases hs : s
  · simpa only [hs, not_true_eq_false] using key i i'
  · simp only [hs, not_false_eq_true, eq_comm (a := i), ← key i' i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The coordinates vanish beyond the rank. -/
theorem coeff_eq_zero (s : Prop) {a b c : R.Label} (i : ℕ) {j : ℕ} (hj : R.rank a b c ≤ j) :
    R.coeff B B' s a b c i j = 0 := by
  unfold coeff
  split_ifs
  · rw [R.B'_eq_zero a b c j hj]
    exact map_zero _
  · rw [R.B_eq_zero a b c j hj]
    exact LinearMap.map_zero₂ _ _

/-- A new vector in its coordinates, cut off at a bound on the rank. -/
theorem sum_coeff_smul_B {N : ℕ} {a b c : R.Label} (hN : R.rank a b c ≤ N) (i : ℕ) :
    ∑ j : Fin N, R.coeff B B' True a b c i j • R.B a b c j = B a b c i := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((R.isDualPair_cutoff hN).1 (B a b c i))
  rw [coeff, if_pos trivial, tracePairing_sphericalTrace]
  rfl

/-- A new covector in its coordinates, cut off at a bound on the rank. -/
theorem sum_coeff_smul_B' {N : ℕ} {a b c : R.Label} (hN : R.rank a b c ≤ N) (i : ℕ) :
    ∑ j : Fin N, R.coeff B B' False a b c i j • R.B' a b c j = B' a b c i := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((R.isDualPair_cutoff hN).2 (B' a b c i))
  rw [coeff, if_neg not_false, tracePairing_sphericalTrace]
  rfl

/-- Below the rank the families of representatives pair by the unit matrix. -/
theorem tracePairing_B_B' {a b c : R.Label} {i j : ℕ} (h : i < R.rank a b c ∨ j < R.rank a b c) :
    tracePairing (scalarTraceForm k) (R.obj b) (R.obj a ⊗ R.obj c) (R.B a b c i) (R.B' a b c j) =
      if i = j then 1 else 0 := by
  rw [← tracePairing_sphericalTrace]
  by_cases hi : i < R.rank a b c
  · by_cases hj : j < R.rank a b c
    · exact (apply_eq_ite_of_isDualPair (R.isDualPair a b c) (Fintype.card_fin _) ⟨i, hi⟩
        ⟨j, hj⟩).trans (if_congr Fin.ext_iff rfl rfl)
    · rw [R.B'_eq_zero a b c j (not_lt.1 hj), if_neg (by omega)]
      exact map_zero _
  · rw [R.B_eq_zero a b c i (not_lt.1 hi), if_neg (by have := h.resolve_left hi; omega)]
    exact LinearMap.map_zero₂ _ _

/-- **The state sum in other dual pairs.**  On a manifold with boundary, with the state of every
triangle of the boundary frozen, it is the sum weighted by the coordinates of the frozen vector or
covector. -/
theorem positionalSum_rebase {V : Type*} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
    (h : IsManifoldPair K L) {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
    (hK : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron,
      t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3)
    {F : Finset G} {de : V → V → R.Label → k}
    (hde : ∀ (e : K.OrdEdge) (j : R.Label), de e.1.1 e.1.2 j ≠ 0 → j.1 ∈ F)
    {wt wt' : V → V → V → ℕ → k}
    (h1 : ∀ t : K.OrdTriangle, t.verts ∉ L.faces →
      wt t.1.1 t.1.2.1 t.1.2.2 = 1 ∧ wt' t.1.1 t.1.2.1 t.1.2.2 = 1)
    (hL : ∀ ℓ : K.OrdEdge → R.Label, (∀ e : K.OrdEdge, de e.1.1 e.1.2 (ℓ e) ≠ 0) →
      ∀ t : K.OrdTriangle, t.verts ∈ L.faces →
        ∃ i < R.rank (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2),
          (∀ j, wt' t.1.1 t.1.2.1 t.1.2.2 j = if i = j then 1 else 0) ∧
          ∀ a, a ∉ t.verts → insert a t.verts ∈ K.faces → ∀ j, wt t.1.1 t.1.2.1 t.1.2.2 j =
            R.coeff B B' (coneTuple a t ∉ P) (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i j) :
    _root_.StateSum.positionalSum (R.rebase hB h0 h0').gp (R.rebase hB h0 h0').gn ∅ de wt' K P =
      _root_.StateSum.positionalSum R.gp R.gn ∅ de wt K P := by
  obtain ⟨N, hN⟩ := R.exists_rank_le F
  have hpure : ∀ t : K.OrdTriangle, ∃ σ : K.OrdTetrahedron, (∀ i, σ.toFun i ∉ (∅ : Set V)) ∧
      (t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3) := fun t =>
    (hK t).imp fun _ hσ => ⟨fun _ => Set.notMem_empty _, hσ⟩
  rw [R.positionalSum_eq_model hN h.finite hde fun t => Or.inr (hpure t)]
  refine ((R.rebase hB h0 h0').positionalSum_eq_model hN h.finite hde
    fun t => Or.inr (hpure t)).trans ?_
  refine (R.model hN).positionalSum_changeBases h hP
    (c := fun p q r i => B (R.incl F p) (R.incl F q) (R.incl F r) i)
    (c' := fun p q r i => B' (R.incl F p) (R.incl F q) (R.incl F r) i)
    (fun p q r => (R.rebase hB h0 h0').isDualPair_cutoff (hN p q r)) (fun t ht => ?_)
    fun ℓ hℓ t ht a ha haK => ?_
  · obtain ⟨h₁, h₂⟩ := h1 t ht
    exact ⟨funext fun i => congrFun h₁ i, funext fun i => congrFun h₂ i⟩
  · obtain ⟨i, hi, hi', hcoeff⟩ := hL (R.incl F ∘ ℓ) hℓ t ht
    refine ⟨fun hp j => (hi' j).trans ?_, fun hp j => (hi' j).trans ?_⟩
    · have hsum := R.sum_coeff_smul_B (B := B) (B' := B') (hN (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) i
      rw [← eq_true hp] at hsum
      simp only [hcoeff a ha haK]
      refine ((R.rebase hB h0 h0').tracePairing_B_B' (Or.inl hi)).symm.trans ?_
      exact congrArg (fun x => tracePairing (scalarTraceForm k) _ _ x _) hsum.symm
    · have hsum := R.sum_coeff_smul_B' (B := B) (B' := B')
        (hN (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) i
      rw [← eq_false (not_not.2 hp)] at hsum
      simp only [hcoeff a ha haK, eq_comm (a := i)]
      refine ((R.rebase hB h0 h0').tracePairing_B_B' (Or.inr hi)).symm.trans ?_
      exact congrArg (fun x => tracePairing (scalarTraceForm k) _ _ _ x) hsum.symm

end HQFT.StateSum.Reps

end
