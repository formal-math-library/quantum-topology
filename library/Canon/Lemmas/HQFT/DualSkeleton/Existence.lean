/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaSymmetry
import Canon.Lemmas.HQFT.DualSkeleton.Vertex
import Canon.Lemmas.HQFT.StateSum.Reps

/-!
# Contraction vectors exist

In a spherical `G`-fusion category the pairing of the two orientations of a rim is perfect, so the
rims of a dual skeleton have contraction vectors.

## Main definitions

* `HQFT.DualSkeleton.ColouredRegions.ContractionVectors.ofDual`: contraction vectors that extend
  dual families.

## Main results

* `HQFT.DualSkeleton.ColouredRegions.rimPairing_comm`: the pairing is symmetric.
* `HQFT.DualSkeleton.ColouredRegions.rimPairing_turnEnds`: it does not depend on the first region.
* `HQFT.DualSkeleton.ColouredRegions.nonempty_contractionVectors`: contraction vectors exist.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB StringDiagram TensorNetwork
open SpineCalculus

universe w w' v u

noncomputable section

/-- Dual families numbered by all natural numbers and zero from some number on may be cut off
anywhere beyond it. -/
theorem TensorNetwork.isDualPair_fin_of_le {k : Type*} [Field k] {A B : Type*} [AddCommGroup A]
    [Module k A] [AddCommGroup B] [Module k B] {p : A →ₗ[k] B →ₗ[k] k} {b : ℕ → A} {b' : ℕ → B}
    {n N : ℕ} (hN : n ≤ N) (h : IsDualPair p (fun i : Fin n => b i) fun i => b' i)
    (hb : ∀ i, n ≤ i → b i = 0) (hb' : ∀ i, n ≤ i → b' i = 0) :
    IsDualPair p (fun i : Fin N => b i) fun i => b' i := by
  have hn : ∀ j : Fin N, j ∉ Set.range (Fin.castLE hN) → n ≤ j := fun j hj =>
    not_lt.1 fun h' => hj ⟨⟨j, h'⟩, rfl⟩
  refine ⟨fun x => Eq.trans (Fintype.sum_of_injective _ (Fin.castLE_injective hN) _ _
    (fun j hj => ?_) fun i => rfl).symm (h.1 x), fun y => Eq.trans
      (Fintype.sum_of_injective _ (Fin.castLE_injective hN) _ _ (fun j hj => ?_)
        fun i => rfl).symm (h.2 y)⟩
  · simp [hb j (hn j hj)]
  · simp [hb' j (hn j hj)]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- A splitting vertex followed by a merging one has the same trace when a turn moves from one
vector to the other. -/
theorem SpineCalculus.leftTrace_split_merge_turn {A B D : C} (A' B' D' : C) [ExactPairing A A']
    [ExactPairing A' A] [ExactPairing B B'] [ExactPairing D' D]
    (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A)) (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D))
    (y : 𝟙_ C ⟶ A' ⊗ (D' ⊗ B')) :
    leftTrace (Pivotal.splitLast D' x ≫ mergeVertex A' B' (Pivotal.rotateFirst A y)) =
      leftTrace (Pivotal.splitLast B y ≫ mergeVertex A D (Pivotal.rotateFirst A' x)) := by
  rw [leftTrace_comp_comm, ← leftTrace_leftPartialTrace_of_matesAgree hA,
    Pivotal.leftPartialTrace_comp_eq, raiseLeft_mergeVertex, lowerLeft_splitLast]

namespace HQFT.DualSkeleton.ColouredRegions

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [local instance] flipPairing flipPairing'

/-- Turning a vertex is linear. -/
theorem turnEnds_sum_smul {ι : Type*} (s : Finset ι) {e₁ e₂ e₃ : C × Bool} (a : ι → k)
    (x : ι → (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))) :
    turnEnds (∑ i ∈ s, a i • x i) = ∑ i ∈ s, a i • turnEnds (x i) := by
  let t : (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) →ₗ[k]
      (𝟙_ C ⟶ rowObj (endRow id [e₂, e₃, e₁])) :=
    { toFun := turnEnds
      map_add' := fun x y => by
        simp only [turnEnds_eq]
        exact Pivotal.rotateFirst_add _ x y
      map_smul' := fun c x => by
        simp only [turnEnds_eq]
        exact Pivotal.rotateFirst_smul _ c x }
  exact (map_sum t (fun i => a i • x i) s).trans
    (Finset.sum_congr rfl fun i _ => map_smul t (a i) (x i))

variable [IsAdditiveSpherical k C] {V : Type*} {X : ColouredRegions V C} {x y z : V}
  (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (v : X.rimModule x y z)

/-- The pairing of the two orientations of a rim is symmetric. -/
theorem rimPairing_comm (w : X.rimModule x z y) :
    X.rimPairing k ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩ w v = X.rimPairing k h v w :=
  (rimPairing_eq h w v).trans (rimPairing_eq' h v w).symm

/-- The pairing of the two orientations of a rim does not depend on the first region. -/
theorem rimPairing_turnEnds (w : X.rimModule y x z) :
    X.rimPairing k ⟨h.2.1, h.2.2, h.1⟩ (turnEnds v) w = X.rimPairing k h v (turnEnds w) := by
  have h' : y ≠ x ∧ x ≠ z ∧ z ≠ y := ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩
  let := X.pairing h.1
  let := X.pairing h.1.symm
  let := X.pairing h.2.1
  let := X.pairing h.2.2.symm
  refine (rimPairing_eq h' (turnEnds v) w).trans (((StateSum.sphericalTrace_apply k _).trans
    (Eq.trans (congrArg (endScalar k) ?_) (StateSum.sphericalTrace_apply k _).symm)).trans
      (rimPairing_eq' h v (turnEnds w)).symm)
  have key := leftTrace_split_merge_turn (A := X.obj x y) (B := X.obj y z) (D := X.obj z x)
    (X.obj y x) (X.obj z y) (X.obj x z) (endPairing_compatible (X.cross_swap x y h.1)
      (X.cross_swap y x h.1.symm)) v w
  refine Eq.trans ?_ (key.symm.trans ?_)
  · rw [turnEnds_eq_rotateFirst (X.cross_swap x y h.1) v]
    rfl
  · rw [turnEnds_eq_rotateFirst (X.cross_swap y x h.1.symm) w]
    rfl

variable {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k)

variable (X x y z) in
include hγ in
/-- The two orientations of a rim have dual families. -/
theorem exists_dual_rimModule :
    ∃ (n : ℕ) (b : ℕ → X.rimModule x y z) (b' : ℕ → X.rimModule x z y),
      ∀ (h : x ≠ y ∧ y ≠ z ∧ z ≠ x) (N : ℕ), n ≤ N →
        (∀ v, ∑ i : Fin N, X.rimPairing k h v (b' i) • b i = v) ∧
          ∀ w, ∑ i : Fin N, X.rimPairing k h (b i) w • b' i = w := by
  by_cases h : x ≠ y ∧ y ≠ z ∧ z ≠ x
  · let := X.pairing h.1
    let := X.pairing h.2.1
    let := X.pairing h.2.2.symm
    obtain ⟨c, c', hc, hz, hz'⟩ :=
      HQFT.StateSum.exists_isDualPair_nat hγ (X.obj x z) (X.obj x y ⊗ X.obj y z)
    let s : X.rimModule x y z ≃ₗ[k] (X.obj x z ⟶ X.obj x y ⊗ X.obj y z) :=
      .ofBijective (splitLastLinearMap (D := X.obj z x) (X.obj x z)) (bijective_splitLast _)
    let t : X.rimModule x z y ≃ₗ[k] (X.obj x y ⊗ X.obj y z ⟶ X.obj x z) :=
      .ofBijective (mergeVertexLinearMap (X.obj y x) (X.obj z y)) (bijective_mergeVertex _ _)
    have hst : ∀ v w, X.rimPairing k h v w =
        _root_.StateSum.tracePairing (_root_.StateSum.sphericalTrace k) _ _ (s v) (t w) :=
      rimPairing_eq' h
    have hN := fun N hN => isDualPair_fin_of_le (N := N) hN hc hz hz'
    exact ⟨_, fun i => s.symm (c i), fun i => t.symm (c' i), fun _ N hn =>
      ⟨fun v => s.injective (by simpa [hst] using (hN N hn).1 (s v)),
        fun w => t.injective (by simpa [hst] using (hN N hn).2 (t w))⟩⟩
  · exact ⟨0, 0, 0, fun h' => absurd h' h⟩

section Dual

variable [LinearOrder V] (K : PreAbstractSimplicialComplex V) {N : ℕ}
  (b : ∀ x y z, Fin N → X.rimModule x y z) (b' : ∀ x y z, Fin N → X.rimModule x z y)

/-- The vectors of all oriented rims that turn into those of the families `b` and `b'` at the rims
whose first region is between the greatest ball and the next one or the least one. -/
def turnedVec (i : Fin N) (x y z : V) : X.rimModule x y z :=
  let base (x y z : V) : X.rimModule x y z := if y < z then b x y z i else b' x z y i
  if y < x ∧ z < x then base x y z
  else if x < z ∧ y < z then turnEnds (base z x y) else turnEnds (turnEnds (base y z x))

variable {b b'}

/-- **Contraction vectors** that extend dual families at the rims seen from the greatest ball. -/
def ContractionVectors.ofDual (hb : ∀ x y z (h : x ≠ y ∧ y ≠ z ∧ z ≠ x), y < z → z < x →
    (∀ v, ∑ i, X.rimPairing k h v (b' x y z i) • b x y z i = v) ∧
      ∀ w, ∑ i, X.rimPairing k h (b x y z i) w • b' x y z i = w) : X.ContractionVectors K k :=
  have hmax : ∀ {x y z : V}, x ≠ y ∧ y ≠ z ∧ z ≠ x →
      (y < x ∧ z < x) ∨ (x < z ∧ y < z) ∨ (z < y ∧ x < y) := by
    intro x y z h
    rcases lt_or_gt_of_ne h.1 with h₁ | h₁ <;> rcases lt_or_gt_of_ne h.2.1 with h₂ | h₂ <;>
      rcases lt_or_gt_of_ne h.2.2 with h₃ | h₃ <;> simp [h₁, h₂, h₃, h₁.trans, h₂.trans, h₃.trans]
  have hturn : ∀ i x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x →
      turnedVec b b' i y z x = turnEnds (turnedVec b b' i x y z) := by
    intro i x y z h
    rcases hmax h with h' | h' | h'
    · simp [turnedVec, h', h'.1.not_gt]
    · simp [turnedVec, h', h'.1.not_gt, h'.2.not_gt]
    · simp [turnedVec, h', h'.1.not_gt, h'.2.not_gt, ModifiedTrace.turnEnds_three]
  have hfirst : ∀ {x y z} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x), y < x ∧ z < x → ∀ v : X.rimModule x y z,
      ∑ i, X.rimPairing k h v (turnedVec b b' i x z y) • turnedVec b b' i x y z = v := by
    intro x y z h h' v
    rcases lt_or_gt_of_ne h.2.1 with hyz | hyz
    · simpa [turnedVec, h', hyz, hyz.not_gt] using (hb x y z h hyz h'.2).1 v
    · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        ((hb x z y ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩ hyz h'.1).2 v)
      rw [rimPairing_comm h]
      simp [turnedVec, h', hyz, hyz.not_gt]
  have hstep : ∀ {x y z} (h : x ≠ y ∧ y ≠ z ∧ z ≠ x), (∀ v : X.rimModule x y z,
      ∑ i, X.rimPairing k h v (turnedVec b b' i x z y) • turnedVec b b' i x y z = v) →
        ∀ v : X.rimModule y z x, ∑ i, X.rimPairing k (x := y) (y := z) (z := x)
          ⟨h.2.1, h.2.2, h.1⟩ v (turnedVec b b' i y x z) • turnedVec b b' i y z x = v := by
    intro x y z h hv v
    have hv' := congrArg turnEnds (hv (turnEnds (turnEnds v)))
    rw [turnEnds_sum_smul, ModifiedTrace.turnEnds_three] at hv'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hv'
    rw [hturn i x y z h, hturn i y x z ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩,
      ← rimPairing_turnEnds h, ModifiedTrace.turnEnds_three]
  { card := N
    vec := turnedVec b b'
    vec_turn := fun i x y z h _ => hturn i x y z h
    sum_smul := fun {x y z} h _ => by
      rcases hmax h with h' | h' | h'
      · exact hfirst h h'
      · exact hstep ⟨h.2.2, h.1, h.2.1⟩ (hfirst _ h')
      · exact hstep _ (hstep ⟨h.2.1, h.2.2, h.1⟩ (hfirst _ h')) }

end Dual

variable (X) in
include hγ in
/-- **Contraction vectors exist** in a spherical `G`-fusion category. -/
theorem nonempty_contractionVectors [LinearOrder V] [Finite V]
    (K : PreAbstractSimplicialComplex V) : Nonempty (X.ContractionVectors K k) := by
  classical
  choose n b b' hb using exists_dual_rimModule (k := k) X (hγ := hγ)
  obtain ⟨N, hN⟩ : ∃ N, ∀ x y z, n x y z ≤ N := by
    let := Fintype.ofFinite V
    exact ⟨Finset.univ.sup fun p : V × V × V => n p.1 p.2.1 p.2.2, fun x y z =>
      Finset.le_sup (f := fun p : V × V × V => n p.1 p.2.1 p.2.2) (Finset.mem_univ (x, y, z))⟩
  exact ⟨.ofDual K (N := N) fun x y z h _ _ => hb x y z h N (hN x y z)⟩

end HQFT.DualSkeleton.ColouredRegions

end
