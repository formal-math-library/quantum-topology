/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Labels
import Canon.Lemmas.StateSum.Graded.Moves

/-!
# Representatives of a graded category and their finite label models

* `HQFT.StateSum.nonempty_reps`: a spherical fusion graded category has representatives with
  dual pairs of morphisms.
* `HQFT.StateSum.Reps.rank_eq_zero`, `Reps.gp_eq_zero`, `Reps.gn_eq_zero`: triangles whose
  degrees do not multiply have no states, and the weights of the tetrahedra vanish there.
* `HQFT.StateSum.Reps.exists_star`, `Reps.star`: the labels of reversed edges; they have the
  inverse degree and the same weight.
* `HQFT.StateSum.Reps.model`: over a finite set of degrees and a bound on the ranks the
  representatives form a label model whose weights are those of `Reps`; it has the symmetry
  under exchanges of neighbouring vertices given by `Reps.star`.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork
open _root_.StateSum (tracePairing scalarTraceForm)

universe w w' v₁ u₁

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- The trace pairing of the spherical trace is that of the trace form of the pivotal structure. -/
theorem tracePairing_sphericalTrace (X Y : C) :
    tracePairing (_root_.StateSum.sphericalTrace k) X Y =
      tracePairing (scalarTraceForm k) X Y := by
  rw [_root_.StateSum.sphericalTrace_eq_scalarTraceForm]

/-- Between two objects of a spherical fusion graded category there is a dual pair of families
for the trace pairing, indexed by `ℕ` and zero beyond the dimension. -/
theorem exists_isDualPair_nat (hγ : γ.IsGFusion k) (X Y : C) :
    ∃ (b : ℕ → (X ⟶ Y)) (b' : ℕ → (Y ⟶ X)),
      IsDualPair (tracePairing (_root_.StateSum.sphericalTrace k) X Y)
          (fun i : Fin (Module.finrank k (X ⟶ Y)) => b i) (fun i => b' i) ∧
        (∀ i, Module.finrank k (X ⟶ Y) ≤ i → b i = 0) ∧
          ∀ i, Module.finrank k (X ⟶ Y) ≤ i → b' i = 0 := by
  have := fun A B : C => IsAdditiveSpherical.finite_hom (k := k) A B
  obtain ⟨c, c', hc⟩ := _root_.StateSum.exists_isDualPair_tracePairing k hγ.unit_end
    hγ.isNonDegenerate X Y
  refine ⟨fun i => if h : i < Module.finrank k (X ⟶ Y) then c ⟨i, h⟩ else 0,
    fun i => if h : i < Module.finrank k (X ⟶ Y) then c' ⟨i, h⟩ else 0, ?_,
    fun i hi => dif_neg hi.not_gt, fun i hi => dif_neg hi.not_gt⟩
  rw [tracePairing_sphericalTrace]
  simpa using hc

/-- **A spherical fusion graded category has representatives.** -/
theorem nonempty_reps (hγ : γ.IsGFusion k) : Nonempty (Reps k γ) := by
  choose n S hS using hγ.exists_simples
  choose B B' hB hz hz' using fun a b c : Σ g, Fin (n g) =>
    exists_isDualPair_nat hγ (S b.1 b.2) (S a.1 a.2 ⊗ S c.1 c.2)
  exact ⟨⟨n, S, hS, B, B', hB, hz, hz'⟩⟩

namespace Reps

variable (R : Reps k γ)

/-- The representatives of all degrees are a family of labels. -/
theorem isLabelFamily : _root_.StateSum.Graded.IsLabelFamily k γ (fun j : R.Label => j.1) R.obj where
  mem j := (R.isRepresentative j.1).mem j.2
  isSimpleObject j := (R.isRepresentative j.1).end_scalar j.2
  eq_zero := by
    rintro ⟨g, i⟩ ⟨h, j⟩ hne f
    by_cases hgh : g = h
    · subst hgh
      exact (R.isRepresentative g).eq_zero i j (fun hij => hne (by rw [hij])) f
    · exact γ.eq_zero_of_ne hgh ((R.isRepresentative g).mem i) ((R.isRepresentative h).mem j) f

/-- The representatives cover every degree. -/
theorem covers (g : G) :
    _root_.StateSum.Graded.Covers γ (fun j : R.Label => j.1) R.obj g := fun X hX => by
  classical
  obtain ⟨m, a, ha⟩ :=
    _root_.StateSum.Graded.covers_label R.isRepresentative {g} (Finset.mem_singleton_self g) X hX
  exact ⟨m, fun l => ⟨⟨⟨(a l).1.1.1, (a l).1.1.2⟩, (a l).1.2⟩, (a l).2⟩, ha⟩

/-- A triangle whose degrees do not multiply has no state. -/
theorem rank_eq_zero {a b c : R.Label} (h : b.1 ≠ a.1 * c.1) : R.rank a b c = 0 := by
  have : Subsingleton (R.obj b ⟶ R.obj a ⊗ R.obj c) :=
    ⟨fun f f' => by
      rw [_root_.StateSum.Graded.vec_eq_zero R.isLabelFamily h f,
        _root_.StateSum.Graded.vec_eq_zero R.isLabelFamily h f']⟩
  exact Module.finrank_zero_of_subsingleton

/-- The weight of a positive tetrahedron vanishes off the states. -/
theorem gp_eq_zero_of_rank_le {a b c d e f : R.Label} {i0 i1 i2 i3 : ℕ}
    (h : R.rank d e c ≤ i0 ∨ R.rank d f b ≤ i1 ∨ R.rank e f a ≤ i2 ∨ R.rank c b a ≤ i3) :
    R.gp a b c d e f i0 i1 i2 i3 = 0 := by
  rcases h with h | h | h | h
  · rw [gp, R.B'_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gp, R.B_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gp, R.B'_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gp, R.B_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl

/-- The weight of a negative tetrahedron vanishes off the states. -/
theorem gn_eq_zero_of_rank_le {a b c d e f : R.Label} {i0 i1 i2 i3 : ℕ}
    (h : R.rank d e c ≤ i0 ∨ R.rank d f b ≤ i1 ∨ R.rank e f a ≤ i2 ∨ R.rank c b a ≤ i3) :
    R.gn a b c d e f i0 i1 i2 i3 = 0 := by
  rcases h with h | h | h | h
  · rw [gn, R.B_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gn, R.B'_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gn, R.B_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl
  · rw [gn, R.B'_eq_zero _ _ _ _ h]; erw [map_zero]; try rfl

/-- The weight of a positive tetrahedron vanishes unless the degrees multiply along its four
triangles. -/
theorem gp_eq_zero {a b c d e f : R.Label}
    (h : ¬ (e.1 = d.1 * c.1 ∧ f.1 = d.1 * b.1 ∧ f.1 = e.1 * a.1 ∧ b.1 = c.1 * a.1))
    (i0 i1 i2 i3 : ℕ) : R.gp a b c d e f i0 i1 i2 i3 = 0 := by
  refine R.gp_eq_zero_of_rank_le ?_
  simp only [not_and_or] at h
  rcases h with h | h | h | h <;> simp [R.rank_eq_zero h]

/-- The weight of a negative tetrahedron vanishes unless the degrees multiply along its four
triangles. -/
theorem gn_eq_zero {a b c d e f : R.Label}
    (h : ¬ (e.1 = d.1 * c.1 ∧ f.1 = d.1 * b.1 ∧ f.1 = e.1 * a.1 ∧ b.1 = c.1 * a.1))
    (i0 i1 i2 i3 : ℕ) : R.gn a b c d e f i0 i1 i2 i3 = 0 := by
  refine R.gn_eq_zero_of_rank_le ?_
  simp only [not_and_or] at h
  rcases h with h | h | h | h <;> simp [R.rank_eq_zero h]

/-- The weight of a label is its value of the trace form on the identity. -/
theorem weight_eq_scalarTraceForm (j : R.Label) :
    R.weight j = scalarTraceForm k (R.obj j) (𝟙 _) := by
  rw [weight, _root_.StateSum.sphericalTrace_eq_scalarTraceForm]

/-- The dimension of a component is the sum of the squares of the weights of its labels. -/
theorem categoryDim_eq_sum (g : G) :
    PivotalCategoryB.categoryDim k (R.S g) = ∑ i, R.weight ⟨g, i⟩ ^ 2 := by
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight, obj, _root_.StateSum.sphericalTrace_id]

/-- The hypothesis of the state sum on the neutral component makes its dimension non-zero. -/
theorem categoryDim_ne_zero
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0) :
    PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := by
  rw [R.categoryDim_eq_sum]
  exact hdim _ _ (R.isRepresentative 1)

/-- There is a permutation of the labels that inverts the degrees and takes every object to its
dual. -/
theorem exists_star : ∃ star : R.Label ≃ R.Label, ∀ j, (star j).1 = j.1⁻¹ ∧
    Nonempty (R.obj (star j) ≅ ((R.obj j)ᘁ : C)) :=
  R.isLabelFamily.exists_star fun j => R.covers (j.1⁻¹)

/-- The label of a reversed edge. -/
def star : R.Label ≃ R.Label :=
  R.exists_star.choose

/-- A reversed edge has the inverse degree. -/
@[simp]
theorem fst_star (j : R.Label) : (R.star j).1 = j.1⁻¹ :=
  (R.exists_star.choose_spec j).1

/-- The object of a reversed edge is the dual. -/
def starIso (j : R.Label) : R.obj (R.star j) ≅ ((R.obj j)ᘁ : C) :=
  (R.exists_star.choose_spec j).2.some

/-- A reversed edge has the same weight. -/
theorem weight_star (j : R.Label) : R.weight (R.star j) = R.weight j := by
  rw [R.weight_eq_scalarTraceForm, R.weight_eq_scalarTraceForm]
  exact (_root_.StateSum.traceDualOfIso k (R.starIso j)).tr_id_eq
    fun _ _ f g => _root_.StateSum.scalarTraceForm_comp_comm k f g

/-- Reversing twice gives the label back. -/
theorem star_star (j : R.Label) : R.star (R.star j) = j := by
  refine R.isLabelFamily.eq_of_iso ⟨?_⟩
  let p : ExactPairing (R.obj (R.star j)) (((R.obj j)ᘁ : C)ᘁ : C) :=
    exactPairingCongrLeft (R.starIso j)
  exact R.starIso (R.star j) ≪≫ rightDualIso inferInstance p ≪≫
    (PivotalCategoryB.pivotalIso (R.obj j)).symm

/-! ### Finite label models -/

variable (F : Finset G) {N : ℕ}

/-- The labels of the degrees in a finite set. -/
abbrev FinLabel : Type w' :=
  Σ g : F, Fin (R.n g)

/-- A label of a degree in the finite set, as a label. -/
def incl (j : R.FinLabel F) : R.Label :=
  ⟨j.1, j.2⟩

/-- Labels are included injectively. -/
theorem incl_injective : Function.Injective (R.incl F) := by
  rintro ⟨⟨g, hg⟩, i⟩ ⟨⟨g', hg'⟩, i'⟩ h
  obtain rfl : g = g' := congrArg Sigma.fst h
  obtain rfl : i = i' := by simpa [incl] using h
  rfl

/-- The labels of the finite family are those with a degree in the set. -/
theorem exists_incl_eq {j : R.Label} (hj : j.1 ∈ F) : ∃ j', R.incl F j' = j :=
  ⟨⟨⟨j.1, hj⟩, j.2⟩, rfl⟩

/-- Some number bounds the ranks of all triples of labels of finitely many degrees. -/
theorem exists_rank_le :
    ∃ N, ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N :=
  ⟨Finset.univ.sup fun t : R.FinLabel F × R.FinLabel F × R.FinLabel F =>
      R.rank (R.incl F t.1) (R.incl F t.2.1) (R.incl F t.2.2),
    fun a b c => Finset.le_sup (f := fun t : R.FinLabel F × R.FinLabel F × R.FinLabel F =>
      R.rank (R.incl F t.1) (R.incl F t.2.1) (R.incl F t.2.2)) (Finset.mem_univ (a, b, c))⟩

variable {F}

/-- The families of the representatives, cut off at a bound on the ranks, are dual pairs. -/
theorem isDualPair_cutoff {a b c : R.Label} (h : R.rank a b c ≤ N) :
    IsDualPair (tracePairing (scalarTraceForm k) (R.obj b) (R.obj a ⊗ R.obj c))
      (fun i : Fin N => R.B a b c i) (fun i : Fin N => R.B' a b c i) := by
  rw [← tracePairing_sphericalTrace]
  have key := (R.isDualPair a b c).extend (Fin.castLE_injective h)
  have hx : ∀ {A : Type v₁} [AddCommGroup A] (f : ℕ → A), (∀ i, R.rank a b c ≤ i → f i = 0) →
      Function.extend (Fin.castLE h) (fun i : Fin (R.rank a b c) => f i) 0 =
        fun i : Fin N => f i := by
    intro A _ f hf
    funext i
    by_cases hi : (i : ℕ) < R.rank a b c
    · rw [show i = Fin.castLE h ⟨i, hi⟩ from Fin.ext rfl, (Fin.castLE_injective h).extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ ?_, hf i (not_lt.1 hi), Pi.zero_apply]
      rintro ⟨x, rfl⟩
      exact hi x.isLt
  rw [← hx (R.B a b c) (R.B_eq_zero a b c), ← hx (R.B' a b c) (R.B'_eq_zero a b c)]
  exact key

variable (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)

/-- The label model of the representatives over a finite set of degrees, with `N` states. -/
abbrev model : _root_.StateSum.LabelModel k (R.FinLabel F) (Fin N) :=
  _root_.StateSum.categoryLabelModel (scalarTraceForm k)
    (_root_.StateSum.Graded.label R.S F)
    (fun a b c i => R.B (R.incl F a) (R.incl F b) (R.incl F c) i)
    (fun a b c i => R.B' (R.incl F a) (R.incl F b) (R.incl F c) i)
    (fun a b c => R.isDualPair_cutoff (hN a b c))

/-- The weights of the labels of the model are those of the representatives. -/
theorem model_d (j : R.FinLabel F) : (R.model hN).d j = R.weight (R.incl F j) :=
  (R.weight_eq_scalarTraceForm (R.incl F j)).symm

/-- The positive weight of the model is that of the representatives. -/
theorem model_gp (a b c d e f : R.FinLabel F) (i0 i1 i2 i3 : Fin N) :
    (R.model hN).gp a b c d e f i0 i1 i2 i3 =
      R.gp (R.incl F a) (R.incl F b) (R.incl F c) (R.incl F d) (R.incl F e) (R.incl F f)
        i0 i1 i2 i3 := by
  simp only [gp, _root_.StateSum.sphericalTrace_eq_scalarTraceForm]
  rfl

/-- The negative weight of the model is that of the representatives. -/
theorem model_gn (a b c d e f : R.FinLabel F) (i0 i1 i2 i3 : Fin N) :
    (R.model hN).gn a b c d e f i0 i1 i2 i3 =
      R.gn (R.incl F a) (R.incl F b) (R.incl F c) (R.incl F d) (R.incl F e) (R.incl F f)
        i0 i1 i2 i3 := by
  simp only [gn, _root_.StateSum.sphericalTrace_eq_scalarTraceForm]
  rfl

/-- When the set of degrees is closed under inversion, exchanges of neighbouring vertices are a
symmetry of the model, the label of a reversed edge being `Reps.star`. -/
theorem exists_swapData (hF : ∀ g ∈ F, g⁻¹ ∈ F) :
    ∃ D : (R.model hN).SwapData, ∀ j, R.incl F (D.star j) = R.star (R.incl F j) := by
  have hmem : ∀ j : R.FinLabel F, (R.star (R.incl F j)).1 ∈ F := fun j => by
    rw [R.fst_star]
    exact hF _ j.1.2
  let s : R.FinLabel F → R.FinLabel F := fun j =>
    ⟨⟨(R.star (R.incl F j)).1, hmem j⟩, (R.star (R.incl F j)).2⟩
  have hs : ∀ j, R.incl F (s j) = R.star (R.incl F j) := fun _ => rfl
  have hinv : Function.Involutive s := fun j =>
    R.incl_injective F (by rw [hs, hs, R.star_star])
  exact ⟨_root_.StateSum.categoryLabelModel_swapData
    (fun X Y f g => _root_.StateSum.scalarTraceForm_comp_comm k f g)
    (_root_.StateSum.Graded.label R.S F) (hinv.toPerm s)
    (fun j => _root_.StateSum.traceDualOfIso k (R.starIso (R.incl F j))) _ _
    (fun a b c => R.isDualPair_cutoff (hN a b c)), hs⟩

end Reps

end HQFT.StateSum

end
