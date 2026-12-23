/-
The collapsed homology with its operators under graded quasi-isomorphisms.
-/
import Canon.Lemmas.Grid.GradedQuasiIso
import Canon.Lemmas.Grid.Torsion.ArcLevel
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.DegreePart
import Canon.Lemmas.Grid.Torsion.OneX

/-!
# Levels and their equivalences

A level of a marked diagram with labelled components is the collapsed homology with the common
variable, for every label the operator induced by the count of the rectangles with one `X` in
a column of that label, and the operators of cell weights, which depend on the parities of the
weights at the labels.  A filtered map gives, by its parts of degree zero and of the degree of
one label, a map commuting with the first two kinds of operators.

## Main definitions

* `Grid.Diagram.LevelEquiv`: two levels are equivalent.

## Main results

* `Grid.Diagram.IsGradedQuasiIso.exists_levelMap`: a graded quasi-isomorphism gives a bijection
  commuting with the variable and the operators of the labels.
* `Grid.Diagram.IsGradedQuasiIso.levelEquiv`: if it also carries cell weights to cell weights,
  an equivalence.
* `Grid.Diagram.LevelEquiv.trans`, `Grid.Diagram.LevelEquiv.symm`.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' n'' l : ℕ}

/-- An isomorphism of collapsed homologies commutes with the common variables and carries, for
every label, the operator of the rectangles with one `X` at that label to the same operator, and the
operator of a function on the cells to that of every function with the same parities. -/
def LevelEquiv (G : Diagram n) (lab : Fin n → Fin (l + 1)) (m : Fin (l + 1) → Fin n)
    (G' : Diagram n') (lab' : Fin n' → Fin (l + 1)) (m' : Fin (l + 1) → Fin n') : Prop :=
  ∃ e : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology m',
    (∀ x, e (G.collapsedVar m x) = G'.collapsedVar m' (e x)) ∧
    (∀ t F F', IsInduced G m G m (G.oneXOp (Finset.univ.filter fun c => lab c = t)) F →
      IsInduced G' m' G' m' (G'.oneXOp (Finset.univ.filter fun c => lab' c = t)) F' →
      ∀ x, e (F x) = F' (e x)) ∧
    ∀ c c', (∀ t, G.labelParity lab c t = G'.labelParity lab' c' t) →
      ∀ x, e (G.cellMap m c x) = G'.cellMap m' c' (e x)

/-- The columns of a label are those of a component. -/
theorem filter_label_eq_columns (G : Diagram n) {lab : Fin n → Fin (l + 1)}
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c) (t : Fin (l + 1)) :
    (Finset.univ.filter fun c => lab c = t) = G.columns (e.symm t) := by
  ext c
  rw [Finset.mem_filter, G.mem_columns, Equiv.eq_symm_apply, he]
  simp

/-- The columns of a component are closed under the next column. -/
theorem mem_columns_next_iff (G : Diagram n) (C : G.Component) (c : Fin n) :
    c ∈ G.columns C ↔ G.next c ∈ G.columns C := by
  rw [G.mem_columns, G.mem_columns, G.comp_next]

/-- Over the field with two elements no sign matters. -/
private theorem rectOp_eq_one (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    G.rectOp (ZMod 2) S ∅ = G.rectOp (ZMod 2) (fun _ => 1) ∅ := by
  unfold rectOp
  simp only [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0)]

/-- Over the field with two elements the graded differential counts rectangles. -/
theorem blockedBoundary_eq_countOp_zero (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    G.blockedBoundary (ZMod 2) S ∅ = G.countOp (ZMod 2) ∅ 0 := by
  rw [← G.blockedBoundary_one_eq_countOp]
  unfold blockedBoundary
  simp only [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0)]

/-- Over the field with two elements a sum is zero exactly when the summands are equal. -/
private theorem add_eq_zero_iff_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (f g : M) :
    f + g = 0 ↔ f = g := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-- The variable of a column of a component shifts the multi-degree. -/
private theorem multiDegree_mulVar (G : Diagram n) (e : G.Component ≃ Fin (l + 1))
    {m : Fin (l + 1) → Fin n} (hme : ∀ i, e (G.comp (m i)) = i) (t : Fin (l + 1))
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.multiDegree e (g.1, g.2 + Pi.single (m t) 1) =
      G.multiDegree e g + -Pi.single t 1 := by
  rw [G.multiDegree_add_single, hme]

/-- **A graded quasi-isomorphism gives a map of levels.**  Its part preserving the bidegrees
induces a bijection of collapsed homologies that commutes with the common variables and with the
operators of every label. -/
theorem IsGradedQuasiIso.exists_levelMap {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} {m' : Fin (l + 1) → Fin n'} {e : G.Component ≃ Fin (l + 1)}
    {e' : G'.Component ≃ Fin (l + 1)} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    {φ φ₀ : Gens n →ₗ[ZMod 2] Gens n'} {ε : ℤˣ}
    (h : G.IsGradedQuasiIso (ZMod 2) G' m m' e e' S S' φ φ₀ ε)
    (he : ∀ c, e (G.comp c) = lab c) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (hm : ∀ i, lab (m i) = i) (hm' : ∀ i, lab' (m' i) = i) :
    ∃ u : G.collapsedHomology m ≃ₗ[ZMod 2] G'.collapsedHomology m',
      IsInduced G m G' m' φ₀ u.toLinearMap ∧
      (∀ x, u (G.collapsedVar m x) = G'.collapsedVar m' (u x)) ∧
      ∀ t F F', IsInduced G m G m (G.oneXOp (Finset.univ.filter fun c => lab c = t)) F →
        IsInduced G' m' G' m' (G'.oneXOp (Finset.univ.filter fun c => lab' c = t)) F' →
        ∀ x, u (F x) = F' (u x) := by
  classical
  obtain ⟨hd, hU, h₀, hlt, hd₀, hinj, hsurj⟩ := h
  rw [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0), one_smul, G.rectOp_eq_one,
    G'.rectOp_eq_one] at hd
  rw [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0), one_smul,
    G.blockedBoundary_eq_countOp_zero, G'.blockedBoundary_eq_countOp_zero] at hd₀
  rw [G.blockedBoundary_eq_countOp_zero, G'.blockedBoundary_eq_countOp_zero] at hinj hsurj
  have hme : ∀ i, e (G.comp (m i)) = i := fun i => (he _).trans (hm i)
  have hme' : ∀ i, e' (G'.comp (m' i)) = i := fun i => (he' _).trans (hm' i)
  set A := G.multiDegree e
  set A' := G'.multiDegree e'
  have hdeg : ∀ g g', φ₀ (Finsupp.single g 1) g' ≠ 0 → A' g' = A g := fun g g' hne => by
    by_contra hc
    exact hne ((Finsupp.mem_supported' _ _).1 (h₀ g) g' fun hg => hc (congrArg Prod.snd hg))
  have hlow : ∀ g g', (φ - φ₀) (Finsupp.single g 1) g' ≠ 0 → A' g' < A g := fun g g' hne => by
    by_contra hc
    exact hne ((Finsupp.mem_supported' _ _).1 (hlt g) g' fun hg => hc hg.2)
  have hφ : Lowers A A' φ := fun g g' hne => by
    by_cases h1 : φ₀ (Finsupp.single g 1) g' = 0
    · refine (hlow g g' ?_).le
      rw [LinearMap.sub_apply, Finsupp.sub_apply, h1, sub_zero]
      exact hne
    · exact (hdeg g g' h1).le
  have hpart : partMap A A' 0 φ = φ₀ := partMap_zero_eq hdeg hlow
  have hU' : ∀ δ t, partMap A A' δ φ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ partMap A A' δ φ := fun δ t =>
    partMap_comp_lmapDomain (G.multiDegree_mulVar e hme t) (G'.multiDegree_mulVar e' hme' t)
      (hU t) δ
  have hU₀ : ∀ t, φ₀ ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) (m t) =
      mulVar (ZMod 2) (Equiv.Perm (Fin n')) (m' t) ∘ₗ φ₀ := fun t => hpart ▸ hU' 0 t
  have hcomm : ∀ z, φ₀ (G.countOp (ZMod 2) ∅ 0 z) - G'.countOp (ZMod 2) ∅ 0 (φ₀ z) ∈
      collapseRel m' := fun z => by
    have h1 := LinearMap.congr_fun hd₀ z
    simp only [LinearMap.comp_apply] at h1
    rw [h1, sub_self]
    exact zero_mem _
  obtain ⟨F₀, hF₀, -⟩ :=
    G.existsUnique_isInduced m G' m' φ₀ (collapseRel_le_comap φ₀ hU₀) hcomm
  have hbij : Function.Bijective F₀ :=
    bijective_of_isInduced (fun a b hab => by rw [← hme a, hab, hme b])
      (fun a b hab => by rw [← hme' a, hab, hme' b]) φ₀ hU₀ hd₀ hinj hsurj hF₀
  refine ⟨LinearEquiv.ofBijective F₀ hbij, hF₀, fun x => ?_, fun t F F' hF hF' x => ?_⟩
  · induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨x, hx⟩ := x
      induction x using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨h1, hv⟩ := (G.isInduced_collapsedVar m) z hx
        obtain ⟨h2, hf⟩ := hF₀ z hx
        obtain ⟨h3, hf'⟩ := hF₀ _ h1
        obtain ⟨h4, hv'⟩ := (G'.isInduced_collapsedVar m') _ h2
        simp only [LinearEquiv.ofBijective_apply]
        rw [hv, hf', hf, hv']
        congr 2
        exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hU₀ 0) z)
  · rw [G.filter_label_eq_columns e he t] at hF
    rw [G'.filter_label_eq_columns e' he' t] at hF'
    -- the product rule in the degree of the label
    have hrule : φ₀ ∘ₗ G.oneXOp (G.columns (e.symm t)) +
        G'.oneXOp (G'.columns (e'.symm t)) ∘ₗ φ₀ =
        G'.countOp (ZMod 2) ∅ 0 ∘ₗ partMap A A' (Pi.single t 1) φ +
          partMap A A' (Pi.single t 1) φ ∘ₗ G.countOp (ZMod 2) ∅ 0 := by
      have h1 := partMap_comp (G.intLowers_rectOp e).lowers hφ (Or.inl (G.intLowers_rectOp e)) t
      have h2 := partMap_comp hφ (G'.intLowers_rectOp e').lowers
        (Or.inr (G'.intLowers_rectOp e')) t
      rw [G.partMap_zero_rectOp, G.partMap_single_rectOp, hpart, hd] at h1
      rw [G'.partMap_zero_rectOp, G'.partMap_single_rectOp, hpart] at h2
      have h3 := h1.symm.trans h2
      rw [← add_eq_zero_iff_eq] at h3 ⊢
      rw [← h3]
      abel
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨x, hx⟩ := x
      induction x using Submodule.Quotient.induction_on with
      | _ z =>
        obtain ⟨h1, hFz⟩ := hF z hx
        obtain ⟨h2, hf⟩ := hF₀ z hx
        obtain ⟨h3, hf'⟩ := hF₀ _ h1
        obtain ⟨h4, hF'z⟩ := hF' _ h2
        simp only [LinearEquiv.ofBijective_apply]
        rw [hFz, hf', hf, hF'z]
        refine (Submodule.Quotient.eq _).2 ⟨Submodule.Quotient.mk
          (partMap A A' (Pi.single t 1) φ z), ?_⟩
        have hz : G.countOp (ZMod 2) ∅ 0 z ∈ collapseRel m :=
          (Submodule.Quotient.mk_eq_zero _).1 hx
        refine (Submodule.Quotient.eq _).2 ?_
        have h5 := LinearMap.congr_fun hrule z
        simp only [LinearMap.comp_apply, LinearMap.add_apply] at h5
        beta_reduce
        rw [ZModModule.sub_eq_add, ZModModule.sub_eq_add, h5, ← add_assoc, ZModModule.add_self,
          zero_add]
        exact collapseRel_le_comap _ (hU' (Pi.single t 1)) hz

/-- **A graded quasi-isomorphism that carries cell weights to cell weights gives an equivalence
of levels.** -/
theorem IsGradedQuasiIso.levelEquiv {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} {m' : Fin (l + 1) → Fin n'} {e : G.Component ≃ Fin (l + 1)}
    {e' : G'.Component ≃ Fin (l + 1)} {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    {φ φ₀ : Gens n →ₗ[ZMod 2] Gens n'} {ε : ℤˣ}
    (h : G.IsGradedQuasiIso (ZMod 2) G' m m' e e' S S' φ φ₀ ε)
    (he : ∀ c, e (G.comp c) = lab c) (he' : ∀ c, e' (G'.comp c) = lab' c)
    (hm : ∀ i, lab (m i) = i) (hm' : ∀ i, lab' (m' i) = i)
    (hcell : ∀ F, IsInduced G m G' m' φ₀ F → ∀ c c',
      (∀ t, G.labelParity lab c t = G'.labelParity lab' c' t) →
        ∀ x, F (G.cellMap m c x) = G'.cellMap m' c' (F x)) :
    G.LevelEquiv lab m G' lab' m' :=
  let ⟨u, hu, hv, hF⟩ := h.exists_levelMap he he' hm hm'
  ⟨u, hv, hF, hcell _ hu⟩

/-- Levels compose, through a validly labelled diagram. -/
theorem LevelEquiv.trans {G : Diagram n} {G' : Diagram n'} {G'' : Diagram n''}
    {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1)} {lab'' : Fin n'' → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} {m' : Fin (l + 1) → Fin n'} {m'' : Fin (l + 1) → Fin n''}
    (h : G.LevelEquiv lab m G' lab' m') (h' : G'.LevelEquiv lab' m' G'' lab'' m'')
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c) :
    G.LevelEquiv lab m G'' lab'' m'' := by
  obtain ⟨u, hv, hF, hR⟩ := h
  obtain ⟨u', hv', hF', hR'⟩ := h'
  refine ⟨u.trans u', fun x => ?_, fun t F F'' h₁ h₂ x => ?_, fun c c'' hc x => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hv, hv']
  · obtain ⟨F', h₃⟩ :=
      G'.exists_oneXOp_isInduced m' (G'.mem_columns_next_iff (e'.symm t))
    rw [← G'.filter_label_eq_columns e' he' t] at h₃
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hF t F F' h₁ h₃,
      hF' t F' F'' h₃ h₂]
  · obtain ⟨c', -, hc'⟩ := G'.exists_labelParity_eq (lab := lab')
      (fun t => ⟨_, (he' _).symm.trans
        (by rw [Function.surjInv_eq G'.comp_surjective (e'.symm t), Equiv.apply_symm_apply])⟩)
      (m' 0) (G.sum_labelParity lab c)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hR c c' (fun t => (hc' t).symm),
      hR' c' c'' fun t => (hc' t).trans (hc t)]

/-- Levels can be exchanged. -/
theorem LevelEquiv.symm {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1)}
    {m : Fin (l + 1) → Fin n} {m' : Fin (l + 1) → Fin n'}
    (h : G.LevelEquiv lab m G' lab' m') : G'.LevelEquiv lab' m' G lab m := by
  obtain ⟨u, hv, hF, hR⟩ := h
  refine ⟨u.symm, fun x => u.injective ?_, fun t F' F h₁ h₂ x => u.injective ?_,
    fun c' c hc x => u.injective ?_⟩
  · rw [u.apply_symm_apply, hv, u.apply_symm_apply]
  · rw [u.apply_symm_apply, hF t F F' h₂ h₁, u.apply_symm_apply]
  · rw [u.apply_symm_apply, hR c c' (fun t => (hc t).symm), u.apply_symm_apply]

/-- A validly marked diagram has the level of itself. -/
theorem LevelEquiv.refl (G : Diagram n) {lab : Fin n → Fin (l + 1)} {m : Fin (l + 1) → Fin n}
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (hm : ∀ t, lab (m t) = t) : G.LevelEquiv lab m G lab m := by
  refine ⟨LinearEquiv.refl _ _, fun x => rfl, fun t F F' hF hF' x => ?_, fun c c' hc x => ?_⟩
  · induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨x, hx⟩ := x
      induction x using Submodule.Quotient.induction_on with
      | _ z => exact (hF z hx).2.trans (hF' z hx).2.symm
  · rw [cellMap_eq_of_labelParity_eq e he hm hc]
    rfl

end Diagram

end Grid
