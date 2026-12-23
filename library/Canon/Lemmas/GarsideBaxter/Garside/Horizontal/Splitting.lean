import Canon.Lemmas.GarsideBaxter.Garside.GluedAspherical
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Component

/-!
# The horizontal splitting of the interval of an affine Coxeter element

The horizontal elements of `[1, c]`, with their components at the orbits of a horizontal system,
are a horizontal splitting of the germ of the interval. A trivial component is added to those of
the orbits, so that there is at least one in rank two, where no root is horizontal.

* `GarsideBaxter.HorizontalSystem.splitting`: the splitting.
* `GarsideBaxter.HorizontalSystem.fixed_some_iff`: the elements of the component of an orbit.
-/

namespace GarsideBaxter

open PreGerm

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}

omit [Fintype B] [DecidableEq B] in
/-- The conjugation of the germ of the interval is conjugation by the Coxeter element. -/
theorem coe_conj_coxeterBalanced (c : M.Group)
    (a : (coxeterBalanced M.toCoxeterSystem c).belowSet) :
    (((coxeterBalanced M.toCoxeterSystem c).toPreGerm.conj a : _) : M.Group) =
      c⁻¹ * (a : M.Group) * c := by
  set G := (coxeterBalanced M.toCoxeterSystem c).toPreGerm
  have h1 : (a : M.Group) * (G.rc a : M.Group) = c := (G.mul_rc a).1
  have h2 : (G.rc a : M.Group) * (G.rc (G.rc a) : M.Group) = c := (G.mul_rc _).1
  rw [show G.conj a = G.rc (G.rc a) from rfl, eq_inv_mul_of_mul_eq h2, eq_inv_mul_of_mul_eq h1]
  group

omit [Fintype B] [DecidableEq B] in
/-- The right complement in the germ of the interval. -/
theorem coe_rc_coxeterBalanced (c : M.Group)
    (a : (coxeterBalanced M.toCoxeterSystem c).belowSet) :
    (((coxeterBalanced M.toCoxeterSystem c).toPreGerm.rc a : _) : M.Group) =
      (a : M.Group)⁻¹ * c :=
  eq_inv_mul_of_mul_eq ((coxeterBalanced M.toCoxeterSystem c).toPreGerm.mul_rc a).1

namespace HorizontalSystem

variable (H : HorizontalSystem M l) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
  (hM : M.IsIrreducibleAffine)

open Classical in
/-- The component of an element of the interval, trivial at the added index. -/
noncomputable def intervalComp : Option H.Orbit →
    (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet →
      (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet
  | none, _ => ⟨1, BalancedInterval.one_mem _⟩
  | some O, a => if h : comp O (a : M.Group) ∈ reflectionInterval M.toCoxeterSystem
      (M.toCoxeterSystem.wordProd l) then ⟨comp O a, h⟩ else a

include hl hmem hM in
/-- The component of a horizontal element. -/
theorem coe_intervalComp_some (O : H.Orbit)
    {a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet}
    (ha : IsHorizontalElement M l (a : M.Group)) :
    (H.intervalComp (some O) a : M.Group) = comp O (a : M.Group) := by
  simp [intervalComp, (comp_spec hmem hl hM ha O).1.1]

include hl hmem hM in
/-- The horizontal splitting of the interval. -/
noncomputable def splitting :
    (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).toPreGerm.Horizontal
      (Option H.Orbit) where
  carrier := {a | IsHorizontalElement M l (a : M.Group)}
  comp := H.intervalComp
  one_mem := isHorizontalElement_one
  mul_mem {a b c} h ha hb := by
    have hc := c.2
    obtain ⟨h1, h2⟩ := h
    change IsHorizontalElement M l (c : M.Group)
    rw [← h1]
    exact (isHorizontalElement_mul_iff hl hmem
      (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) (h1.symm ▸ hc)
      (h1.symm ▸ h2)).2 ⟨ha, hb⟩
  left_mem {a b c} h hc :=
    ((isHorizontalElement_mul_iff hl hmem (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM)
      (h.1.symm ▸ c.2) (h.1.symm ▸ h.2)).1 (h.1.symm ▸ hc)).1
  right_mem {a b c} h hc :=
    ((isHorizontalElement_mul_iff hl hmem (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM)
      (h.1.symm ▸ c.2) (h.1.symm ▸ h.2)).1 (h.1.symm ▸ hc)).2
  conj_mem_iff {a} := by
    simp only [Set.mem_ofPred_eq, coe_conj_coxeterBalanced]
    exact isHorizontalElement_conj_iff hl hmem a.2
  rc_not_mem {a} ha := by
    simp only [Set.mem_ofPred_eq, coe_rc_coxeterBalanced]
    exact IsHorizontalElement.not_complement hl hmem hM ha
  comp_mem i {a} ha := by
    cases i with
    | none => exact isHorizontalElement_one
    | some O =>
      simp only [Set.mem_ofPred_eq, H.coe_intervalComp_some hl hmem hM O ha]
      exact (comp_spec hmem hl hM ha O).1
  comp_comp i {a} ha := by
    cases i with
    | none => rfl
    | some O =>
      have h1 := H.coe_intervalComp_some hl hmem hM O ha
      refine Subtype.ext ?_
      rw [H.coe_intervalComp_some hl hmem hM O (h1.symm ▸ (comp_spec hmem hl hM ha O).1), h1,
        comp_comp hmem hl hM ha O]
  comp_of_ne {i j} hij {a} ha := by
    cases j with
    | none => rfl
    | some O' =>
      refine Subtype.ext ?_
      cases i with
      | none =>
        rw [H.coe_intervalComp_some hl hmem hM O' isHorizontalElement_one]
        change comp O' (1 : M.Group) = 1
        exact comp_eq (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem
          isHorizontalElement_one (le_antisymm
            (le_inf le_rfl (by simp [intervalSpace])) inf_le_left)
      | some O =>
        have h1 := H.coe_intervalComp_some hl hmem hM O ha
        rw [H.coe_intervalComp_some hl hmem hM O' (h1.symm ▸ (comp_spec hmem hl hM ha O).1), h1]
        exact comp_comp_of_ne hmem hl hM ha fun e => hij (congrArg some e)
  ext {a b} ha hb h := Subtype.ext <| eq_of_comp_eq hmem hl hM ha hb fun O => by
    rw [← H.coe_intervalComp_some hl hmem hM O ha, h, H.coe_intervalComp_some hl hmem hM O hb]
  combine f hf := by
    have hfO : ∀ O : H.Orbit, IsHorizontalElement M l (f (some O) : M.Group) ∧
        comp O (f (some O) : M.Group) = (f (some O) : M.Group) := fun O => by
      obtain ⟨h1, h2⟩ := hf (some O)
      exact ⟨h1, by rw [← H.coe_intervalComp_some hl hmem hM O h1, h2]⟩
    obtain ⟨u, hu, hcomp⟩ := exists_of_comp hmem hl hM (fun O => (f (some O) : M.Group)) hfO
    refine ⟨⟨u, hu.1⟩, hu, fun i => ?_⟩
    cases i with
    | none => exact (hf none).2
    | some O => exact Subtype.ext ((H.coe_intervalComp_some hl hmem hM O hu).trans (hcomp O))
  mul_iff {a b c} ha hb hc := by
    constructor
    · intro h i
      cases i with
      | none => exact (coxeterBalanced _ _).toPreGerm.one_isMul _
      | some O =>
        obtain ⟨h1, h2⟩ := comp_mul hmem hl hM (h.1.symm ▸ hc) (h.1.symm ▸ h.2) O
        refine ⟨?_, ?_⟩
        · rw [H.coe_intervalComp_some hl hmem hM O ha, H.coe_intervalComp_some hl hmem hM O hb,
            H.coe_intervalComp_some hl hmem hM O hc, h1, h.1]
        · rw [H.coe_intervalComp_some hl hmem hM O ha, H.coe_intervalComp_some hl hmem hM O hb,
            H.coe_intervalComp_some hl hmem hM O hc]
          rw [h.1] at h2
          exact h2
    · intro h
      refine mul_eq_of_comp (H := H) hmem hl hM ha hb hc fun O => ?_
      rw [← H.coe_intervalComp_some hl hmem hM O ha, ← H.coe_intervalComp_some hl hmem hM O hb,
        ← H.coe_intervalComp_some hl hmem hM O hc]
      exact h (some O)
  conj_comp i {a} ha := by
    refine Subtype.ext ?_
    cases i with
    | none =>
      rw [coe_conj_coxeterBalanced]
      simp [intervalComp]
    | some O =>
      have ha' : IsHorizontalElement M l (((coxeterBalanced M.toCoxeterSystem
          (M.toCoxeterSystem.wordProd l)).toPreGerm.conj a : _) : M.Group) := by
        rw [coe_conj_coxeterBalanced]
        exact (isHorizontalElement_conj_iff hl hmem a.2).2 ha
      rw [H.coe_intervalComp_some hl hmem hM O ha', coe_conj_coxeterBalanced,
        coe_conj_coxeterBalanced, H.coe_intervalComp_some hl hmem hM O ha]
      exact comp_conj hmem hl hM ha O

/-- The elements of the component of an orbit are the horizontal elements with subspace in the
span of the orbit. -/
theorem fixed_some_iff {O : H.Orbit}
    {a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet} :
    (H.splitting hl hmem hM).Fixed (some O) a ↔
      IsHorizontalElement M l (a : M.Group) ∧ intervalSpace M (a : M.Group) ≤ H.orbitSpan O := by
  refine ⟨fun ⟨ha, h⟩ => ⟨ha, ?_⟩, fun ⟨ha, h⟩ => ⟨ha, Subtype.ext ?_⟩⟩
  · have h1 : comp O (a : M.Group) = (a : M.Group) :=
      (H.coe_intervalComp_some hl hmem hM O ha).symm.trans (congrArg Subtype.val h)
    have h2 := (comp_spec hmem hl hM ha O).2
    rw [h1] at h2
    exact h2.le.trans inf_le_right
  · exact (H.coe_intervalComp_some hl hmem hM O ha).trans (comp_eq
      (finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hl hmem ha
      (inf_eq_left.2 h).symm)

/-- The elements of the added component are trivial. -/
theorem fixed_none_iff
    {a : (coxeterBalanced M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)).belowSet} :
    (H.splitting hl hmem hM).Fixed none a ↔ (a : M.Group) = 1 := by
  refine ⟨fun ⟨_, h⟩ => (congrArg Subtype.val h).symm, fun h => ⟨?_, Subtype.ext h.symm⟩⟩
  change IsHorizontalElement M l (a : M.Group)
  rw [h]
  exact isHorizontalElement_one

end HorizontalSystem

end GarsideBaxter
