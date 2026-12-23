/-
The split tower of a single piece.
-/
import Canon.Lemmas.FloerLinks.Homology.SplitTower

/-!
# The split tower of a single piece

A complex filters itself in one step, with itself as the only piece, in height zero.

## Main definitions

* `FloerLinks.SplitTower.single`

## Main results

* `FloerLinks.SplitTower.component_single`
-/

universe w v u

open CategoryTheory Limits DerivedCategory

open ZeroObject

noncomputable section

namespace FloerLinks.SplitTower

variable {C : Type u} [Category.{v} C] [Abelian C] (ι : Type) [Fintype ι] [Unique ι]
  (B : CochainComplex C ℤ)

/-- The steps: the complex up to height zero and nothing above. -/
private abbrev singleF (r : ℤ) : CochainComplex C ℤ := if r ≤ 0 then B else 0

/-- The quotients: the complex in height zero alone. -/
private abbrev singleGr (r : ℤ) : CochainComplex C ℤ := if r = 0 then B else 0

private theorem isZero_singleF {r : ℤ} (h : 0 < r) : IsZero (singleF B r) := by
  rw [singleF, if_neg (by omega)]
  exact isZero_zero _

private theorem isZero_singleGr {r : ℤ} (h : r ≠ 0) : IsZero (singleGr B r) := by
  rw [singleGr, if_neg h]
  exact isZero_zero _

/-- **The tower with one piece, in height zero.** -/
def single : SplitTower ι (fun _ => 0) B where
  F := singleF B
  gr := singleGr B
  incl r r' h :=
    if h' : r' ≤ 0 then eqToHom (by rw [singleF, singleF, if_pos h', if_pos (by omega)]) else 0
  proj r :=
    if h' : r = 0 then eqToHom (by rw [singleF, singleGr, if_pos h', if_pos (by omega)]) else 0
  incl_proj r r' h := by
    by_cases h0 : r = 0
    · rw [dif_neg (by omega), zero_comp]
    · exact (isZero_singleGr B h0).eq_of_tgt _ _
  shortExact r r' h := by
    by_cases hr : r < 0
    · exact (ShortComplex.Splitting.ofIsIsoOfIsZero _
        (by simp only [dif_pos (show r' ≤ 0 by omega)]; infer_instance)
        (isZero_singleGr B hr.ne)).shortExact
    · refine (ShortComplex.Splitting.ofIsZeroOfIsIso _ (isZero_singleF B (by omega)) ?_).shortExact
      by_cases h0 : r = 0
      · simp only [dif_pos h0]
        infer_instance
      · exact ⟨0, (isZero_singleF B (by omega)).eq_of_src _ _,
          (isZero_singleGr B h0).eq_of_src _ _⟩
  top := ⟨0, fun _ hr => isZero_singleF B hr⟩
  neg r hr := isZero_singleGr B hr.ne
  base := eqToIso (if_pos le_rfl).symm
  piece _ := B
  inj _ r := if h : r = 0 then eqToHom (if_pos h).symm else 0
  prj _ r := if h : r = 0 then eqToHom (if_pos h) else 0
  inj_eq_zero _ _ h := dif_neg (Ne.symm h)
  prj_eq_zero _ _ h := dif_neg (Ne.symm h)
  inj_prj _ r h := by simp [← h]
  inj_prj_ne x y _ h := absurd (Subsingleton.elim x y) h
  total r := by
    by_cases h : r = 0
    · subst h
      simp
    · exact (isZero_singleGr B h).eq_of_src _ _

variable [HasDerivedCategory.{w} C]

/-- A tower with one piece has no components. -/
theorem component_single (x y : ι) : (single ι B).component x y = 0 := by
  have h : (single ι B).prj y 1 = 0 := (single ι B).prj_eq_zero y _ (by simp)
  simp [component, h]

end FloerLinks.SplitTower

end
