/-
The strip over a chord of the link, as a disc, for tests and refutations.
-/
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.LinkStrip

/-!
# The strip over a chord of the link

* `KnotContact.LinkDiscSanity.trivialStrip`: the disc over a chord, with one negative puncture.
-/

noncomputable section

namespace KnotContact.LinkDiscSanity

open scoped RealInnerProductSpace ContDiff
open Complex (I)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The covector of a chord is a unit vector. -/
theorem norm_start (c : LinkChord K p) : ‖c.start.2‖ = 1 := by
  rcases c.start_mem with ⟨s, -, h, -⟩ | ⟨-, h⟩ <;> exact h

/-- On the strip coordinate at the origin the map is the straight strip. -/
theorem flowStrip_exp_zero {x : Phase} {L a : ℝ} {w : ℂ} (h0 : 0 ≤ w.im) (hπ : w.im ≤ Real.pi) :
    flowStrip x L a 0 (Complex.exp w) =
      (x.1 + (w.im / Real.pi * L) • x.2, (a * Real.exp (L / Real.pi * w.re)) • x.2) := by
  simpa using flowStrip_exp (x := x) (L := L) (a := a) (b := 0) h0 hπ

/-- The strip over a chord, its covectors scaled by `a`, is a disc with one negative puncture. -/
def trivialStrip (hJ : IsCylindrical J) (c : LinkChord K p) {a : ℝ} (ha : 0 < a) :
    LinkDisc K p J where
  arity := 1
  puncture _ := 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  isPositive _ := false
  toFun := flowStrip c.start c.length a 0
  top := c
  chord _ := c
  shape := .inl fun _ => rfl
  contDiffOn z hz := (contDiffAt_flowStrip hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := flowStrip_snd_ne_zero (norm_start c) ha.ne' z
  holomorphic z hz :=
    fderivWithin_flowStrip hJ (norm_start c) ha hz.1 (by simpa using hz.2 0)
  boundary s hs := by
    have h2 := flowStrip_snd_ne_zero (L := c.length) (b := 0) (norm_start c) ha.ne' (s : ℂ)
    have hsc : (flowStrip c.start c.length a 0 (s : ℂ)).2 =
        (a * Real.exp (c.length / Real.pi * (halfLog (s - (0 : ℝ))).re)) • c.start.2 := rfl
    rcases lt_or_gt_of_ne (hs 0) with h | h
    · have h1 := flowStrip_fst_left (x := c.start) (L := c.length) (a := a) h
      rcases c.finish_mem with ⟨t, ht, -, ho⟩ | ⟨hp, -⟩
      · exact Or.inl ⟨h2, t, by rw [h1, ht], by
          rw [hsc, real_inner_smul_left]; exact mul_eq_zero_of_right _ ho⟩
      · exact Or.inr ⟨by rw [h1]; exact hp, h2⟩
    · have h1 := flowStrip_fst_right (x := c.start) (L := c.length) (a := a) h
      rcases c.start_mem with ⟨t, ht, -, ho⟩ | ⟨hp, -⟩
      · exact Or.inl ⟨h2, t, by rw [h1, ht], by
          rw [hsc, real_inner_smul_left]; exact mul_eq_zero_of_right _ ho⟩
      · exact Or.inr ⟨by rw [h1]; exact hp, h2⟩
  asymptotic_top := ⟨a, ha, fun n => ⟨1, one_pos, 0, 0, fun w hw _ => by
    rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
      (fun v hv => by
        simp [flowStrip_exp_zero hv.1 hv.2, LinkChord.cylinder, flowCylinder, smul_smul]) hw n]
    simp⟩⟩
  cylindrical := hJ
  asymptotic i := ⟨a, ha, fun n => ⟨1, one_pos, 0, 0, fun w hw _ => by
    rw [iteratedFDerivWithin_congr (f := fun _ : ℂ => (0 : Phase))
      (fun v hv => by
        simp [flowStrip_exp_zero hv.1 hv.2, LinkChord.cylinder, flowCylinder, smul_smul]) hw n]
    simp⟩⟩

end KnotContact.LinkDiscSanity

end
