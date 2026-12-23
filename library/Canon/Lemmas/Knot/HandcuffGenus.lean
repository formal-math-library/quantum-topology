/-
A knot of genus one: the unit circle in the complement of a handcuff graph.
-/
import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Knot.SeifertOpens
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Surface.DiscLog
import Canon.Lemmas.Topology.CommutatorLog

/-!
# A knot of genus one

The unit circle of the plane `z = 0` of `ℝ³` bounds the flat unit disc, and it bounds the torus
with one hole `Knot.handleSurface`.  Remove from `ℝ³` a handcuff graph that misses the torus with
one hole and pierces the disc: the line `x = 0`, `z = -1`, the ellipse `y = 0`,
`8 (1 + z)² + x² = 5` around it, and the ray `x = y = 0`, `8 (1 + z)² ≥ 5`, `z ≥ -1` that joins
the ellipse to infinity through the centre of the disc.  In the open set that is left,
`Knot.Handcuff.compl`, the unit circle is a knot `Knot.Handcuff.knot` whose genus is one:

* the torus with one hole is a Seifert surface of genus one in the open set
  (`Knot.Handcuff.isSeifertSurface_knot`, `Knot.Handcuff.isOfType_surface`);
* no Seifert surface of the knot in the open set is a disc
  (`Knot.Handcuff.not_isOfType_zero`).  The complex functions
  `A = 8 (1 + z)² + x² - 5 + i y` and `B = 1 + z + i x` have no zeros on the open set and are
  nowhere both positive real, their imaginary parts are `sin t` and `cos t` along the circle, and
  a disc has continuous logarithms, so `Complex.false_of_log_of_loop` applies;
* hence `Knot.Handcuff.genus_knot : Knot.genus Knot.Handcuff.knot = 1`.

In `ℝ³` itself the same circle is the unknot, of genus zero.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace Knot

namespace Handcuff

/-- The function `8 (1 + z)² + x² - 5 + i y` on `ℝ³`.  Its zero set is the ellipse `y = 0`,
`8 (1 + z)² + x² = 5`. -/
def angleA (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 5, q 1⟩

/-- The function `1 + z + i x` on `ℝ³`.  Its zero set is the line `x = 0`, `z = -1`. -/
def angleB (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨1 + q 2, q 0⟩

/-- A complex function is continuous when its real and imaginary parts are. -/
theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) := by
  have h : (fun x => (⟨f x, g x⟩ : ℂ)) =
      fun x => ((f x : ℝ) : ℂ) + ((g x : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.mk_eq_add_mul_I _ _
  rw [h]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

theorem continuous_angleA : Continuous angleA :=
  continuous_complex_mk (by fun_prop) (by fun_prop)

theorem continuous_angleB : Continuous angleB :=
  continuous_complex_mk (by fun_prop) (by fun_prop)

/-- The complement in `ℝ³` of the handcuff graph: the points where `angleA` and `angleB` do not
vanish and are not both positive real. -/
def compl : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {q | angleA q ≠ 0 ∧ angleB q ≠ 0 ∧
    ((angleA q).im ≠ 0 ∨ (angleA q).re < 0 ∨ (angleB q).im ≠ 0 ∨ (angleB q).re < 0)}
  is_open' := by
    have hA := continuous_angleA
    have hB := continuous_angleB
    refine (isOpen_ne_fun hA continuous_const).inter
      ((isOpen_ne_fun hB continuous_const).inter ?_)
    exact (isOpen_ne_fun (Complex.continuous_im.comp hA) continuous_const).union
      ((isOpen_lt (Complex.continuous_re.comp hA) continuous_const).union
        ((isOpen_ne_fun (Complex.continuous_im.comp hB) continuous_const).union
          (isOpen_lt (Complex.continuous_re.comp hB) continuous_const)))

theorem mem_compl {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ compl ↔ angleA q ≠ 0 ∧ angleB q ≠ 0 ∧
      ((angleA q).im ≠ 0 ∨ (angleA q).re < 0 ∨ (angleB q).im ≠ 0 ∨ (angleB q).re < 0) :=
  Iff.rfl

/-- The torus with one hole misses the handcuff graph. -/
theorem handleSurface_subset_compl : handleSurface ⊆ compl := by
  rintro q ⟨hq, hz⟩
  unfold handleFun at hq
  refine mem_compl.2 ⟨fun hA => ?_, fun hB => ?_, ?_⟩
  · have h1 : 8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 5 = 0 := congrArg Complex.re hA
    have h2 : q 1 = 0 := congrArg Complex.im hA
    rw [h2] at hq
    nlinarith
  · have h1 : 1 + q 2 = 0 := congrArg Complex.re hB
    have h2 : q 0 = 0 := congrArg Complex.im hB
    rw [h2, h1] at hq
    nlinarith [sq_nonneg (q 1)]
  · by_contra hcon
    simp only [not_or, not_not, not_lt] at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have h1' : q 1 = 0 := h1
    have h2' : 0 ≤ 8 * (1 + q 2) ^ 2 + q 0 ^ 2 - 5 := h2
    have h3' : q 0 = 0 := h3
    have h4' : 0 ≤ 1 + q 2 := h4
    rw [h1', h3'] at hq
    rw [h3'] at h2'
    have h5 : (1 + q 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith

/-- The unit circle of the plane `z = 0` misses the handcuff graph. -/
theorem unknot_mem_compl (i : Fin 1) (t : ℝ) : unknot i t ∈ compl :=
  handleSurface_subset_compl
    (carrier_unknot_subset_handleSurface (mem_iUnion.2 ⟨i, mem_range_self t⟩))

/-- The unit circle of the plane `z = 0`, as a knot in the complement of the handcuff graph. -/
def knot : Link (𝓡 3) compl 1 := unknot.restrict compl unknot_mem_compl

/-- The points of the knot are those of the unit circle. -/
theorem knot_apply (i : Fin 1) (t : ℝ) :
    (knot i t : EuclideanSpace ℝ (Fin 3)) = unknotCurve t := rfl

/-- In `ℝ³` the torus with one hole is a Seifert surface of the unknot. -/
theorem isSeifertSurface_unknot_handleSurface : IsSeifertSurface unknot handleSurface := by
  refine IsSeifertSurface.of_isOfType isOfType_handleSurface ?_ ?_
  · rintro p ⟨hp, hpK⟩
    refine exists_chart_handleSurface_of_neg hp.1 (lt_of_le_of_ne hp.2 fun h0 => hpK ?_)
    exact mem_carrier_unknot_iff_handleFun.2 ⟨hp.1, h0⟩
  · intro p hp
    exact exists_chart_handleSurface_of_mem_unknot hp

/-- In the complement of the handcuff graph the torus with one hole is a Seifert surface of the
knot. -/
theorem isSeifertSurface_knot :
    IsSeifertSurface knot (Subtype.val ⁻¹' handleSurface : Set compl) :=
  isSeifertSurface_unknot_handleSurface.restrict compl unknot_mem_compl
    handleSurface_subset_compl

/-- The Seifert surface of the knot in the complement of the handcuff graph has genus one. -/
theorem isOfType_surface :
    Surface.IsOfType ↥(Subtype.val ⁻¹' handleSurface : Set compl) 1 1 0 :=
  isOfType_handleSurface.of_homeomorph
    (preimageValHomeomorph handleSurface_subset_compl).symm

/-- **No Seifert surface of the knot in the complement of the handcuff graph is a disc.** -/
theorem not_isOfType_zero {F : Set compl} (hF : IsSeifertSurface knot F) :
    ¬ Surface.IsOfType F 0 1 0 := by
  intro h0
  have hsub := hF.carrier_subset
  have hval : Continuous fun s : F => ((s : compl) : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hγmem : ∀ t : ℝ, knot 0 t ∈ F := fun t => hsub (mem_iUnion.2 ⟨0, mem_range_self t⟩)
  have hγc : Continuous fun t : ℝ => (⟨knot 0 t, hγmem t⟩ : F) :=
    Continuous.subtype_mk (knot.contMDiff 0).continuous _
  have hγ0 : (⟨knot 0 (2 * π), hγmem _⟩ : F) = ⟨knot 0 0, hγmem _⟩ := by
    apply Subtype.ext
    have h := knot.periodic 0 0
    rw [zero_add] at h
    exact h
  refine Complex.false_of_log_of_loop
    (fun f hf hf0 => h0.exists_continuous_log f hf hf0)
    (A := fun s : F => angleA ((s : compl) : EuclideanSpace ℝ (Fin 3)))
    (B := fun s : F => angleB ((s : compl) : EuclideanSpace ℝ (Fin 3)))
    (continuous_angleA.comp hval) (continuous_angleB.comp hval)
    (fun s => (mem_compl.1 (s : compl).2).1) (fun s => (mem_compl.1 (s : compl).2).2.1)
    (fun s => (mem_compl.1 (s : compl).2).2.2) hγc hγ0 ?_ ?_ ?_ ?_
  · intro t
    have h : (angleA (unknotCurve t)).re = 3 + Real.cos t ^ 2 := by
      simp only [angleA, unknotCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    show 0 < (angleA (unknotCurve t)).re
    rw [h]
    positivity
  · intro t
    show 0 < (angleB (unknotCurve t)).re
    simp [angleB, unknotCurve]
  · intro t
    refine ⟨1, one_pos, ?_⟩
    show (angleA (unknotCurve t)).im = 1 * Real.sin t
    simp [angleA, unknotCurve]
  · intro t
    refine ⟨1, one_pos, ?_⟩
    show (angleB (unknotCurve t)).im = 1 * Real.cos t
    simp [angleB, unknotCurve]

/-- The unit circle bounds no disc in the complement of the handcuff graph. -/
theorem not_exists_isSeifertSurface_disc :
    ¬ ∃ F : Set compl, IsSeifertSurface knot F ∧ Surface.IsOfType F 0 1 0 :=
  fun ⟨_, hF, h0⟩ => not_isOfType_zero hF h0

/-- **The unit circle in the complement of the handcuff graph is a knot of genus one.** -/
theorem genus_knot : genus knot = 1 := by
  refine le_antisymm (genus_le isSeifertSurface_knot isOfType_surface) ?_
  by_contra hlt
  have h0 : genus knot = 0 := by omega
  obtain ⟨F', hF', hg⟩ := exists_isSeifertSurface_genus isSeifertSurface_knot
  rw [h0] at hg
  exact not_isOfType_zero hF' hg

end Handcuff

end Knot
