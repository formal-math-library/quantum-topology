/-
The mirror image of a disc with two positive punctures.
-/
import Canon.Lemmas.KnotContact.MixedStrip

/-!
# The mirror image of the strip with two positive ends

The reflection in the plane of the ellipse keeps the standard structure and the chords between the
ellipse and the point, so it carries the disc to another with the same punctures and chords.

## Main definitions

* `KnotContact.mirrorStrip`: that disc.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Complex (I)

/-- The reflection of phase space in the plane of the ellipse. -/
def mirror : Phase →ₗᵢ[ℝ] Phase where
  toFun x := (!₂[x.1 0, x.1 1, -x.1 2], !₂[x.2 0, x.2 1, -x.2 2])
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' r x := by
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
  norm_map' x := by
    simp [Prod.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem mirror_apply (x : Phase) :
    mirror x = (!₂[x.1 0, x.1 1, -x.1 2], !₂[x.2 0, x.2 1, -x.2 2]) :=
  rfl

theorem standard_mirror (x v : Phase) :
    StructureModels.standard (mirror x) (mirror v) = mirror (StructureModels.standard x v) := by
  have hn : ‖(mirror x).2‖ = ‖x.2‖ := by
    simp [mirror_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [StructureModels.standard_apply, StructureModels.standard_apply, hn, mirror_apply,
    mirror_apply]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp

/-- Convergence to a cylinder in the plane is kept by the reflection. -/
theorem IsAsymptoticToCylinder.mirror {u U : ℂ → Phase} {x σ : ℝ}
    (hu : IsAsymptoticToCylinder u x σ U) (hU : ∀ w, KnotContact.mirror (U w) = U w) :
    IsAsymptoticToCylinder (fun z => KnotContact.mirror (u z)) x σ U := by
  obtain ⟨a, ha, hd⟩ := hu
  refine ⟨a, ha, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hd n
  refine ⟨δ, hδ, C, R, fun w hw hr => le_of_eq_of_le ?_ (hC w hw hr)⟩
  have e : (fun w => ((KnotContact.mirror (u (x + Complex.exp w))).1 - (U w).1,
      ‖(U w).2‖⁻¹ • ((KnotContact.mirror (u (x + Complex.exp w))).2 - a • (U w).2))) =
      (KnotContact.mirror.toLinearIsometryEquiv rfl) ∘ fun w => ((u (x + Complex.exp w)).1 -
        (U w).1, ‖(U w).2‖⁻¹ • ((u (x + Complex.exp w)).2 - a • (U w).2)) := by
    funext v
    have h1 := congrArg (fun y : Phase => y.1 2) (hU v)
    have h2 := congrArg (fun y : Phase => y.2 2) (hU v)
    simp [mirror_apply] at h1 h2
    have z1 : (U v).1 2 = 0 := by linarith
    have z2 : (U v).2 2 = 0 := by linarith
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [mirror_apply, z1, z2]
  rw [e]
  exact LinearIsometryEquiv.norm_iteratedFDerivWithin_comp_left _ _ uniqueDiffOn_endStrip hw n

theorem mirror_toVertex (w : ℂ) :
    mirror (toVertex.cylinder false w) = toVertex.cylinder false w := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [mirror_apply, LinkChord.cylinder, flowCylinder, toVertex, axisPoint, vertex]

theorem mirror_fromVertex (w : ℂ) :
    mirror (fromVertex.cylinder true w) = fromVertex.cylinder true w := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [mirror_apply, LinkChord.cylinder, flowCylinder, fromVertex, vertex]

/-- The mirror image of the disc. -/
def mirrorStrip : LinkDisc ellipse axisPoint StructureModels.standard where
  arity := 1
  puncture := mixedStrip.puncture
  puncture_strictMono := mixedStrip.puncture_strictMono
  isPositive := mixedStrip.isPositive
  toFun z := mirror (mixedStrip.toFun z)
  top := toVertex
  chord := mixedStrip.chord
  shape := mixedStrip.shape
  contDiffOn := mirror.toContinuousLinearMap.contDiff.comp_contDiffOn mixedStrip.contDiffOn
  fibre_ne_zero z hz h := mixedStrip.fibre_ne_zero z hz (by
    ext i
    have := congrArg (fun v : Space => v i) h
    fin_cases i <;> simpa [mirror_apply] using this)
  holomorphic z hz := by
    show fderivWithin ℝ ((mirror.toLinearIsometryEquiv rfl) ∘ mixedStrip.toFun) upperHalf z 1 +
      StructureModels.standard (mirror (mixedStrip.toFun z))
        (fderivWithin ℝ ((mirror.toLinearIsometryEquiv rfl) ∘ mixedStrip.toFun) upperHalf z I) = 0
    rw [LinearIsometryEquiv.comp_fderivWithin _
      (show UniqueDiffWithinAt ℝ upperHalf z from uniqueDiffWithinAt_upper hz.1)]
    have := congrArg mirror (mixedStrip.holomorphic z hz)
    rw [map_add, map_zero, ← standard_mirror] at this
    simpa using this
  boundary s hs := by
    rcases mixedStrip.boundary s hs with ⟨h0, t, ht, hi⟩ | ⟨h1, h0⟩
    · refine Or.inl ⟨fun h => h0 (by
        ext i
        have := congrArg (fun v : Space => v i) h
        fin_cases i <;> simpa [mirror_apply] using this), t, ?_, ?_⟩
      · rw [mirror_apply, ← ht]
        ext i
        fin_cases i <;> simp [ellipse_apply]
      · rw [← hi, deriv_ellipse]
        simp [mirror_apply, PiLp.inner_apply, Fin.sum_univ_three]
    · refine Or.inr ⟨?_, fun h => h0 (by
        ext i
        have := congrArg (fun v : Space => v i) h
        fin_cases i <;> simpa [mirror_apply] using this)⟩
      rw [mirror_apply, h1]
      ext i
      fin_cases i <;> simp [axisPoint]
  asymptotic_top := mixedStrip.asymptotic_top.mirror mirror_toVertex
  asymptotic i := (mixedStrip.asymptotic i).mirror mirror_fromVertex
  cylindrical := mixedStrip.cylindrical

end KnotContact

end
