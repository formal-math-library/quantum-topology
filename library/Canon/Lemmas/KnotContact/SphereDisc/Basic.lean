/-
Holomorphic discs in the cotangent bundle of the sphere.
-/
import Canon.KnotContact.ConormalDGA
import Canon.Lemmas.KnotContact.SphereDisc.Tangent
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeSections

/-!
# Discs in the cotangent bundle of the sphere

The lines of the Reeb flow are the points of the cotangent bundle of the sphere: a unit vector `p`
and a vector `q` normal to it are the line along `p` through `q`.  An almost complex structure that
is lifted from there has discs there: their boundary is on the image of the unit conormal lift of
the knot, and lifts to it.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

/-- The almost complex structure of the cotangent bundle of the sphere from which `J` is lifted. -/
def sphereStructure (J : Phase → Phase →L[ℝ] Phase) (l : Phase) : Phase →L[ℝ] Phase :=
  (lineMotion l).comp ((J l).comp (lineVector l))

variable {J : Phase → Phase →L[ℝ] Phase} {x : Phase} {U W : ℂ → Phase} {z : ℂ}

theorem contDiffOn_sphereStructure (hJ : IsCylindrical J) :
    ContDiffOn ℝ ∞ (sphereStructure J) {x | x.2 ≠ 0} :=
  contDiff_lineMotion.contDiffOn.clm_comp (hJ.contDiffOn.clm_comp contDiff_lineVector.contDiffOn)

theorem differentiableAt_sphereStructure (hJ : IsCylindrical J) (hx : x.2 ≠ 0) :
    DifferentiableAt ℝ (sphereStructure J) x :=
  ((contDiffOn_sphereStructure hJ).contDiffAt ((isOpen_ne_fun continuous_snd
    continuous_const).mem_nhds hx)).differentiableAt (by simp)

theorem formCurl_fderiv_orientedLine (hx : x.2 ≠ 0) (v w : Phase) :
    formCurl (fderiv ℝ orientedLine) x v w = 0 :=
  sub_eq_zero.2 ((contDiffAt_orientedLine hx).isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) v w)

/-- **The lines along a holomorphic map**: their linearised equation is the image of that of the
map. -/
theorem IsCylindrical.linearisedAlong_orientedLine (hJ : IsCylindrical J) (hl : IsLifted J)
    (hz : z ∈ upperHalf) (hU : DifferentiableWithinAt ℝ U upperHalf z) (h0 : (U z).2 ≠ 0)
    (hUJ : fderivWithin ℝ U upperHalf z 1 + J (U z) (fderivWithin ℝ U upperHalf z I) = 0)
    (hW : DifferentiableWithinAt ℝ W upperHalf z) :
    linearisedAlong (sphereStructure J) (fun z => orientedLine (U z))
        (fun z => fderiv ℝ orientedLine (U z) (W z)) z =
      fderiv ℝ orientedLine (U z) (linearisedAlong J U W z) := by
  have ho : ∀ᶠ y in 𝓝 (U z), y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0
  have hl0 : (orientedLine (U z)).2 ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_orientedLine_snd h0])
  have h1 := ((contDiffAt_orientedLine h0).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => sphereStructure J (orientedLine y)) _ (U z) :=
    (differentiableAt_sphereStructure hJ hl0).hasFDerivAt.comp (U z) h1
  have h3 := apply_linearised (P := fderiv ℝ orientedLine)
    (A := fun y => sphereStructure J (orientedLine y)) hz hU hW
    (((contDiffAt_orientedLine h0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    h2.differentiableAt ((hJ.contDiffOn.contDiffAt ho).differentiableAt (by simp))
    (ho.mono fun y hy v => hJ.fderiv_orientedLine_map hl hy v) hUJ
  have h4 : HasFDerivWithinAt (fun z => orientedLine (U z)) _ upperHalf z :=
    h1.comp_hasFDerivWithinAt z hU.hasFDerivWithinAt
  rw [h3, formCurl_fderiv_orientedLine h0, formCurl_fderiv_orientedLine h0, linearisedAlong,
    h4.fderivWithin (uniqueDiffOn_upperHalf z hz), h2.fderiv]
  simp

/-- A map that is smooth off the punctures has derivatives there. -/
theorem differentiableWithinAt_half {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {x : Fin k → ℝ} {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    (hz : z ∈ puncturedHalf x) : DifferentiableWithinAt ℝ f upperHalf z :=
  ((hf z hz).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt
    (by simp)

/-- The velocity of the lines along a map. -/
theorem fderivWithin_orientedLine {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    (hz : z ∈ puncturedHalf x) (hU : DifferentiableWithinAt ℝ U upperHalf z) (h0 : (U z).2 ≠ 0)
    (hu : ∀ z ∈ puncturedHalf x, u z = orientedLine (U z)) : fderivWithin ℝ u upperHalf z =
      (fderiv ℝ orientedLine (U z)).comp (fderivWithin ℝ U upperHalf z) := by
  rw [(eventuallyEq_of_mem (puncturedHalf_mem_nhdsWithin hz) hu).fderivWithin_eq (hu z hz)]
  exact (((contDiffAt_orientedLine h0).differentiableAt
    (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hU.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_upperHalf z hz.1)

/-- The velocities of a map to the cotangent bundle of the sphere. -/
theorem fderivWithin_mem_lineTangent {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (hl : ∀ z ∈ puncturedHalf x, u z ∈ cotangentSphere)
    (hz : z ∈ puncturedHalf x) (ζ : ℂ) : fderivWithin ℝ u upperHalf z ζ ∈ lineTangent (u z) := by
  have h0 : (u z).2 ≠ 0 := norm_ne_zero_iff.1 ((hl z hz).1 ▸ one_ne_zero)
  have h1 := fderiv_orientedLine_mem h0 (fderivWithin ℝ u upperHalf z ζ)
  rwa [← ContinuousLinearMap.comp_apply, ← fderivWithin_orientedLine hz
    (differentiableWithinAt_half hu hz) h0 fun z hz => (orientedLine_eq_self (hl z hz)).symm,
    orientedLine_eq_self (hl z hz)] at h1

/-! ### Regular maps -/

/-- The right-hand sides of the linearised equation at the map `u`: smooth fields of tangent vectors
that decay exponentially at the ends, in the coordinates of strips. -/
structure IsSphereTarget {k : ℕ} (x : Fin k → ℝ) (u f : ℂ → Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ f (puncturedHalf x)
  mem : ∀ z ∈ puncturedHalf x, f z ∈ lineTangent (u z)
  decay : ∀ e, IsExpDecaying (endSign e) fun w => Real.exp w.re • f (endPoint x e w)

/-- The variations of the map `u` with the boundary condition `S`: smooth fields of tangent vectors
that on the boundary are in the spaces `S`.  At the ends they are velocities of automorphisms of the
half plane, which move the punctures, up to exponentially small terms. -/
structure IsSphereVariation (S : ℝ → Submodule ℝ Phase) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase)
    (V : ℂ → Phase) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ V (puncturedHalf x)
  mem : ∀ z ∈ puncturedHalf x, V z ∈ lineTangent (u z)
  boundary : ∀ s : ℝ, (∀ i, s ≠ x i) → V s ∈ S s
  ends : ∀ e, ∃ a b c : ℝ, IsExpDecaying (endSign e) fun w => V (endPoint x e w) -
    fderivWithin ℝ u upperHalf (endPoint x e w) (automorphismField a b c (endPoint x e w))

/-- The map `u` is regular for the almost complex structure `j` and the boundary condition `S`: its
linearised equation is onto. -/
def IsSphereRegular (S : ℝ → Submodule ℝ Phase) (j : Phase → Phase →L[ℝ] Phase) {k : ℕ}
    (x : Fin k → ℝ) (u : ℂ → Phase) : Prop :=
  ∀ f, IsSphereTarget x u f → ∃ V, IsSphereVariation S x u V ∧
    ∀ z ∈ puncturedHalf x, linearisedAlong j u V z = f z

end KnotContact

end
