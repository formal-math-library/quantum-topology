/-
Smoothness of the gradient of the Chern-Simons-Dirac functional in families.
-/
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.Direction

/-!
# The gradient on smooth families

The curvature, the covariant derivative of the spinor and the unperturbed gradient of the
Chern-Simons-Dirac functional send smooth families of fields to smooth families.

## Main results

* `FurtherProofs.MonopoleKnot.isSmoothFamily_gradient`: smooth families.
* `FurtherProofs.MonopoleKnot.isSmoothField_gradient`: smooth fields.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A field is smooth if the constant family is. -/
theorem isSmoothField_of_family {x : MonopoleFloer.Field Y} (hx : IsSmoothFamily fun _ : P => x) :
    IsSmoothField x := by
  have hc : ContMDiff (𝓡 3) (𝓘(ℝ, P).prod (𝓡 3)) ∞ fun y : Y => ((0 : P), y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨hx.1.comp hc, hx.2.comp hc⟩

/-- The perturbation is added to the gradient. -/
theorem gradient_eq_add (u : (x : Y) → TangentSpace (𝓡 3) x)
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y) :
    gradient he u q x = gradient he u (fun _ => 0) x + q x :=
  Prod.ext (funext fun y => funext fun k => by simp [gradient])
    (funext fun y => by simp [gradient])

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Products of smooth families of quaternions. -/
private theorem contMDiff_mul {f g : P × Y → ℍ[ℝ]}
    (hf : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hg : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => f p * g p :=
  contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf hg

variable (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  {z : P → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)

include hu hz

/-- The curvatures of a smooth family form a smooth family. -/
theorem contMDiff_starCurvature_family (k : Fin 3) : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : P × Y => starCurvature he u (z p.1).1 p.2 k := by
  have ha : ∀ i, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : P × Y => (z p.1).1 p.2 i :=
    contMDiff_pi_space.1 hz.1
  have hd : ∀ i j, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : P × Y => frameDeriv e i (fun y => (z p.1).1 y j) p.2 := fun i j =>
    contMDiff_frameDeriv_family he i (F := fun s y => (z s).1 y j) (ha j)
  have h0 := contMDiff_pi_space.1 hu
  have h1 := fun i => contMDiff_pi_space.1
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu)
  have h2 := fun i j => ((h1 (k + 1) i).mul (h1 (k + 2) j)).sub ((h1 (k + 1) j).mul (h1 (k + 2) i))
  refine ((((hd (k + 1) (k + 2)).sub (hd (k + 2) (k + 1))).sub (ContMDiff.sum (t := Finset.univ)
    fun m _ => (contMDiff_family_of_point (contMDiff_structureFunction he (k + 1) (k + 2) m)).mul
      (ha m))).sub (contMDiff_family_of_point
        ((((h0 0).mul (h2 1 2)).add ((h0 1).mul (h2 2 0))).add ((h0 2).mul (h2 0 1))))).congr
          fun p => ?_
  simp [starCurvature, curvature, dotProduct, cross_apply, Fin.sum_univ_three]

/-- The covariant derivatives of the spinors of a smooth family form a smooth family. -/
theorem contMDiff_spinorDeriv_family (i : Fin 3) : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun p : P × Y => spinorDeriv he u p.2 ((z p.1).1 p.2) ((z p.1).2 p.2)
      (fun j => frameDeriv e j (z p.1).2 p.2) i := by
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) := imQCLM.contMDiff.comp hu
  have hn' := contMDiff_family_of_point (W := P) hn
  have hs : ∀ (r : ℝ) {f : P × Y → ℍ[ℝ]}, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => r • f p := fun r f hf =>
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hf
  exact (((contMDiff_frameDeriv_family he i (F := fun s => (z s).2) hz.2).add (hs (1 / 2)
    (contMDiff_mul (contMDiff_family_of_point (contMDiff_spinCoeff i)) hz.2))).sub (hs (1 / 2)
    (contMDiff_mul (contMDiff_mul hz.2 (contMDiff_family_of_point
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hn))) hn'))).sub
    (((contMDiff_pi_space.1 hz.1 i).div_const 2).smul (contMDiff_mul hz.2 hn'))

/-- **The gradient sends smooth families to smooth families.** -/
theorem isSmoothFamily_gradient : IsSmoothFamily fun p => gradient he u (fun _ => 0) (z p) := by
  have hn' := contMDiff_family_of_point (W := P) (imQCLM.contMDiff.comp hu)
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · refine ((contMDiff_starCurvature_family he hu hz k).add
      (contMDiff_bilin (cliffordCLM k) hz.2 (contMDiff_mul hz.2 hn'))).congr fun p => ?_
    simp only [gradient, im_quadratic_eq_cliffordCLM]
    simp
    rfl
  · refine (ContMDiff.sum (t := Finset.univ) fun i _ => contMDiff_mul
      (contMDiff_const (c := imQ (Pi.single i 1)))
        (contMDiff_spinorDeriv_family he hu hz i)).neg.congr fun p => ?_
    simp [gradient, diracOperator, dirac, clifford]

omit hz in
/-- The gradient of a smooth field is smooth. -/
theorem isSmoothField_gradient {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    IsSmoothField (gradient he u (fun _ => 0) x) :=
  isSmoothField_of_family (isSmoothFamily_gradient he hu (P := ℝ) (z := fun _ => x)
    ⟨contMDiff_family_of_point hx.1, contMDiff_family_of_point hx.2⟩)

end FurtherProofs.MonopoleKnot
