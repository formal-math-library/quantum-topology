import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleLinearization
import Canon.Lemmas.Links2.HolomorphicPolygon.VertexDecay

/-!
# The coordinates of vector fields along a triangle

A smooth vector field along a triangle has smooth coordinates in a frame on the strip.  One with
compact support in the open disk, the right-hand side of the linearised equation there, gives a
right-hand side for the operator on the strip, which is smooth with compact support too.

## Main definitions

* `Published2.Links.HolomorphicPolygon.stripSource r K η`: the right-hand side on the strip.

## Main results

* `Published2.Links.HolomorphicPolygon.contDiffOn_coframe_field`: smoothness of the coordinates.
* `Published2.Links.HolomorphicPolygon.frame_stripSource`: the right-hand side in the frame.
* `Published2.Links.HolomorphicPolygon.stripSource_mem`: it is a good unknown.
* `Published2.Links.HolomorphicPolygon.triangleOperator_eq_stripSource_iff`: a map solves the
  equation on the strip exactly when the vector field that is this map in the frame solves the
  linearised equation on the disk.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleWeight triangleSections
  frameStructure triangleOperator IsOverTriangle IsTriangleLinearization)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon

/-- The map of the strip to the disk is smooth off the origin. -/
theorem contDiffOn_stripPoint : ContDiffOn ℝ ∞ stripPoint triangleStrip := fun p hp => by
  rw [funext stripPoint_eq]
  refine (ContDiffAt.comp (g := stripMap) p (StripDisc.contDiffAt_stripMap ?_)
    equivRealProdCLM.symm.contDiff.contDiffAt).contDiffWithinAt
  exact exp_pi_I_mul_add_I_ne_zero (by simpa [Complex.equivRealProdCLM_symm_apply] using hp.1.1.1)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hp.1.1.2)

/-- The derivative of the map of the strip to the disk is smooth. -/
theorem contDiffAt_stripRate {q : ℝ × ℝ} (hq : q ∈ openStrip) : ContDiffAt ℝ ∞ stripRate q := by
  have hre := re_symm_mem hq
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le
  have h : ContDiffAt ℂ ∞ (fun w : ℂ => 2 * π * Complex.I * Complex.exp (π * Complex.I * w) /
      (Complex.exp (π * Complex.I * w) + Complex.I) ^ 2) (equivRealProdCLM.symm q) := by
    refine ContDiffAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 hE)
  refine ((h.restrict_scalars ℝ).comp q
    equivRealProdCLM.symm.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_openStrip.mem_nhds hq] with p hp
  have hre := re_symm_mem hp
  exact (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le)).deriv

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X} {S : Set (ℝ × ℝ)}

/-- The vectors of a smooth field along a framed map have smooth coordinates. -/
theorem contDiffOn_coframe (hr : IsFramedOn r S) {V : ℝ × ℝ → Fin d → ℂ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q => (⟨r.map q, V q⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) S) :
    ContDiffOn ℝ ∞ (fun q => r.coframe q (V q)) S := by
  intro p hp
  set z := r.map p
  have hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨h, hev⟩ := contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨u, hu⟩ := Orientation.frameInChart_inverse (hr.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart z q)) S p :=
    (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart z p))
      |>.comp_contDiffWithinAt p h
  have h2 := ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
      z).contMDiffWithinAt_iff (IM := 𝓘(ℝ, ℝ × ℝ)) (IB := 𝓘(ℝ, Fin d → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        rwa [extChartAt_source] at hz)).1 (hV p hp)
  refine (hi.clm_apply (contMDiffWithinAt_iff_contDiffWithinAt.1 h2.2)).congr_of_eventuallyEq ?_
    (coframe_eq_inverse hr hp hz _)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact coframe_eq_inverse hr hqs hq _

variable {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {D : Set ℂ}

/-- The coordinates on the strip of a smooth vector field on the disk are smooth. -/
theorem contDiffOn_coframe_field (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = u (stripPoint q)) (hS : S ⊆ triangleStrip)
    (hD : MapsTo stripPoint S D) (hξ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) D) :
    ContDiffOn ℝ ∞ (fun q => r.coframe q (ξ (stripPoint q))) S := by
  refine contDiffOn_coframe ⟨fun q hq => hr.1 q (hS hq), hr.2.mono (prod_mono hS Subset.rfl)⟩
    (V := fun q => ξ (stripPoint q)) ?_
  refine (hξ.comp (contDiffOn_stripPoint.mono hS).contMDiffOn hD).congr fun q hq => ?_
  exact Bundle.TotalSpace.ext (hmap q (hS hq)) HEq.rfl

/-- The right-hand side, on the strip, of the equation with the right-hand side `η` on the disk. -/
def stripSource (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) : ℝ × ℝ → Fin d → ℂ :=
  openStrip.indicator fun q => triangleWeight q •
    scaleBy (conj (stripRate q)) (frameStructure r K q) (r.coframe q (η (stripPoint q)))

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)}

/-- The right-hand side on the strip, in the frame. -/
theorem frame_stripSource (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = u (stripPoint q)) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    r.frame q (stripSource r K η q) = triangleWeight q •
      scaleBy (conj (stripRate q)) (K (stripPoint q) (u (stripPoint q)))
        (η (stripPoint q)) := by
  have hqt := openStrip_subset_triangleStrip hq
  have h : ∀ w : Fin d → ℂ, r.frame q (r.coframe q w) = w := hr.frame_coframe hqt
  set A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K (stripPoint q) (r.map q)
  set c := conj (stripRate q)
  set w : Fin d → ℂ := η (stripPoint q)
  rw [stripSource, indicator_of_mem hq, map_smul, ← hmap q hqt]
  congr 1
  show r.frame q (c.re • r.coframe q w + c.im • r.coframe q (A (r.frame q (r.coframe q w)))) =
    c.re • w + c.im • A w
  rw [h, map_add, map_smul, map_smul, h, h]

/-- The right-hand side on the strip is a good unknown. -/
theorem stripSource_mem (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = u (stripPoint q))
    (hA : ContDiffOn ℝ ∞ (frameStructure r K) triangleStrip)
    (hη : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1)) {R : ℝ} (hR : R < 1)
    (hc : ∀ z, R < ‖z‖ → η z = 0) : stripSource r K η ∈ triangleSections d := by
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR
  set C := (fun z : ℂ => equivRealProdCLM (stripInv z)) '' closedBall 0 R
  have hC : IsCompact C := (isCompact_closedBall 0 R).image_of_continuousOn
    (equivRealProdCLM.continuous.comp_continuousOn
      (HeegaardFloer.differentiableOn_stripInv.continuousOn.mono hsub))
  have hCs : C ⊆ openStrip := image_subset_iff.2 fun z hz => (exists_stripPoint_eq (hsub hz)).1
  have h0 : ∀ q ∉ C, stripSource r K η q = 0 := fun q hq => by
    by_cases hqs : q ∈ openStrip
    · have hη0 : η (stripPoint q) = 0 := hc _ (not_le.1 fun h => hq
        ⟨stripPoint q, mem_closedBall_zero_iff.2 h, by
          simp only [stripPoint_eq,
            FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (re_symm_mem hqs))]
          exact equivRealProdCLM.apply_symm_apply q⟩)
      rw [stripSource, indicator_of_mem hqs, hη0]
      exact (congrArg _ ((congrArg _ (map_zero (r.coframe q))).trans (map_zero _))).trans
        (smul_zero _)
    · exact indicator_of_notMem hqs _
  have hts : tsupport (stripSource r K η) ⊆ C :=
    closure_minimal (fun q hq => not_not.1 fun h => hq (h0 q h)) hC.isClosed
  refine mem_triangleSections_of_tsupport (contDiff_iff_contDiffAt.2 fun q => ?_)
    (HasCompactSupport.of_support_subset_isCompact hC (subset_closure.trans hts)) (hts.trans hCs)
  by_cases hq : q ∈ openStrip
  · have hn := isOpen_openStrip.mem_nhds hq
    have hw := contDiffOn_coframe_field hr hmap openStrip_subset_triangleStrip
      (fun q hq => stripPoint_mem_ball hq) hη
    have hrate := Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_stripRate hq)
    refine ContDiffAt.congr_of_eventuallyEq (f := fun q => triangleWeight q •
      scaleBy (conj (stripRate q)) (frameStructure r K q)
        (r.coframe q (η (stripPoint q)))) ?_ ?_
    · refine (contDiffAt_triangleWeight (openStrip_subset_triangleStrip hq).2).smul
        (ContDiffAt.clm_apply (ContDiffAt.add ?_ ?_) (hw.contDiffAt hn))
      · exact (Complex.reCLM.contDiff.contDiffAt.comp q hrate).smul contDiffAt_const
      · exact (Complex.imCLM.contDiff.contDiffAt.comp q hrate).smul
          ((hA.mono openStrip_subset_triangleStrip).contDiffAt hn)
    · filter_upwards [hn] with q hq using indicator_of_mem hq _
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hq (hCs h)] with q hq using h0 q hq

/-- Scaling by a number other than zero is injective. -/
theorem scaleBy_injective {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ∀ w, A (A w) = -w) {c : ℂ}
    (hc : c ≠ 0) : Function.Injective (scaleBy c A) := by
  have h : A * A = -1 := ContinuousLinearMap.ext hA
  refine Function.LeftInverse.injective (g := scaleBy c⁻¹ A) fun w => ?_
  have e := DFunLike.congr_fun (scaleBy_mul_scaleBy h c⁻¹ c) w
  rw [inv_mul_cancel₀ hc] at e
  exact e.trans (by simp [scaleBy])

/-- The derivative of the map of the strip to the disk has no zeros. -/
theorem stripRate_ne_zero {q : ℝ × ℝ} (hq : q ∈ openStrip) : stripRate q ≠ 0 := by
  have hre := re_symm_mem hq
  have hE := exp_pi_I_mul_add_I_ne_zero hre.1.le hre.2.le
  rw [stripRate, (hasDerivAt_stripMap hE).deriv]
  exact div_ne_zero (by simp [Real.pi_ne_zero, Complex.exp_ne_zero]) (pow_ne_zero 2 hE)

/-- **Solutions on the strip are solutions on the disk.** -/
theorem triangleOperator_eq_stripSource_iff {Tα Tβ Tγ : Set X} {x y v : X}
    {ψ : TriangleClass Tα Tβ Tγ x y v} (hr : IsOverTriangle r K ψ)
    (hlin : IsTriangleLinearization r K) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K z q (K z q w) = -w)
    {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ContDiffOn ℝ ∞ ζ openStrip)
    {ξ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)}
    (hξ : ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (ζ q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) : triangleOperator r K ζ q = stripSource r K η q ↔
      linearization K (diskExtension u) ξ (stripPoint q) = η (stripPoint q) := by
  have hqt : q ∈ triangleStrip := FarFloer.Signs.openStrip_subset_triangleStrip hq
  have hpunct : stripPoint q ∈ puncturedTriangle := by
    rw [Orientation.stripPoint_eq_stripMap]
    exact FloerAnalysis.trianglePoint_mem hqt
  have h1 := frame_triangleOperator hr hlin hu hmap hsq hζ hξ hq
  have h2 := frame_stripSource (K := K) (η := η) (isFramedOn_triangle hr) hmap hq
  have hinj : Function.Injective (r.frame q) := Function.LeftInverse.injective
    (g := r.coframe q) fun w => (isFramedOn_triangle hr).coframe_frame hqt w
  rw [← hinj.eq_iff, h1, h2, (smul_right_injective _ (triangleWeight_pos hqt.2).ne').eq_iff]
  exact (scaleBy_injective (hsq _ hpunct _) ((map_ne_zero _).2 (stripRate_ne_zero hq))).eq_iff

end Published2.Links.HolomorphicPolygon

end
