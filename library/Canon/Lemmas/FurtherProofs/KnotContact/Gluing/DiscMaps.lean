/-
Discs as maps of the open half plane, in affine coordinates, and their limits.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Coordinate
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcOfCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps

/-!
# Discs as maps of the open half plane

The discs for a target with given cylinders at their ends are smooth maps of the open half plane.
In affine coordinates and with its covectors scaled such a map is one for the scaled target.  When
maps of this kind converge, so do their first derivatives.

## Main results

* `KnotContact.Compactness.IsSetting.affine_mem_cylinderMaps`: discs in affine coordinates.
* `KnotContact.Compactness.IsSetting.tendstoLocallyUniformlyOn_fderiv`: first derivatives.
-/

open Filter Metric Set Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A map in affine coordinates is the map moved by a symmetry. -/
theorem HalfMap.toComplex_affine (u : HalfMap) (q : ℝ × ℝ × ℝ) {z : ℂ} (hz : 0 < z.im) :
    (u.affine q).toComplex z = u.moved q.1 q.2.1 q.2.2 z :=
  ((u.affine q).toComplex_coe ⟨z, hz⟩).trans (u.affine_apply q ⟨z, hz⟩)

namespace Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {c : ι} {k : ℕ}
  {e : Fin k → ι}

/-- Targets that agree have the same discs. -/
theorem Target.IsSame.cylinderMaps_subset {T T' : Target} (h : T.IsSame T') :
    cylinderMaps T L R V c e ⊆ cylinderMaps T' L R V c e := by
  rintro v ⟨b, u, hb, hu, huv⟩
  exact ⟨b, u, hb, h.isEndDisc hu, huv⟩

/-- Discs in affine coordinates, with their covectors scaled, as maps of the half plane. -/
theorem IsSetting.affine_mem_cylinderMaps (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯)
    {v : HalfMap} (hv : v ∈ cylinderMaps T L R V c e) (q : ℝ × ℝ × ℝ) :
    v.affine q ∈ cylinderMaps (T.scale (Real.exp (-q.2.2))) L R V c e := by
  obtain ⟨b, u, hb, hu, huv⟩ := hv
  have h1 := hu.comp_affine h hT (Real.exp_pos q.1) q.2.1 (Real.exp_pos q.2.2)
  rw [← Real.exp_neg] at h1
  refine ⟨_, _, fun i j hij => ?_, h1, fun z => ?_⟩
  · exact div_lt_div_of_pos_right (sub_lt_sub_right (hb hij) _) (Real.exp_pos _)
  · have h2 : 0 < (q.2.1 + Real.exp q.1 * z : ℂ).im := by
      rw [im_affine]
      exact mul_pos (Real.exp_pos _) z.im_pos
    have h3 := huv ⟨_, h2⟩
    rw [← v.toComplex_coe] at h3
    rw [v.affine_apply, add_comm]
    exact congrArg (scaleFibre (Real.exp q.2.2)) h3

/-- A disc is smooth on the open half plane, and its covectors are not zero there. -/
theorem IsEndDisc.contDiffOn {κ : Type*} {T : Target} {b : κ → ℝ} {e : κ → ι} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) :
    ContDiffOn ℝ ∞ w {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0 :=
  ⟨hw.isCurve.contDiffOn.mono fun _ (hz : 0 < Complex.im _) => ⟨hz, hz.le⟩,
    fun _ hz => hw.isCurve.mapsTo ⟨hz, hz.le⟩⟩

/-- Discs are smooth maps of the open half plane. -/
theorem contDiffOn_toComplex {T : Target} {v : HalfMap} (hv : v ∈ cylinderMaps T L R V c e) :
    ContDiffOn ℝ ∞ v.toComplex {z | 0 < z.im} := by
  obtain ⟨b, u, -, hu, huv⟩ := hv
  exact hu.contDiffOn.1.congr fun z hz => (v.toComplex_coe ⟨z, hz⟩).trans (huv ⟨z, hz⟩)

/-- The first derivatives of discs that converge on the open half plane converge too. -/
theorem IsSetting.tendstoLocallyUniformlyOn_fderiv (h : IsSetting 𝒯 L R V) {T : ℕ → Target}
    (hT : ∀ m, T m ∈ 𝒯) {v : ℕ → HalfMap} (hv : ∀ m, v m ∈ cylinderMaps (T m) L R V c e)
    {w : ℂ → Phase} (hw : ContinuousOn w {z | 0 < z.im}) (hw0 : ∀ z : ℂ, 0 < z.im → (w z).2 ≠ 0)
    (hvw : TendstoLocallyUniformlyOn (fun m => (v m).toComplex) w atTop {z | 0 < z.im}) :
    TendstoLocallyUniformlyOn (fun m => fderiv ℝ (v m).toComplex) (fderiv ℝ w) atTop
      {z | 0 < z.im} := by
  have hD : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hD' : {z : ℂ | 0 < z.im} ∩ upperHalf = {z | 0 < z.im} :=
    inter_eq_left.2 fun z (hz : 0 < z.im) => hz.le
  choose b u _ hu huv using hv
  have huv' : ∀ m, EqOn (v m).toComplex (u m) {z | 0 < z.im} := fun m z hz =>
    ((v m).toComplex_coe ⟨z, hz⟩).trans (huv m ⟨z, hz⟩)
  have h1 := h.isFamily.tendstoSmoothlyOn h.isLagrangianCone (Or.inr rfl) hD hT (u := u) (w := w)
    (fun z hz => by
      obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hD z hz.1
      exact ⟨r, hr, .of_forall fun m => (hu m).isCurve.mono isOpen_ball hr'⟩)
    (by rwa [hD']) (fun z hz => hw0 z hz.1) (by rw [hD']; exact hvw.congr fun m => huv' m)
  have h2 := h1.tendstoLocallyUniformlyOn_fderivWithin uniqueDiffOn_upperHalf
  rw [hD'] at h2
  have h3 : ∀ (f : ℂ → Phase), ∀ z ∈ {z : ℂ | 0 < z.im}, fderivWithin ℝ f upperHalf z =
      fderiv ℝ f z := fun f z hz => fderivWithin_of_mem_nhds
    (mem_of_superset (hD.mem_nhds hz) fun z (hz : 0 < z.im) => hz.le)
  refine (h2.congr fun m z hz => ?_).congr_right (h3 w)
  exact (h3 (u m) z hz).trans ((huv' m).eventuallyEq_of_mem (hD.mem_nhds hz)).fderiv_eq.symm

end Compactness

end KnotContact

end
