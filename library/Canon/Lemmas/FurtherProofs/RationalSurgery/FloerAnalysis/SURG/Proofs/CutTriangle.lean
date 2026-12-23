/-
The triangles that a falling curve cuts off over a generator of the cores.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.BandTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.DiagTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingComponent
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingComponent
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingEdges

/-!
# The triangles cut off by a falling curve

Let a family of circles consist of the translates of the cores and, in the middle half of the band
of the meridian, of the periods of graphs `s = C t + c` with `C` antitone and countably many `c`,
and let `C` take the angle `L` of a crossing of the meridian's core with a lower circle at the
single height `θ`.  Then a generator `σ` of the lower circles and the cores has beside it one
triangle in the strip over each band: under the translate, or cut off by `C`, which may wind many
times round the band of the meridian.  The product of their conformal maps is a holomorphic
Whitney triangle, and a holomorphic triangle with these vertices that avoids inside a dense set of
the points outside the triangles is this product.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition`: the family, the generator and the crossing.
* `FloerAnalysis.Surgery.WindingFrame.cutRegion`, `cutEdge`: the region and the edge over a band.
* `FloerAnalysis.Surgery.WindingFrame.IsCutPiece`: the conformal triangle of a band.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.exists_piece`: the conformal triangles.
* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.exists_product`: the product triangle.
* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.eq_product`: it is the only one.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (bandDeriv IsLiftedTriangle mem_bandStrip mapsTo_cutTriangle
  mapsTo_graphTriangle cutTriangle graphTriangle)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- *A cut position*: the family `B` has the translates of the cores beside one member that misses
the middle halves of their bands and runs, in that of the meridian, on translates of the falling
graph of `C` by countably many amounts; the generator `σ` is at the angle `L` in the band of the
meridian, which `C` takes at `θ` alone. -/
structure IsCutPosition (B : Fin d → Circle → S) (σ : Fin d → Circle) (C : ℝ → ℝ)
    (L θ : ℝ) : Prop where
  /-- A generator of the lower circles and the cores. -/
  tuple : IsCrossingTuple (range ∘ F.lower) F.core σ
  /-- The angle of its point on the meridian. -/
  exp_level : Circle.exp L = σ F.μ
  /-- The graph is smooth. -/
  contDiff : ContDiff ℝ 1 C
  /-- It falls. -/
  antitone : Antitone C
  /-- It takes the angle at one height. -/
  eq_iff : ∀ t, C t = L ↔ t = θ
  /-- Steeply. -/
  deriv_neg : deriv C θ < 0
  /-- Off the core. -/
  ne_zero : θ ≠ 0
  /-- In the middle half of the band. -/
  abs_height_lt : |θ| < 1 / 2
  /-- Off the meridian the family is the translates. -/
  graph : ∀ j, j ≠ F.μ → ∀ s, B j (Circle.exp s) = F.band j (s, translateHeight s)
  /-- The last member misses the middle halves of the other bands. -/
  band_ne : ∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → ∀ u, B F.μ u ≠ F.band j p
  /-- In the middle half of the meridian's band it is on translates of the graph. -/
  middle : ∃ T : Set ℝ, T.Countable ∧ ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 →
    F.band F.μ p ∈ range (B F.μ) → p.1 - C p.2 ∈ T
  /-- There it runs along the graph itself. -/
  apply_middle : ∀ t : ℝ, |t| ≤ 1 / 2 → ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧
    B F.μ u = F.band F.μ (C t, t) ∧
    velocity (B F.μ) u = r * bandDeriv (F.band F.μ) (C t, t) (deriv C t, 1)

variable (σ : Fin d → Circle) (C : ℝ → ℝ) (L θ : ℝ)

/-- The angle of the generator over the band `j`: `L`, or the one in the period `[0, 2 π)`. -/
def cutLevel (j : Fin d) : ℝ :=
  if j = F.μ then L else toIcoMod Real.two_pi_pos 0 (Complex.arg (σ j))

/-- The height of the crossing with the family at this angle. -/
def cutHeight (j : Fin d) : ℝ :=
  if j = F.μ then θ else translateHeight (F.cutLevel σ L j)

/-- The angle of the crossing of the family and the core. -/
def cutVertex (j : Fin d) : ℝ :=
  if j = F.μ then C 0 else π

/-- The family in the strip over the band `j`. -/
def cutEdge (j : Fin d) : Set (ℝ × ℝ) :=
  if j = F.μ then {p | p.1 = C p.2} else {p | p.2 = translateHeight p.1}

/-- The triangle in the strip over the band `j`. -/
def cutRegion (j : Fin d) : Set (ℝ × ℝ) :=
  if j = F.μ then cutTriangle C L θ else graphTriangle translateHeight (F.cutLevel σ L j)

/-- The map `Ψ` is the conformal triangle over the band `j`. -/
def IsCutPiece (j : Fin d) (Ψ : ℂ → ℝ × ℝ) : Prop :=
  IsLiftedTriangle (F.band j) (F.cutRegion σ C L θ j) {p | p.1 = F.cutLevel σ L j}
    (F.cutEdge C j) {p | p.2 = 0} Ψ (F.cutLevel σ L j, F.cutHeight σ L θ j)
    (F.cutVertex C j, 0) (F.cutLevel σ L j, 0)

namespace IsCutPosition

variable {F σ C L θ} {B : Fin d → Circle → S} (hP : F.IsCutPosition B σ C L θ)

include hP

/-- The angle is that of the generator. -/
theorem exp_cutLevel (j : Fin d) : Circle.exp (F.cutLevel σ L j) = σ j := by
  rw [cutLevel]
  split_ifs with hj
  · rw [hj, hP.exp_level]
  · refine Eq.trans (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (σ j : ℂ)), ?_⟩)
      (Circle.exp_arg _)
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring

/-- The point of the angle on the core is the generator. -/
theorem band_level_zero (j : Fin d) : F.band j (F.cutLevel σ L j, 0) = F.core j (σ j) := by
  rw [← hP.exp_cutLevel j, F.core_exp]

/-- The angle is a radius of its band. -/
theorem exists_level_mem (j : Fin d) : ∃ i, F.cutLevel σ L j ∈ F.level j i := by
  obtain ⟨p, hp⟩ := hP.tuple
  exact ⟨p j, ((F.isRadial j).mem_iff (p j) (_, 0) (by simp)).1 (hP.band_level_zero j ▸ hp j)⟩

/-- In the other bands it lies in the period and is not `π`. -/
theorem level_mem_of_ne {j : Fin d} (hj : j ≠ F.μ) :
    F.cutLevel σ L j ∈ Ioo 0 (2 * π) ∧ F.cutLevel σ L j ≠ π := by
  obtain ⟨i, hi⟩ := hP.exists_level_mem j
  have hI : F.cutLevel σ L j ∈ Ico 0 (2 * π) := by
    rw [cutLevel, if_neg hj]
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (σ j : ℂ))
  refine ⟨⟨hI.1.lt_of_ne fun h => F.zero_notMem j i 0 hj ?_, hI.2⟩, fun h =>
    F.zero_notMem j i 1 hj ?_⟩
  · simpa [← h] using hi
  · simpa [h] using hi

/-- The heights are not zero and less than one. -/
theorem height_spec (j : Fin d) :
    F.cutHeight σ L θ j ≠ 0 ∧ |F.cutHeight σ L θ j| < 1 := by
  rw [cutHeight]
  split_ifs with hj
  · exact ⟨hP.ne_zero, hP.abs_height_lt.trans (by norm_num)⟩
  · obtain ⟨hL, hLπ⟩ := hP.level_mem_of_ne hj
    refine ⟨fun h => (dslope_translateHeight_neg hL).ne ?_,
      (translateHeight_spec.2.2 _).trans_lt (by norm_num)⟩
    rw [dslope_of_ne _ hLπ, slope_def_field, h, translateHeight, Real.sin_pi]
    simp

/-- The triangles are at heights of at most one half. -/
theorem abs_snd_le {j : Fin d} {p : ℝ × ℝ} (hp : p ∈ F.cutRegion σ C L θ j) :
    |p.2| ≤ 1 / 2 := by
  rw [cutRegion] at hp
  split_ifs at hp with hj
  · have h := abs_sub_left_of_mem_uIcc hp.1
    simp only [sub_zero] at h
    exact h.trans hP.abs_height_lt.le
  · have h := abs_sub_left_of_mem_uIcc hp.2
    simp only [sub_zero] at h
    exact h.trans ((translateHeight_spec.2.2 _).trans (by norm_num))

/-- So inside the strips. -/
theorem abs_snd_lt {j : Fin d} {p : ℝ × ℝ} (hp : p ∈ F.cutRegion σ C L θ j) : |p.2| < 1 :=
  (hP.abs_snd_le hp).trans_lt (by norm_num)

/-- The family in the middle half of a band other than the meridian's is its translate. -/
theorem snd_eq {j : Fin d} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2)
    (he : F.band j p ∈ circleSet B) : p.2 = translateHeight p.1 := by
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  rcases eq_or_ne i F.μ with rfl | hi
  · exact absurd hu (hP.band_ne j hj p hp u)
  obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  rw [hP.graph i hi] at hu
  have hsm : |translateHeight r| < 1 := (translateHeight_spec.2.2 r).trans_lt (by norm_num)
  have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
  obtain rfl := F.band_disjoint i j _ _ hsm hp1 hu
  obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (r, _) p hsm hp1 hu
  have h2' : translateHeight r = p.2 := h2
  rw [← h2', show r = p.1 + k * (2 * π) from eq_add_of_sub_eq' hk,
    (translateHeight_spec.2.1.int_mul k) p.1]

/-- In the middle half of the band of the meridian the family is its last member. -/
theorem mem_range_middle {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) (he : F.band F.μ p ∈ circleSet B) :
    F.band F.μ p ∈ range (B F.μ) := by
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 he
  rcases eq_or_ne i F.μ with rfl | hi
  · exact ⟨u, hu⟩
  obtain ⟨r, rfl⟩ := Circle.exp_surjective u
  rw [hP.graph i hi] at hu
  exact absurd (F.band_disjoint i F.μ _ _ ((translateHeight_spec.2.2 r).trans_lt (by norm_num))
    (hp.trans_lt (by norm_num)) hu) hi

/-- **An edge on the family** in the middle half of the meridian's band keeps its distance to the
graph. -/
theorem fst_eq {X : Type*} [TopologicalSpace X] {s : Set X} {w : X → ℝ × ℝ}
    (hs : IsPreconnected s) (hw : ContinuousOn w s) (hws : ∀ z ∈ s, |(w z).2| ≤ 1 / 2)
    (he : ∀ z ∈ s, F.band F.μ (w z) ∈ circleSet B) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    (w x).1 - C (w x).2 = (w y).1 - C (w y).2 := by
  obtain ⟨T, hT, hmem⟩ := hP.middle
  exact eq_of_mem_countable hs ((continuous_fst.comp_continuousOn hw).sub
    (hP.contDiff.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hw))) hT
    (fun z hz => hmem _ (hws z hz) (hP.mem_range_middle (hws z hz) (he z hz))) hx hy

/-- The images of the triangles over different bands are disjoint. -/
theorem disjoint_regions :
    Pairwise (Function.onFun Disjoint fun j => F.band j '' F.cutRegion σ C L θ j) :=
  fun i j hij => disjoint_left.2 fun q hi hj => by
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨p', hp', he⟩ := hj
    exact hij (F.band_disjoint j i p' p (hP.abs_snd_lt hp') (hP.abs_snd_lt hp) he).symm

/-- **The lift of a component.**  A disc in the image of a triangle, lifted from a point of it,
stays at heights of at most one half and, off the band of the meridian, in the triangle. -/
theorem exists_lift [RiemannSurface S] {j : Fin d} {f : ℂ → S}
    (hf : ContinuousOn f (closedBall 0 1))
    (hfK : MapsTo f (closedBall 0 1) (F.band j '' F.cutRegion σ C L θ j)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) {e : ℝ × ℝ} (he : e ∈ F.cutRegion σ C L θ j)
    (hfe : F.band j e = f z₀) :
    ∃ w : ℂ → ℝ × ℝ, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) bandStrip ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F.band j (w z) = f z) ∧ w z₀ = e ∧
      MapsTo w (closedBall 0 1)
        {p | |p.2| ≤ 1 / 2 ∧ (j ≠ F.μ → p ∈ F.cutRegion σ C L θ j)} := by
  obtain ⟨w, hwc, hws, hwf, hwe⟩ := (F.isBand j).exists_discLift hf
    (hfK.mono_right (image_mono fun p hp => mem_bandStrip.2 (hP.abs_snd_lt hp))) hz₀
    (mem_bandStrip.2 (hP.abs_snd_lt he)) hfe
  have hper : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : ℤ,
      ((w z).1 + m * (2 * π), (w z).2) ∈ F.cutRegion σ C L θ j := fun z hz => by
    obtain ⟨p, hp, hpe⟩ := hfK hz
    obtain ⟨h2, n, hn⟩ := (F.isBand j).injective p (w z) (hP.abs_snd_lt hp)
      (mem_bandStrip.1 (hws hz)) (hpe.trans (hwf z hz).symm)
    exact ⟨n, by rwa [← eq_add_of_sub_eq' hn, ← h2]⟩
  refine ⟨w, hwc, hws, hwf, hwe, fun z hz => ⟨?_, fun hj => ?_⟩⟩
  · obtain ⟨m, hm⟩ := hper z hz
    exact (hP.abs_snd_le hm :)
  · rw [cutRegion, if_neg hj] at he hper ⊢
    exact mapsTo_graphTriangle (hP.level_mem_of_ne hj).1
      (convex_closedBall (0 : ℂ) 1).isPreconnected hwc hper hz₀ (hwe ▸ he) hz

variable [RiemannSurface S]

/-- **The conformal triangle** over each band. -/
theorem exists_piece (j : Fin d) : ∃ Ψ, F.IsCutPiece σ C L θ j Ψ := by
  have hpos : Isotopy.IsPositiveAt (F.band j) 0 := by
    have h := F.band_pos j (0, 0) (by simp)
    have hd := (((F.isBand j).contMDiff (0, 0)).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
    rw [hd] at h
    exact h
  obtain ⟨hθ0, hθ1⟩ := hP.height_spec j
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [IsCutPiece, cutRegion, cutEdge, cutVertex, cutHeight, cutLevel, if_pos]
      at hθ0 hθ1 ⊢
    exact (F.isBand _).exists_cutTriangle hpos (hP.contDiff.differentiable (by simp))
      hP.antitone hP.eq_iff hP.deriv_neg hθ0 hθ1
  · obtain ⟨hL, hLπ⟩ := hP.level_mem_of_ne hj
    simp only [IsCutPiece, cutRegion, cutEdge, cutVertex, cutHeight, if_neg hj]
    exact (F.isBand _).exists_graphTriangle hpos
      (translateHeight_spec.1.differentiable (by simp)) (by simp [translateHeight]) hLπ
      (fun s hs => dslope_translateHeight_neg
        (ordConnected_Ioo.uIcc_subset hL ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hs))
      fun s _ => (translateHeight_spec.2.2 s).trans_lt (by norm_num)

/-- The images of the triangles are compact. -/
theorem isCompact_image (j : Fin d) : IsCompact (F.band j '' F.cutRegion σ C L θ j) := by
  obtain ⟨Ψ, hΨ⟩ := hP.exists_piece j
  refine IsCompact.image ?_ (F.isBand j).contMDiff.continuous
  rw [← hΨ.bijOn.image_eq]
  exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hΨ.continuousOn

/-- **One component.**  A disc in the image of a triangle, holomorphic inside, with the edges on
the three families and the two vertices on the radius, is the conformal triangle. -/
theorem eqOn_comp {j : Fin d} {Ψ : ℂ → ℝ × ℝ} (hΨ : F.IsCutPiece σ C L θ j Ψ) {f : ℂ → S}
    (hf : ContinuousOn f (closedBall 0 1))
    (hfK : MapsTo f (closedBall 0 1) (F.band j '' F.cutRegion σ C L θ j))
    (hfd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ circleSet F.lower)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ circleSet B)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ circleSet F.core)
    (hx : f (-Complex.I) = F.band j (F.cutLevel σ L j, F.cutHeight σ L θ j))
    (hv : f Complex.I = F.band j (F.cutLevel σ L j, 0)) :
    EqOn f (F.band j ∘ Ψ) (closedBall 0 1) := by
  set l := F.cutLevel σ L j with hl
  obtain ⟨hθ0, hθ1⟩ := hP.height_spec j
  have hG := F.isBand j
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcp : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcn : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hxT : (l, F.cutHeight σ L θ j) ∈ F.cutRegion σ C L θ j :=
    hΨ.apply_x ▸ hΨ.bijOn.mapsTo hcm
  obtain ⟨w, hwc, hws, hwf, hwx, hwM⟩ := hP.exists_lift hf hfK hcm hxT hx.symm
  have hcirc : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  have hwA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = l := fun z hz hre => by
    have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h => hcirc h.1
    rw [F.fst_eq_of_lower j isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
      (fun z h => hwf z (hs h) ▸ hA z h.1 h.2) (x := z) (y := -Complex.I) ⟨hz, hre⟩
      ⟨by simp, by simp⟩, hwx]
  have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (w z).2 = 0 := fun z hz hre him =>
    F.snd_eq_zero_of_core j (hws (hcirc hz)) (hwf z (hcirc hz) ▸ hC z hz hre him)
  have hwB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → w z ∈ F.cutEdge C j := by
    intro z hz hre him
    rw [cutEdge]
    split_ifs with hj
    · subst hj
      have hs : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} ⊆ closedBall (0 : ℂ) 1 :=
        fun z h => hcirc h.1
      have h := hP.fst_eq isPreconnected_lowerLeftArc (hwc.mono hs) (fun z h => (hwM (hs h)).1)
        (fun z h => hwf z (hs h) ▸ hB z h.1 h.2.1 h.2.2) (x := z) (y := -Complex.I)
        ⟨hz, hre, him⟩ ⟨by simp, by simp, by simp⟩
      rw [hwx] at h
      simp only [hl, cutLevel, cutHeight, if_pos, (hP.eq_iff θ).2 rfl, sub_self] at h
      exact sub_eq_zero.1 h
    · exact hP.snd_eq hj (hwM (hcirc hz)).1 (hwf z (hcirc hz) ▸ hB z hz hre him)
  have hwv : w Complex.I = (l, 0) :=
    Prod.ext (hwA _ (by simp) (by simp)) (hwC _ (by simp) (by simp) (by simp))
  have hne : F.band j (w (-Complex.I)) ≠ F.band j (w Complex.I) := by
    rw [hwx, hwv]
    exact fun h => hθ0 (hG.injective (l, _) (l, 0) hθ1 (by simp) h).1
  have hwd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F.band j ∘ w) z := fun z hz =>
    (hfd z hz).congr_of_eventuallyEq (mem_of_superset (closedBall_mem_nhds_of_mem hz) hwf)
  have hwT : MapsTo w (closedBall 0 1) (F.cutRegion σ C L θ j) ∧
      w (-1) = (F.cutVertex C j, 0) := by
    have hy2 := hwC (-1) (by simp) (by simp) (by simp)
    have hy1 := hwB (-1) (by simp) (by simp) (by simp)
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [cutEdge, if_pos rfl, mem_ofPred_eq] at hy1
      rw [cutRegion, if_pos rfl, cutVertex, if_pos rfl]
      refine ⟨mapsTo_cutTriangle hP.contDiff.continuous hP.antitone hP.eq_iff hwc hws
        (hG.isOpen_image_lift hwc hws hwd hcm hcp hne) fun z hz => ?_,
        Prod.ext (by rw [hy1, hy2]) hy2⟩
      rcases le_total 0 z.re with hre | hre
      · exact Or.inl ((hwA z hz hre).trans (by rw [hl, cutLevel, if_pos rfl]))
      · rcases le_total 0 z.im with him | him
        · exact Or.inr (Or.inl (hwC z hz hre him))
        · have h := hwB z hz hre him
          rw [cutEdge, if_pos rfl] at h
          exact Or.inr (Or.inr h)
    · refine ⟨fun z hz => (hwM hz).2 hj, ?_⟩
      rw [cutEdge, if_neg hj, mem_ofPred_eq, hy2] at hy1
      rw [cutVertex, if_neg hj]
      refine Prod.ext ?_ hy2
      by_contra hπ
      have hI := (hwM hcn).2 hj
      rw [cutRegion, if_neg hj] at hI
      have hs : (w (-1)).1 ∈ Ioo 0 (2 * π) := ordConnected_Ioo.uIcc_subset
        (hP.level_mem_of_ne hj).1 ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hI.1
      refine (dslope_translateHeight_neg hs).ne ?_
      rw [dslope_of_ne _ hπ, slope_def_field, ← hy1, translateHeight, Real.sin_pi]
      simp
  have hwΨ := hΨ.eqOn w hwc hwT.1 hwd hwA (fun z hz hre => ?_) fun z hz => ?_
  · exact fun z hz => by rw [← hwf z hz, comp_apply, hwΨ hz]
  · rcases le_total 0 z.im with him | him
    · exact Or.inr (hwC z hz hre him)
    · exact Or.inl (hwB z hz hre him)
  · rcases hz with rfl | rfl | rfl
    · exact hwx.trans hΨ.apply_x.symm
    · exact hwT.2.trans hΨ.apply_y.symm
    · exact hwv.trans hΨ.apply_v.symm

variable [Nonempty S] {Ψ : Fin d → ℂ → ℝ × ℝ}

/-- **The product triangle.** -/
theorem exists_product (hΨ : ∀ j, F.IsCutPiece σ C L θ j (Ψ j)) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z)) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ B)) (torus (range ∘ F.core))
        (SymmetricProductSpace.mk fun j => F.band j (F.cutLevel σ L j, F.cutHeight σ L θ j))
        (SymmetricProductSpace.mk fun j => F.band j (F.cutVertex C j, 0))
        (SymmetricProductSpace.mk fun j => F.band j (F.cutLevel σ L j, 0)) u := by
  obtain ⟨u, hu, hhol⟩ := exists_productDisc (Ψ := fun j => F.band j ∘ Ψ j)
    (fun j => (F.isBand j).contMDiff.continuous.comp_continuousOn (hΨ j).continuousOn)
    fun j => (hΨ j).mdifferentiableAt
  have hcirc : ∀ (j : Fin d) {z : ℂ}, ‖z‖ = 1 → |(Ψ j z).2| ≤ 1 / 2 := fun j z hz =>
    hP.abs_snd_le ((hΨ j).bijOn.mapsTo (mem_closedBall_zero_iff.2 hz.le))
  refine ⟨u, hu, hhol, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · rw [hu, hz]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_x])
  · rw [hu, hz]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_y])
  · rw [hu, hz]
    exact congrArg SymmetricProductSpace.mk (funext fun j => by
      simp only [comp_apply, (hΨ j).apply_v])
  · obtain ⟨e, he⟩ := hP.tuple
    rw [hu]
    refine ⟨fun i => F.band (e.symm i) (Ψ (e.symm i) z), fun i => ?_,
      (mk_eq_mk_iff _ _).2 ⟨e, funext fun j => by simp⟩⟩
    have h := ((F.isRadial (e.symm i)).mem_iff i (F.cutLevel σ L (e.symm i), 0) (by simp)).1
      (hP.band_level_zero (e.symm i) ▸ (by simpa using he (e.symm i)))
    exact ((F.isRadial (e.symm i)).mem_iff i _ ((hcirc _ hz).trans_lt (by norm_num))).2
      ((hΨ (e.symm i)).mem_a z hz hre ▸ h)
  · rw [hu]
    refine ⟨_, fun j => ?_, rfl⟩
    have h := (hΨ j).mem_b z hz hre him
    rw [cutEdge] at h
    simp only [comp_apply]
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [if_pos rfl] at h
      obtain ⟨v, -, -, hv, -⟩ := hP.apply_middle _ (hcirc F.μ hz)
      exact ⟨v, hv.trans (congrArg _ (Prod.ext h.symm rfl))⟩
    · rw [if_neg hj] at h
      exact ⟨_, (hP.graph j hj _).trans (congrArg _ (Prod.ext rfl h.symm))⟩
  · rw [hu]
    refine ⟨_, fun j => ?_, rfl⟩
    have h : (Ψ j z).2 = 0 := (hΨ j).mem_c z hz hre him
    refine ⟨Circle.exp (Ψ j z).1, ?_⟩
    rw [F.core_exp]
    exact congrArg _ (Prod.ext rfl h.symm)

/-- **Uniqueness over all classes.**  A holomorphic triangle with these vertices that avoids
inside a dense set of the points outside the images of the triangles is the product triangle. -/
theorem eq_product (hΨ : ∀ j, F.IsCutPiece σ C L θ j (Ψ j))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ B)) (torus (range ∘ F.core))
      (SymmetricProductSpace.mk fun j => F.band j (F.cutLevel σ L j, F.cutHeight σ L θ j))
      (SymmetricProductSpace.mk fun j => F.band j (F.cutVertex C j, 0))
      (SymmetricProductSpace.mk fun j => F.band j (F.cutLevel σ L j, 0)) u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    {D : Set S} (hD : (⋃ j, F.band j '' F.cutRegion σ C L θ j)ᶜ ⊆ closure D)
    (havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → ∀ p ∈ D, p ∉ points (u z)) :
    ∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) := by
  have hvert : ∀ (w : ℂ), w ∈ closedBall (0 : ℂ) 1 → ∀ j, Ψ j w ∈ F.cutRegion σ C L θ j :=
    fun w hw j => (hΨ j).bijOn.mapsTo hw
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcp : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hP.isCompact_image
    hP.disjoint_regions hu
    (p₀ := fun j => F.band j (F.cutLevel σ L j, F.cutHeight σ L θ j))
    (fun j => ⟨_, (hΨ j).apply_x ▸ hvert _ hcm j, rfl⟩) hcm
    (fun z hz => hW.1 z hz) hD havoid
  have hpt : ∀ j (w : closedBall (0 : ℂ) 1), f j w ∈ points (u w) := fun j w => by
    rw [hfu]
    exact mem_points_mk.2 ⟨j, rfl⟩
  intro z
  rw [hfu z]
  refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
  refine hP.eqOn_comp (hΨ j) (hfc j) (hfK j) (hfd j) (fun w hw hre => ?_)
    (fun w hw hre him => ?_) (fun w hw hre him => ?_) ?_ ?_ z.2
  · exact mem_circleSet_of_mem_torus (hW.2.2.2.1 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre)
      (hpt j _)
  · exact mem_circleSet_of_mem_torus
      (hW.2.2.2.2.1 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre him) (hpt j _)
  · exact mem_circleSet_of_mem_torus
      (hW.2.2.2.2.2 ⟨w, mem_closedBall_zero_iff.2 hw.le⟩ hw hre him) (hpt j _)
  · exact hfp ⟨_, hcm⟩ _ (fun i => ⟨_, (hΨ i).apply_x ▸ hvert _ hcm i, rfl⟩)
      (hW.1 ⟨_, hcm⟩ rfl) j
  · exact hfp ⟨_, hcp⟩ _ (fun i => ⟨_, (hΨ i).apply_v ▸ hvert _ hcp i, rfl⟩)
      (hW.2.2.1 ⟨_, hcp⟩ rfl) j

end IsCutPosition

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

end
