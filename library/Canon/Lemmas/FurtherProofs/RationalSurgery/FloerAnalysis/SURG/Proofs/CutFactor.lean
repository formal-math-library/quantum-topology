/-
The triangle cut off by an antitone curve in a band as a factor of a product triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.LiftedTriangle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.BandImmersedChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.FactorTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingDiagDirections
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingDiagDiscs

/-!
# Cut triangles as factors

Let a band carry the triangle between a radius, an antitone curve and the core, perhaps several
times round, and let three sets meet its periods along connected pieces only in translates of the
three lines.  Then the conformal triangle is a factor: a disc in its image lifts with the boundary
on two or three of the lines, so lies in the triangle, and with two it is constant, as an open
image would reach the side opposite to the vertex.  When three curves run along the sides their
directions turn as straight ones.

## Main definitions

* `FloerAnalysis.Isotopy.IsCutSides`: three sets along the periods of a cut triangle.

## Main results

* `FloerAnalysis.Isotopy.IsBand.isTriangleFactor_cut`: the factor.
* `FloerAnalysis.Isotopy.IsBand.hasFactorTurns_cut`: the directions along its sides.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A map of the disc into a region that is open inside, with no boundary point in the interior,
takes every other point of the region on the circle, if the region is a closed cell. -/
theorem exists_mem_sphere_of_open_image {X : Type*} [TopologicalSpace X] [T2Space X]
    {w Ψ : ℂ → X} {T : Set X} (hw : ContinuousOn w (closedBall 0 1))
    (hwT : MapsTo w (closedBall 0 1) T) (hopen : IsOpen (w '' ball 0 1))
    (hΨc : ContinuousOn Ψ (closedBall 0 1)) (hΨ : Ψ '' closedBall 0 1 = T)
    (hΨi : Ψ '' ball 0 1 = interior T) (hsphere : ∀ z : ℂ, ‖z‖ = 1 → w z ∉ interior T)
    {q : X} (hq : q ∈ T) (hqi : q ∉ interior T) : ∃ z : ℂ, ‖z‖ = 1 ∧ w z = q := by
  set K := w '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hw).isClosed
  have hUK : w '' ball 0 1 ⊆ K := image_mono ball_subset_closedBall
  have hUi : w '' ball 0 1 ⊆ interior T :=
    interior_maximal ((image_mono ball_subset_closedBall).trans hwT.image_subset) hopen
  have hconn : IsPreconnected (interior T) := hΨi ▸
    (convex_ball (0 : ℂ) 1).isPreconnected.image Ψ (hΨc.mono ball_subset_closedBall)
  have hin : interior T ⊆ w '' ball 0 1 := by
    refine hconn.subset_left_of_subset_union hopen hK.isOpen_compl
      (disjoint_left.2 fun p h h' => h' (hUK h)) (fun p hp => ?_)
      ⟨w 0, hUi (mem_image_of_mem w (mem_ball_self one_pos)),
        mem_image_of_mem w (mem_ball_self one_pos)⟩
    refine (em (p ∈ K)).imp ?_ id
    rintro ⟨z, hz, rfl⟩
    exact ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h =>
      hsphere z h hp), rfl⟩
  have hTK : T ⊆ K := by
    rw [← hΨ, ← closure_ball (0 : ℂ) one_ne_zero]
    refine (ContinuousOn.image_closure (by rwa [closure_ball _ one_ne_zero])).trans ?_
    exact (closure_mono (hΨi ▸ hin.trans hUK)).trans hK.closure_eq.subset
  obtain ⟨z, hz, rfl⟩ := hTK hq
  exact ⟨z, (mem_closedBall_zero_iff.1 hz).eq_of_not_lt fun h =>
    hqi (hUi (mem_image_of_mem w (mem_ball_zero_iff.2 h))), rfl⟩

namespace Isotopy

open _root_.FloerAnalysis.Isotopy

/-- The periods of the triangle cut by a curve. -/
def cutPeriods (C : ℝ → ℝ) (L θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ k : ℤ, (p.1 + k * (2 * π), p.2) ∈ cutTriangle C L θ}

/-- The periods are at heights between the core and the crossing. -/
theorem abs_snd_le_of_mem_cutPeriods {C : ℝ → ℝ} {L θ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cutPeriods C L θ) : |p.2| ≤ |θ| := by
  obtain ⟨k, hk, -⟩ := hp
  simpa using abs_sub_left_of_mem_uIcc hk

/-- The interior of a cut triangle is off its lines. -/
theorem ne_of_mem_interior_cutTriangle {C : ℝ → ℝ} {L θ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior (cutTriangle C L θ)) : p.1 ≠ L ∧ p.1 ≠ C p.2 ∧ p.2 ≠ 0 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have key : ∀ u v : ℝ, |u| < ε → |v| < ε → (p.1 + u, p.2 + v) ∈ cutTriangle C L θ :=
    fun u v hu hv => interior_subset (hb (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      simpa using And.intro hu hv))
  have h2 : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have h2' : |-(ε / 2)| < ε := by rwa [abs_neg]
  have h0 : |(0 : ℝ)| < ε := by simpa
  obtain ⟨-, a1⟩ := key (ε / 2) 0 h2 h0
  obtain ⟨-, a2⟩ := key (-(ε / 2)) 0 h2' h0
  obtain ⟨b1, -⟩ := key 0 (ε / 2) h0 h2
  obtain ⟨b2, -⟩ := key 0 (-(ε / 2)) h0 h2'
  simp only [add_zero] at a1 a2
  simp only [uIcc, mem_Icc] at a1 a2 b1 b2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h] at a1 a2
    rcases le_total L (C p.2) with e | e
    · rw [min_eq_left e] at a2; linarith [a2.1]
    · rw [max_eq_left e] at a1; linarith [a1.2]
  · rw [h] at a1 a2
    rcases le_total L (C p.2) with e | e
    · rw [max_eq_right e] at a1; linarith [a1.2]
    · rw [min_eq_right e] at a2; linarith [a2.1]
  · rw [h] at b1 b2
    rcases le_total 0 θ with e | e
    · rw [min_eq_left e] at b2; linarith [b2.1]
    · rw [max_eq_left e] at b1; linarith [b1.2]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- *Three sets along the periods of a cut triangle*: along a connected piece in the periods `A`
keeps the angle, `B` the distance to the curve, and `C₀` is on the core. -/
structure IsCutSides (G : ℝ × ℝ → S) (C : ℝ → ℝ) (L θ : ℝ) (A B C₀ : Set S) : Prop where
  /-- The set of the radius. -/
  radius : ∀ (s : Set ℂ) (w : ℂ → ℝ × ℝ), IsPreconnected s → ContinuousOn w s →
    (∀ z ∈ s, w z ∈ cutPeriods C L θ) → (∀ z ∈ s, G (w z) ∈ A) →
    ∀ z ∈ s, ∀ z' ∈ s, (w z).1 = (w z').1
  /-- The set of the curve. -/
  curve : ∀ (s : Set ℂ) (w : ℂ → ℝ × ℝ), IsPreconnected s → ContinuousOn w s →
    (∀ z ∈ s, w z ∈ cutPeriods C L θ) → (∀ z ∈ s, G (w z) ∈ B) →
    ∀ z ∈ s, ∀ z' ∈ s, (w z).1 - C (w z).2 = (w z').1 - C (w z').2
  /-- The set of the core. -/
  core : ∀ p ∈ cutPeriods C L θ, G p ∈ C₀ → p.2 = 0

variable [RiemannSurface S] {G : ℝ × ℝ → S} {C : ℝ → ℝ} {L θ : ℝ}

namespace IsBand

variable (hG : IsBand G) (hC : ContDiff ℝ 1 C) (hanti : Antitone C)
  (hθ : ∀ t, C t = L ↔ t = θ) (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) {Ψ : ℂ → ℝ × ℝ}
  (hΨ : IsLiftedTriangle G (cutTriangle C L θ) {p | p.1 = L} {p | p.1 = C p.2} {p | p.2 = 0} Ψ
    (L, θ) (C 0, 0) (L, 0))

include hG hC hanti hθ hθ0 hθ1 hΨ in
/-- **The cut triangle is a factor.** -/
theorem isTriangleFactor_cut {A B C₀ : Set S} (hs : IsCutSides G C L θ A B C₀) :
    IsTriangleFactor A B C₀ (G ∘ Ψ) := by
  set T := cutTriangle C L θ
  have hCL : C 0 ≠ L := fun h => hθ0 ((hθ 0).1 h).symm
  have hCL2 : C (θ / 2) ≠ L := fun h => hθ0 (by linarith [(hθ _).1 h])
  have hImg : G ∘ Ψ '' closedBall 0 1 = G '' T := by rw [image_comp, hΨ.bijOn.image_eq]
  have hcm : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcn : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcp : Complex.I ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
  have hcirc : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  have hxT : (L, θ) ∈ T := hΨ.apply_x ▸ hΨ.bijOn.mapsTo hcm
  have hyT : (C 0, (0 : ℝ)) ∈ T := hΨ.apply_y ▸ hΨ.bijOn.mapsTo hcn
  have hvT : (L, (0 : ℝ)) ∈ T := hΨ.apply_v ▸ hΨ.bijOn.mapsTo hcp
  -- the lift of a disc of the image
  have hlift : ∀ {f : ℂ → S} {z₀ : ℂ} {e : ℝ × ℝ}, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) (G ∘ Ψ '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) →
      z₀ ∈ closedBall (0 : ℂ) 1 → e ∈ T → f z₀ = G e →
      ∃ w : ℂ → ℝ × ℝ, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) bandStrip ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, G (w z) = f z) ∧ w z₀ = e ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, w z ∈ cutPeriods C L θ) ∧
        ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z := by
    intro f z₀ e hf hfK hfd hz₀ he hfe
    rw [hImg] at hfK
    obtain ⟨w, hwc, hws, hwf, hwe⟩ := hG.exists_discLift hf
      (hfK.mono_right (image_mono hΨ.subset_strip)) hz₀ (hΨ.subset_strip he) hfe.symm
    refine ⟨w, hwc, hws, hwf, hwe, fun z hz => ?_, fun z hz =>
      (hfd z hz).congr_of_eventuallyEq (mem_of_superset (closedBall_mem_nhds_of_mem hz) hwf)⟩
    obtain ⟨p, hp, hpe⟩ := hfK hz
    obtain ⟨h2, n, hn⟩ := hG.injective p (w z) (mem_bandStrip.1 (hΨ.subset_strip hp))
      (mem_bandStrip.1 (hws hz)) (hpe.trans (hwf z hz).symm)
    refine ⟨n, ?_⟩
    rwa [← eq_add_of_sub_eq' hn, ← h2]
  -- a disc with its boundary on two lines is constant
  have hconst : ∀ {f : ℂ → S} {w : ℂ → ℝ × ℝ} {z₀ : ℂ} {e q : ℝ × ℝ},
      z₀ ∈ closedBall (0 : ℂ) 1 → ContinuousOn w (closedBall 0 1) →
      MapsTo w (closedBall 0 1) bandStrip → (∀ z ∈ closedBall (0 : ℂ) 1, G (w z) = f z) →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ w) z) → f z₀ = G e →
      (∀ z : ℂ, ‖z‖ = 1 → (w z).1 = L ∨ (w z).2 = 0 ∨ (w z).1 = C (w z).2) →
      q ∈ T → q ∉ interior T → (∀ z : ℂ, ‖z‖ = 1 → w z ≠ q) →
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = G e := by
    intro f w z₀ e q hz₀ hwc hws hwf hwd hfe hline hq hqi hmiss z hz
    by_contra hne
    have hopen := hG.isOpen_image_lift hwc hws hwd hz hz₀
      (by rwa [hwf z hz, hwf z₀ hz₀, hfe])
    have hwT := mapsTo_cutTriangle hC.continuous hanti hθ hwc hws hopen hline
    obtain ⟨x, hx, hxq⟩ := exists_mem_sphere_of_open_image hwc hwT hopen hΨ.continuousOn
      hΨ.bijOn.image_eq hΨ.bijOn_interior.image_eq (fun x hx h => by
        obtain ⟨h1, h2, h3⟩ := ne_of_mem_interior_cutTriangle h
        rcases hline x hx with e' | e' | e'
        exacts [h1 e', h3 e', h2 e']) hq hqi
    exact hmiss x hx hxq
  have hradius : ∀ {f : ℂ → S} {w : ℂ → ℝ × ℝ}, ContinuousOn w (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, G (w z) = f z) →
      (∀ z ∈ closedBall (0 : ℂ) 1, w z ∈ cutPeriods C L θ) →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A) → ∀ {z₀ : ℂ}, ‖z₀‖ = 1 → 0 ≤ z₀.re →
      (w z₀).1 = L → ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L := by
    intro f w hwc hwf hwP hA z₀ h₀ h₀' he z hz hre
    rw [← he]
    exact hs.radius _ w Surgery.isPreconnected_rightArc (hwc.mono fun x hx => hcirc hx.1)
      (fun x hx => hwP x (hcirc hx.1)) (fun x hx => hwf x (hcirc hx.1) ▸ hA x hx.1 hx.2)
      z ⟨hz, hre⟩ z₀ ⟨h₀, h₀'⟩
  have hI : ∀ {z₀ : ℂ}, z₀ = -Complex.I ∨ z₀ = Complex.I →
      ‖z₀‖ = 1 ∧ z₀.re = 0 ∧ z₀ ∈ closedBall (0 : ℂ) 1 := by
    rintro z₀ (rfl | rfl) <;> simp
  refine ⟨hG.contMDiff.continuous.comp_continuousOn hΨ.continuousOn, hΨ.mdifferentiableAt,
    fun f hf hfK hfd hA hB hC₀ hvert => ?_, ?_, ?_, ?_⟩
  · obtain ⟨w, hwc, hws, hwf, hwx, hwP, hwd⟩ := hlift hf hfK hfd hcm hxT
      ((hvert _ (Or.inl rfl)).trans (congrArg G hΨ.apply_x))
    have hwA := hradius hwc hwf hwP hA (z₀ := -Complex.I) (by simp) (by simp)
      (congrArg Prod.fst hwx)
    have hwB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (w z).1 = C (w z).2 := by
      intro z hz hre him
      have hsub : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0} ⊆ closedBall (0 : ℂ) 1 :=
        fun x hx => hcirc hx.1
      have h := hs.curve _ w Surgery.isPreconnected_lowerLeftArc (hwc.mono hsub)
        (fun x hx => hwP x (hsub hx)) (fun x hx => hwf x (hsub hx) ▸ hB x hx.1 hx.2.1 hx.2.2)
        z ⟨hz, hre, him⟩ (-Complex.I) ⟨by simp, by simp, by simp⟩
      rw [hwx] at h
      simp only [(hθ θ).2 rfl, sub_self] at h
      linarith
    have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (w z).2 = 0 := fun z hz hre him =>
      hs.core _ (hwP z (hcirc hz)) (hwf z (hcirc hz) ▸ hC₀ z hz hre him)
    have hwv : w Complex.I = (L, 0) :=
      Prod.ext (hwA _ (by simp) (by simp)) (hwC _ (by simp) (by simp) (by simp))
    have hne : G (w (-Complex.I)) ≠ G (w Complex.I) := by
      rw [hwx, hwv]
      exact fun h => hθ0 (hG.injective (L, θ) (L, 0) hθ1 (by simp) h).1
    have hwT := mapsTo_cutTriangle hC.continuous hanti hθ hwc hws
      (hG.isOpen_image_lift hwc hws hwd hcm hcp hne) fun z hz => by
        rcases le_total 0 z.re with hre | hre
        · exact Or.inl (hwA z hz hre)
        · rcases le_total 0 z.im with him | him
          · exact Or.inr (Or.inl (hwC z hz hre him))
          · exact Or.inr (Or.inr (hwB z hz hre him))
    have hwy : w (-1) = (C 0, 0) := by
      have h2 := hwC (-1) (by simp) (by simp) (by simp)
      exact Prod.ext (by rw [hwB (-1) (by simp) (by simp) (by simp), h2]) h2
    have hwΨ := hΨ.eqOn w hwc hwT hwd hwA (fun z hz hre => ?_) fun z hz => ?_
    · exact fun z hz => by rw [← hwf z hz, comp_apply, hwΨ hz]
    · rcases le_total 0 z.im with him | him
      · exact Or.inr (hwC z hz hre him)
      · exact Or.inl (hwB z hz hre him)
    · rcases hz with rfl | rfl | rfl
      exacts [hwx.trans hΨ.apply_x.symm, hwy.trans hΨ.apply_y.symm, hwv.trans hΨ.apply_v.symm]
  · intro f z₀ hz₀ hf hfK hfd hfe hA hB
    obtain ⟨h1, h2, h3⟩ := hI hz₀
    rw [comp_apply, hΨ.apply_x] at hfe ⊢
    obtain ⟨w, hwc, hws, hwf, hwe, hwP, hwd⟩ := hlift hf hfK hfd h3 hxT hfe
    have hwA := hradius hwc hwf hwP hA h1 h2.ge (congrArg Prod.fst hwe)
    have hwB : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).1 = C (w z).2 := fun z hz hre => by
      have hsub : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ⊆ closedBall (0 : ℂ) 1 := fun x hx => hcirc hx.1
      have h := hs.curve _ w isPreconnected_leftArc (hwc.mono hsub) (fun x hx => hwP x (hsub hx))
        (fun x hx => hwf x (hsub hx) ▸ hB x hx.1 hx.2) z ⟨hz, hre⟩ z₀ ⟨h1, h2.le⟩
      rw [hwe] at h
      simp only [(hθ θ).2 rfl, sub_self] at h
      linarith
    refine hconst (q := ((L + C 0) / 2, 0)) h3 hwc hws hwf hwd hfe (fun z hz => ?_) ?_
      (fun h => (ne_of_mem_interior_cutTriangle h).2.2 rfl) fun z hz h => ?_
    · exact (le_total 0 z.re).imp (hwA z hz) fun hre => Or.inr (hwB z hz hre)
    · exact ⟨left_mem_uIcc, by
        rw [uIcc, mem_Icc]
        constructor <;> linarith [min_le_left L (C 0), min_le_right L (C 0),
          le_max_left L (C 0), le_max_right L (C 0)]⟩
    · rcases le_total 0 z.re with hre | hre
      · have := hwA z hz hre
        rw [h] at this
        exact hCL (by simp only at this; linarith)
      · have := hwB z hz hre
        rw [h] at this
        exact hCL (by simp only at this; linarith)
  · intro f z₀ hz₀ hf hfK hfd hfe hB hC₀
    obtain ⟨h1, h2, h3⟩ := hI hz₀
    rw [comp_apply, hΨ.apply_y] at hfe ⊢
    obtain ⟨w, hwc, hws, hwf, hwe, hwP, hwd⟩ := hlift hf hfK hfd h3 hyT hfe
    have hwB : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = C (w z).2 := fun z hz hre => by
      have hsub : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun x hx => hcirc hx.1
      have h := hs.curve _ w Surgery.isPreconnected_rightArc (hwc.mono hsub)
        (fun x hx => hwP x (hsub hx)) (fun x hx => hwf x (hsub hx) ▸ hB x hx.1 hx.2)
        z ⟨hz, hre⟩ z₀ ⟨h1, h2.ge⟩
      rw [hwe] at h
      simp only [sub_self] at h
      linarith
    have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).2 = 0 := fun z hz hre =>
      hs.core _ (hwP z (hcirc hz)) (hwf z (hcirc hz) ▸ hC₀ z hz hre)
    refine hconst (q := (L, θ / 2)) h3 hwc hws hwf hwd hfe (fun z hz => ?_) ?_
      (fun h => (ne_of_mem_interior_cutTriangle h).1 rfl) fun z hz h => ?_
    · exact Or.inr ((le_total z.re 0).imp (hwC z hz) (hwB z hz))
    · refine ⟨?_, left_mem_uIcc⟩
      rw [uIcc, mem_Icc]
      constructor <;> linarith [min_le_left 0 θ, min_le_right 0 θ, le_max_left 0 θ,
        le_max_right 0 θ]
    · rcases le_total 0 z.re with hre | hre
      · have := hwB z hz hre
        rw [h] at this
        exact hCL2 this.symm
      · have := hwC z hz hre
        rw [h] at this
        exact hθ0 (by simp only at this; linarith)
  · intro f z₀ hz₀ hf hfK hfd hfe hA hC₀
    obtain ⟨h1, h2, h3⟩ := hI hz₀
    rw [comp_apply, hΨ.apply_v] at hfe ⊢
    obtain ⟨w, hwc, hws, hwf, hwe, hwP, hwd⟩ := hlift hf hfK hfd h3 hvT hfe
    have hwA := hradius hwc hwf hwP hA h1 h2.ge (congrArg Prod.fst hwe)
    have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).2 = 0 := fun z hz hre =>
      hs.core _ (hwP z (hcirc hz)) (hwf z (hcirc hz) ▸ hC₀ z hz hre)
    refine hconst (q := (C (θ / 2), θ / 2)) h3 hwc hws hwf hwd hfe (fun z hz => ?_) ?_
      (fun h => (ne_of_mem_interior_cutTriangle h).2.1 rfl) fun z hz h => ?_
    · exact (le_total 0 z.re).imp (hwA z hz) fun hre => Or.inl (hwC z hz hre)
    · refine ⟨?_, right_mem_uIcc⟩
      rw [uIcc, mem_Icc]
      constructor <;> linarith [min_le_left 0 θ, min_le_right 0 θ, le_max_left 0 θ,
        le_max_right 0 θ]
    · rcases le_total 0 z.re with hre | hre
      · have := hwA z hz hre
        rw [h] at this
        exact hCL2 this
      · have := hwC z hz hre
        rw [h] at this
        exact hθ0 (by simp only at this; linarith)

include hG hC hθ1 hΨ in
/-- **The directions along a cut triangle**, when three curves run along its sides. -/
theorem hasFactorTurns_cut (hpos : IsPositiveAt G 0) (hd : deriv C θ < 0) {α β γ : Circle → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => α (Circle.exp x))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => β (Circle.exp x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => γ (Circle.exp x))
    (hrunA : ∀ t ∈ uIcc 0 θ, ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ α u = G (L, t) ∧
      velocity α u = r * bandDeriv G (L, t) (0, 1))
    (hrunB : ∀ t ∈ uIcc 0 θ, ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ β u = G (C t, t) ∧
      velocity β u = r * bandDeriv G (C t, t) (deriv C t, 1))
    (hrunC : ∀ s ∈ uIcc L (C 0), ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ γ u = G (s, 0) ∧
      velocity γ u = r * bandDeriv G (s, 0) (1, 0)) :
    HasFactorTurns α β γ (G ∘ Ψ) := by
  have hπ := Real.pi_pos
  -- the rectangle
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    hΨ.continuousOn).isBounded.subset_closedBall 0
  set R := max M 0
  set H := (|θ| + 1) / 2 with hH
  have hθH : |θ| < H ∧ H < 1 := ⟨by rw [hH]; linarith, by rw [hH]; linarith⟩
  set P : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-|θ|) |θ|
  set K : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (-H) H
  have hR : 0 ≤ R := le_max_right _ _
  have hKi : interior K = Ioo (-(R + 1)) (R + 1) ×ˢ Ioo (-H) H := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
  have hPK : P ⊆ interior K := fun p hp => by
    rw [hKi]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1, hθH.1], by linarith [hp.2.2, hθH.1]⟩⟩
  have hK1 : ∀ p ∈ interior K, |p.2| < 1 := fun p hp => by
    rw [hKi] at hp
    exact abs_lt.2 ⟨by linarith [hp.2.1, hθH.2], by linarith [hp.2.2, hθH.2]⟩
  have hΨP : MapsTo Ψ (closedBall 0 1) P := fun z hz => by
    have h1 := mem_closedBall_zero_iff.1 (hM (mem_image_of_mem Ψ hz))
    exact ⟨abs_le.1 ((norm_fst_le (Ψ z)).trans (h1.trans (le_max_left M 0))),
      abs_le.1 (by simpa using abs_sub_left_of_mem_uIcc (hΨ.bijOn.mapsTo hz).1)⟩
  obtain ⟨h, O, χ, ζ, hχ, hζd, hζ⟩ := hG.exists_immersedChart
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(0, 0), hPK ⟨⟨by linarith, hR⟩, by simp, abs_nonneg θ⟩⟩
    (fun p (hp : p ∈ K) => mem_bandStrip.2
      (abs_lt.2 ⟨by linarith [hp.2.1, hθH.2], by linarith [hp.2.2, hθH.2]⟩))
  obtain ⟨U, ρ, hU, hρc, hρ, hturn⟩ := exists_frame_of_contDiffOn isOpen_interior hPK
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _)) hζd
    fun p hp => hG.signedArea_fderiv_immersedCoord_pos hpos hχ isOpen_interior hζ hζd.continuousOn
      (hPK hp) (hK1 p (hPK hp))
  set p : ℝ → ℝ × ℝ := fun t => Ψ (Complex.exp (t * Complex.I)) with hp
  have hcb : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hpT : ∀ t, p t ∈ cutTriangle C L θ := fun t => hΨ.bijOn.mapsTo (hcb t)
  have hpP : ∀ t, p t ∈ P := fun t => hΨP (hcb t)
  have hpc : Continuous p := hΨ.continuousOn.comp_continuous (by fun_prop) hcb
  have hUp : Continuous fun t => U (p t) := hU.comp_continuous hpc hpP
  have hρp : Continuous fun t => ρ (p t) := hρc.comp_continuous hpc hpP
  have harg : ∀ {f : ℝ → ℂ}, Continuous f → (∀ t, 0 < (f t).im) →
      Continuous fun t => (f t).arg := fun hf h0 => continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr (h0 t).ne'))).comp
      hf.continuousAt
  have hdir : ∀ {c : Circle → S}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun x : ℝ => c (Circle.exp x)) →
      ∀ {s : Circle} {r t : ℝ}, r ≠ 0 → c s = G (p t) → ∀ {v : ℝ × ℝ}, v ≠ 0 →
      velocity c s = r * bandDeriv G (p t) v →
      turn (chartVelocity (χ (ζ (p t))) c s) =
        Complex.exp ((2 * (U (p t) + ((v.1 : ℂ) + v.2 * ρ (p t)).arg) : ℝ) * Complex.I) :=
    fun {c} hc {s r t} hr hs {v} hv hvel => (hG.turn_chartVelocity_immersed hχ isOpen_interior hζ
      hζd.continuousOn (hPK (hpP _)) hc hs hr hvel).trans (hturn _ (hpP _) _ hv)
  choose fa ra hfa0 hfa hva using hrunA
  choose fb rb hfb0 hfb hvb using hrunB
  choose fc rc hfc0 hfc hvc using hrunC
  set σa : ℝ → Circle := fun t => fa _ (hpT t).1
  set σb : ℝ → Circle := fun t => fb _ (hpT t).1
  classical
  set σc : ℝ → Circle := fun t => if h : (p t).1 ∈ uIcc L (C 0) then fc _ h else 1
  have ha : ∀ t ∈ Icc (-(π / 2)) (π / 2), α (σa t) = G (p t) ∧
      turn (chartVelocity (χ (ζ (p t))) α (σa t)) =
        Complex.exp ((2 * (U (p t) + (ρ (p t)).arg) : ℝ) * Complex.I) := by
    intro t ht
    have hl : (p t).1 = L := hΨ.mem_a _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
    have he : (L, (p t).2) = p t := Prod.ext hl.symm rfl
    have hs : α (σa t) = G (p t) := (hfa _ (hpT t).1).trans (congrArg G he)
    refine ⟨hs, ?_⟩
    simpa using hdir hα (hfa0 _ (hpT t).1) hs (v := (0, 1)) (by simp)
      ((hva _ (hpT t).1).trans (by rw [he]))
  have hc : ∀ t ∈ Icc (π / 2) π, γ (σc t) = G (p t) ∧
      turn (chartVelocity (χ (ζ (p t))) γ (σc t)) =
        Complex.exp ((2 * U (p t) : ℝ) * Complex.I) := by
    intro t ht
    have hl : (p t).2 = 0 := hΨ.mem_c _ (Complex.norm_exp_ofReal_mul_I t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    have hm : (p t).1 ∈ uIcc L (C 0) := hl ▸ (hpT t).2
    have he : ((p t).1, (0 : ℝ)) = p t := Prod.ext rfl hl.symm
    have hs : γ (σc t) = G (p t) := by simp only [σc, dif_pos hm, hfc, he]
    refine ⟨hs, ?_⟩
    simpa using hdir hγ (hfc0 _ hm) hs (v := (1, 0)) (by simp)
      (by simp only [σc, dif_pos hm, hvc, he])
  set A : ℝ × ℝ → ℂ := fun q => ((deriv C q.2 : ℝ) : ℂ) + ρ q
  have hAim : ∀ q ∈ P, 0 < (A q).im := fun q hq => by simpa [A] using hρ q hq
  have hb : ∀ t ∈ Icc π (3 * π / 2), β (σb t) = G (p t) ∧
      turn (chartVelocity (χ (ζ (p t))) β (σb t)) =
        Complex.exp ((2 * (U (p t) + (A (p t)).arg) : ℝ) * Complex.I) := by
    intro t ht
    have hl : (p t).1 = C (p t).2 := hΨ.mem_b _ (Complex.norm_exp_ofReal_mul_I t)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by
        rw [Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
    have he : (C (p t).2, (p t).2) = p t := Prod.ext hl.symm rfl
    have hs : β (σb t) = G (p t) := (hfb _ (hpT t).1).trans (congrArg G he)
    refine ⟨hs, ?_⟩
    simpa [A] using hdir hβ (hfb0 _ (hpT t).1) hs (v := (deriv C (p t).2, 1)) (by simp)
      ((hvb _ (hpT t).1).trans (by rw [he]))
  have e1 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have e2 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul]
  have hx : ∀ t : ℝ, Complex.exp (t * Complex.I) = -Complex.I → p t = (L, θ) := fun t ht => by
    simp only [hp, ht, hΨ.apply_x]
  have hxP : (L, θ) ∈ P := hx _ e1 ▸ hpP _
  refine ⟨h, O, χ, fun z => ζ (Ψ z), σa, σb, σc, fun t => U (p t) + (ρ (p t)).arg,
    fun t => U (p t) + (A (p t)).arg, fun t => U (p t), 0, 1, hχ,
    hζd.continuousOn.comp hΨ.continuousOn (hΨP.mono_right hPK),
    fun z hz => (hζ _ (hPK (hΨP hz))).1, fun z hz => (hζ _ (hPK (hΨP hz))).2,
    (hUp.add (harg hρp fun t => hρ _ (hpP t))).continuousOn, hUp.continuousOn,
    (hUp.add (harg ((Complex.continuous_ofReal.comp ((hC.continuous_deriv le_rfl).comp
      (continuous_snd.comp hpc))).add hρp) fun t => hAim _ (hpP t))).continuousOn,
    ha, hc, hb, ?_, ?_, ?_⟩
  · show U (p (3 * π / 2)) + (A (p (3 * π / 2))).arg -
      (U (p (-(π / 2))) + (ρ (p (-(π / 2)))).arg) + ((0 : ℤ) : ℝ) * π ∈ _
    rw [hx _ e1, hx _ e2, add_sub_add_left_eq_sub, Int.cast_zero, zero_mul, add_zero]
    have h1 := Surgery.arg_mem_Ioo_of_im_pos (hAim _ hxP)
    have h2 := Surgery.arg_mem_Ioo_of_im_pos (hρ _ hxP)
    refine arg_sub_mem_of_cross ?_ (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    simp only [A, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hρ _ hxP]
  · show U (p π) - (U (p π) + (A (p π)).arg) + ((1 : ℤ) : ℝ) * π ∈ _
    have h1 := Surgery.arg_mem_Ioo_of_im_pos (hAim _ (hpP π))
    rw [Int.cast_one, one_mul]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · show U (p (π / 2)) - (U (p (π / 2)) + (ρ (p (π / 2))).arg) +
      (((0 : ℤ) + 1 : ℤ) : ℝ) * π ∈ _
    have h1 := Surgery.arg_mem_Ioo_of_im_pos (hρ _ (hpP (π / 2)))
    rw [zero_add, Int.cast_one, one_mul]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

end IsBand

end Isotopy

end FurtherProofs.RationalSurgery.FloerAnalysis

end
