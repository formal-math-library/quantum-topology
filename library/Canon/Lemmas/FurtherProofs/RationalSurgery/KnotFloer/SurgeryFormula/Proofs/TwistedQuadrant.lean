/-
Lower circles off a disc about half of the meridian from its crossing with the longitude.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleCoordinates
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleLower
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.RadialGraph

/-!
# The quadrant of the crossing

An elliptical disc about the first half of the meridian, starting at the crossing with the
longitude, contains a round disc about the crossing.  Lower circles that miss its centre are
pushed off all of it and then get fingers from a point of its rim in the quadrant to the right
of the longitude and below the meridian.  So no lower circle meets that half of the meridian, and
the point lies in one region with all points of the band of the meridian in that quadrant next to
the longitude.

## Main definitions

* `FloerAnalysis.Surgery.halfMeridianDisc`: the elliptical disc in the coordinates of the cross.

## Main results

* `FloerAnalysis.Surgery.IsTriangleCoordinates.exists_lowerCircles_quadrant`: the circles.
* `FloerAnalysis.Surgery.exists_band_mem_quadrant`: one region.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open HeegaardFloer (velocity)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand)

/-- The affine map of the plane that carries the closed unit disc onto the elliptical disc about
the half of the meridian. -/
def halfMeridianMap (R : ℝ) (z : ℂ) : ℝ × ℝ :=
  (1 / 4 + (5 / 16 - R / 16) * z.re, R / 2 * z.im)

/-- The elliptical disc about the half `[0, 1 / 2] × {0}` of the meridian. -/
def halfMeridianDisc (R : ℝ) : Set (ℝ × ℝ) :=
  halfMeridianMap R '' closedBall 0 1

/-- The point on the rim of the elliptical disc from which the fingers start. -/
@[reducible] def quadrantPoint (R : ℝ) : ℝ × ℝ :=
  (R / 20, -(3 * R / 10))

/-- The point is the image of a point of the unit circle. -/
theorem halfMeridianMap_rim (R : ℝ) : halfMeridianMap R ⟨-(4 / 5), -(3 / 5)⟩ = quadrantPoint R :=
  Prod.ext (by simp [halfMeridianMap]; ring) (by simp [halfMeridianMap]; ring)

/-- The norm of that point of the unit circle. -/
theorem norm_rim : ‖(⟨-(4 / 5), -(3 / 5)⟩ : ℂ)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
  norm_num

/-- The point lies in the elliptical disc. -/
theorem quadrantPoint_mem (R : ℝ) : quadrantPoint R ∈ halfMeridianDisc R :=
  ⟨_, mem_closedBall_zero_iff.2 norm_rim.le, halfMeridianMap_rim R⟩

/-- The elliptical disc is convex. -/
theorem convex_halfMeridianDisc (R : ℝ) : Convex ℝ (halfMeridianDisc R) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
  refine ⟨a • z + b • w, convex_closedBall 0 1 hz hw ha hb hab, ?_⟩
  obtain rfl : b = 1 - a := by linarith
  ext <;> simp [halfMeridianMap] <;> ring

/-- A point of the plane in the elliptical disc. -/
theorem mem_halfMeridianDisc {R : ℝ} (hR : 0 < R) (hR' : R < 1 / 2) {x : ℝ × ℝ}
    (hx : ((x.1 - 1 / 4) / (5 / 16 - R / 16)) ^ 2 + (x.2 / (R / 2)) ^ 2 ≤ 1) :
    x ∈ halfMeridianDisc R := by
  refine ⟨⟨(x.1 - 1 / 4) / (5 / 16 - R / 16), x.2 / (R / 2)⟩, mem_closedBall_zero_iff.2 ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  · have h1 : (5 / 16 - R / 16 : ℝ) ≠ 0 := by linarith
    exact Prod.ext (by simp only [halfMeridianMap]; rw [mul_div_cancel₀ _ h1]; ring)
      (by simp only [halfMeridianMap]; field_simp)

/-- A small round disc about the crossing lies in the elliptical disc. -/
theorem mem_halfMeridianDisc_of_sq_le {R : ℝ} (hR : 0 < R) (hR' : R < 1 / 2) {x : ℝ × ℝ}
    (hx : x.1 ^ 2 + x.2 ^ 2 ≤ (R / 20) ^ 2) : x ∈ halfMeridianDisc R := by
  refine mem_halfMeridianDisc hR hR' ?_
  have h1 : |x.1| ≤ R / 20 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have h2 : |x.2| ≤ R / 20 := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have ha : 0 < 5 / 16 - R / 16 := by linarith
  have e1 : |(x.1 - 1 / 4) / (5 / 16 - R / 16)| ≤ 49 / 50 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    constructor <;> linarith
  have e2 : |x.2 / (R / 2)| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos (half_pos hR), div_le_iff₀ (half_pos hR)]
    linarith
  nlinarith [sq_abs ((x.1 - 1 / 4) / (5 / 16 - R / 16)), sq_abs (x.2 / (R / 2)),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

/-- The half of the meridian lies in the elliptical disc. -/
theorem halfMeridian_mem {R : ℝ} (hR : 0 < R) (hR' : R < 1 / 2) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (1 / 2)) : (u, (0 : ℝ)) ∈ halfMeridianDisc R := by
  refine mem_halfMeridianDisc hR hR' ?_
  have ha : 0 < 5 / 16 - R / 16 := by linarith
  have e1 : |(u - 1 / 4) / (5 / 16 - R / 16)| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact (sq_le_one_iff_abs_le_one _).2 e1

/-- **A disc cleared.**  An isotopy supported in a disc pushes a closed set off its centre off
any smaller closed disc. -/
theorem exists_ambientIsotopy_clear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr : ball 0 r ⊆ O) {K : Set S} (hK : IsClosed K)
    (h0 : ψ 0 ∉ K) :
    ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' ball 0 r)ᶜ,
      ∀ z ∈ closedBall (0 : ℂ) s, ψ z ∉ A.map 1 '' K := by
  have h0O : (0 : ℂ) ∈ O := hr (mem_ball_self (hs.trans hsr))
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z : ℂ, dist z 0 < ε → ψ z ∈ Kᶜ :=
    Metric.eventually_nhds_iff.1 <|
      (hψ.contMDiffOn.continuousOn.continuousAt (hψ.isOpen.mem_nhds h0O)).preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds h0)
  set ρ := min ε s / 2 with hρd
  have hρ : 0 < ρ := half_pos (lt_min hε hs)
  have hρε : ρ < ε := by linarith [min_le_left ε s]
  have hρs : ρ < s := by linarith [min_le_right ε s]
  obtain ⟨Θ, hΘ, hray, hgraph, -⟩ := Manifold.exists_supportedFamily_radialGraph (E := ℂ) hρ
    (hρs.trans hsr) (τ := fun _ => (s + r) / 2) (fun _ _ => contDiffAt_const) (fun _ _ _ => rfl)
    fun _ _ => ⟨by linarith, by linarith⟩
  obtain ⟨A, hA⟩ := hψ.exists_ambientIsotopy hr hΘ
  refine ⟨A, fun z hz => ?_⟩
  rintro ⟨x, hx, e⟩
  -- a preimage near the centre
  obtain ⟨w, hw, hwz⟩ : ∃ w, ‖w‖ ≤ ρ ∧ Θ 1 w = z := by
    rcases eq_or_ne z 0 with rfl | hne
    · obtain ⟨c, -, hc⟩ := hray 1 0
      exact ⟨0, by simpa using hρ.le, by simpa using hc⟩
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hne
    set u : ℂ := ‖z‖⁻¹ • z with hud
    have hu : ‖u‖ = 1 := by simp [hud, hnz.ne']
    have hn : ∀ a : ℝ, 0 ≤ a → ‖a • u‖ = a := fun a ha => by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]
    have hg : ‖z‖ ∈ Icc ‖Θ 1 ((0 : ℝ) • u)‖ ‖Θ 1 (ρ • u)‖ := by
      obtain ⟨c, -, hc⟩ := hray 1 0
      refine ⟨by simp [hc], ?_⟩
      rw [hgraph _ (hn ρ hρ.le), norm_smul, hn ρ hρ.le, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) hρ), div_mul_cancel₀ _ hρ.ne']
      linarith [mem_closedBall_zero_iff.1 hz]
    obtain ⟨a, ha, hae⟩ := intermediate_value_Icc hρ.le
      ((continuous_norm.comp ((hΘ.contDiff 1).continuous.comp
        (by fun_prop : Continuous fun a : ℝ => a • u))).continuousOn) hg
    refine ⟨a • u, (hn a ha.1).le.trans ha.2, ?_⟩
    obtain ⟨c, hc, hce⟩ := hray 1 (a • u)
    simp only [comp_apply] at hae
    rw [hce, norm_smul, hn a ha.1, Real.norm_eq_abs, abs_of_pos hc] at hae
    rw [hce, smul_smul, hud, smul_smul, hae, mul_inv_cancel₀ hnz.ne', one_smul]
  have hwO : w ∈ O := hr (mem_ball_zero_iff.2 (by linarith))
  rw [← hwz, ← hA 1 w hwO] at e
  exact hball w (by rw [dist_zero_right]; linarith) ((A.map 1).injective e ▸ hx)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ θ₀ R : ℝ}
  {G : Fin t → ℝ × ℝ → S} {A : ℝ × ℝ → S}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- Coordinates on a cross are coordinates on thinner ones. -/
theorem IsTriangleCoordinates.mono (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    {R' : ℝ} (hR' : 0 < R') (hle : R' ≤ R) :
    IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R' G A := by
  have hsub : cross R' ⊆ cross R := fun x hx => mem_cross.2 ((mem_cross.1 hx).imp
    (fun ⟨m, hm⟩ => ⟨m, hm.trans_le hle⟩) fun ⟨m, hm⟩ => ⟨m, hm.trans_le hle⟩)
  exact
    { H with
      pos := hR'
      lt_half := hle.trans_lt H.lt_half
      isLocalDiffeomorphAt := fun x hx => H.isLocalDiffeomorphAt x (hsub hx)
      injective := fun x hx y hy => H.injective x (hsub hx) y (hsub hy)
      torus_pos := fun x hx => H.torus_pos x (hsub hx)
      level_torus := fun x hx => H.level_torus x (hsub hx)
      notMem_feet := fun x hx => H.notMem_feet x (hsub hx) }

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] in
/-- The coordinates about the half of the meridian are a disc. -/
theorem IsTriangleCoordinates.isDisc (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A) :
    BP.IsDisc (fun z : ℂ => A (halfMeridianMap R z)) (ball 0 (3 / 2)) := by
  have hR := H.pos
  have hR' := H.lt_half
  set a : ℝ := 5 / 16 - R / 16 with had
  have ha : 0 < a := by linarith
  set L : ℂ →L[ℝ] ℝ × ℝ := (a • Complex.reCLM).prod ((R / 2) • Complex.imCLM)
  have hval : halfMeridianMap R = fun z => ((1 / 4 : ℝ), (0 : ℝ)) + L z :=
    funext fun z => Prod.ext (by simp [halfMeridianMap, L, had]) (by simp [halfMeridianMap, L])
  have hder : ∀ z, HasFDerivAt (halfMeridianMap R) L z := fun z => by
    rw [hval]
    exact L.hasFDerivAt.const_add _
  have hE : ContDiff ℝ ∞ (halfMeridianMap R) := by
    rw [hval]
    exact contDiff_const.add L.contDiff
  have him : ∀ z : ℂ, z ∈ ball (0 : ℂ) (3 / 2) → |z.re| < 3 / 2 ∧ |z.im| < 3 / 2 := fun z hz =>
    ⟨z.abs_re_le_norm.trans_lt (mem_ball_zero_iff.1 hz),
      z.abs_im_le_norm.trans_lt (mem_ball_zero_iff.1 hz)⟩
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) (3 / 2) → halfMeridianMap R z ∈ cross R := fun z hz =>
    mem_cross.2 (Or.inr ⟨0, by
      rw [Int.cast_zero, sub_zero]
      show |R / 2 * z.im| < R
      rw [abs_mul, abs_of_pos (half_pos hR)]
      nlinarith [(him z hz).2]⟩)
  refine ⟨isOpen_ball, fun z hz => ((H.isLocalDiffeomorphAt _ (hmem z hz)).contMDiffAt.comp z
    hE.contMDiff.contMDiffAt).contMDiffWithinAt, fun z hz w hw e => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨m, hm⟩, n, hn⟩ := H.injective _ (hmem z hz) _ (hmem w hw) e
    simp only [halfMeridianMap, ← had] at hm hn
    obtain ⟨z1, z2⟩ := him z hz
    obtain ⟨w1, w2⟩ := him w hw
    rw [abs_lt] at z1 z2 w1 w2
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by
      have : |(m : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
      exact_mod_cast this)
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by
      have : |(n : ℝ)| < 1 := by rw [abs_lt]; constructor <;> nlinarith
      exact_mod_cast this)
    simp only [Int.cast_zero] at hm hn
    exact Complex.ext (mul_left_cancel₀ ha.ne' (by linarith))
      (mul_left_cancel₀ (half_pos hR).ne' (by linarith))
  · set D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (halfMeridianMap R z)
    have hd : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => A (halfMeridianMap R z)) z : ℂ →L[ℝ] ℂ) =
        D.comp L := by
      refine (mfderiv_comp z (g := A) (f := halfMeridianMap R)
        ((H.isLocalDiffeomorphAt _ (hmem z hz)).mdifferentiableAt (by simp))
        (hE.contMDiff.mdifferentiable (by simp) z)).trans ?_
      rw [mfderiv_eq_fderiv, (hder z).fderiv]
      rfl
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => A (halfMeridianMap R z)) z : ℂ →L[ℝ] ℂ).det
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det hd).symm
    have e := BP.signedArea_map_eq (D.comp L) 1 Complex.I
    rw [show signedArea 1 Complex.I = 1 by simp [signedArea], mul_one] at e
    refine lt_of_lt_of_eq ?_ e
    have e1 : L 1 = a • ((1 : ℝ), (0 : ℝ)) := by simp [L]
    have e2 : L Complex.I = (R / 2) • ((0 : ℝ), (1 : ℝ)) := by simp [L]
    refine (mul_pos (mul_pos ha (half_pos hR)) (H.torus_pos _ (hmem z hz))).trans_eq ?_
    simp only [ContinuousLinearMap.comp_apply, e1, e2, map_smul]
    show a * (R / 2) * signedArea (D (1, 0)) (D (0, 1)) = _
    simp [signedArea, Complex.real_smul]
    ring

/-- **Lower circles off the disc about half of the meridian**, with fingers from the point of its
rim in the quadrant inside any neighbourhood of that quadrant. -/
theorem IsTriangleCoordinates.exists_lowerCircles_quadrant
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A) (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {U : Set S} (hU : IsOpen U)
    (hUq : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < R → -R < x.2 → x.2 < 0 → A x ∈ U)
    {κ : Type*} [Finite κ] {b : κ → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {P : Set S} (hP : P.Finite) :
    ∃ α : Fin (t + 1) → Circle → S,
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k)) ∧
      (Pairwise fun k k' => Disjoint (range (α k)) (range (α k'))) ∧
      IsConnected (⋃ k, range (α k))ᶜ ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k))) ∧
      (∀ x ∈ halfMeridianDisc R, ∀ k, A x ∉ range (α k)) ∧
      (∀ k, Disjoint (range (α k)) P) ∧
      (∀ k j u v, α k u = b j v → (conj (velocity (α k) u) * velocity (b j) v).im ≠ 0) ∧
      ∃ T' : Set S, T'.Finite ∧ T' ⊆ U ∧ HasFingers α (A (quadrantPoint R)) U T' := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hι : Topology.IsEmbedding (level C ∘ Φ) :=
    (((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))).isEmbedding
  set ψ : ℂ → S := fun z => A (halfMeridianMap R z) with hψd
  have hψ : BP.IsDisc ψ (ball 0 (3 / 2)) := H.isDisc
  obtain ⟨c₀, hc₀, hd₀, hcon₀, hD₀, hb₀, -⟩ :=
    h.exists_lowerCircles_fingers hφ hH Φ isOpen_univ (mem_univ (ψ 0))
      (b := fun e : Empty => e.elim) (fun e => e.elim) (P := ∅) finite_empty
  -- off the disc
  obtain ⟨I, hI⟩ := exists_ambientIsotopy_clear hψ (s := 6 / 5) (r := 7 / 5) (by norm_num)
    (by norm_num) (ball_subset_ball (by norm_num))
    (isClosed_iUnion_of_finite fun k => (isCompact_range (hc₀ k).isEmbedding.continuous).isClosed)
    (K := circleSet c₀) (fun hm => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact hb₀ k hk)
  set e₁ : unitInterval → S ≃ₜ S := fun τ => (I.map (τ : ℝ)).toHomeomorph with he₁
  set c₁ : Fin (t + 1) → Circle → S := fun k => I.map 1 ∘ c₀ k with hc₁d
  have hr₁ : ∀ k, range (c₁ k) = e₁ 1 '' range (c₀ k) := fun k => range_comp (I.map 1) (c₀ k)
  have hc₁ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₁ k) := fun k =>
    Canon.isSmoothEmbedding_diffeomorph_comp (hc₀ k) (I.map 1)
  have hd₁ : Pairwise fun k k' => Disjoint (range (c₁ k)) (range (c₁ k')) := fun k k' hne => by
    simp only [hr₁]
    exact (disjoint_image_iff (e₁ 1).injective).2 (hd₀ hne)
  have hcon₁ : IsConnected (⋃ k, range (c₁ k))ᶜ := by
    rw [show (⋃ k, range (c₁ k))ᶜ = e₁ 1 '' (⋃ k, range (c₀ k))ᶜ by
      rw [image_compl_eq (Homeomorph.bijective _), image_iUnion]
      simp only [hr₁]]
    exact hcon₀.image _ (Homeomorph.continuous _).continuousOn
  have hD₁ : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (c₁ k)) := fun k => by
    rw [hr₁]
    exact boundsSingularDisc_isotopy hι (fun x => (h.mem_exterior_iff _ 0).2 le_rfl)
      (I.contMDiff_map.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun x => I.map_zero x) (hc₀ k).isEmbedding (hD₀ k)
  have hclear : ∀ z : ℂ, ‖z‖ ≤ 6 / 5 → ψ z ∈ (circleSet c₁)ᶜ := fun z hz hm => by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    exact hI z (mem_closedBall_zero_iff.2 hz) ⟨c₀ k u, mem_iUnion.2 ⟨k, u, rfl⟩, hu⟩
  -- fingers from the rim
  set Z : Set S := ψ '' closedBall (0 : ℂ) 1
  have hcl : closedBall (0 : ℂ) 1 ⊆ ball 0 (3 / 2) := closedBall_subset_ball (by norm_num)
  have hZ : IsClosed Z := ((isCompact_closedBall 0 1).image_of_continuousOn
    (hψ.contMDiffOn.continuousOn.mono hcl)).isClosed
  set z₁ : ℂ := ⟨-(4 / 5), -(3 / 5)⟩ with hz₁
  have hψz₁ : ψ z₁ = A (quadrantPoint R) := congrArg A (halfMeridianMap_rim R)
  have hbZ : A (quadrantPoint R) ∈ Z := ⟨z₁, mem_closedBall_zero_iff.2 norm_rim.le, hψz₁⟩
  have hbc : A (quadrantPoint R) ∈ closure Zᶜ := by
    have hlim : Tendsto (fun τ : ℝ => ψ ((1 + τ) • z₁)) (𝓝[>] 0) (𝓝 (A (quadrantPoint R))) := by
      have h1 : Tendsto (fun τ : ℝ => (1 + τ) • z₁) (𝓝[>] 0) (𝓝 z₁) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        exact (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
      rw [← hψz₁]
      exact (hψ.contMDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (by rw [norm_rim]; norm_num)))).tendsto.comp h1
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with τ hτ
    rintro ⟨z, hz, e⟩
    have hn : ‖(1 + τ) • z₁‖ = 1 + τ := by
      rw [norm_smul, norm_rim, Real.norm_eq_abs, abs_of_pos (by linarith [hτ.1]), mul_one]
    have := hψ.injOn (hcl hz) (mem_ball_zero_iff.2 (by rw [hn]; linarith [hτ.2])) e
    rw [this, mem_closedBall_zero_iff, hn] at hz
    linarith [hτ.1]
  have hR := H.pos
  obtain ⟨α, hα, hαd, hαc, hαD, hαZ, hαP, hαt, hfing⟩ :=
    h.exists_fingers_of_lowerCircles Φ hc₁ hd₁ hcon₁ hD₁ hZ hbZ hbc
      (by
        rw [Set.disjoint_left]
        rintro _ ⟨z, hz, rfl⟩
        exact hclear z ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)))
      (hψ.isPreconnected_diff_image_closedBall zero_le_one (by norm_num : (1 : ℝ) < 6 / 5)
        (ball_subset_ball (by norm_num)) hcon₁.isPreconnected (by
          rintro _ ⟨z, hz, rfl⟩
          exact hclear z (mem_ball_zero_iff.1 hz).le))
      hU (hUq (quadrantPoint R) (by simp; linarith) (by simp; linarith) (by simp; linarith)
        (by simp; linarith))
      hb hP
  refine ⟨α, hα, hαd, hαc, hαD, fun x hx k => ?_, hαP, hαt, hfing⟩
  obtain ⟨z, hz, rfl⟩ := hx
  exact fun hk => disjoint_left.1 (hαZ k) hk ⟨z, hz, rfl⟩

omit [T2Space X] [CompactSpace X] in
/-- **One region in the quadrant.**  When the disc about half of the meridian misses the lower
circles, the point of its rim and all points of the band of the meridian in the quadrant next to the
longitude lie in one component of the complement of the circles and a picture off the open quadrant.
-/
theorem exists_band_mem_quadrant (h : SurfaceCollar oY T φ oX C)
    (H : IsTriangleCoordinates T φ (level C ∘ Φ) a₀ θ₀ R G A)
    {α : Fin (t + 1) → Circle → S} {B : Fin (t + 1) → ℝ × ℝ → S} {c : Circle → S} {δ : ℝ}
    {σ : ℝ × ℝ → ℝ} (Rb : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c δ σ)
    (hdisc : ∀ x ∈ halfMeridianDisc R, ∀ k, A x ∉ range (α k)) {E : Set S}
    (hEA : ∀ x : ℝ × ℝ, 0 < x.1 → x.1 < R → -R < x.2 → x.2 < 0 → A x ∉ E)
    (hEB : ∀ s ∈ Ioo θ₀ (θ₀ + 2 * π), ∀ v ∈ Ioo (-1 : ℝ) 0, B (Fin.last t) (s, v) ∉ E) :
    ∃ η > 0, ∀ s ∈ Ioo θ₀ (θ₀ + η), ∀ v ∈ Ioo (-1 : ℝ) 0, B (Fin.last t) (s, v) ∈
      connectedComponentIn (univ \ (circleSet α ∪ E)) (A (quadrantPoint R)) := by
  set μ : Fin (t + 1) := Fin.last t
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  have hπ := Real.pi_pos
  have hR := H.pos
  set r := R / 20 with hrd
  have hr : 0 < r := by linarith
  have hBc := (Rb.isBand μ).contMDiff.continuous
  -- no level next to the longitude
  have hcl : IsClosed (circleSet α) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((Rb.isRadial μ).isSmoothEmbedding (some k)).isEmbedding.continuous).isClosed
  obtain ⟨η₀, hη₀, hlev⟩ : ∃ η > 0, ∀ s : ℝ, dist s θ₀ < η → B μ (s, 0) ∈ (circleSet α)ᶜ :=
    Metric.eventually_nhds_iff.1 <| (hBc.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ))))
      |>.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds fun hm => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hm
        exact Rb.zero_notMem μ k 0 (by simpa [μ] using hk))
  set η := min η₀ (min (π * r) π) with hηd
  have hη : 0 < η := lt_min hη₀ (lt_min (by positivity) hπ)
  have hη1 : η ≤ η₀ := min_le_left _ _
  have hη2 : η ≤ π * r := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ π := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, fun s hs v hv => ?_⟩
  set M := univ \ (circleSet α ∪ E)
  -- the rectangle
  set Rc : Set S := B μ '' Ioo θ₀ (θ₀ + η) ×ˢ Ioo (-1 : ℝ) 0
  have hRc : IsPreconnected Rc :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hBc.continuousOn
  have hRcM : Rc ⊆ M := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro (hm | hm)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      have h0 : B μ (x, 0) ∈ range (α k) :=
        ((Rb.isRadial_lower μ).mem_iff k (x, y) (abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩)).1 hk
      refine hlev x ?_ (mem_iUnion.2 ⟨k, h0⟩)
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
      linarith [hx.2]
    · exact hEB x ⟨hx.1, by linarith [hx.2]⟩ y hy hm
  -- the disc in the quadrant
  set Qd : Set (ℝ × ℝ) := halfMeridianDisc R ∩ Ioo 0 R ×ˢ Ioo (-R) 0
  have hQd : Convex ℝ Qd :=
    (convex_halfMeridianDisc R).inter ((convex_Ioo 0 R).prod (convex_Ioo (-R) 0))
  have hQdR : ∀ x ∈ Qd, x ∈ cross R := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by
      rw [Int.cast_zero, sub_zero, abs_of_pos hx.2.1.1]
      exact hx.2.1.2⟩)
  set D : Set S := A '' Qd
  have hD : IsPreconnected D := hQd.isPreconnected.image _ fun x hx =>
    (H.isLocalDiffeomorphAt x (hQdR x hx)).contMDiffAt.continuousAt.continuousWithinAt
  have hDM : D ⊆ M := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro (hm | hm)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
      exact hdisc x hx.1 k hk
    · exact hEA x hx.2.1.1 hx.2.1.2 hx.2.2.1 hx.2.2.2 hm
  -- they meet
  set s₁ := θ₀ + η / 2 with hs₁
  have hev : ∀ᶠ y in 𝓝[<] (0 : ℝ), σ (s₁, y) ∈ Ioo θ₀ (θ₀ + η) ∧
      δ * (-y) / (2 * π) < r / 2 ∧ y ∈ Ioo (-1 : ℝ) 0 := by
    have hc := Rb.contDiff_angle.continuous
    refine Eventually.and ?_ (Eventually.and ?_ (Ioo_mem_nhdsLT (by norm_num)))
    · refine nhdsWithin_le_nhds <| ContinuousAt.preimage_mem_nhds (x := (0 : ℝ))
        (hc.comp (by fun_prop)).continuousAt (isOpen_Ioo.mem_nhds ?_)
      show σ (s₁, 0) ∈ Ioo θ₀ (θ₀ + η)
      rw [Rb.angle_zero]
      exact ⟨by linarith, by linarith⟩
    · refine nhdsWithin_le_nhds <| ContinuousAt.preimage_mem_nhds (x := (0 : ℝ))
        (f := fun y : ℝ => δ * (-y) / (2 * π)) (Continuous.continuousAt (by fun_prop))
        (Iio_mem_nhds ?_)
      simp only [neg_zero, mul_zero, zero_div]
      linarith
  obtain ⟨y, ⟨hσ1, hσ2⟩, hy2, hy⟩ := hev.exists
  set x : ℝ × ℝ := ((σ (s₁, y) - θ₀) / (2 * π), δ * y / (2 * π)) with hxd
  have hx1 : 0 < x.1 := div_pos (by linarith) (by linarith)
  have hx1' : x.1 < r / 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
  have hx2 : x.2 < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Rb.pos hy.2) (by linarith)
  have hx2' : -(r / 2) < x.2 := by
    have : x.2 = -(δ * (-y) / (2 * π)) := by rw [hxd]; ring
    linarith
  have hxQ : x ∈ Qd := ⟨mem_halfMeridianDisc_of_sq_le hR H.lt_half (by nlinarith),
    ⟨hx1, by linarith⟩, by linarith, hx2⟩
  have hmeet : B μ (s₁, y) = A x := hι <| by
    rw [H.level_torus x (hQdR x hxQ), Rb.level_band _ (abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩)]
    simp only [torusPlane, torusCoord, hxd]
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0),
      mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), add_sub_cancel]
  have hbD : A (quadrantPoint R) ∈ D := mem_image_of_mem _ ⟨quadrantPoint_mem R,
    ⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  have hxD : B μ (s₁, y) ∈ D := hmeet ▸ mem_image_of_mem _ hxQ
  have hxR : B μ (s₁, y) ∈ Rc := mem_image_of_mem _ ⟨⟨by linarith, by linarith⟩, hy⟩
  exact (hD.union _ hxD hxR hRc).subset_connectedComponentIn (Or.inl hbD)
    (union_subset hDM hRcM) (Or.inr (mem_image_of_mem _ ⟨hs, hv⟩))

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
