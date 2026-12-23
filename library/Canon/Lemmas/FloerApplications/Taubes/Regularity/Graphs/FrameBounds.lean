/-
Frames along a holomorphic curve in a Euclidean space, with uniform bounds.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameLengths
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.TameSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalField
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Frames with uniform bounds

A section along a holomorphic curve that is nowhere tangent to it is bounded and uniformly
transverse, with bounded derivatives, also near the punctures and the critical points.

## Main definitions

* `FarFloer.Taubes.ambientFrame ι α J v e z`: the multiples of the section in the Euclidean space.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_isTameAt`: the section and its derivative are bounded.
* `FarFloer.Taubes.IsTransverseFrame.exists_norm_le`: the section is uniformly transverse.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {E : TangentBundle (𝓡 3) M → M}
  {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ}

/-- A compact set of injective linear maps is bounded below. -/
theorem exists_forall_le_norm_of_isCompact {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {C : Set (W →L[ℝ] V)}
    (hC : IsCompact C) (h : ∀ L ∈ C, Function.Injective L) :
    ∃ K, 0 ≤ K ∧ ∀ L ∈ C, ∀ b, ‖b‖ ≤ K * ‖L b‖ := by
  refine hC.induction_on (p := fun s => ∃ K, 0 ≤ K ∧ ∀ L ∈ s, ∀ b, ‖b‖ ≤ K * ‖L b‖)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ fun L hL => ?_
  · rintro s t hst ⟨K, hK, h⟩
    exact ⟨K, hK, fun L hL => h L (hst hL)⟩
  · rintro s t ⟨K, hK, h⟩ ⟨K', hK', h'⟩
    refine ⟨max K K', hK.trans (le_max_left _ _), ?_⟩
    rintro L (hL | hL) b
    · exact (h L hL b).trans (by gcongr; exact le_max_left _ _)
    · exact (h' L hL b).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨K, hK⟩ := exists_eventually_le_norm (h L hL)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hK, max K 0, le_max_right _ _, fun L' hL' b =>
      (hL' b).trans (by gcongr; exact le_max_left _ _)⟩

/-- The derivative of a map to a Euclidean space in a chart. -/
theorem fderiv_comp_tangentCoordChange (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    (fderiv ℝ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) (extChartAt (𝓡 3) x₀ x)).comp
      (tangentCoordChange (𝓡 3) x x₀ x) = ambientDeriv ι x := by
  have hx' : x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rwa [extChartAt_source] at hx
  have h1 : ContDiffAt ℝ ∞ (fun y => ι ((extChartAt (𝓡 3) x₀).symm y))
      (extChartAt (𝓡 3) x₀ x) := by
    refine ContMDiffAt.contDiffAt (hι.contMDiffAt.comp _ ?_)
    exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ((extChartAt (𝓡 3) x₀).map_source hx))
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp x
    (mdifferentiableAt_extChartAt hx').hasMFDerivAt
  have h3 : ι =ᶠ[𝓝 x] (fun y => ι ((extChartAt (𝓡 3) x₀).symm y)) ∘ extChartAt (𝓡 3) x₀ := by
    filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
    exact congrArg ι ((extChartAt (𝓡 3) x₀).left_inv hy).symm
  refine Eq.trans ?_ (h2.congr_of_eventuallyEq h3).mfderiv.symm
  rw [mfderiv_extChartAt_eq_tangentCoordChange hx']
  rfl

variable (ι v α J e) in
/-- The multiples of the section `e`, in the Euclidean space. -/
def ambientFrame (z : v.Domain) : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
  (ambientVector ι (v.map z).2).comp (complexLine α J (v.map z).2 (e z))

/-- Bounds over a part of the surface with normal discs in a chart. -/
theorem exists_isTameAt_of_isNormalBox (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hvi : IsOpen v.interior) (hY : ∀ z ∈ v.interior, Y z ≠ 0) {r : ℝ} (hr : 0 < r) {x₀ : M}
    {κ : ℂ → v.Domain} {Ω : Set ℂ} (h : IsNormalBox α J E v e Y r x₀ κ Ω) :
    ∃ K : ℝ, ∀ ζ ∈ Ω,
      (∀ a u, ‖ambientVector ι (v.map (κ ζ)).2 (curveDeriv v (κ ζ) a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map (κ ζ)).2 (curveDeriv v (κ ζ) a) +
          ambientFrame ι α J v e (κ ζ) u‖) ∧
      ∀ u : ℂ, ‖u‖ ≤ 1 → IsTameAt ι v (fun z => ambientFrame ι α J v e z u) K (κ ζ) := by
  obtain ⟨b, hκ, hb⟩ := h.exists_isCoordinate
  have hΩ := hκ.isOpen
  set φ := extChartAt (𝓡 3) x₀
  set f := fun y => ι (φ.symm y)
  have hf : ContDiffOn ℝ ∞ f φ.target :=
    (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  -- the derivative along the curve and the discs
  have h1 : IsBoundedMap Ω (φ.target ×ˢ {L | L.IsInvertible}) fun ζ =>
      normalDerivInChart α J E v e Y x₀ (κ ζ) 0 := by
    have h2 := h.isBoundedMap.comp_affine (hΩ.prod isOpen_ball) hΩ (ContinuousLinearMap.inl ℝ ℂ ℂ) 0
      (fun ζ hζ => by simpa using ⟨hζ, hr⟩)
    exact h2.congr fun ζ _ => by simp
  set Q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space) → ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) := fun q =>
    ((ContinuousLinearMap.inl ℝ ℝ _).comp (.fst ℝ ℝ Space) +
      (ContinuousLinearMap.inr ℝ ℝ _).comp ((fderiv ℝ f q.1).comp (.snd ℝ ℝ Space))).comp q.2
  have hQ : ContDiffOn ℝ ∞ Q (φ.target ×ˢ {L | L.IsInvertible}) := by
    have h2 : ContDiffOn ℝ ∞ (fun q : Space × (ℂ × ℂ →L[ℝ] ℝ × Space) => fderiv ℝ f q.1)
        (φ.target ×ˢ {L | L.IsInvertible}) :=
      (hf.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (m := ∞) le_rfl).comp contDiffOn_fst
        fun q hq => hq.1
    exact (contDiffOn_const.add (contDiffOn_const.clm_comp
      (h2.clm_comp contDiffOn_const))).clm_comp contDiffOn_snd
  have hQ2 (x : M) (hx : x ∈ φ.source) (L : ℂ × ℂ →L[ℝ] ℝ × Space) :
      Q (φ x, (lineChange x x₀ x).comp L) = (ambientVector ι x).comp L := by
    refine ContinuousLinearMap.ext fun c => ?_
    have h3 := DFunLike.congr_fun (fderiv_comp_tangentCoordChange hι hx) (L c).2
    exact Prod.ext (by simp [Q, lineChange, ambientVector]) ((zero_add _).trans h3)
  have hQ3 : MapsTo Q (φ.target ×ˢ {L | L.IsInvertible}) {L | Function.Injective L} := by
    rintro ⟨y, L⟩ ⟨hy, hL⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ φ.source, φ x = y := ⟨φ.symm y, φ.map_target hy, φ.right_inv hy⟩
    have h3 : L = (lineChange x x₀ x).comp ((lineChange x₀ x x).comp L) := by
      rw [← ContinuousLinearMap.comp_assoc, lineChange_comp hx (mem_extChartAt_source x)]
      rfl
    change Function.Injective (Q (φ x, L))
    rw [h3, hQ2 x hx]
    refine (ambientVector_injective hι2 x).comp ?_
    refine Function.Injective.comp (g := lineChange x₀ x x) ?_ hL.injective
    refine Function.LeftInverse.injective (g := lineChange x x₀ x) fun c => ?_
    exact DFunLike.congr_fun (lineChange_comp hx (mem_extChartAt_source x)) c
  have hG := h1.comp hΩ hQ ((isOpen_extChartAt_target x₀).prod isOpen_isInvertible) hQ3
  set G := fun ζ => Q (normalDerivInChart α J E v e Y x₀ (κ ζ) 0)
  have hGe (ζ : ℂ) (hζ : ζ ∈ Ω) (c d : ℂ) : G ζ (c, d) =
      ambientVector ι (v.map (κ ζ)).2 (curveDeriv v (κ ζ) (Y (κ ζ) * c)) +
        ambientFrame ι α J v e (κ ζ) d := by
    have h3 : (constantMove α J E v e 0).map = v.map := map_constantMove_zero hE
    have h4 : (v.map (κ ζ)).2 ∈ φ.source := by
      have h5 := h.mem_source hζ (w := 0) (by simpa using hr)
      rwa [h3] at h5
    have h5 : G ζ = (ambientVector ι (v.map (κ ζ)).2).comp (normalDeriv α J E v e Y (κ ζ) 0) := by
      rw [← hQ2 _ h4]
      simp only [G, normalDerivInChart, h3]
      rfl
    rw [h5, ContinuousLinearMap.comp_apply, normalDeriv_zero hE, map_add]
    rfl
  -- constants
  obtain ⟨C, hCO, hC, hGC⟩ := hG.exists_isCompact
  obtain ⟨K₀, hK₀, hK₀'⟩ := exists_forall_le_norm_of_isCompact hC fun L hL => hCO hL
  obtain ⟨K₁, hK₁⟩ := hG.exists_norm_le hΩ 1
  obtain ⟨K₂, hK₂⟩ := (hb.comp hΩ (contDiffOn_inv ℝ) isOpen_compl_singleton
    (mapsTo_univ _ _)).exists_norm_le hΩ 0
  refine ⟨|K₁| * K₀ + K₀ + |K₁| + |K₁| * (|K₂| * K₀), fun ζ hζ => ?_⟩
  have hy := hY _ (hκ.mem_interior hζ)
  have hG0 : ‖G ζ‖ ≤ |K₁| := by
    simpa using (hK₁ ζ hζ 0 zero_le_one).trans (le_abs_self _)
  have hG1 : ‖fderiv ℝ G ζ‖ ≤ |K₁| := by
    rw [← norm_iteratedFDeriv_one]
    exact (hK₁ ζ hζ 1 le_rfl).trans (le_abs_self _)
  have hb0 : ‖(b ζ)⁻¹‖ ≤ |K₂| := by
    simpa using (hK₂ ζ hζ 0 le_rfl).trans (le_abs_self _)
  have hGa (a u : ℂ) : ambientVector ι (v.map (κ ζ)).2 (curveDeriv v (κ ζ) a) +
      ambientFrame ι α J v e (κ ζ) u = G ζ (a / Y (κ ζ), u) := by
    rw [hGe ζ hζ, mul_div_cancel₀ _ hy]
  have hGa0 (a : ℂ) : ambientVector ι (v.map (κ ζ)).2 (curveDeriv v (κ ζ) a) =
      G ζ (a / Y (κ ζ), 0) := by
    rw [← hGa, map_zero, add_zero]
  have hGle (c : ℂ × ℂ) : ‖G ζ c‖ ≤ |K₁| * ‖c‖ := ContinuousLinearMap.le_of_opNorm_le _ hG0 c
  have hn (c : ℂ) : ‖((c, 0) : ℂ × ℂ)‖ = ‖c‖ := by simp [Prod.norm_mk]
  have hn' (c : ℂ) : ‖((0, c) : ℂ × ℂ)‖ = ‖c‖ := by simp [Prod.norm_mk]
  refine ⟨fun a u => ?_, fun u hu => ?_⟩
  · rw [hGa, hGa0]
    have h3 := hK₀' _ (hGC hζ) (a / Y (κ ζ), u)
    have h4 : ‖G ζ (a / Y (κ ζ), 0)‖ ≤ |K₁| * (K₀ * ‖G ζ (a / Y (κ ζ), u)‖) :=
      (hGle _).trans (mul_le_mul_of_nonneg_left ((hn _).trans_le ((norm_fst_le _).trans h3))
        (abs_nonneg _))
    have h5 := (norm_snd_le ((a / Y (κ ζ), u) : ℂ × ℂ)).trans h3
    have h6 : 0 ≤ (|K₁| + |K₁| * (|K₂| * K₀)) * ‖G ζ (a / Y (κ ζ), u)‖ := by positivity
    linarith
  · obtain ⟨Φ, hΦ0, hΦ, hΦ'⟩ := hκ.exists_inverse hζ
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (κ ζ) L :=
      ⟨_, (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt⟩
    have hLa (a : ℂ) : L a * (conj (b ζ) * Y (κ ζ)) = a := by
      have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ :=
        (hκ.contMDiffOn.contMDiffAt (hΩ.mem_nhds hζ)).mdifferentiableAt (by simp)
      obtain ⟨D, hD, hD'⟩ : ∃ D : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ (Φ (κ ζ)) D ∧
          ∀ w, D w = w * (conj (b ζ) * Y (κ ζ)) :=
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ, by rw [hΦ0]; exact h3.hasMFDerivAt, hκ.mfderiv_apply hζ⟩
      have h4 := (hD.comp (κ ζ) hL).congr_of_eventuallyEq (f₁ := id)
        (by filter_upwards [hΦ'] with z hz; exact hz.symm)
      have h5 := hasMFDerivAt_unique h4 (hasMFDerivAt_id (κ ζ))
      exact (hD' _).symm.trans (DFunLike.congr_fun h5 a)
    have hG2 : HasFDerivAt G (fderiv ℝ G ζ) (Φ (κ ζ)) := by
      rw [hΦ0]
      exact ((hG.contDiffOn.contDiffAt (hΩ.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt
    have hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N))
        (fun z => ambientFrame ι α J v e z u) (κ ζ)
        ((ContinuousLinearMap.apply ℝ _ ((0, u) : ℂ × ℂ)).comp ((fderiv ℝ G ζ).comp L)) := by
      refine (((ContinuousLinearMap.apply ℝ _ ((0, u) : ℂ × ℂ)).hasFDerivAt.comp _
        hG2).hasMFDerivAt.comp (κ ζ) hL).congr_of_eventuallyEq ?_
      filter_upwards [hΦ', hΦ.continuousAt.preimage_mem_nhds (hΦ0 ▸ hΩ.mem_nhds hζ)] with z hz hz'
      have h3 := hGe (Φ z) hz' 0 u
      rw [hz, mul_zero, map_zero, map_zero, zero_add] at h3
      exact h3.symm
    have hF := hasMFDerivAt_ambientCurve hι ((hv.contMDiffAt
      (hvi.mem_nhds (hκ.mem_interior hζ))).mdifferentiableAt (by simp))
    refine ⟨hD.mdifferentiableAt, ?_, fun a => ?_⟩
    · have h3 := hGe ζ hζ 0 u
      rw [mul_zero, map_zero, map_zero, zero_add] at h3
      have h4 := hGle (0, u)
      rw [h3, hn'] at h4
      have h5 : |K₁| * ‖u‖ ≤ |K₁| := mul_le_of_le_one_right (abs_nonneg _) hu
      have h6 : 0 ≤ |K₁| * K₀ + K₀ + |K₁| * (|K₂| * K₀) := by positivity
      linarith
    · rw [hD.mfderiv, hF.mfderiv]
      change ‖fderiv ℝ G ζ (L a) (0, u)‖ ≤ _ * ‖ambientVector ι (v.map (κ ζ)).2
        (curveDeriv v (κ ζ) a)‖
      rw [hGa0]
      have h3 : ‖L a‖ ≤ |K₂| * (K₀ * ‖G ζ (a / Y (κ ζ), 0)‖) := by
        have h4 : L a = conj (b ζ)⁻¹ * (a / Y (κ ζ)) := by
          have h5 : conj (b ζ) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hζ)
          nth_rewrite 2 [← hLa a]
          rw [map_inv₀]
          field_simp
        rw [h4, norm_mul, norm_conj]
        have h5 := hK₀' _ (hGC hζ) (a / Y (κ ζ), 0)
        rw [hn] at h5
        gcongr
      have h4 : ‖fderiv ℝ G ζ (L a) (0, u)‖ ≤ |K₁| * ‖L a‖ * ‖u‖ := by
        have h5 := (fderiv ℝ G ζ (L a)).le_opNorm (0, u)
        rw [hn'] at h5
        exact h5.trans (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ hG1 _)
      have h5 : |K₁| * ‖L a‖ * ‖u‖ ≤ |K₁| * (|K₂| * (K₀ * ‖G ζ (a / Y (κ ζ), 0)‖)) :=
        (mul_le_of_le_one_right (by positivity) hu).trans (by gcongr)
      have h6 : 0 ≤ (|K₁| * K₀ + K₀ + |K₁|) * ‖G ζ (a / Y (κ ζ), 0)‖ := by positivity
      linarith

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Bounds over windows of an end give bounds near the puncture. -/
theorem exists_eventually_nhdsNE_of_endMap [T1Space v.Domain] {p : v.Domain} {s : ℤˣ}
    {P : ℝ → v.Domain → Prop} (hP : ∀ K K' z, K ≤ K' → P K z → P K' z)
    (h : ∀ t : ℝ, ∃ K S ρ : ℝ, 0 < ρ ∧ ∀ ζ : ℂ, S < s * ζ.re → |ζ.im - t| < ρ →
      P K (endMap v p s ζ)) : ∃ K, ∀ᶠ z in 𝓝[≠] p, P K z := by
  obtain ⟨K, S, hK⟩ : ∃ K S : ℝ, ∀ x > S, ∀ t ∈ Icc (0 : ℝ) 1, P K (halfCylinder v p s x t) := by
    refine isCompact_Icc.induction_on
      (p := fun A => ∃ K S : ℝ, ∀ x > S, ∀ t ∈ A, P K (halfCylinder v p s x t))
      ⟨0, 0, by simp⟩ ?_ ?_ fun t _ => ?_
    · rintro A A' hA ⟨K, S, h⟩
      exact ⟨K, S, fun x hx t ht => h x hx t (hA ht)⟩
    · rintro A A' ⟨K, S, h⟩ ⟨K', S', h'⟩
      refine ⟨max K K', max S S', ?_⟩
      rintro x hx t (ht | ht)
      · exact hP _ _ _ (le_max_left _ _) (h x ((le_max_left _ _).trans_lt hx) t ht)
      · exact hP _ _ _ (le_max_right _ _) (h' x ((le_max_right _ _).trans_lt hx) t ht)
    · obtain ⟨K, S, ρ, hρ, h⟩ := h ((s : ℤ) * t)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hρ), K, S, fun x hx t' ht' => ?_⟩
      rw [mem_ball, Real.dist_eq] at ht'
      refine h ((s : ℤ) * (x + t' * I)) ?_ ?_
      · rcases Int.units_eq_one_or s with h | h <;> simpa [h] using hx
      · rcases Int.units_eq_one_or s with h | h
        · simpa [h] using ht'
        · rw [abs_sub_comm] at ht'
          simpa [h, sub_eq_add_neg, add_comm] using ht'
  refine ⟨K, (eventually_nhdsNE_iff s).2 ⟨S, fun x hx t => ?_⟩⟩
  obtain ⟨t', ht', h⟩ := Function.Periodic.exists_mem_Ico₀
    (halfCylinder_add_one (v := v) (p := p) (s := s) x) one_pos t
  exact h ▸ hK x hx t' (Ico_subset_Icc_self ht')

section Global

variable {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

theorem ambientFrame_one (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (z : v.Domain) : ambientFrame ι α J v e z 1 = ambientVector ι (v.map z).2 (e z) := by
  simp [ambientFrame, complexLine_apply]

theorem ambientFrame_I (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (z : v.Domain) : ambientFrame ι α J v e z I =
      ambientVector ι (v.map z).2 (complexStructure α J (v.map z).2 (e z)) := by
  simp [ambientFrame, complexLine_apply]

theorem ambientFrame_eq (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (u : ℂ) :
    (fun z => ambientFrame ι α J v e z u) = (u.re • fun z => ambientFrame ι α J v e z 1) +
      u.im • fun z => ambientFrame ι α J v e z I := by
  funext z
  have h1 : u = u.re • 1 + u.im • I := by simp [re_add_im]
  conv_lhs => rw [h1, map_add, map_smul, map_smul]
  rfl

/-- **The frame near the punctures.** -/
theorem IsTransverseFrame.exists_isTameAt_end [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hv : IsTransverseFrame α J.1 v σ l e X T A) {p : v.Domain} (hp : p ∈ v.punctures) :
    ∃ K : ℝ, ∀ᶠ z in 𝓝[≠] p,
      (∀ a u, ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) + ambientFrame ι α J.1 v e z u‖) ∧
      ∀ u : ℂ, ‖u‖ ≤ 1 → IsTameAt ι v (fun z => ambientFrame ι α J.1 v e z u) K z := by
  have hT2 : T2Space v.Domain := hv.isCurve.2.1
  have hvs := hv.isCurve.2.2.2.2.1
  obtain ⟨ψ, k, hψ, he⟩ := hv.exists_turns
  refine exists_eventually_nhdsNE_of_endMap (s := σ p) (fun K K' z hK h => ⟨fun a u =>
    (h.1 a u).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _)), fun u hu =>
      (h.2 u hu).mono hK⟩) fun t => ?_
  obtain ⟨x₀, S, ρ, b, hρ, hκ, hb, hx, hV, hA⟩ := exists_isBoundedMap_end hα hn J.2 hv.isCurve
    hv.isSurfaceField hψ hp (he p hp) t
  obtain ⟨r, hr, h⟩ := exists_isNormalBox_of_isBoundedMap hE hκ hb hx (hκ.contDiffOn_comp
    (contMDiff_fst.comp_contMDiffOn hvs)) hV hA
  obtain ⟨K, hK⟩ := exists_isTameAt_of_isNormalBox hE hι hι2 hvs isOpen_punctured
    hv.isSurfaceField.ne_zero hr h
  exact ⟨K, S, ρ, hρ, fun ζ h1 h2 => hK ζ ⟨h1, h2⟩⟩

/-- **The frame is bounded**, with its derivative. -/
theorem IsTransverseFrame.exists_isTameAt [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hv : IsTransverseFrame α J.1 v σ l e X T A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ v.interior, ∀ u : ℂ,
      IsTameAt ι v (fun z => ambientFrame ι α J.1 v e z u) (K * ‖u‖) z := by
  have hT2 : T2Space v.Domain := hv.isCurve.2.1
  have h0 (p : v.Domain) (hp : p ∈ v.interior \ immersedPart v) : ∃ (c : ℝ)
      (V : (x : M) → TangentSpace (𝓡 3) x),
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ᶠ z in 𝓝 p, e z = (c, V (v.map z).2) := (hv.isPullbackAt p hp).1
  obtain ⟨K₁, h1⟩ := exists_isTameAt_section hι hι1 hι2 hα hv.isCurve hv.isSmoothAlong
    (fun p hp => let ⟨c, V, hV, h⟩ := h0 p hp; ⟨fun _ => c, V, contMDiff_const, hV, h⟩)
    fun p hp => by
      obtain ⟨K, hK⟩ := hv.exists_isTameAt_end hα hn hE hι hι2 hp
      refine ⟨K, hK.mono fun z hz => ?_⟩
      exact (hz.2 1 (by simp)).congr (.of_forall fun y => (ambientFrame_one J.1 y).symm)
  obtain ⟨K₂, h2⟩ := exists_isTameAt_section hι hι1 hι2 hα hv.isCurve
    (hv.isSmoothAlong.complexStructure hα J.2 isOpen_punctured)
    (fun p hp => by
      obtain ⟨c, V, hV, h⟩ := h0 p hp
      obtain ⟨h3, h4⟩ := contMDiff_complexStructure (J := J) (g := fun _ => c) contMDiff_const hV hα
      exact ⟨_, _, h3, h4, h.mono fun z hz => congrArg _ hz⟩)
    fun p hp => by
      obtain ⟨K, hK⟩ := hv.exists_isTameAt_end hα hn hE hι hι2 hp
      refine ⟨K, hK.mono fun z hz => ?_⟩
      exact (hz.2 I (by simp)).congr (.of_forall fun y => (ambientFrame_I J.1 y).symm)
  refine ⟨|K₁| + |K₂|, by positivity, fun z hz u => ?_⟩
  have h3 := (h1 z hz).congr (.of_forall fun y => ambientFrame_one (α := α) J.1 y)
  have h4 := (h2 z hz).congr (.of_forall fun y => ambientFrame_I (α := α) J.1 y)
  refine (((h3.const_smul u.re).add (h4.const_smul u.im)).congr
    (.of_eq (ambientFrame_eq J.1 u))).mono ?_
  have h5 := mul_le_mul (abs_re_le_norm u) (le_abs_self K₁) (h3.norm_le.trans' (norm_nonneg _))
    (norm_nonneg _)
  have h6 := mul_le_mul (abs_im_le_norm u) (le_abs_self K₂) (h4.norm_le.trans' (norm_nonneg _))
    (norm_nonneg _)
  linarith

/-- **The section is uniformly transverse to the curve.** -/
theorem IsTransverseFrame.exists_norm_le [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hv : IsTransverseFrame α J.1 v σ l e X T A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ immersedPart v, ∀ a u,
      ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) + ambientFrame ι α J.1 v e z u‖ := by
  obtain ⟨hcpt, hT2, -, -, hvs, hvJ, -, -⟩ := hv.isCurve
  obtain ⟨K₁, hK₁, h1⟩ := hv.exists_isTameAt hα hn hE hι hι1 hι2
  obtain ⟨C, hC, h2⟩ := exists_metricLength_le hα J.2 hι hι1 hι2
  have h3 (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ immersedPart v,
      c ≤ metricLength α J.1 (v.map z).2 (normalPart α J.1 v z (e z)) → ∀ a u,
      ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) +
          ambientFrame ι α J.1 v e z u‖ := by
    refine ⟨1 + (K₁ + 1) * (C / c), by positivity, fun z hz h4 a u => ?_⟩
    have hz1 : curveDeriv v z 1 ≠ 0 := fun h => one_ne_zero (hz.2 (h.trans (map_zero _).symm))
    have hzJ := hvJ z hz.1
    set w := curveDeriv v z a + complexLine α J.1 (v.map z).2 (e z) u
    have hw : normalPart α J.1 v z w =
        complexLine α J.1 (v.map z).2 (normalPart α J.1 v z (e z)) u := by
      rw [map_add, normalPart_curveDeriv hα J.2 hzJ hz1, normalPart_complexLine hα J.2 hzJ,
        zero_add]
    obtain ⟨b, -, h5⟩ := exists_metricLength_sq_eq_add hα J.2 hzJ hz1 w
    have h6 : ‖u‖ * c ≤ C * ‖ambientVector ι (v.map z).2 w‖ := by
      refine le_trans ?_ (h2 _ w).1
      refine (mul_le_mul_of_nonneg_left h4 (norm_nonneg u)).trans ?_
      rw [← metricLength_complexLine hα J.2, ← hw]
      exact le_of_sq_le_sq (h5 ▸ le_add_of_nonneg_right (sq_nonneg _)) (Real.sqrt_nonneg _)
    have h7 : ambientVector ι (v.map z).2 w = ambientVector ι (v.map z).2 (curveDeriv v z a) +
        ambientFrame ι α J.1 v e z u := map_add _ _ _
    rw [← h7]
    have h8 : ‖u‖ ≤ C / c * ‖ambientVector ι (v.map z).2 w‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact h6
    have h9 : ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ ≤
        ‖ambientVector ι (v.map z).2 w‖ + K₁ * ‖u‖ := by
      rw [eq_sub_of_add_eq h7.symm]
      exact (norm_sub_le _ _).trans (add_le_add_right (h1 z hz.1 u).norm_le _)
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ K₁ + 1)
    linarith
  have h4 (p : v.Domain) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ z in 𝓝 p, z ∈ immersedPart v → ∀ a u,
      ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) +
          ambientFrame ι α J.1 v e z u‖ := by
    by_cases hp : p ∈ v.interior
    · obtain ⟨c, hc, h⟩ : ∃ c > 0, ∀ᶠ z in 𝓝 p, z ∈ immersedPart v →
          c ≤ metricLength α J.1 (v.map z).2 (normalPart α J.1 v z (e z)) := by
        by_cases hpi : p ∈ immersedPart v
        · obtain ⟨Q, hQ, hQ'⟩ := exists_isLineField hα hv.isCurve
          have h5 : 0 < metricLength α J.1 (v.map p).2 (Q p (e p)) := by
            rw [hQ' p hpi]
            exact Real.sqrt_pos.2 (metricForm_self_pos hα J.2 _ (hv.normalPart_ne_zero p hpi))
          have h6 := (IsSmoothAlong.continuousOn_metricLength hα J.2 (hQ.isSmoothAlong
            isOpen_punctured subset_rfl hv.isSmoothAlong)).continuousAt
              (isOpen_punctured.mem_nhds hp)
          refine ⟨_, half_pos h5, (h6.eventually_const_lt (half_lt_self h5)).mono fun z h hz => ?_⟩
          rw [← hQ' z hz]
          exact h.le
        · obtain ⟨-, c, hc, h⟩ := hv.isPullbackAt p ⟨hp, hpi⟩
          exact ⟨c, hc, (eventually_nhdsWithin_iff.1 h).mono fun z hz hzi =>
            hz fun h => hpi (h ▸ hzi)⟩
      obtain ⟨K, hK, h5⟩ := h3 c hc
      exact ⟨K, hK, h.mono fun z hz hzi => h5 z hzi (hz hzi)⟩
    · obtain ⟨K, hK⟩ := hv.exists_isTameAt_end hα hn hE hι hι2 (not_not.1 hp)
      refine ⟨max K 0, le_max_right _ _, (eventually_nhdsWithin_iff.1 hK).mono
        fun z hz hzi a u => ((hz fun h => hp (h ▸ hzi.1)).1 a u).trans ?_⟩
      gcongr
      exact le_max_left _ _
  obtain ⟨K, hK, h5⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ (univ : Set v.Domain), z ∈ immersedPart v → ∀ a u,
      ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) +
          ambientFrame ι α J.1 v e z u‖ := by
    refine isCompact_univ.induction_on (p := fun s => ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ s,
      z ∈ immersedPart v → ∀ a u, ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ + ‖u‖ ≤
        K * ‖ambientVector ι (v.map z).2 (curveDeriv v z a) +
          ambientFrame ι α J.1 v e z u‖) ⟨0, le_rfl, by simp⟩ ?_ ?_ fun p _ => ?_
    · rintro s t hst ⟨K, hK, h⟩
      exact ⟨K, hK, fun z hz => h z (hst hz)⟩
    · rintro s t ⟨K, hK, h⟩ ⟨K', hK', h'⟩
      refine ⟨max K K', hK.trans (le_max_left _ _), ?_⟩
      rintro z (hz | hz) hzi a u
      · exact (h z hz hzi a u).trans (by gcongr; exact le_max_left _ _)
      · exact (h' z hz hzi a u).trans (by gcongr; exact le_max_right _ _)
    · obtain ⟨K, hK, h⟩ := h4 p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, K, hK, fun z hz => hz⟩
  exact ⟨K, hK, fun z hz => h5 z (mem_univ z) hz⟩

end Global

end FarFloer.Taubes
