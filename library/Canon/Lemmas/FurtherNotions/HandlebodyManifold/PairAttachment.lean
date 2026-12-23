/-
A 2-handle that cancels a 1-handle is attached together with other 2-handles.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Cancel
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellChart
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellTube
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RotatedFeet
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.SameCore
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Stages
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.StandardTube
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ThinTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Transport
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TubeBands

/-!
# Attaching a cancelling pair

Let `B'` arise from `B` by attaching a 1-handle, and let `X` arise from `B` by attaching 2-handles
off this 1-handle.  Then `X` also arises from `B'` by attaching these 2-handles and one more, along
a half tube that runs once through the 1-handle.

## Main results

* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.exists_isTwoHandleAttachment`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {β : Bool → EuclideanHalfSpace 4 → B} {g : B → B'} {n : ℕ}
  {T : Fin n → Circle × EuclideanHalfSpace 3 → B}

/-- The bands of half tubes are compact. -/
theorem IsHalfTubeFamily.isCompact_bands (hT : IsHalfTubeFamily T) :
    IsCompact {x | ∃ i u, ∃ t ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} := by
  have h : {x | ∃ i u, ∃ t ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} =
      ⋃ i, T i ∘ stripPoint '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    ext x
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨u, t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨_, t, ht, rfl⟩
  rw [h]
  exact isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    ((hT.isLocalDiffeomorph i).contMDiff.continuous.comp contMDiff_stripPoint.continuous)

/-- Two disjoint families of half tubes are one family. -/
theorem IsHalfTubeFamily.fin_append {m : ℕ} {S : Fin m → Circle × EuclideanHalfSpace 3 → B}
    (hT : IsHalfTubeFamily T) (hS : IsHalfTubeFamily S) (hd : ∀ i j p q, T i p ≠ S j q) :
    IsHalfTubeFamily (Fin.append T S) where
  isLocalDiffeomorph i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hT.isLocalDiffeomorph i
    · rw [Fin.append_right]
      exact hS.isLocalDiffeomorph i
  injective i j p q := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro e
    · simp only [Fin.append_left] at e
      obtain ⟨rfl, rfl⟩ := hT.injective _ _ _ _ e
      exact ⟨rfl, rfl⟩
    · simp only [Fin.append_left, Fin.append_right] at e
      exact absurd e (hd _ _ _ _)
    · simp only [Fin.append_left, Fin.append_right] at e
      exact absurd e.symm (hd _ _ _ _)
    · simp only [Fin.append_right] at e
      obtain ⟨rfl, rfl⟩ := hS.injective _ _ _ _ e
      exact ⟨rfl, rfl⟩

/-- The standard half tube begins at the unit half-sphere of the first foot. -/
theorem exists_modelFoot_eq_modelTube_zero : ∃ v : EuclideanHalfSpace 4, ‖v.1‖ = 1 ∧
    modelFoot false v = modelTube 0 ⟨0, le_rfl⟩ := by
  refine ⟨⟨!₂[0, 1, 0, 0], le_rfl⟩, ?_, Subtype.ext ?_⟩
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;> norm_num [modelFoot, modelTube, beside] <;> rfl

section Cancel

variable {S S₁ : Circle × EuclideanHalfSpace 3 → B'}

omit [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] in
/-- A half tube with the core of `S` that is standard in the 1-handle passes the unit half-spheres
of the feet only once when `S` does. -/
theorem IsHalfTubeFamily.ne_of_standard (hS₁ : IsHalfTubeFamily fun _ : Fin 1 => S₁)
    (hc : ∀ u, ∃ u', S₁ (u, ⟨0, le_rfl⟩) = S (u', ⟨0, le_rfl⟩))
    (honce : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, ‖v.1‖ = 1 →
      g (β false v) ≠ S (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩)) {δ : ℝ} (hδ : 0 < δ)
    (hstd : ∀ s w v, |s| < δ → ‖w.1‖ < δ → modelFoot false v = modelTube s w →
      g (β false v) = S₁ (Circle.exp (2 * Real.pi * s), w))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {v : EuclideanHalfSpace 4} (hv : ‖v.1‖ = 1) :
    g (β false v) ≠ S₁ (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩) := by
  have key : ∀ u v, ‖v.1‖ = 1 → g (β false v) = S₁ (u, ⟨0, le_rfl⟩) →
      S₁ (u, ⟨0, le_rfl⟩) = S (Circle.exp (2 * Real.pi * 0), ⟨0, le_rfl⟩) := fun u v hv e => by
    obtain ⟨u', hu'⟩ := hc u
    obtain ⟨s', hs', rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u'
    rcases hs'.1.eq_or_lt with h0 | h0
    · rw [hu', ← h0]
    rcases hs'.2.eq_or_lt with rfl | h1
    · rw [hu', mul_one, Circle.exp_two_pi, mul_zero, Circle.exp_zero]
    · exact absurd (e.trans hu') (honce s' ⟨h0, h1⟩ _ hv)
  intro e
  obtain ⟨v₀, hv₀, e₀⟩ := exists_modelFoot_eq_modelTube_zero
  have h1 := key _ v₀ hv₀ (hstd 0 _ v₀ (by rwa [abs_zero]) (by rwa [norm_zero]) e₀)
  have h2 := congrArg Prod.fst (hS₁.injective 0 0 _ _ ((key _ v hv e).trans h1.symm)).2
  exact hs.1.ne' (mul_left_cancel₀ Real.two_pi_pos.ne' (Circle.exp_injOn_Ico (by simp)
    ⟨mul_nonneg Real.two_pi_pos.le hs.1.le, mul_lt_of_lt_one_right Real.two_pi_pos hs.2⟩
    (by simp [Real.pi_pos]) h2))

omit [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B'] in
/-- The direction of the band of a half tube depends only on the half tube near its core. -/
theorem exists_hasDerivAt_congr {S₂ : Circle × EuclideanHalfSpace 3 → B'} {ε : ℝ}
    (hε : 0 < ε) {u : Circle} (e : ∀ w, ‖w.1‖ < ε → S₂ (u, w) = S₁ (u, w))
    (hd : ∃ m > 0, HasDerivAt
      (fun t => (invFun S (S₁ (u, ⟨!₂[0, t, 0], le_rfl⟩))).2.1) !₂[0, m, 0] 0) :
    ∃ m > 0, HasDerivAt
      (fun t => (invFun S (S₂ (u, ⟨!₂[0, t, 0], le_rfl⟩))).2.1) !₂[0, m, 0] 0 := by
  obtain ⟨m, hm, hd⟩ := hd
  refine ⟨m, hm, hd.congr_of_eventuallyEq ?_⟩
  have hw : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε :=
    continuous_abs.continuousAt.eventually_lt_const (by rwa [abs_zero])
  filter_upwards [hw] with t ht
  rw [e]
  simpa [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs] using ht

variable [T2Space B]

/-- A compact part of `B` off the 1-handle and off a half tube has a neighbourhood off them. -/
theorem IsOneHandleAttachment.exists_isCompact_nhds [T2Space B'] (h : IsOneHandleAttachment β g)
    (hS : IsHalfTubeFamily fun _ : Fin 1 => S) {Z : Set B} (hZ : IsCompact Z)
    (hZβ : ∀ b v, ‖v.1‖ ≤ 1 → β b v ∉ Z) (hZS : ∀ x ∈ Z, ∀ u, g x ≠ S (u, ⟨0, le_rfl⟩)) :
    ∃ L : Set B, IsCompact L ∧ Z ⊆ interior L ∧ (∀ b v, ‖v.1‖ ≤ 1 → β b v ∉ L) ∧
      ∀ x ∉ footCores β, ∀ u, g x = S (u, ⟨0, le_rfl⟩) → x ∉ L := by
  have : LocallyCompactSpace B := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  let K : Set B := ⋃ b, β b '' {v | ‖v.1‖ ≤ 1}
  have hK : IsOpen Kᶜ := (isCompact_iUnion fun b => (isCompact_halfBall 1).image_of_continuousOn
    fun v (hv : ‖v.1‖ ≤ 1) => (h.foot_isLocalDiffeomorphAt b v
      (by linarith)).contMDiffAt.continuousAt.continuousWithinAt).isClosed.isOpen_compl
  have hKf : ∀ x ∈ Kᶜ, x ∉ footCores β := by
    rintro x hx ⟨b, v, hv, e⟩
    exact hx (mem_iUnion.2 ⟨b, v, show ‖v.1‖ ≤ 1 by linarith, e⟩)
  have hO := ContinuousOn.isOpen_inter_preimage (f := g) (fun x hx => (h.isLocalDiffeomorphAt x
    (hKf x hx)).contMDiffAt.continuousAt.continuousWithinAt) hK
      hS.isClosed_attachingCircles.isOpen_compl
  obtain ⟨L, hL, hZL, hLO⟩ := exists_compact_between hZ hO fun x hx => by
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨b, v, hv, rfl⟩ := mem_iUnion.1 hz
      exact hZβ b v hv hx
    · rintro ⟨_, u, e⟩
      exact hZS x hx u e.symm
  exact ⟨L, hL, hZL, fun b v hv hx => (hLO hx).1 (mem_iUnion.2 ⟨b, v, hv, rfl⟩),
    fun x _ u e hx => (hLO hx).2 ⟨0, u, e.symm⟩⟩

omit [T2Space B] in
/-- The half tube in a chart of the feet does not meet the part of `B` off the chart and off the
1-handle. -/
theorem IsOneHandleAttachment.apply_modelTube_ne (h : IsOneHandleAttachment β g)
    {D : EuclideanHalfSpace 4 → B} (hD : Injective D)
    (hDβ : ∀ b v, ‖v.1‖ ≤ 1 → D (modelFoot b v) = β b v) {L : Set B} (hDL : ∀ x, D x ∉ L)
    (hLβ : ∀ b v, ‖v.1‖ ≤ 1 → β b v ∉ L) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (w : EuclideanHalfSpace 3) {x : B} (hx : x ∈ L) : g (D (modelTube s w)) ≠ g x := by
  have hm : ∀ b v, ‖v.1‖ < 1 → β b v ≠ D (modelTube s w) := fun b v hv e => by
    rw [← hDβ b v hv.le] at e
    cases b
    · exact absurd hs.1 (not_le.2 (exists_modelFoot_false_iff.1 ⟨v, hv, hD e⟩))
    · exact absurd hs.2 (not_le.2 (exists_modelFoot_true_iff.1 ⟨v, hv, hD e⟩))
  intro e
  obtain rfl | ⟨b, v, hv, e', rfl⟩ := (h.eq_iff _ (by
    rintro ⟨b, v, hv, e'⟩
    exact hm b v (by linarith) e') _ (by
    rintro ⟨b, v, hv, rfl⟩
    exact hLβ b v (by linarith) hx)).1 e
  · exact hDL _ hx
  · have h1 : 1 < ‖(halfInvert v).1‖ := not_le.1 fun h => hLβ _ _ h hx
    rw [norm_halfInvert, one_lt_inv₀ (by linarith [hv.1])] at h1
    exact hm b v h1 e'.symm

end Cancel

/-- **Attaching a cancelling pair.**  Let `B'` arise from `B` by attaching a 1-handle, and let `X`
arise from `B` by attaching 2-handles along half tubes `T` whose bands do not meet the 1-handle.
Then `X` also arises from `B'` by attaching 2-handles along half tubes with the same bands and along
one more, whose band is that of a half tube `S` that runs once through the 1-handle. -/
theorem IsOneHandleAttachment.exists_isTwoHandleAttachment {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) 1 X] [T2Space B]
    [IsManifold (𝓡∂ 4) ∞ B] [T2Space B'] [IsManifold (𝓡∂ 4) ∞ B'] (h : IsOneHandleAttachment β g)
    {S : Circle × EuclideanHalfSpace 3 → B'} (hS : IsHalfTubeFamily fun _ : Fin 1 => S)
    {γ : ℝ → Space} (hγ : ∀ t, ‖γ t‖ = 1)
    (hrun : ∀ s t, |s| < 1 / 4 → |t| ≤ 1 → g (β false (behind ((2 : ℝ) ^ (4 * s) • γ t) 0)) =
      S (Circle.exp (2 * Real.pi * s), ⟨!₂[0, t, 0], le_rfl⟩))
    (honce : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, ‖v.1‖ = 1 →
      g (β false v) ≠ S (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩))
    (hT : IsHalfTubeFamily T) {f : B → X} {k : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}
    (hX : IsTwoHandleAttachment T f k)
    (hβ : ∀ b v, ‖v.1‖ ≤ 1 → ∀ i u, ∀ t ∈ Icc (-1 : ℝ) 1, β b v ≠ T i (u, ⟨!₂[0, t, 0], le_rfl⟩))
    (hTS : ∀ i u, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u', ∀ t' ∈ Icc (-1 : ℝ) 1,
      g (T i (u, ⟨!₂[0, t, 0], le_rfl⟩)) ≠ S (u', ⟨!₂[0, t', 0], le_rfl⟩))
    {o : Manifold.Orientation (𝓡∂ 4) B} {o' : Manifold.Orientation (𝓡∂ 4) B'}
    {oX : Manifold.Orientation (𝓡∂ 4) X} (hg : ∀ x ∉ footCores β, o.PreservesAt o' g x)
    (hf : ∀ x ∉ attachingCircles T, o.PreservesAt oX f x) :
    ∃ (T' : Fin (1 + n) → Circle × EuclideanHalfSpace 3 → B') (f' : B' → X)
      (k' : Fin (1 + n) → ℂ × Kirby.UnknotZeroTrace.Disc → X),
      IsHalfTubeFamily T' ∧ IsTwoHandleAttachment T' f' k' ∧
      {x | ∃ i u, ∃ t ∈ Icc (-1 : ℝ) 1, T' i (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} =
        {x | ∃ u, ∃ t ∈ Icc (-1 : ℝ) 1, S (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} ∪
          g '' {x | ∃ i u, ∃ t ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, t, 0], le_rfl⟩) = x} ∧
      ∀ y ∉ attachingCircles T', o'.PreservesAt oX f' y := by
  obtain ⟨A, S₁, hS₁, hc₁, hd₁, δ, hδ, hstd⟩ := h.exists_standardTube hS hγ hrun
  have h' := h.comp_thicken A
  have hA : ∀ v : EuclideanHalfSpace 4, ‖(thicken A v).1‖ = ‖v.1‖ :=
    norm_thicken_linearIsometryEquiv A
  have hZc := hT.isCompact_bands
  set Z := {x | ∃ i u, ∃ t ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, t, 0], le_rfl⟩) = x}
  have h0 : (⟨!₂[0, 0, 0], le_rfl⟩ : EuclideanHalfSpace 3) = ⟨0, le_rfl⟩ := Subtype.ext (by
    ext j
    fin_cases j <;> rfl)
  obtain ⟨L, hL, hZL, hLβ, hLS⟩ := h'.exists_isCompact_nhds hS₁ hZc (fun b v hv => by
    rintro ⟨i, u, t, ht, e⟩
    exact hβ b _ ((hA v).trans_le hv) i u t ht e.symm) (by
    rintro _ ⟨i, u, t, ht, rfl⟩ u' e
    obtain ⟨u'', hu⟩ := hc₁ u'
    refine hTS i u t ht u'' 0 (by simp) ?_
    rw [h0, e, hu])
  obtain ⟨D, hD, hDi, hDL, ⟨ρ, hρ, hDβ⟩, ε, hε, hDS⟩ := h'.exists_chart hS₁ hδ hstd
    (fun s hs v hv => hS₁.ne_of_standard (β := fun b => β b ∘ thicken A) hc₁
      (fun s hs v hv => honce s hs _ ((hA v).trans hv)) hδ hstd hs hv) hL.isClosed hLβ hLS
  obtain ⟨S₂, F, k₂, hS₂, hS₂D, hF, hFg, hFo⟩ := h'.exists_cancel hD hDi ⟨ρ, hρ, hDβ⟩
  obtain ⟨T₁, hT₁, hT₁e, hT₁b, hT₁L⟩ := hT.exists_thin isOpen_interior
    fun i u t ht => hZL ⟨i, u, t, ht, rfl⟩
  obtain ⟨k₁, hk₁⟩ := hX.exists_handles hT₁ hT₁e
  have hT₁L' : ∀ i p, T₁ i p ∈ L := fun i p => interior_subset (hT₁L i p)
  have hLF : ∀ x ∈ L, F (g x) = x := fun x hx => hFg x (by
    rintro ⟨m, rfl⟩
    exact hDL m hx)
  have hLfoot : ∀ x ∈ L, x ∉ footCores fun b => β b ∘ thicken A := by
    rintro x hx ⟨b, v, hv, rfl⟩
    exact hLβ b v (by linarith) hx
  -- the half tube of the cancelling handle does not meet the others
  have hLS₂ : ∀ x ∈ L, ∀ q, S₂ q ≠ g x := by
    rintro x hx ⟨u, w⟩
    obtain ⟨s, hs, rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u
    rw [hS₂D s hs]
    exact h'.apply_modelTube_ne hDi (fun b v hv => hDβ b v (by linarith)) hDL hLβ hs w hx
  have hTS₂ : IsHalfTubeFamily (Fin.append (fun _ : Fin 1 => S₂) fun i => g ∘ T₁ i) :=
    hS₂.fin_append ⟨fun i p => (hT₁.isLocalDiffeomorph i p).comp _ _
      (h'.isLocalDiffeomorphAt _ (hLfoot _ (hT₁L' i p))), fun i j p q e =>
        hT₁.injective i j p q ((hLF _ (hT₁L' i p)).symm.trans
          ((congrArg F e).trans (hLF _ (hT₁L' j q))))⟩ fun _ i p q => hLS₂ _ (hT₁L' i q) p
  have hFT : (fun i => F ∘ (g ∘ T₁ i)) = T₁ := funext fun i => funext fun p => hLF _ (hT₁L' i p)
  have hY := hF.append (S := fun i => g ∘ T₁ i) (g := f) (k := k₁) hTS₂ (by rwa [hFT])
  -- near its core it is the half tube that was made standard
  have hS₁₂ : ∀ u w, ‖w.1‖ < ε → S₂ (u, w) = S₁ (u, w) := fun u w hw => by
    obtain ⟨s, hs, rfl⟩ := DiscBoundary.exists_mem_Icc_exp_eq u
    exact (hS₂D s hs w).trans (hDS s hs w hw)
  have hgZ : IsCompact (g '' Z) := hZc.image_of_continuousOn fun x hx => (h'.isLocalDiffeomorphAt x
    (hLfoot x (interior_subset (hZL hx)))).contMDiffAt.continuousAt.continuousWithinAt
  have hc₂ : ∀ u, ∃ u', S₂ (u, ⟨0, le_rfl⟩) = S (u', ⟨0, le_rfl⟩) := fun u => by
    rw [hS₁₂ u _ (by rwa [norm_zero])]
    exact hc₁ u
  have hd₂ := fun u => exists_hasDerivAt_congr hε (hS₁₂ u) (hd₁ u)
  obtain ⟨Ψ, hΨo, hΨZ, hΨS⟩ := exists_diffeomorph_of_core_eq hS hS₂ hc₂ hd₂
    hgZ.isClosed.isOpen_compl
    (by
      rintro u t ht ⟨_, ⟨i, u', t', ht', rfl⟩, e⟩
      exact hTS i u' t' ht' u t ht e)
    (by
      rintro u t ht ⟨x, hx, e⟩
      exact hLS₂ x (interior_subset (hZL hx)) _ e.symm)
  refine ⟨_, _, _, hTS₂.map Ψ, hY.map Ψ, ?_, fun y hy => ?_⟩
  · rw [← hΨS]
    ext x
    constructor
    · rintro ⟨i, u, t, ht, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact Or.inl ⟨_, ⟨u, t, ht, rfl⟩, rfl⟩
      | right i =>
        rw [Fin.append_right]
        have hz : T i (u, ⟨!₂[0, t, 0], le_rfl⟩) ∈ Z := ⟨i, u, t, ht, rfl⟩
        refine Or.inr ⟨_, hz, ?_⟩
        rw [comp_apply, comp_apply, hT₁b i u t ht, hΨZ _ fun h => h ⟨_, hz, rfl⟩]
    · rintro (⟨_, ⟨u, t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨i, u, t, ht, rfl⟩, rfl⟩)
      · exact ⟨Fin.castAdd n 0, u, t, ht, by rw [Fin.append_left]; rfl⟩
      · refine ⟨Fin.natAdd 1 i, u, t, ht, ?_⟩
        rw [Fin.append_right, comp_apply, comp_apply, hT₁b i u t ht,
          hΨZ _ fun h => h ⟨_, ⟨i, u, t, ht, rfl⟩, rfl⟩]
  · obtain ⟨x, rfl⟩ := Ψ.surjective y
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hx := mt (apply_mem_attachingCircles_iff Ψ).2 hy
    have hd := ((hY.map Ψ).isLocalDiffeomorphAt _ hy).mdifferentiableAt hn
    rw [attachingCircles_fin_append, mem_union, not_or] at hx
    have hFx : F x ∉ attachingCircles T := by
      rintro ⟨i, u, e⟩
      obtain ⟨r, hr, hr'⟩ := hT₁e i
      rw [← hr' u _ (by rwa [norm_zero]), ← hLF _ (hT₁L' i _)] at e
      exact hx.2 ⟨i, u, hF.injOn (fun ⟨_, u', e'⟩ => hLS₂ _ (hT₁L' i _) _ e') hx.1 e⟩
    refine (hΨo o' x).of_comp_right ?_ hd (Ψ.contMDiff.mdifferentiable hn x)
    have e : ((f ∘ F) ∘ Ψ.symm) ∘ Ψ = f ∘ F :=
      funext fun b => congrArg (f ∘ F) (Ψ.symm_apply_apply b)
    rw [e]
    exact (hf _ hFx).comp (hFo o o' (by rwa [footCores_comp_thicken]) x hx.1)
      ((hX.isLocalDiffeomorphAt _ hFx).mdifferentiableAt hn)
      ((hF.isLocalDiffeomorphAt _ hx.1).mdifferentiableAt hn)

end FurtherNotions.RelativeHandlebody

end
