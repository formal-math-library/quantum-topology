/-
A handle order with a saddle of index one, changed to have a circle of minima.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.LowRegion
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.RingModel
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# A circle of minima

The minimum of a handle order and one saddle of index one are replaced by a circle of minima: in
the low part of the two, read in the ring model, the model is glued to the order above level zero,
where both increase along the field.

## Main results

* `HandleCalculus.Wall.exists_ringFunction`.
-/

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight of the order: zero below `-1/8` and one from `1/8` on. -/
private def ringWeight (s : ℝ) : ℝ := Real.smoothTransition (4 * s + 1 / 2)

/-- The weight vanishes low. -/
private theorem ringWeight_eq_zero {s : ℝ} (hs : s ≤ -(1 / 8)) : ringWeight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight is one high. -/
private theorem ringWeight_eq_one {s : ℝ} (hs : 1 / 8 ≤ s) : ringWeight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The weight is smooth. -/
private theorem contDiff_ringWeight : ContDiff ℝ ∞ ringWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The derivative of a weighted mean of two increasing functions, the second above the first, is
positive. -/
private theorem mean_deriv_pos {u k : ℝ → ℝ} {u' k' B : ℝ} (hu : HasDerivAt u u' 0)
    (hk : HasDerivAt k k' 0) (hu' : 0 < u') (hk' : 0 < k') (hle : u 0 + B ≤ k 0) :
    ∃ d, 0 < d ∧ HasDerivAt
      (fun t => (1 - ringWeight (u t)) * (u t + B) + ringWeight (u t) * k t) d 0 := by
  have hw := ((contDiff_ringWeight.differentiable (by simp)) (u 0)).hasDerivAt.comp 0 hu
  refine ⟨_, ?_, (((hw.const_sub 1).mul (hu.add_const B)).add (hw.mul hk))⟩
  simp only [comp_apply]
  have h0 : 0 ≤ deriv ringWeight (u 0) :=
    (Real.smoothTransition.monotone.comp fun a b h => by linarith).deriv_nonneg
  have h1 : ringWeight (u 0) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h2 : 0 ≤ deriv ringWeight (u 0) * u' * (k 0 - (u 0 + B)) :=
    mul_nonneg (mul_nonneg h0 hu'.le) (sub_nonneg.2 hle)
  rcases h1.2.eq_or_lt with he | hlt
  · rw [he]
    nlinarith
  · nlinarith [mul_pos (sub_pos.2 hlt) hu', mul_nonneg h1.1 hk'.le]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [T2Space W] [CompactSpace W]

/-- The minimum and a saddle of index one of a handle order can be replaced by a circle of minima
of a smooth function, which is a sum of squares in a tube about it and otherwise has the critical
points of the order with their germs. -/
theorem exists_ringFunction {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ}
    (h : IsHandleOrder f X φ a b) {q : W} (hq : IsLinearZero X q 1)
    (o : Manifold.Orientation (𝓡 4) W) :
    ∃ (p : W) (F : W → ℝ) (T : CircleModel → W) (b₀ C : ℝ),
      IsLinearZero X p 0 ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F ∧
      IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ T ∧ Injective T ∧
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves o T ∧ 0 < C ∧
      (∀ y, F (T y) = b₀ + C * (‖y.1‖ ^ 2 / (1 + ‖y.1‖ ^ 2))) ∧
      (∀ x, b₀ + 1 ≤ f x) ∧
      (∀ x, x ∉ T '' {y | y.1 = 0} → IsCriticalPoint (𝓡 4) F x →
        x ≠ p ∧ x ≠ q ∧ F =ᶠ[𝓝 x] f) ∧
      ∀ x, IsCriticalPoint (𝓡 4) f x → x ≠ p → x ≠ q →
        x ∉ T '' {y | y.1 = 0} ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨p, hp, hu⟩ := h.existsUnique_source
  have hsys : IsLowSystem X φ p fun _ : Fin 1 => q :=
    { isFlow := h.isFlow
      contMDiff_field := h.isGradientLike.1
      source := hp
      saddle := fun _ => hq
      injective := injective_of_subsingleton _
      branch := fun _ x hx hlim => by
        obtain ⟨p', hp', hb⟩ := h.branch_low x q hq hx hlim
        exact hu p' hp' ▸ hb }
  obtain ⟨Y, ψ, z, G, U, T₀, r, hM⟩ := exists_ringModel
  have hY := hM.isLowSystem
  -- the orientation of the tube of the model
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨o', ho'⟩ : ∃ o' : Manifold.Orientation (𝓡 4) W, ∀ e : E4 → W, ∀ y,
      MDifferentiableAt (𝓡 4) (𝓡 4) e (T₀ y) →
      (Manifold.Orientation.euclidean 4).PreservesAt o' e (T₀ y) →
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt o
        (e ∘ T₀) y := by
    have hd := fun y => (hM.isLocalDiffeomorph y).contMDiffAt.mdifferentiableAt
      (n := ∞) (by simp)
    rcases Manifold.Orientation.preservesAt_or_neg
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (Manifold.Orientation.euclidean 4) ((hM.isLocalDiffeomorph
        ((0, 1) : CircleModel)).mfderivToContinuousLinearEquiv (by simp)).bijective with hT | hT
    · exact ⟨o, fun e y he hp => Manifold.Orientation.PreservesAt.comp hp
        (Manifold.Orientation.preserves_of_connected hM.isLocalDiffeomorph hT y) he (hd y)⟩
    · refine ⟨-o, fun e y he hp => ?_⟩
      have hn := hp.neg
      rw [Manifold.Orientation.neg_neg] at hn
      exact Manifold.Orientation.PreservesAt.comp hn
        (Manifold.Orientation.preserves_of_connected hM.isLocalDiffeomorph hT y) he (hd y)
  -- the map of the low parts, straight off the lowest part of the model
  have hcG : ContinuousOn G U := hM.contDiffOn.continuousOn
  have hN : {y | y ∈ U ∧ G y < -(1 / 4)} ∈ 𝓝 (0 : E4) :=
    (hcG.isOpen_inter_preimage hM.isOpen isOpen_Iio).mem_nhds hM.source_low
  obtain ⟨e, e', K, ⟨hto, hfrom, hleft, hright⟩, hDo, hloc, hloc', he0, hez, ⟨-, -, hKN, -⟩,
    hcomm, -⟩ := hY.exists_diffeo (by norm_num : 2 ≤ 3) hsys (standardOrientation 4) o'.toOther hN
  set D : Set E4 := lowBasin ψ 0 fun _ : Fin 1 => z
  set D' : Set W := lowBasin φ p fun _ : Fin 1 => q
  set L : Set E4 := {y | y ∈ U ∧ G y ≤ 1 / 4}
  have hLD : L ⊆ D ∩ U := fun y hy => ⟨hM.subset_lowBasin hy, hy.1⟩
  set C : Set W := e '' L
  have hC : IsClosed C := (hM.isCompact.image_of_continuousOn fun y hy =>
    ((hloc y (hLD hy).1).1.contMDiffAt.continuousAt).continuousWithinAt).isClosed
  set A : Set W := e '' (D ∩ U)
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := (hloc y hy.1).1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter (hDo.inter hM.isOpen)) inter_subset_left).mem_nhds
        ⟨y, ⟨hyΦ, hy⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.2, hΦ hw.1⟩
  have hCA : C ⊆ A := image_mono hLD
  have hinv : ∀ y ∈ D, e' (e y) = y := fun y hy => hleft hy
  obtain ⟨m, hm⟩ := (isCompact_range h.isMorse.1.continuous).bddBelow
  have hmin : ∀ x, m ≤ f x := fun x => hm ⟨x, rfl⟩
  set B := m - 3 with hB
  classical
  set F : W → ℝ := fun x => if x ∈ C then
    (1 - ringWeight (G (e' x))) * (G (e' x) + B) + ringWeight (G (e' x)) * f x else f x
  have hFA : ∀ y ∈ D ∩ U, F (e y) =
      (1 - ringWeight (G y)) * (G y + B) + ringWeight (G y) * f (e y) := fun y hy => by
    by_cases hyC : e y ∈ C
    · simp only [F, if_pos hyC, hinv y hy.1]
    · have hG : 1 / 4 < G y := not_le.1 fun hle => hyC ⟨y, ⟨hy.2, hle⟩, rfl⟩
      simp only [F, if_neg hyC, ringWeight_eq_one (show 1 / 8 ≤ G y by linarith)]
      ring
  have hFC : ∀ x ∉ C, F =ᶠ[𝓝 x] f := fun x hx =>
    eventually_of_mem (hC.isOpen_compl.mem_nhds hx) fun w hw => if_neg hw
  have hnear : ∀ y ∈ D ∩ U, F =ᶠ[𝓝 (e y)] fun w => (1 - ringWeight (G (e' w))) * (G (e' w) + B) +
      ringWeight (G (e' w)) * f w := fun y hy =>
    eventually_of_mem (hA.mem_nhds (mem_image_of_mem e hy)) fun w hw => by
      obtain ⟨y', hy', rfl⟩ := hw
      simp only [hFA y' hy', hinv y' hy'.1]
  have hGs : ∀ y ∈ U, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ G y := fun y hy =>
    (hM.contDiffOn.contDiffAt (hM.isOpen.mem_nhds hy)).contMDiffAt
  have hws : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ringWeight := contDiff_ringWeight.contMDiff
  have hFs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := fun x => by
    by_cases hx : x ∈ C
    · obtain ⟨y, hy, rfl⟩ := hCA hx
      have hu1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun w => G (e' w)) (e y) :=
        ContMDiffAt.comp (e y) (by rw [hinv y hy.1]; exact hGs y hy.2)
          (hloc' (e y) (hto hy.1)).contMDiffAt
      have hw1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun w => ringWeight (G (e' w))) (e y) :=
        (hws _).comp (e y) hu1
      exact (((contMDiffAt_const.sub hw1).mul (hu1.add contMDiffAt_const)).add
        (hw1.mul (h.isMorse.1 _))).congr_of_eventuallyEq (hnear y hy)
    · exact (h.isMorse.1 x).congr_of_eventuallyEq (hFC x hx)
  -- critical points of the order in the low part
  have hfix : ∀ y ∈ D, IsCriticalPoint (𝓡 4) f (e y) → y = 0 ∨ y = z := fun y hy hc => by
    have hflow : ∀ t, φ t (e y) = e y := h.isGradientLike.flow_eq_self h.isFlow hc
    rcases hto hy with hl | ⟨u, hl⟩ <;> simp only [hflow, tendsto_const_nhds_iff] at hl
    · exact .inl (hleft.injOn hy (.inl hY.tendsto_source) (hl.trans he0.symm))
    · refine .inr (hleft.injOn hy (.inr ⟨0, ?_⟩) (hl.trans (hez 0).symm))
      simp only [hY.flow_saddle 0]
      exact tendsto_const_nhds
  have hne0 : ∀ y ∈ U, -(1 / 4) ≤ G y → y ≠ 0 ∧ y ≠ z := fun y _ hG =>
    ⟨fun H => absurd (H ▸ hG) hM.source_low.2.not_ge,
      fun H => absurd (H ▸ hG) hM.saddle_low.2.not_ge⟩
  have htrans : ∀ y ∈ D ∩ U, |G y| ≤ 1 / 8 → ¬ IsCriticalPoint (𝓡 4) F (e y) := by
    intro y hy hG hF
    obtain ⟨h1, h2⟩ := abs_le.1 hG
    have hyd : HasDerivAt (fun t => ψ t y) (Y y) 0 := by
      have h0 : HasDerivAt (fun t => ψ t y) (Y (ψ 0 y)) 0 :=
        hasDerivAt_iff_hasFDerivAt.2 (hY.isFlow.isIntegralCurve y 0).hasFDerivAt
      rwa [hY.isFlow.map_zero] at h0
    have hu1 : HasDerivAt (fun t => G (ψ t y)) (fderiv ℝ G y (Y y)) 0 := by
      refine (HasFDerivAt.comp_hasDerivAt (l := G) (l' := fderiv ℝ G y) (0 : ℝ) ?_ hyd)
      rw [hY.isFlow.map_zero]
      exact ((hM.contDiffOn.contDiffAt (hM.isOpen.mem_nhds hy.2)).differentiableAt
        (by simp)).hasFDerivAt
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t => e (ψ t y)) 0 :=
      MDifferentiableAt.comp (g := e) (0 : ℝ)
        (by rw [hY.isFlow.map_zero]; exact (hloc y hy.1).1.mdifferentiableAt (by simp))
        hyd.differentiableAt.mdifferentiableAt
    have hk : DifferentiableAt ℝ (fun t => f (e (ψ t y))) 0 :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (g := f) (0 : ℝ)
        ((h.isMorse.1 _).mdifferentiableAt (by simp)) hγ)
    have hyK : y ∉ K := fun H => by linarith [(hKN H).2]
    have hcrit : ¬ IsCriticalPoint (𝓡 4) f (e y) := fun H => by
      obtain ⟨a1, a2⟩ := hne0 y hy.2 (by linarith)
      exact (hfix y hy.1 H).elim a1 a2
    have hk' : deriv (fun t => f (e (ψ t y))) 0 =
        differential (𝓡 4) 𝓘(ℝ, ℝ) f (e y) (X (e y)) := by
      have hf := h.isFlow.hasDerivAt_comp (h.isMorse.1.mdifferentiable (by simp)) (e y) 0
      rw [h.isFlow.map_zero] at hf
      refine (uniqueDiffWithinAt_Ici 0).eq_deriv _ hk.hasDerivAt.hasDerivWithinAt
        (hf.hasDerivWithinAt.congr (fun t ht => ?_) ?_)
      · rw [hcomm y hy.1 hyK t ht]
      · rw [hY.isFlow.map_zero, h.isFlow.map_zero]
    obtain ⟨d, hd, hder⟩ := mean_deriv_pos (B := B) hu1 hk.hasDerivAt
      (hM.increasing y hy.2 (by linarith [abs_le.2 ⟨h1, h2⟩]))
      (hk' ▸ h.isGradientLike.2.1 _ hcrit)
      (by simp only [hY.isFlow.map_zero]; linarith [hmin (e y)])
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t y ∈ D ∩ U :=
      hyd.continuousAt.preimage_mem_nhds
        ((hDo.inter hM.isOpen).mem_nhds (by rwa [hY.isFlow.map_zero]))
    have hder' : HasDerivAt (fun t => F (e (ψ t y))) d 0 :=
      hder.congr_of_eventuallyEq (hev.mono fun t ht => hFA _ ht)
    have hzero : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => F (e (ψ t y))) 0 0 := by
      have hF0 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) F (e (ψ 0 y)) 0 := by
        rw [hY.isFlow.map_zero, ← hF.2]
        exact hF.1.hasMFDerivAt
      exact (hF0.comp 0 hγ.hasMFDerivAt).congr_mfderiv (by simp; rfl)
    have hz : HasFDerivAt (fun t => F (e (ψ t y))) (0 : ℝ →L[ℝ] ℝ) 0 := hzero.hasFDerivAt
    have := hz.hasDerivAt.unique hder'
    simp at this
    exact hd.ne this
  -- the tube
  have hTD : ∀ x θ, ‖x‖ < r →
      T₀ (x, θ) ∈ D ∩ U ∧ G (T₀ (x, θ)) = ‖x‖ ^ 2 - 1 ∧ G (T₀ (x, θ)) < -(1 / 8) :=
    fun x θ hx => by
      obtain ⟨h1, h2⟩ := hM.apply_tube x θ hx
      have h3 : ‖x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg x, hM.le_half]
      exact ⟨⟨hM.subset_lowBasin ⟨h1, by linarith⟩, h1⟩, h2, by linarith⟩
  have hTy : ∀ y : CircleModel, thinCircle r T₀ y ∈ D ∩ U ∧
      G (thinCircle r T₀ y) = ‖squash r y.1‖ ^ 2 - 1 ∧ G (thinCircle r T₀ y) < -(1 / 8) :=
    fun y => hTD _ _ (norm_squash_lt hM.pos y.1)
  have hT₁ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ (thinCircle r T₀) := fun y =>
    IsLocalDiffeomorphAt.comp (g := T₀) (f := Prod.map (squash r) id) _ _
      (((isLocalDiffeomorph_squash hM.pos) y.1).prodMap
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph y.2))
      (hM.isLocalDiffeomorph _)
  have hTe : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ (e ∘ thinCircle r T₀) := fun y =>
    IsLocalDiffeomorphAt.comp _ _ (hT₁ y) (hloc _ (hTy y).1.1).1
  have hcore : ∀ x, x ∈ (e ∘ thinCircle r T₀) '' {y | y.1 = 0} ↔
      x ∈ e '' (T₀ '' {y | y.1 = 0}) := fun x => by
    constructor
    · rintro ⟨⟨u, θ⟩, rfl : u = 0, rfl⟩
      exact ⟨_, ⟨(squash r 0, θ), squash_zero r, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨u, θ⟩, rfl : u = 0, rfl⟩, rfl⟩
      exact ⟨(0, θ), rfl, by simp [thinCircle, squash_zero]⟩
  refine ⟨p, F, e ∘ thinCircle r T₀, B - 1, r ^ 2, hp, hFs, hTe, fun y y' hy => ?_, ?_,
    pow_pos hM.pos 2, fun y => ?_, fun x => by linarith [hmin x], fun x hx hF => ?_,
    fun x hx hxp hxq => ?_⟩
  · have h1 : thinCircle r T₀ y = thinCircle r T₀ y' :=
      hleft.injOn (hTy y).1.1 (hTy y').1.1 hy
    have h2 := hM.injective h1
    exact Prod.ext (injective_squash hM.pos (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2
  · intro y
    have hd := hloc _ (hTy y).1.1
    have hpos : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt o
        (e ∘ T₀) (squash r y.1, y.2) := by
      refine ho' e _ (hd.1.mdifferentiableAt (by simp)) ?_
      rw [Manifold.Orientation.preservesAt_iff_other]
      have := hd.2
      rw [← Manifold.Orientation.toOther_euclidean] at this
      exact this
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.map (squash r) id) hpos
      (Manifold.Orientation.PreservesAt.prodMap (preserves_squash hM.pos y.1)
        (Surface.circleOrientation.preservesAt_id y.2)
        (((isLocalDiffeomorph_squash hM.pos) y.1).contMDiffAt.mdifferentiableAt (by simp))
        mdifferentiableAt_id)
      ((IsLocalDiffeomorphAt.comp (f := T₀) _ _ (hM.isLocalDiffeomorph _)
        hd.1).mdifferentiableAt (by simp))
      ((((isLocalDiffeomorph_squash hM.pos) y.1).prodMap
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph y.2)).mdifferentiableAt (by simp))
  · obtain ⟨h1, h2, h3⟩ := hTy y
    rw [comp_apply, hFA _ h1, ringWeight_eq_zero h3.le, h2, norm_squash hM.pos, mul_pow, div_pow,
      Real.sq_sqrt (by positivity)]
    ring
  · by_cases hxA : x ∈ A
    swap
    · have hxC : x ∉ C := fun H => hxA (hCA H)
      refine ⟨fun H => hxC ⟨0, ⟨hM.source_low.1, by linarith [hM.source_low.2]⟩, he0.trans H.symm⟩,
        fun H => hxC ⟨z, ⟨hM.saddle_low.1, by linarith [hM.saddle_low.2]⟩, (hez 0).trans H.symm⟩,
        hFC x hxC⟩
    obtain ⟨y, hy, rfl⟩ := hxA
    rcases lt_trichotomy (G y) (-(1 / 8)) with hlow | hmid | hhigh
    · exfalso
      refine hx ((hcore _).2 (mem_image_of_mem e (hM.critical y hy.2 (by linarith) ?_)))
      have hev : F ∘ e =ᶠ[𝓝 y] fun w => G w + B := by
        filter_upwards [(hDo.inter hM.isOpen).mem_nhds hy,
          (hcG.isOpen_inter_preimage hM.isOpen isOpen_Iio).mem_nhds ⟨hy.2, hlow⟩] with w hw hw'
        rw [comp_apply, hFA w hw, ringWeight_eq_zero (le_of_lt hw'.2)]
        ring
      have h0 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (F ∘ e) y 0 := by
        have hF0 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) F (e y) 0 := hF.2 ▸ hF.1.hasMFDerivAt
        exact (hF0.comp y ((hloc y hy.1).1.mdifferentiableAt (by simp)).hasMFDerivAt
          ).congr_mfderiv (by simp)
      have h1 : HasFDerivAt (fun w => G w + B) (0 : E4 →L[ℝ] ℝ) y :=
        (h0.congr_of_eventuallyEq hev.symm).hasFDerivAt
      have h2 := h1.fderiv
      rwa [fderiv_add_const] at h2
    · exact absurd hF (htrans y hy (by rw [hmid]; norm_num))
    · by_cases hle : G y ≤ 1 / 8
      · exact absurd hF (htrans y hy (abs_le.2 ⟨hhigh.le, hle⟩))
      push Not at hle
      obtain ⟨a1, a2⟩ := hne0 y hy.2 (by linarith)
      refine ⟨fun H => a1 (hleft.injOn hy.1 (.inl hY.tendsto_source) (H.trans he0.symm)),
        fun H => a2 (hleft.injOn hy.1 (hM.subset_lowBasin
          ⟨hM.saddle_low.1, by linarith [hM.saddle_low.2]⟩) (H.trans (hez 0).symm)), ?_⟩
      have hc : ContinuousAt e' (e y) := (hloc' _ (hto hy.1)).contMDiffAt.continuousAt
      filter_upwards [hnear y hy, hc.preimage_mem_nhds (by
        rw [hinv y hy.1]
        exact (hcG.isOpen_inter_preimage hM.isOpen isOpen_Ioi).mem_nhds ⟨hy.2, hle⟩)] with w hw hw'
      rw [hw, ringWeight_eq_one (le_of_lt hw'.2)]
      ring
  · have hxC : x ∉ C := by
      rintro ⟨y, hy, rfl⟩
      rcases hfix y (hLD hy).1 hx with rfl | rfl
      exacts [hxp he0, hxq (hez 0)]
    refine ⟨fun H => hxC ?_, hFC x hxC⟩
    obtain ⟨_, ⟨⟨u, θ⟩, rfl : u = 0, rfl⟩, rfl⟩ := (hcore x).1 H
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := hTD 0 θ (by simpa using hM.pos)
    exact ⟨_, ⟨h2, by linarith⟩, rfl⟩

end HandleCalculus.Wall

end
