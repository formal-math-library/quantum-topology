/-
The trajectories of a diagram of a slab cross the shifted surface once.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabCurves
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Sides
import Canon.Lemmas.Sutured.DiagramOfField.MaximalCurve

/-!
# Crossings of the shifted surface

In the closed slab the crossing function `s + c g` increases along the field of the diagram.  On
the side `-c` it is not positive and vanishes only where `g = 1`, on `R₊`, and on the side `c`
it is not negative and vanishes only on `R₋`.  A curve from the inside runs forwards to an upper
zero on the side `c` or to `R₊`, where the function is positive, and backwards to where it is
negative; a curve from an edge stays in its side and runs into `R₊` or `R₋`.  So the trajectories
of the region meet the zero set once.

## Main results

* `FarFloer.Sutured.exists_forward_crossed`, `exists_backward_crossed`: the signs at the ends.
* `FarFloer.Sutured.existsUnique_crossing`, `exists_trajectory_of_mem`.
* `FarFloer.Sutured.exists_end_edgeA`, `exists_begin_edgeB`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}
  {D : BalancedDiagram γ} {α β : ℝ} {τ σ : S.Surface × ℝ → ℝ}
  {hσ : IsDecomposingTube γ fun p => S.tube (p.1, σ p)}

/-- The points of the shifted surface are the zeros of the crossing function in the slab. -/
theorem mem_carrier_shift_iff (hτ : ∀ p : S.Surface × ℝ, |p.2| ≤ c → τ p = p.2 + c * g (S.tube p))
    (hτσ : ∀ x t, τ (x, σ (x, t)) = t) (hστ : ∀ x t, σ (x, τ (x, t)) = t)
    (hσ0 : ∀ x, |σ (x, 0)| ≤ c) {q : M} :
    q ∈ (S.withTube _ hσ).carrier ↔ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} ∧
      extend S.tube Prod.snd (0 : M → ℝ) q + c * g q = 0 := by
  constructor
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    obtain rfl : t = 0 := ht
    refine ⟨⟨(x, σ (x, 0)), abs_le.1 (hσ0 x), rfl⟩, ?_⟩
    show extend S.tube Prod.snd (0 : M → ℝ) (S.tube (x, σ (x, 0))) + c * g _ = 0
    have h := hτσ x 0
    rw [hτ _ (hσ0 x)] at h
    exact (congrArg (· + c * g (S.tube (x, σ (x, 0)))) (S.fibre_apply _)).trans h
  · rintro ⟨⟨⟨x, s⟩, hs, rfl⟩, h0⟩
    rw [S.fibre_apply, ← hτ (x, s) (abs_le.2 hs)] at h0
    refine ⟨(x, 0), rfl, ?_⟩
    show S.tube (x, σ (x, 0)) = S.tube (x, s)
    conv_lhs => rw [← h0, hστ]

/-- The crossing function is continuous along a curve in the slab. -/
theorem continuousOn_crossing (hs : S.IsSlab c g w V a h X U Z) {cu : ℝ → M} {J : Set ℝ}
    (hcu : ContinuousOn cu J) (hK : ∀ t ∈ J, cu t ∈ range S.tube) :
    ContinuousOn (fun t => extend S.tube Prod.snd (0 : M → ℝ) (cu t) + c * g (cu t)) J := by
  refine ContinuousOn.add (fun t ht => ?_)
    (continuousOn_const.mul (hs.contMDiff_height.continuous.comp_continuousOn hcu))
  obtain ⟨p, hp⟩ := hK t ht
  exact ContinuousAt.comp_continuousWithinAt (hp ▸ (S.mdifferentiableAt_fibre p).continuousAt)
    (hcu t ht)

/-- No interior point of a side is on the shifted surface. -/
theorem mem_inside_of_carrier (hs : S.IsSlab c g w V a h X U Z) {q : M}
    (hq : q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}) (hqi : q ∈ (𝓡∂ 3).interior M)
    (h0 : extend S.tube Prod.snd (0 : M → ℝ) q + c * g q = 0) :
    q ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c} := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [S.fibre_apply] at h0
  have hg := hs.mem_Ioo _ hqi
  exact ⟨p, ⟨by nlinarith [hs.pos, hg.2], by nlinarith [hs.pos, hg.1]⟩, rfl⟩

/-- The field has no zero inside the slab. -/
theorem field_ne_zero_inside (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {q : M}
    (hq : q ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) : D.field q ≠ 0 := by
  intro h0
  have hqK := image_mono (f := S.tube) (fun p hp => Ioo_subset_Icc_self hp :
    {p : S.Surface × ℝ | p.2 ∈ Ioo (-c) c} ⊆ {p | p.2 ∈ Icc (-c) c}) hq
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨z, -, s, hsc, hze⟩ := (hs.zero_iff _ (hs.mem_open hqK)).1 (heq _ hqK ▸ h0)
  have h2 := congrArg Prod.snd (S.isDecomposingTube.2.1.injective hze)
  dsimp only at h2
  rw [h2] at hsc
  exact (abs_lt.2 hp).ne hsc

/-- **Forwards from the inside.**  A curve from an interior point inside the slab reaches, through
interior points inside it, one above the level where the crossing function is positive. -/
theorem exists_forward_crossed (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {q : M} (hq : q ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) (hqi : q ∈ (𝓡∂ 3).interior M) :
    ∃ (cu : ℝ → M) (T : ℝ), 0 < T ∧ IsMIntegralCurveOn cu D.field (Icc 0 T) ∧ cu 0 = q ∧
      0 < D.height (cu T) ∧ 0 < extend S.tube Prod.snd (0 : M → ℝ) (cu T) + c * g (cu T) ∧
      (∀ t ∈ Icc 0 T, cu t ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) ∧
      ∀ t ∈ Ico 0 T, cu t ∈ (𝓡∂ 3).interior M := by
  have hgl := D.isGradientLike
  have hT' := D.tori_eq_empty
  have hne := field_ne_zero_inside hs heq hq
  set φ := extend S.tube Prod.snd (0 : M → ℝ)
  have hfq : |D.height q| < 1 :=
    hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero) hqi
  have hφq : -c < φ q := by
    obtain ⟨p, hp, rfl⟩ := hq
    rw [show φ (S.tube p) = p.2 from S.fibre_apply p]
    exact hp.1
  have hint : ∀ {cu : ℝ → M} {T t : ℝ}, IsMIntegralCurveOn cu D.field (Icc 0 T) → cu 0 = q →
      t ∈ Ico 0 T → cu t ∈ (𝓡∂ 3).interior M := fun {cu T t} hcu h0 ht => by
    have hlt : |D.height (cu t)| < 1 := by
      by_cases hz : D.field (cu t) = 0
      · exact hgl.abs_lt_one_of_zero hz
      have h1 := hgl.height_lt hT' ht.2 (hcu.mono (Icc_subset_Icc_left ht.1)) hz
      refine abs_lt.2 ⟨?_, h1.trans_le (hgl.2.2.2.2.2.2.1.1 _).2⟩
      rcases ht.1.eq_or_lt with rfl | h2
      · rw [h0]; exact (abs_lt.1 hfq).1
      · have := hgl.height_lt hT' h2 (hcu.mono (Icc_subset_Icc_right ht.2.le)) (h0.symm ▸ hne)
        rw [h0] at this
        linarith [(abs_lt.1 hfq).1]
    exact (hgl.mem_interior_iff_of_abs_lt hT' ht.1 (hcu.mono (Icc_subset_Icc_right ht.2.le))
      (h0.symm ▸ hfq) hlt).1 (h0.symm ▸ hqi)
  have hin : ∀ {cu : ℝ → M} {J : Set ℝ}, IsPreconnected J → (0 : ℝ) ∈ J →
      IsMIntegralCurveOn cu D.field J → cu 0 = q → ∀ t ∈ J,
      cu t ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c} := fun hJ h0J hcu h0 t ht =>
    mem_slab_of_curve hs heq hJ hcu h0J (Or.inr (Or.inr (Or.inr rfl))) (h0.symm ▸ hq) ht
  have hmono : ∀ {cu : ℝ → M} {T : ℝ}, 0 < T → IsMIntegralCurveOn cu D.field (Icc 0 T) →
      cu 0 = q → φ q ≤ φ (cu T) := fun {cu T} hT hcu h0 => by
    have := (hs.crossing_lt hgl hT' heq hT hcu (fun t ht =>
      image_mono (f := S.tube) (fun p hp => Ioo_subset_Icc_self hp :
        {p : S.Surface × ℝ | p.2 ∈ Ioo (-c) c} ⊆ {p | p.2 ∈ Icc (-c) c})
        (hin isPreconnected_Icc (left_mem_Icc.2 hT.le) hcu h0 t ht)) (h0.symm ▸ hne)).1
    rwa [h0] at this
  rcases hgl.exists_forward hT' hqi hne with
    ⟨cu, p, hcu, h0, hp, -, hlim⟩ | ⟨cu, T, hT, hcu, h0, hcT, hfT⟩
  · have hpK : p ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} :=
      (DecomposingSurface.isClosed_tube_image isClosed_Icc subset_rfl).mem_of_tendsto hlim
        ((eventually_ge_atTop 0).mono fun t ht => image_mono (f := S.tube)
          (fun p hp => Ioo_subset_Icc_self hp :
            {p : S.Surface × ℝ | p.2 ∈ Ioo (-c) c} ⊆ {p | p.2 ∈ Icc (-c) c})
          (hin isPreconnected_Ici self_mem_Ici hcu h0 t ht))
    obtain ⟨r, -, hrp⟩ := id hpK
    have hφc : ContinuousAt φ p := hrp ▸ (S.mdifferentiableAt_fibre r).continuousAt
    have hge : φ q ≤ φ p := ge_of_tendsto (hφc.tendsto.comp hlim)
      ((eventually_gt_atTop 0).mono fun t ht => hmono ht (hcu.mono fun s hs' => hs'.1) h0)
    obtain ⟨z, hz, ⟨rfl, -⟩ | ⟨rfl, hfp⟩⟩ := zero_of_mem_slab hs heq hlev hα hβ hpK hp
    · rw [show φ (S.tube (z, -c)) = -c from S.fibre_apply _] at hge
      linarith
    have hG : 0 < φ (S.tube (z, c)) + c * g (S.tube (z, c)) := by
      rw [show φ (S.tube (z, c)) = c from S.fibre_apply _, (hs.standardZero hz).2.2.2]
      nlinarith [hs.pos]
    have hlimG : Tendsto (fun t => φ (cu t) + c * g (cu t)) atTop
        (𝓝 (φ (S.tube (z, c)) + c * g (S.tube (z, c)))) :=
      (hφc.tendsto.comp hlim).add
        (((hs.contMDiff_height.continuous.tendsto _).comp hlim).const_mul c)
    obtain ⟨T, ⟨hT, hTf⟩, hTG⟩ := (((eventually_gt_atTop (0 : ℝ)).and
      (((hgl.2.1.continuous.tendsto _).comp hlim).eventually_const_lt (hfp.symm ▸ hβ))).and
        (hlimG.eventually_const_lt hG)).exists
    have hcu' : IsMIntegralCurveOn cu D.field (Icc 0 T) := hcu.mono fun s hs' => hs'.1
    exact ⟨cu, T, hT, hcu', h0, hTf, hTG,
      hin isPreconnected_Icc (left_mem_Icc.2 hT.le) hcu' h0, fun t ht => hint hcu' h0 ht⟩
  · refine ⟨cu, T, hT, hcu, h0, hfT.symm ▸ one_pos, ?_,
      hin isPreconnected_Icc (left_mem_Icc.2 hT.le) hcu h0, fun t ht => hint hcu h0 ht⟩
    rw [hs.eq_rPlus _ hcT, mul_one]
    linarith [hmono hT hcu h0]

/-- **Backwards from the inside.**  A curve into an interior point inside the slab comes, through
interior points inside it, from one below the level where the crossing function is negative. -/
theorem exists_backward_crossed (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {q : M} (hq : q ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) (hqi : q ∈ (𝓡∂ 3).interior M) :
    ∃ (cu : ℝ → M) (T : ℝ), T < 0 ∧ IsMIntegralCurveOn cu D.field (Icc T 0) ∧ cu 0 = q ∧
      D.height (cu T) < 0 ∧ extend S.tube Prod.snd (0 : M → ℝ) (cu T) + c * g (cu T) < 0 ∧
      (∀ t ∈ Icc T 0, cu t ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) ∧
      ∀ t ∈ Ioc T 0, cu t ∈ (𝓡∂ 3).interior M := by
  have hgl := D.isGradientLike
  have hT' := D.tori_eq_empty
  have hne := field_ne_zero_inside hs heq hq
  set φ := extend S.tube Prod.snd (0 : M → ℝ)
  have hfq : |D.height q| < 1 :=
    hgl.abs_lt_one_of_interior (fun _ => hgl.abs_lt_one_of_zero) hqi
  have hφq : φ q < c := by
    obtain ⟨p, hp, rfl⟩ := hq
    rw [show φ (S.tube p) = p.2 from S.fibre_apply p]
    exact hp.2
  have hne' : ∀ {cu : ℝ → M} {T : ℝ}, T ≤ 0 → IsMIntegralCurveOn cu D.field (Icc T 0) →
      cu 0 = q → D.field (cu T) ≠ 0 := fun hT hcu h0 hz => hne <| by
    rw [← h0]
    rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hcu (left_mem_Icc.2 hT)
      (right_mem_Icc.2 hT) hz]
  have hint : ∀ {cu : ℝ → M} {T t : ℝ}, IsMIntegralCurveOn cu D.field (Icc T 0) → cu 0 = q →
      t ∈ Ioc T 0 → cu t ∈ (𝓡∂ 3).interior M := fun {cu T t} hcu h0 ht => by
    have hlt : |D.height (cu t)| < 1 := by
      have h1 := hgl.height_lt hT' ht.1 (hcu.mono (Icc_subset_Icc_right ht.2))
        (hne' (ht.1.le.trans ht.2) hcu h0)
      refine abs_lt.2 ⟨(hgl.2.2.2.2.2.2.1.1 _).1.trans_lt h1, ?_⟩
      rcases ht.2.eq_or_lt with rfl | h2
      · rw [h0]; exact (abs_lt.1 hfq).2
      · have hcu' := hcu.mono (Icc_subset_Icc_left ht.1.le)
        have := hgl.height_lt hT' h2 hcu' (hne' h2.le hcu' h0)
        rw [h0] at this
        linarith [(abs_lt.1 hfq).2]
    exact (hgl.mem_interior_iff_of_abs_lt hT' ht.2 (hcu.mono (Icc_subset_Icc_left ht.1.le)) hlt
      (h0.symm ▸ hfq)).2 (h0.symm ▸ hqi)
  have hin : ∀ {cu : ℝ → M} {J : Set ℝ}, IsPreconnected J → (0 : ℝ) ∈ J →
      IsMIntegralCurveOn cu D.field J → cu 0 = q → ∀ t ∈ J,
      cu t ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c} := fun hJ h0J hcu h0 t ht =>
    mem_slab_of_curve hs heq hJ hcu h0J (Or.inr (Or.inr (Or.inr rfl))) (h0.symm ▸ hq) ht
  have hmono : ∀ {cu : ℝ → M} {T : ℝ}, T < 0 → IsMIntegralCurveOn cu D.field (Icc T 0) →
      cu 0 = q → φ (cu T) ≤ φ q := fun {cu T} hT hcu h0 => by
    have := (hs.crossing_lt hgl hT' heq hT hcu (fun t ht =>
      image_mono (f := S.tube) (fun p hp => Ioo_subset_Icc_self hp :
        {p : S.Surface × ℝ | p.2 ∈ Ioo (-c) c} ⊆ {p | p.2 ∈ Icc (-c) c})
        (hin isPreconnected_Icc (right_mem_Icc.2 hT.le) hcu h0 t ht)) (hne' hT.le hcu h0)).1
    rwa [h0] at this
  rcases hgl.exists_backward hT' hqi hne with
    ⟨cu, p, hcu, h0, hp, -, hlim⟩ | ⟨cu, T, hT, hcu, h0, hcT, hfT⟩
  · have hpK : p ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} :=
      (DecomposingSurface.isClosed_tube_image isClosed_Icc subset_rfl).mem_of_tendsto hlim
        ((eventually_le_atBot 0).mono fun t ht => image_mono (f := S.tube)
          (fun p hp => Ioo_subset_Icc_self hp :
            {p : S.Surface × ℝ | p.2 ∈ Ioo (-c) c} ⊆ {p | p.2 ∈ Icc (-c) c})
          (hin isPreconnected_Iic self_mem_Iic hcu h0 t ht))
    obtain ⟨r, -, hrp⟩ := id hpK
    have hφc : ContinuousAt φ p := hrp ▸ (S.mdifferentiableAt_fibre r).continuousAt
    have hle : φ p ≤ φ q := le_of_tendsto (hφc.tendsto.comp hlim)
      ((eventually_lt_atBot 0).mono fun t ht => hmono ht (hcu.mono fun s hs' => hs'.2) h0)
    obtain ⟨z, hz, ⟨rfl, hfp⟩ | ⟨rfl, -⟩⟩ := zero_of_mem_slab hs heq hlev hα hβ hpK hp
    swap
    · rw [show φ (S.tube (z, c)) = c from S.fibre_apply _] at hle
      linarith
    have hG : φ (S.tube (z, -c)) + c * g (S.tube (z, -c)) < 0 := by
      rw [show φ (S.tube (z, -c)) = -c from S.fibre_apply _, (hs.standardZero hz).2.1]
      nlinarith [hs.pos]
    have hlimG : Tendsto (fun t => φ (cu t) + c * g (cu t)) atBot
        (𝓝 (φ (S.tube (z, -c)) + c * g (S.tube (z, -c)))) :=
      (hφc.tendsto.comp hlim).add
        (((hs.contMDiff_height.continuous.tendsto _).comp hlim).const_mul c)
    obtain ⟨T, ⟨hT, hTf⟩, hTG⟩ := (((eventually_lt_atBot (0 : ℝ)).and
      (((hgl.2.1.continuous.tendsto _).comp hlim).eventually_lt_const (hfp.symm ▸ hα))).and
        (hlimG.eventually_lt_const hG)).exists
    have hcu' : IsMIntegralCurveOn cu D.field (Icc T 0) := hcu.mono fun s hs' => hs'.2
    exact ⟨cu, T, hT, hcu', h0, hTf, hTG,
      hin isPreconnected_Icc (right_mem_Icc.2 hT.le) hcu' h0, fun t ht => hint hcu' h0 ht⟩
  · refine ⟨cu, T, hT, hcu, h0, by linarith, ?_,
      hin isPreconnected_Icc (right_mem_Icc.2 hT.le) hcu h0, fun t ht => hint hcu h0 ht⟩
    rw [hs.eq_rMinus _ hcT]
    linarith [hmono hT hcu h0]

/-- A curve of the field meets the shifted surface once at most. -/
theorem eq_of_mem_shift (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q) {cu : ℝ → M} {r r' : ℝ}
    (hrr : r ≤ r') (hcu : IsMIntegralCurveOn cu D.field (Icc r r'))
    (hr : cu r ∈ S.tube '' {p | p.2 ∈ Icc (-c) c})
    (h0 : extend S.tube Prod.snd (0 : M → ℝ) (cu r) + c * g (cu r) = 0)
    (h0' : extend S.tube Prod.snd (0 : M → ℝ) (cu r') + c * g (cu r') = 0) : r = r' := by
  refine hrr.eq_or_lt.resolve_right fun hlt => ?_
  have hK : ∀ t ∈ Icc r r', cu t ∈ S.tube '' {p | p.2 ∈ Icc (-c) c} := fun t ht =>
    mem_slab_of_curve hs heq isPreconnected_Icc hcu (left_mem_Icc.2 hrr) (Or.inl rfl) hr ht
  have hne : D.field (cu r) ≠ 0 := fun hz => by
    obtain ⟨z, hzZ, s, hsc, hze⟩ := (hs.zero_iff _ (hs.mem_open hr)).1 (heq _ hr ▸ hz)
    obtain ⟨-, hl, -, hu⟩ := hs.standardZero hzZ
    rw [← hze, S.fibre_apply] at h0
    rcases (abs_eq hs.pos.le).1 hsc with rfl | rfl
    · rw [hu] at h0
      nlinarith [hs.pos]
    · rw [hl] at h0
      nlinarith [hs.pos]
  have := (hs.crossing_lt D.isGradientLike D.tori_eq_empty heq hlt hcu hK hne).2
  rw [h0, h0'] at this
  exact lt_irrefl _ this

/-- A point of a trajectory of a curve of the field, with its time. -/
theorem mem_trajectory_of_curve {p : D.Surface} {cu : ℝ → M} {r r' : ℝ}
    (hcu : IsMIntegralCurveOn cu D.field (uIcc r r')) (hr : cu r = D.inclusion p) :
    (r' - r, cu r') ∈ D.trajectory p := by
  refine ⟨fun u => cu (u + r), (hcu.comp_add r).mono fun u hu => ?_, by simpa using hr, by simp⟩
  show u + r ∈ uIcc r r'
  rcases le_total r r' with hle | hle
  · rw [uIcc_of_le (sub_nonneg.2 hle)] at hu
    rw [uIcc_of_le hle]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [uIcc_of_ge (sub_nonpos.2 hle)] at hu
    rw [uIcc_of_ge hle]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **One crossing.**  The trajectory of a point inside the slab meets the shifted surface once in
the interior. -/
theorem existsUnique_crossing (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {p : D.Surface} (hp : D.inclusion p ∈ S.tube '' {r | r.2 ∈ Ioo (-c) c}) :
    ∃! b, b ∈ D.trajectory p ∧ (b.2 ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} ∧
      extend S.tube Prod.snd (0 : M → ℝ) b.2 + c * g b.2 = 0) ∧ b.2 ∈ (𝓡∂ 3).interior M := by
  have hgl := D.isGradientLike
  set φ := extend S.tube Prod.snd (0 : M → ℝ)
  set G := fun q => φ q + c * g q
  have hpi := (D.range_inclusion.subset ⟨p, rfl⟩).1
  have hsub : {r : S.Surface × ℝ | r.2 ∈ Ioo (-c) c} ⊆ {r | r.2 ∈ Icc (-c) c} :=
    fun r hr => Ioo_subset_Icc_self hr
  have hne := field_ne_zero_inside hs heq hp
  -- the sign of the time of a crossing
  have hsign : ∀ t q, (t, q) ∈ D.trajectory p → G q = 0 →
      (0 < t → G (D.inclusion p) < 0) ∧ (t < 0 → 0 < G (D.inclusion p)) := by
    rintro t q ⟨cu, hcu, h0, h1⟩ hG
    obtain rfl : cu t = q := h1
    change IsMIntegralCurveOn cu D.field (uIcc 0 t) at hcu
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [uIcc_of_le ht.le] at hcu
      have hK := fun u hu => image_mono (f := S.tube) hsub (mem_slab_of_curve hs heq
        isPreconnected_Icc hcu (left_mem_Icc.2 ht.le) (Or.inr (Or.inr (Or.inr rfl)))
        (h0.symm ▸ hp) (r := u) hu)
      have := (hs.crossing_lt hgl D.tori_eq_empty heq ht hcu hK (h0.symm ▸ hne)).2
      rw [h0] at this
      exact this.trans_le hG.le
    · rw [uIcc_of_ge ht.le] at hcu
      have hK := fun u hu => image_mono (f := S.tube) hsub (mem_slab_of_curve hs heq
        isPreconnected_Icc hcu (right_mem_Icc.2 ht.le) (Or.inr (Or.inr (Or.inr rfl)))
        (h0.symm ▸ hp) (r := u) hu)
      have := (hs.crossing_lt hgl D.tori_eq_empty heq ht hcu hK fun hz => hne <| by
        rw [← h0]
        rwa [apply_eq_of_field_eq_zero hgl.1 ordConnected_Icc hcu (left_mem_Icc.2 ht.le)
          (right_mem_Icc.2 ht.le) hz]).2
      rw [h0] at this
      exact hG.ge.trans_lt this
  have hex : ∃ b ∈ D.trajectory p, (b.2 ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} ∧ G b.2 = 0) ∧
      b.2 ∈ (𝓡∂ 3).interior M := by
    rcases lt_trichotomy (G (D.inclusion p)) 0 with hlt | heq0 | hgt
    · obtain ⟨cu, T, hT, hcu, h0, -, hGT, hin, hint⟩ :=
        exists_forward_crossed hs heq hlev hα hβ hp hpi
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Ioo hT.le
        (continuousOn_crossing hs hcu.continuousOn fun u hu => image_subset_range _ _ (hin u hu))
        (show (0 : ℝ) ∈ Ioo _ _ from ⟨by rw [h0]; exact hlt, hGT⟩)
      have hmem := mem_trajectory_of_curve (r := 0) (r' := t) (hcu.mono (by
        rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)) h0
      exact ⟨_, hmem, ⟨image_mono (f := S.tube) hsub (hin t (Ioo_subset_Icc_self ht)), hGt⟩,
        hint t (Ioo_subset_Ico_self ht)⟩
    · obtain ⟨cu, T, hT, hcu, h0, -⟩ := exists_forward_crossed hs heq hlev hα hβ hp hpi
      exact ⟨_, mem_trajectory_of_curve (r := 0) (r' := 0) (hcu.mono (by
        rw [uIcc_self, singleton_subset_iff]; exact left_mem_Icc.2 hT.le)) h0,
        ⟨h0.symm ▸ image_mono (f := S.tube) hsub hp, h0.symm ▸ heq0⟩, h0.symm ▸ hpi⟩
    · obtain ⟨cu, T, hT, hcu, h0, -, hGT, hin, hint⟩ :=
        exists_backward_crossed hs heq hlev hα hβ hp hpi
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Ioo hT.le
        (continuousOn_crossing hs hcu.continuousOn fun u hu => image_subset_range _ _ (hin u hu))
        (show (0 : ℝ) ∈ Ioo _ _ from ⟨hGT, by rw [h0]; exact hgt⟩)
      have hmem := mem_trajectory_of_curve (r := 0) (r' := t) (hcu.mono (by
        rw [uIcc_of_ge ht.2.le]; exact Icc_subset_Icc_left ht.1.le)) h0
      exact ⟨_, hmem, ⟨image_mono (f := S.tube) hsub (hin t (Ioo_subset_Icc_self ht)), hGt⟩,
        hint t (Ioo_subset_Ioc_self ht)⟩
  obtain ⟨⟨t, q⟩, htq, hb, hqi⟩ := hex
  refine ⟨(t, q), ⟨htq, hb, hqi⟩, fun ⟨t', q'⟩ ⟨htq', hb', _⟩ => ?_⟩
  obtain ⟨hpos, hneg⟩ := hsign t q htq hb.2
  obtain ⟨hpos', hneg'⟩ := hsign t' q' htq' hb'.2
  obtain ⟨cu, hcu, h0, hcq⟩ := htq
  obtain ⟨cu', hcu', h0', hcq'⟩ := htq'
  obtain rfl : cu t = q := hcq
  obtain rfl : cu' t' = q' := hcq'
  change IsMIntegralCurveOn cu D.field (uIcc 0 t) at hcu
  change IsMIntegralCurveOn cu' D.field (uIcc 0 t') at hcu'
  -- the longer of the two curves passes through both points
  have key : ∀ {t t' : ℝ} {cu cu' : ℝ → M}, IsMIntegralCurveOn cu D.field (uIcc 0 t) →
      IsMIntegralCurveOn cu' D.field (uIcc 0 t') → cu 0 = cu' 0 → t ∈ uIcc 0 t' →
      cu t ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} → cu' t' ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} →
      G (cu t) = 0 → G (cu' t') = 0 → t = t' := by
    intro t t' cu cu' hcu hcu' he ht hK hK' hG hG'
    have hct : cu t = cu' t := Manifold.eqOn_uIcc_of_isMIntegralCurveOn hgl.1 hcu
      (hcu'.mono (uIcc_subset_uIcc left_mem_uIcc ht)) he right_mem_uIcc
    rw [hct] at hK hG
    have hsub' : Icc (min t t') (max t t') ⊆ uIcc 0 t' := uIcc_subset_uIcc ht right_mem_uIcc
    rcases le_total t t' with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hsub'
      exact eq_of_mem_shift hs heq hle (hcu'.mono hsub') hK hG hG'
    · rw [min_eq_right hle, max_eq_left hle] at hsub'
      exact (eq_of_mem_shift hs heq hle (hcu'.mono hsub') hK' hG' hG).symm
  have hcase : t ∈ uIcc 0 t' ∨ t' ∈ uIcc 0 t := by
    rcases lt_trichotomy t 0 with h1 | h1 | h1
    · rcases lt_or_ge 0 t' with h2 | h2
      · linarith [hneg h1, hpos' h2]
      rcases le_total t' t with h3 | h3
      · exact Or.inl (by rw [uIcc_of_ge h2]; exact ⟨h3, h1.le⟩)
      · exact Or.inr (by rw [uIcc_of_ge h1.le]; exact ⟨h3, h2⟩)
    · exact Or.inl (h1 ▸ left_mem_uIcc)
    · rcases lt_or_ge t' 0 with h2 | h2
      · linarith [hpos h1, hneg' h2]
      rcases le_total t t' with h3 | h3
      · exact Or.inl (by rw [uIcc_of_le h2]; exact ⟨h1.le, h3⟩)
      · exact Or.inr (by rw [uIcc_of_le h1.le]; exact ⟨h2, h3⟩)
  obtain rfl : t' = t := hcase.elim
    (fun ht => (key hcu hcu' (h0.trans h0'.symm) ht hb.1 hb'.1 hb.2 hb'.2).symm)
    (fun ht => key hcu' hcu (h0'.trans h0.symm) ht hb'.1 hb.1 hb'.2 hb.2)
  exact Prod.ext rfl (Manifold.eqOn_uIcc_of_isMIntegralCurveOn hgl.1 hcu' hcu
    (h0'.trans h0.symm) right_mem_uIcc)

/-- An interior point inside the slab is on the trajectory of a point of the surface there. -/
theorem exists_trajectory_of_mem (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {q : M} (hq : q ∈ S.tube '' {p | p.2 ∈ Ioo (-c) c}) (hqi : q ∈ (𝓡∂ 3).interior M) :
    ∃ p, D.inclusion p ∈ S.tube '' {r | r.2 ∈ Ioo (-c) c} ∧ ∃ t, (t, q) ∈ D.trajectory p := by
  have hfc := D.isGradientLike.2.1.continuous
  rcases lt_trichotomy (D.height q) 0 with hlt | h0 | hgt
  · obtain ⟨cu, T, hT, hcu, h0, hfT, -, hin, hint⟩ :=
      exists_forward_crossed hs heq hlev hα hβ hq hqi
    obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hT.le (hfc.comp_continuousOn hcu.continuousOn)
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨by simpa [h0] using hlt, hfT⟩)
    obtain ⟨p, hp⟩ := D.range_inclusion.ge ⟨hint t (Ioo_subset_Ico_self ht), hft⟩
    refine ⟨p, hp ▸ hin t (Ioo_subset_Icc_self ht), 0 - t, ?_⟩
    exact h0 ▸ mem_trajectory_of_curve (hcu.mono (by
      rw [uIcc_of_ge ht.1.le]; exact Icc_subset_Icc_right ht.2.le)) hp.symm
  · obtain ⟨p, hp⟩ := D.range_inclusion.ge ⟨hqi, h0⟩
    refine ⟨p, hp ▸ hq, 0 - 0, ?_⟩
    obtain ⟨cu, T, hT, hcu, hc0, -, -, -, -⟩ := exists_forward_crossed hs heq hlev hα hβ hq hqi
    exact hc0 ▸ mem_trajectory_of_curve (r := 0) (r' := 0) (hcu.mono (by
      rw [uIcc_self, singleton_subset_iff]; exact left_mem_Icc.2 hT.le)) (hc0.trans hp.symm)
  · obtain ⟨cu, T, hT, hcu, h0, hfT, -, hin, hint⟩ :=
      exists_backward_crossed hs heq hlev hα hβ hq hqi
    obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hT.le (hfc.comp_continuousOn hcu.continuousOn)
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨hfT, by simpa [h0] using hgt⟩)
    obtain ⟨p, hp⟩ := D.range_inclusion.ge ⟨hint t (Ioo_subset_Ioc_self ht), hft⟩
    refine ⟨p, hp ▸ hin t (Ioo_subset_Icc_self ht), 0 - t, ?_⟩
    exact h0 ▸ mem_trajectory_of_curve (hcu.mono (by
      rw [uIcc_of_le ht.2.le]; exact Icc_subset_Icc_left ht.1.le)) hp.symm

/-- **Ends of the first edges.**  From a point of the surface on the side `-c` the trajectory runs
in that side into `R₊`, where the crossing function vanishes. -/
theorem exists_end_edgeA (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {p : D.Surface} {x : S.Surface} (hx : S.tube (x, -c) = D.inclusion p) :
    ∃ b ∈ D.trajectory p, 0 < b.1 ∧ (b.2 ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} ∧
      extend S.tube Prod.snd (0 : M → ℝ) b.2 + c * g b.2 = 0) ∧ b.2 ∈ γ.rPlus := by
  have hgl := D.isGradientLike
  obtain ⟨hpi, hp0⟩ := D.range_inclusion.subset ⟨p, rfl⟩
  have hne : D.field (D.inclusion p) ≠ 0 := fun hz => by
    rcases hlev _ hz with h1 | h1 <;> linarith
  rcases hgl.exists_forward D.tori_eq_empty hpi hne with
    ⟨cu, q, hcu, h0, hq, hlt, hlim⟩ | ⟨cu, T, hT, hcu, h0, hcT, -⟩
  · obtain ⟨y, rfl⟩ := limit_mem_side hs heq isPreconnected_Ici self_mem_Ici hcu (Or.inr rfl)
      (h0.trans hx.symm) (Ici_mem_atTop 0) hlim
    obtain ⟨z, -, ⟨-, h1⟩ | ⟨h1, -⟩⟩ := zero_of_mem_slab hs heq hlev hα hβ
      ⟨(y, -c), ⟨le_rfl, by linarith [hs.pos]⟩, rfl⟩ hq
    · linarith
    · have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective h1)
      simp only at this
      linarith [hs.pos]
  · obtain ⟨r, hr, hrT⟩ := mem_slab_of_curve hs heq isPreconnected_Icc hcu (left_mem_Icc.2 hT.le)
      (Or.inr (Or.inr (Or.inl rfl))) ⟨(x, -c), rfl, hx.trans h0.symm⟩ (right_mem_Icc.2 hT.le)
    have hr' : r.2 = -c := hr
    refine ⟨_, mem_trajectory_of_curve (r := 0) (r' := T)
      (hcu.mono (by rw [uIcc_of_le hT.le])) h0, by simpa using hT,
      ⟨⟨r, ⟨hr'.ge, by linarith [hs.pos]⟩, hrT⟩, ?_⟩, hcT⟩
    rw [hs.eq_rPlus _ hcT, ← hrT, S.fibre_apply, hr']
    ring

/-- **Ends of the second edges.**  Into a point of the surface on the side `c` the trajectory
runs in that side from `R₋`, where the crossing function vanishes. -/
theorem exists_begin_edgeB (hs : S.IsSlab c g w V a h X U Z)
    (heq : ∀ q ∈ S.tube '' {p | p.2 ∈ Icc (-c) c}, D.field q = w q)
    (hlev : ∀ q, D.field q = 0 → D.height q = α ∨ D.height q = β) (hα : α < 0) (hβ : 0 < β)
    {p : D.Surface} {x : S.Surface} (hx : S.tube (x, c) = D.inclusion p) :
    ∃ b ∈ D.trajectory p, b.1 < 0 ∧ (b.2 ∈ S.tube '' {r | r.2 ∈ Icc (-c) c} ∧
      extend S.tube Prod.snd (0 : M → ℝ) b.2 + c * g b.2 = 0) ∧ b.2 ∈ γ.rMinus := by
  have hgl := D.isGradientLike
  obtain ⟨hpi, hp0⟩ := D.range_inclusion.subset ⟨p, rfl⟩
  have hne : D.field (D.inclusion p) ≠ 0 := fun hz => by
    rcases hlev _ hz with h1 | h1 <;> linarith
  rcases hgl.exists_backward D.tori_eq_empty hpi hne with
    ⟨cu, q, hcu, h0, hq, hlt, hlim⟩ | ⟨cu, T, hT, hcu, h0, hcT, -⟩
  · obtain ⟨y, rfl⟩ := limit_mem_side hs heq isPreconnected_Iic self_mem_Iic hcu (Or.inl rfl)
      (h0.trans hx.symm) (Iic_mem_atBot 0) hlim
    obtain ⟨z, -, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := zero_of_mem_slab hs heq hlev hα hβ
      ⟨(y, c), ⟨by linarith [hs.pos], le_rfl⟩, rfl⟩ hq
    · have := congrArg Prod.snd (S.isDecomposingTube.2.1.injective h1)
      simp only at this
      linarith [hs.pos]
    · linarith
  · obtain ⟨r, hr, hrT⟩ := mem_slab_of_curve hs heq isPreconnected_Icc hcu (right_mem_Icc.2 hT.le)
      (Or.inr (Or.inl rfl)) ⟨(x, c), rfl, hx.trans h0.symm⟩ (left_mem_Icc.2 hT.le)
    have hr' : r.2 = c := hr
    refine ⟨_, mem_trajectory_of_curve (r := 0) (r' := T)
      (hcu.mono (by rw [uIcc_of_ge hT.le])) h0, by simpa using hT,
      ⟨⟨r, ⟨by linarith [hs.pos], hr'.le⟩, hrT⟩, ?_⟩, hcT⟩
    rw [hs.eq_rMinus _ hcT, ← hrT, S.fibre_apply, hr']
    ring

end FarFloer.Sutured
