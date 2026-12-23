/-
Lemmas only: triangles of circles off the longitude of a frame.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FloerAnalysis.SURG.PolygonLabel
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FibreFunction
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# Level circles

The longitude of a frame with an angle is all of one angle.  The cores miss it, except for that of
the meridian, which it crosses once.  Let other circles have this property too.  Then the sum of the
labels at a corner is a function of its points, so a triangle of the lower circles, these circles
and the cores changes the number of points at negative angles by the change of its domain along the
longitude.  Triangles that vanish above the meridian lead from a generator with its points there to
the least generator only.

## Main definitions

* `FurtherProofs.ContactClass.IsLevelFamily F A k V`: the circles `V` are level.

## Main results

* `FurtherProofs.ContactClass.IsFrameAngle.exists_levelLifts`: the lifts along level circles.
* `FurtherProofs.ContactClass.IsFrameAngle.lowerCount_add_eq`: the change along a triangle.
* `FurtherProofs.ContactClass.IsFrameAngle.eq_of_triangle`: triangles to the least generator.
-/

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- The angle in `[0, 2 π)` of a point with the argument `x`. -/
theorem coreLevel_exp_eq_sub (x : ℝ) :
    coreLevel (2 * π) (Circle.exp x) = x - ⌊x / (2 * π)⌋ * (2 * π) := by
  have hπ := Real.two_pi_pos
  have h1 := (le_div_iff₀ hπ).1 (Int.floor_le (x / (2 * π)))
  have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (x / (2 * π)))
  rw [← coreLevel_exp (s₀ := 2 * π) (q := x - ⌊x / (2 * π)⌋ * (2 * π))
    ⟨sub_le_iff_le_add.2 (le_add_of_nonneg_left (sub_nonneg.2 h1)), by linarith⟩]
  exact congrArg _ (Circle.exp_eq_exp.2 ⟨⌊x / (2 * π)⌋, le_antisymm (sub_le_iff_le_add.1 le_rfl)
      (le_sub_iff_add_le.1 le_rfl)⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The circles `V` are *level* for the angle `A`: the longitude misses those other than that of the
meridian, which it crosses once.  There this circle is the graph of `k` in the band, and the angle
runs once along it. -/
structure IsLevelFamily (F : WindingFrame S d) (A : C(S, Circle)) (k : ℝ → ℝ)
    (V : Fin d → Circle → S) : Prop where
  /-- They are a curve family. -/
  isCurveFamily : IsCurveFamily V
  /-- The longitude misses the other circles. -/
  notMem_long : ∀ j, j ≠ F.μ → ∀ u, V j u ∉ range F.long
  /-- It meets the circle of the meridian once. -/
  eq_of_mem_long : ∀ u, V F.μ u ∈ range F.long → u = Circle.exp F.s₀
  /-- There this circle is a graph. -/
  eventually_eq : ∀ᶠ s in 𝓝 F.s₀, V F.μ (Circle.exp s) = F.band F.μ (s, k s)
  /-- The height is differentiable. -/
  differentiableAt : DifferentiableAt ℝ k F.s₀
  /-- The height is in the band. -/
  height_lt : |k F.s₀| < 1
  /-- The angle runs once along the circle. -/
  degree : ∀ H, IsCircleLift A (V F.μ) H → ∀ s, H (s + 2 * π) = H s + 2 * π

/-- The number of points of a tuple at negative angles. -/
def lowerCount (F : WindingFrame S d) (A : C(S, Circle)) (V : Fin d → Circle → S)
    (τ : Fin d → Circle) : ℕ :=
  (Finset.univ.filter fun j => coreLevel F.s₀ (A (V j (τ j))) < 0).card

variable {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {k l : ℝ → ℝ}
  {V W : Fin d → Circle → S}

/-- The point of the circle of the meridian on the longitude. -/
theorem IsLevelFamily.self_exp (hV : IsLevelFamily F A k V) :
    V F.μ (Circle.exp F.s₀) = F.band F.μ (F.s₀, k F.s₀) :=
  hV.eventually_eq.self_of_nhds

/-- The circles meet the radius of the longitude once. -/
theorem IsLevelFamily.eq_of_band_mem (hV : IsLevelFamily F A k V) {t : ℝ} (ht : |t| < 1)
    (h : F.band F.μ (F.s₀, t) ∈ circleSet V) : t = k F.s₀ := by
  have hl := F.isRadius.apply_exp t ht
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [hV.eq_of_mem_long u ⟨_, hl.trans hu.symm⟩, hV.self_exp] at hu
    exact ((F.isBand F.μ).injective _ _ hV.height_lt ht hu).1.symm
  · exact absurd ⟨_, hl.trans hu.symm⟩ (hV.notMem_long j hj u)

/-- **An argument of the map of the frame**, constant on the lower circles.  Along a closed curve it
gives a lift together with the turns of the angle. -/
theorem IsFrameAngle.exists_argument (h : IsFrameAngle F i₀ A) :
    ∃ (g : S → ℝ) (b : Fin d → ℤ), (∀ i u, g (F.lower i u) = b i * (2 * π)) ∧
      ∀ {c : Circle → S} {a : ℝ → ℝ}, Continuous c → IsCircleLift A c a →
        IsCircleLift F.map c fun s => g (c (Circle.exp s)) + ⌊a s / (2 * π)⌋ * (2 * π) := by
  obtain ⟨Ψ, r, hΨ, hΨ0, hΨC, hΨC', hr, hr2, hmap⟩ := h.exists_deformation
  set C := range (F.lower i₀) with hC
  have hΨC₁ : ∀ t, ∀ p ∈ C, Ψ (t, p) = p := fun t p hp => hΨC t p ((h.eq_one_iff p).2 hp)
  have hΨC₂ : ∀ t, ∀ p ∉ C, Ψ (t, p) ∉ C := fun t p hp hp' =>
    hΨC' t p (mt (h.eq_one_iff p).1 hp) ((h.eq_one_iff _).2 hp')
  have hrn : ∀ s (m : ℤ), r (s - m * (2 * π)) = r s - m * (2 * π) := fun s m => by
    have := IsCircleLift.add_int_mul (H := r) (n := 1) (fun s => by rw [hr2]; simp) s (-m)
    push_cast at this
    rw [sub_eq_add_neg, ← neg_mul, this]
    ring
  let R : Circle → Circle := fun z => Circle.exp (r (coreLevel (2 * π) z))
  have hR : Continuous R :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      ((Circle.exp.continuous.comp hr).congr fun s => by
        simp only [R, comp_apply, coreLevel_exp_eq_sub, hrn]
        exact Circle.exp_eq_exp.2 ⟨⌊s / (2 * π)⌋, le_antisymm (sub_le_iff_le_add.1 le_rfl)
            (le_sub_iff_add_le.1 le_rfl)⟩)
  let g₀ : S → ℝ := fun p => r (coreLevel (2 * π) (A p))
  have hg₀ : ContinuousOn g₀ Cᶜ := hr.comp_continuousOn
    (continuousOn_coreLevel.comp A.continuous.continuousOn fun p hp h' =>
      hp ((h.eq_one_iff p).1 h'))
  set g : S → ℝ := fun p => g₀ (Ψ (1, p)) with hgd
  have hfg : ∀ p, Circle.exp (g p) = F.map p := fun p => (hmap p _ (exp_coreLevel _ _).symm).symm
  -- the argument on a lower circle
  have hb : ∀ i, ∃ b : ℤ, ∀ u, g (F.lower i u) = b * (2 * π) := fun i => by
    obtain ⟨b, hb⟩ := Circle.exp_eq_one.1 ((hfg (F.lower i 1)).trans (F.map_lower i 1))
    refine ⟨b, fun u => hb ▸ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [hgd, g₀, hΨC₁ 1 _ (mem_range_self _), (h.eq_one_iff _).2 (mem_range_self _)]
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have := sub_eq_sub_of_exp_eq isPreconnected_univ (P := fun t => g (F.lower i (Circle.exp t)))
        (Q := fun _ => 0) ((hg₀.comp (hΨ.comp (by fun_prop)).continuousOn
          fun p hp => hΨC₂ 1 p hp).comp_continuous
          ((F.lower_isSmoothEmbedding i).contMDiff.continuous.comp Circle.exp.continuous)
            fun t => disjoint_left.1 (F.lower_disjoint hi) (mem_range_self _)).continuousOn
        continuousOn_const (fun t _ => by rw [hfg, F.map_lower, Circle.exp_zero]) (mem_univ 0)
        (mem_univ θ)
      rw [Circle.exp_zero] at this
      linarith
  choose b hb using hb
  refine ⟨g, b, hb, fun {c a} hc ha => ?_⟩
  obtain ⟨L, hL⟩ := exists_isCircleLift F.map hc
  obtain ⟨L₀, hL₀, -, h0⟩ := exists_lift_sub_eq (hR.comp A.continuous) hg₀ (fun _ => rfl) hΨ hΨ0
    hΨC₁ hΨC₂ (hc.comp Circle.exp.continuous) hL.1 fun s => (hL.2 s).trans (hfg _).symm
  refine ⟨((hL.1.sub hL₀).add (hr.comp ha.1)).congr fun s => ?_, fun s => ?_⟩
  · have h1 := h0 s
    simp only [comp_apply, g₀, ← ha.2 s, coreLevel_exp_eq_sub, hrn] at h1
    simp only [Pi.add_apply, Pi.sub_apply, comp_apply, hgd, g₀]
    linarith
  · rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hfg]

/-- **Lifts along level circles.**  Cut at the longitude, the sum of their values at a tuple is the
sum over its points of one function.  On the lower circles this function is a constant, less one
turn at negative angles. -/
theorem IsFrameAngle.exists_levelLifts (h : IsFrameAngle F i₀ A)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) :
    ∃ (φ : S → ℝ) (b : Fin d → ℤ), (∀ i u, φ (F.lower i u) =
        (b i - if coreLevel F.s₀ (A (F.lower i u)) < 0 then 1 else 0 : ℤ) * (2 * π)) ∧
      ∀ {k : ℝ → ℝ} {V : Fin d → Circle → S}, IsLevelFamily F A k V →
        ∃ H : Fin d → ℝ → ℝ, (∀ j, IsCircleLift F.map (V j) (H j)) ∧
          (∀ j s, H j (s + 2 * π) = H j s + F.coreDegree j * (2 * π)) ∧
          ∀ τ : Fin d → Circle, τ F.μ ≠ Circle.exp F.s₀ →
            pointSum V (fun j => cutLift (H j) (F.coreDegree j) F.s₀)
              (SymmetricProductSpace.mk fun j => V j (τ j)) = ∑ j, φ (V j (τ j)) + 2 * π := by
  have hπ := Real.two_pi_pos
  obtain ⟨g, b, hb, hlift⟩ := h.exists_argument
  refine ⟨fun p => g p + ⌊coreLevel F.s₀ (A p) / (2 * π)⌋ * (2 * π), b, fun i u => ?_,
    fun {k V} hV => ?_⟩
  · obtain ⟨h1, h2⟩ := coreLevel_mem F.s₀ (A (F.lower i u))
    have h3 := h.s₀_mem
    simp only [hb]
    split_ifs with h4
    · rw [show ⌊coreLevel F.s₀ (A (F.lower i u)) / (2 * π)⌋ = -1 from
        Int.floor_eq_iff.2 ⟨by rw [le_div_iff₀ hπ]; push_cast; linarith [h3.1],
          by rw [div_lt_iff₀ hπ]; push_cast; linarith⟩]
      push_cast
      ring
    · rw [Int.floor_eq_zero_iff.2 ⟨div_nonneg (not_lt.1 h4) hπ.le, by
        rw [div_lt_one hπ]; exact h2.le.trans_lt h3.2⟩]
      simp
  have hc : ∀ j, Continuous (V j) := hV.isCurveFamily.continuous
  -- the angles along the circles
  have hang : ∀ j, ∃ a, IsCircleLift A (V j) a ∧
      (∀ s, a (s + 2 * π) = a s + F.coreDegree j * (2 * π)) ∧
      ∀ s ∈ Ico (F.s₀ - 2 * π) F.s₀, (j = F.μ → s ≠ F.s₀ - 2 * π) →
        a s = coreLevel F.s₀ (A (V j (Circle.exp s))) := fun j => by
    have hcont : ∀ s, A (V j (Circle.exp s)) ≠ Circle.exp F.s₀ →
        ContinuousAt (fun s => coreLevel F.s₀ (A (V j (Circle.exp s)))) s := fun s hs =>
      ((continuousOn_coreLevel_compl F.s₀).continuousAt (isOpen_compl_singleton.mem_nhds hs)).comp
        (f := fun s => A (V j (Circle.exp s)))
        (A.continuous.comp ((hc j).comp Circle.exp.continuous)).continuousAt
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨a, ha⟩ := exists_isCircleLift A (hc F.μ)
      have hne : ∀ s ∈ Ioo (F.s₀ - 2 * π) F.s₀, A (V F.μ (Circle.exp s)) ≠ Circle.exp F.s₀ :=
        fun s hs h' => by
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hV.eq_of_mem_long _ (hE _ h'))
          have h1 : (-1 : ℝ) < m := by nlinarith [hs.1]
          have h2 : (m : ℝ) < 0 := by nlinarith [hs.2]
          have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
          have h2' : m < 0 := by exact_mod_cast h2
          omega
      have hmid : F.s₀ - π ∈ Ioo (F.s₀ - 2 * π) F.s₀ := ⟨by linarith, by linarith⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((ha.2 (F.s₀ - π)).trans (exp_coreLevel F.s₀ _).symm)
      refine ⟨fun s => a s - m * (2 * π), ⟨ha.1.sub continuous_const, fun s => ?_⟩, fun s => ?_,
        fun s hs h0 => ?_⟩
      · rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, ha.2]
      · simp only [hV.degree a ha, WindingFrame.coreDegree, if_pos, Int.cast_one]
        ring
      · have := sub_eq_sub_of_exp_eq isPreconnected_Ioo ha.1.continuousOn
          (fun s hs => (hcont s (hne s hs)).continuousWithinAt)
          (fun s _ => (ha.2 s).trans (exp_coreLevel F.s₀ _).symm) hmid
          (b := s) ⟨lt_of_le_of_ne hs.1 (h0 rfl).symm, hs.2⟩
        linarith
    · refine ⟨fun s => coreLevel F.s₀ (A (V j (Circle.exp s))), ⟨continuous_iff_continuousAt.2
        fun s => hcont s fun h' => hV.notMem_long j hj _ (hE _ h'), fun s => exp_coreLevel _ _⟩,
        fun s => ?_, fun s _ _ => rfl⟩
      simp only [Circle.exp_add_two_pi, WindingFrame.coreDegree, if_neg hj, Int.cast_zero, zero_mul,
        add_zero]
  choose a ha ha2 hlev using hang
  let H : Fin d → ℝ → ℝ := fun j s => g (V j (Circle.exp s)) + ⌊a j s / (2 * π)⌋ * (2 * π)
  have hdeg : ∀ j s, H j (s + 2 * π) = H j s + F.coreDegree j * (2 * π) := fun j s => by
    simp only [H, ha2, Circle.exp_add_two_pi]
    rw [add_div, mul_div_cancel_right₀ _ hπ.ne', Int.floor_add_intCast]
    push_cast
    ring
  refine ⟨H, fun j => hlift (hc j) (ha j), hdeg, fun τ hτ => ?_⟩
  have hs := fun j => coreLevel_mem F.s₀ (τ j)
  have hsμ : coreLevel F.s₀ (τ F.μ) ≠ F.s₀ - 2 * π := fun h' => hτ (by
    rw [← exp_coreLevel F.s₀ (τ F.μ), h', Circle.exp_sub_two_pi])
  rw [pointSum_eq hV.isCurveFamily.injective hV.isCurveFamily.disjoint
    (fun j => periodic_cutLift (hdeg j) F.s₀) (s := fun j => coreLevel F.s₀ (τ j))
    (congrArg _ (funext fun j => by rw [exp_coreLevel])),
    Finset.sum_congr rfl fun j _ => show cutLift (H j) (F.coreDegree j) F.s₀ _ =
      (g (V j (τ j)) + ⌊coreLevel F.s₀ (A (V j (τ j))) / (2 * π)⌋ * (2 * π)) +
        if j = F.μ then 2 * π else 0 from ?_, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]
  have h1 := hlev j _ (hs j) fun hj => hj ▸ hsμ
  rw [exp_coreLevel] at h1
  simp only [cutLift, H, exp_coreLevel, h1]
  rw [show ⌊(coreLevel F.s₀ (τ j) - F.s₀) / (2 * π)⌋ = -1 from
    Int.floor_eq_iff.2 ⟨by rw [le_div_iff₀ hπ]; push_cast; linarith [(hs j).1],
      by rw [div_lt_iff₀ hπ]; push_cast; linarith [(hs j).2]⟩, WindingFrame.coreDegree]
  split_ifs <;> push_cast <;> ring

/-- **The label of a generator** of level circles counts its points at negative angles. -/
theorem IsLevelFamily.sum_eq_sub_lowerCount (hV : IsLevelFamily F A k V) {φ : S → ℝ}
    {b : Fin d → ℤ} (hφ : ∀ i u, φ (F.lower i u) =
      (b i - if coreLevel F.s₀ (A (F.lower i u)) < 0 then 1 else 0 : ℤ) * (2 * π))
    {τ : Fin d → Circle} (hτ : IsCrossingTuple (range ∘ F.lower) V τ) :
    τ F.μ ≠ Circle.exp F.s₀ ∧
      ∑ j, φ (V j (τ j)) = (∑ i, b i - lowerCount F A V τ : ℤ) * (2 * π) := by
  obtain ⟨e, he⟩ := hτ
  refine ⟨fun h' => F.notMem_lower hV.height_lt (mem_iUnion.2 ⟨e F.μ, ?_⟩), ?_⟩
  · rw [← hV.self_exp, ← h']
    exact he F.μ
  · rw [Finset.sum_congr rfl fun j _ => show φ (V j (τ j)) = (b (e j) -
      if coreLevel F.s₀ (A (V j (τ j))) < 0 then 1 else 0 : ℤ) * (2 * π) by
        obtain ⟨z, hz⟩ := he j
        rw [← hz, hφ], ← Finset.sum_mul, ← Int.cast_sum, Finset.sum_sub_distrib,
      Equiv.sum_comp e b, Finset.sum_boole]
    rfl

variable [RiemannSurface S]

/-- The cores are level. -/
theorem IsFrameAngle.isLevelFamily_core (h : IsFrameAngle F i₀ A) :
    IsLevelFamily F A 0 F.core where
  isCurveFamily := F.isCurveFamily_core
  notMem_long j hj u := fun ⟨v, hv⟩ => by
    obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    exact F.long_notMem_band j (s, 0) v hj (by simp) (hv.trans hs)
  eq_of_mem_long u := fun ⟨v, hv⟩ => by
    obtain ⟨s, rfl, hs⟩ := F.exists_core_eq F.μ u
    obtain ⟨-, m, hm⟩ := F.eq_of_long_eq (p := (s, 0)) (by simp) (hv.trans hs)
    exact Circle.exp_eq_exp.2 ⟨m, le_antisymm (sub_le_iff_le_add'.1 hm.le)
        (le_sub_iff_add_le'.1 hm.ge)⟩
  eventually_eq := Eventually.of_forall fun s => F.core_exp F.μ s
  differentiableAt := differentiableAt_const _
  height_lt := by simp
  degree H hH s := by
    have := hH.sub_eq_sub (H' := id) ⟨continuous_id, fun θ => (h.core_self _).symm⟩ s (s + 2 * π)
    simp only [id] at this
    linarith

/-- **Across the circle of the meridian** a function on the regions changes along the longitude by
its jump. -/
theorem IsLevelFamily.sub_eq_of_hasJump (hV : IsLevelFamily F A k V) (hW : IsLevelFamily F A l W)
    {g : S → ℤ} {C : Set S} (hC : C = circleSet F.lower ∪ (circleSet V ∪ circleSet W))
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u) {a b : ℝ}
    (hk : k F.s₀ ∈ Ioo a b) (hl : l F.s₀ ∉ Icc a b) (ha : -1 < a) (hb : b < 1) {N : ℤ}
    (hN : HasJump g (V F.μ) F.s₀ N) :
    g (F.band F.μ (F.s₀, b)) - g (F.band F.μ (F.s₀, a)) = N := by
  have hfam := hV.isCurveFamily
  have hcl : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) := fun hc =>
    isClosed_iUnion_of_finite hc.isClosed_range
  have hGc : Continuous fun t => F.band F.μ (F.s₀, t) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  have habs : ∀ t ∈ Icc a b, |t| < 1 := fun t ht =>
    abs_lt.2 ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hlow : ∀ t ∈ Icc a b, F.band F.μ (F.s₀, t) ∉ circleSet F.lower := fun t ht =>
    F.notMem_lower (habs t ht)
  have hoffW : ∀ t ∈ Icc a b, F.band F.μ (F.s₀, t) ∉ circleSet W := fun t ht h =>
    hl (hW.eq_of_band_mem (habs t ht) h ▸ ht)
  have hoff : ∀ t ∈ Icc a b, t ≠ k F.s₀ → F.band F.μ (F.s₀, t) ∉ C := fun t ht hne h => by
    rw [hC] at h
    rcases h with h | h | h
    exacts [hlow t ht h, hne (hV.eq_of_band_mem (habs t ht) h), hoffW t ht h]
  -- the two sides
  have hconst : ∀ I ⊆ Icc a b, IsPreconnected I → k F.s₀ ∉ I → ∀ s ∈ I, ∀ t ∈ I,
      g (F.band F.μ (F.s₀, s)) = g (F.band F.μ (F.s₀, t)) := fun I hI hIc hI0 s hs t ht => by
    have hsub : (fun t => F.band F.μ (F.s₀, t)) '' I ⊆ Cᶜ := by
      rintro _ ⟨r, hr, rfl⟩
      exact hoff r (hI hr) fun e => hI0 (e ▸ hr)
    exact hg _ (hsub ⟨t, ht, rfl⟩) _ ((hIc.image _ hGc.continuousOn).subset_connectedComponentIn
      ⟨t, ht, rfl⟩ hsub ⟨s, hs, rfl⟩)
  set p := F.band F.μ (F.s₀, k F.s₀)
  have hpt : V F.μ (Circle.exp F.s₀) = p := hV.self_exp
  obtain ⟨τ, hτ0, h1, h2⟩ : ∃ τ > 0, a ≤ k F.s₀ + -τ ∧ k F.s₀ + τ ≤ b :=
    ⟨min (b - k F.s₀) (k F.s₀ - a), lt_min (sub_pos.2 hk.2) (sub_pos.2 hk.1),
      by linarith [min_le_right (b - k F.s₀) (k F.s₀ - a)],
      le_sub_iff_add_le'.1 (min_le_left (b - k F.s₀) (k F.s₀ - a))⟩
  have hd : HasDerivAt (fun t : ℝ => chartAt ℂ p (F.band F.μ (F.s₀, k F.s₀ + t)))
      (Isotopy.bandDeriv (F.band F.μ) (F.s₀, k F.s₀) (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀, k F.s₀)).comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) F.s₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add (k F.s₀)))
      (by simp)
  have hsgn : 0 < (conj (coordVelocity (V F.μ) p (Circle.exp F.s₀)) *
      Isotopy.bandDeriv (F.band F.μ) (F.s₀, k F.s₀) (0, 1)).im := by
    have hv : coordVelocity (V F.μ) p (Circle.exp F.s₀) =
        Isotopy.bandDeriv (F.band F.μ) (F.s₀, k F.s₀) (1, deriv k F.s₀) := by
      rw [← hpt, show coordVelocity (V F.μ) (V F.μ (Circle.exp F.s₀)) (Circle.exp F.s₀) =
        velocity (V F.μ) (Circle.exp F.s₀) from tangentCoordChange_self (mem_extChartAt_source _)]
      exact (F.isBand F.μ).velocity_eq (hfam.contMDiff F.μ) (q := fun s => (s, k s))
        ((hasDerivAt_id _).prodMk hV.differentiableAt.hasDerivAt) hV.eventually_eq
    have h := F.band_pos F.μ (F.s₀, k F.s₀) hV.height_lt
    rw [hv, show ((1 : ℝ), deriv k F.s₀) = (1, 0) + deriv k F.s₀ • (0, 1) by simp, map_add,
      map_smul, map_add, Complex.real_smul, map_mul, Complex.conj_ofReal, add_mul, Complex.add_im,
      mul_assoc, Complex.im_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im,
      mul_zero, add_zero, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [signedArea] at h
    calc (0 : ℝ) < _ := h
      _ = _ := by rw [neg_mul, ← sub_eq_add_neg]; rfl
  have key := (HS.sub_eq_of_crossing_path (C := C) (hC ▸ (hcl F.isCurveFamily_lower).union
    ((hcl hfam).union (hcl hW.isCurveFamily))) hg (hfam.injective F.μ) (hfam.contMDiff F.μ)
    (hfam.velocity_ne_zero F.μ) hN ?_ (x₀ := p) (hpt ▸ mem_chart_source ℂ _)
    (τ := τ) (σ := fun t => F.band F.μ (F.s₀, k F.s₀ + t)) hτ0 (hGc.comp (by fun_prop)).continuousOn
    (by simp only [add_zero, hpt, p]) (fun t ht h0 => hoff _ ⟨h1.trans (add_le_add le_rfl ht.1),
      (add_le_add le_rfl ht.2).trans h2⟩ (by simpa using h0)) hd).1 hsgn
  · rw [← key, hconst (Icc (k F.s₀ + τ) b) (Icc_subset_Icc (by linarith [hk.1]) le_rfl)
      isPreconnected_Icc (fun h' => h'.1.not_gt (lt_add_of_pos_right _ hτ0)) b (right_mem_Icc.2 h2)
          (k F.s₀ + τ)
      (left_mem_Icc.2 h2), hconst (Icc a (k F.s₀ + -τ)) (Icc_subset_Icc le_rfl (by linarith [hk.2]))
      isPreconnected_Icc (fun h' => h'.2.not_gt (add_lt_of_le_of_neg le_rfl (neg_lt_zero.2 hτ0))) a
          (left_mem_Icc.2 h1) (k F.s₀ + -τ)
      (right_mem_Icc.2 h1)]
  · rw [hpt]
    have hp : p ∉ circleSet F.lower ∪ circleSet W ∪
        ⋃ j ∈ ({F.μ}ᶜ : Set (Fin d)), range (V j) := by
      rintro ((h | h) | h)
      · exact hlow _ (Ioo_subset_Icc_self hk) h
      · exact hoffW _ (Ioo_subset_Icc_self hk) h
      · obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 h
        exact hV.notMem_long j hj u ⟨_, (F.isRadius.apply_exp _ hV.height_lt).trans hu.symm⟩
    filter_upwards [(((hcl F.isCurveFamily_lower).union (hcl hW.isCurveFamily)).union
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        hfam.isClosed_range j)).isOpen_compl.mem_nhds hp] with y hy hyC
    rw [hC] at hyC
    rcases hyC with h | h | h
    · exact absurd (Or.inl (Or.inl h)) hy
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hjμ : j = F.μ
      · exact hjμ ▸ hj
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hjμ, hj⟩)) hy
    · exact absurd (Or.inl (Or.inr h)) hy

section Triangle

variable [Nonempty S] {τ σ : Fin d → Circle} {x y v : SymmetricProductSpace S d} {t : ℝ}

/-- **The change along a triangle.**  From a generator over `τ` to one over `σ` the number of points
at negative angles changes as the domain does along the longitude. -/
theorem IsFrameAngle.lowerCount_add_eq (h : IsFrameAngle F i₀ A)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) (hV : IsLevelFamily F A k V)
    (hk : k F.s₀ ≠ 0) (ht : |k F.s₀| < t) (ht1 : t < 1)
    (hτ : IsCrossingTuple (range ∘ F.lower) V τ) (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hx : SymmetricProductSpace.mk (fun j => V j (τ j)) = x)
    (hv : SymmetricProductSpace.mk (fun j => F.core j (σ j)) = v)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ V)) (torus (range ∘ F.core))
      x y v u) {g : S → ℤ}
    (hgu : ∀ w, w ∉ circleSet F.lower → w ∉ circleSet V → w ∉ circleSet F.core →
      HasWindingAt w u (g w)) (hg : HS.IsTriangleDomain F.lower V F.core x y v g) :
    lowerCount F A F.core σ + g (F.band F.μ (F.s₀, t)) =
      lowerCount F A V τ + g (F.band F.μ (F.s₀, -t)) := by
  have ht0 : 0 < t := (abs_nonneg _).trans_lt ht
  have hC := h.isLevelFamily_core
  obtain ⟨φ, b, hφ, hL⟩ := h.exists_levelLifts hE
  obtain ⟨HV, hV1, hV2, hV3⟩ := hL hV
  obtain ⟨HC, hC1, hC2, hC3⟩ := hL hC
  obtain ⟨s, s', hys, -, hjV⟩ := hg.upper
  obtain ⟨r, r', -, hyr, hjC⟩ := hg.third
  -- the points on the longitude
  have hVq : V F.μ (Circle.exp F.s₀) ∉ circleSet F.lower ∪ circleSet F.core := by
    rw [hV.self_exp]
    rintro (h' | h')
    · exact F.notMem_lower hV.height_lt h'
    · exact F.notMem_core hV.height_lt hk h'
  have hCq : F.core F.μ (Circle.exp F.s₀) ∉ circleSet F.lower ∪ circleSet V := by
    rw [F.core_exp]
    rintro (h' | h')
    · exact F.notMem_lower (by simp) h'
    · exact hk (hV.eq_of_band_mem (by simp) h').symm
  -- the jumps there
  have hcon : ∀ {C : Set S}, C = circleSet F.lower ∪ circleSet V ∪ circleSet F.core →
      ∀ w ∈ Cᶜ, ∀ w' ∈ connectedComponentIn Cᶜ w, g w' = g w := by
    rintro C rfl
    have := hg.const
    rwa [Set.sdiff_sdiff, ← compl_eq_univ_sdiff] at this
  have hjumps : g (F.band F.μ (F.s₀, t)) - g (F.band F.μ (F.s₀, -t)) =
      crossCount F.s₀ (s F.μ) (s' F.μ) + crossCount F.s₀ (r F.μ) (r' F.μ) := by
    have h1 := fun a b => hV.sub_eq_of_hasJump hC (a := a) (b := b) rfl
      (hcon (union_assoc _ _ _).symm) (N := crossCount F.s₀ (s F.μ) (s' F.μ))
    have h2 := fun a b => hC.sub_eq_of_hasJump hV (a := a) (b := b) rfl
      (hcon (by rw [union_comm (circleSet F.core), union_assoc]))
      (N := crossCount F.s₀ (r F.μ) (r' F.μ))
    simp only [Pi.zero_apply] at h1 h2
    have h3 := abs_lt.1 ht
    rcases hk.lt_or_gt with hk | hk
    · have h4 := h1 (-t) (k F.s₀ / 2) ⟨h3.1, by linarith⟩ (fun h' => h'.2.not_gt
        ((div_lt_iff₀ zero_lt_two).2 (hk.trans_le (by norm_num))))
        (neg_lt_neg ht1) (by linarith) (hjV F.μ F.s₀ hVq)
      have h5 := h2 (k F.s₀ / 2) t ⟨(div_lt_iff₀ zero_lt_two).2 (hk.trans_le (by norm_num)), ht0⟩
          (fun h' => by linarith [h'.1])
        (by linarith) ht1 (hjC F.μ F.s₀ hCq)
      linarith
    · have h4 := h1 (k F.s₀ / 2) t ⟨half_lt_self hk, h3.2⟩ (fun h' => h'.1.not_gt
        (div_pos hk zero_lt_two))
        ((lt_div_iff₀ zero_lt_two).2 (lt_of_le_of_lt (by norm_num) hk)) ht1 (hjV F.μ F.s₀ hVq)
      have h5 := h2 (-t) (k F.s₀ / 2) ⟨neg_lt_zero.2 (hk.le.trans_lt h3.2), div_pos hk zero_lt_two⟩
          (fun h' => h'.2.not_gt
          (half_lt_self hk))
        (neg_lt_neg ht1) (by linarith) (hjC F.μ F.s₀ hCq)
      linarith
  -- the labels
  have hy : pointSum F.core (fun j => cutLift (HC j) (F.coreDegree j) F.s₀) y =
      pointSum V (fun j => cutLift (HV j) (F.coreDegree j) F.s₀) y := by
    obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hys.trans hyr.symm)
    have he' : ∀ j, F.core j (Circle.exp (r' j)) = V (e j) (Circle.exp (s (e j))) :=
      congrFun he
    rw [← hyr, hC3 (fun j => Circle.exp (r' j)) fun h' => ?_, hyr, ← hys,
      hV3 (fun j => Circle.exp (s j)) fun h' => ?_,
      ← Equiv.sum_comp e fun j => φ (V j (Circle.exp (s j)))]
    · simp only [he']
    · refine hVq (Or.inr (mem_iUnion.2 ⟨e.symm F.μ, Circle.exp (r' (e.symm F.μ)), ?_⟩))
      rw [he', e.apply_symm_apply, h']
    · exact hCq (Or.inr (mem_iUnion.2 ⟨e F.μ, Circle.exp (s (e F.μ)), by rw [← he', h']⟩))
  have key := triangle_label_identity F.isCurveFamily_lower hV.isCurveFamily hC.isCurveFamily hu
    (fun w h1 h2 h3 => hgu w h1 h2 h3) F.map_lower hV1 hC1 hV2 hC2 (fun _ => F.s₀) (fun _ => F.s₀)
    (fun _ => crossCount F.s₀ (s F.μ) (s' F.μ)) (fun _ => crossCount F.s₀ (r F.μ) (r' F.μ))
    (fun j hj i => ?_) (fun j hj i => ?_) (fun j hj => ?_) fun j hj => ?_
  · obtain ⟨hτμ, hτs⟩ := hV.sum_eq_sub_lowerCount hφ hτ
    obtain ⟨hσμ, hσs⟩ := hC.sum_eq_sub_lowerCount hφ hσ
    rw [hy, ← hx, ← hv, hV3 τ hτμ, hC3 σ hσμ, hτs, hσs] at key
    simp only [WindingFrame.coreDegree, ite_mul, one_mul, zero_mul, ← Int.cast_add,
      ← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at key
    have h1 : ((lowerCount F A F.core σ + g (F.band F.μ (F.s₀, t)) : ℤ) : ℝ) =
        (lowerCount F A V τ + g (F.band F.μ (F.s₀, -t)) : ℤ) := by
      refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
      rw [show g (F.band F.μ (F.s₀, t)) = g (F.band F.μ (F.s₀, -t)) +
        (crossCount F.s₀ (s F.μ) (s' F.μ) + crossCount F.s₀ (r F.μ) (r' F.μ)) by linarith]
      push_cast at key ⊢
      linarith
    exact_mod_cast h1
  · obtain rfl : j = F.μ := by_contra fun hne => hj (if_neg hne)
    exact ⟨fun h' => hVq (Or.inl (mem_iUnion.2 ⟨i, h'⟩)),
      fun h' => hVq (Or.inr (mem_iUnion.2 ⟨i, h'⟩))⟩
  · obtain rfl : j = F.μ := by_contra fun hne => hj (if_neg hne)
    exact ⟨fun h' => hCq (Or.inl (mem_iUnion.2 ⟨i, h'⟩)),
      fun h' => hCq (Or.inr (mem_iUnion.2 ⟨i, h'⟩))⟩
  · obtain rfl : j = F.μ := by_contra fun hne => hj (if_neg hne)
    exact hjV F.μ F.s₀ hVq
  · obtain rfl : j = F.μ := by_contra fun hne => hj (if_neg hne)
    exact hjC F.μ F.s₀ hCq

/-- **Triangles to the least generator.**  Let the points of a generator of the lower circles and
the level circles off the meridian be in the lower half of the circle.  A triangle with a
non-negative domain that vanishes on the longitude above the meridian leads from it to the least
generator. -/
theorem IsFrameAngle.eq_of_triangle (h : IsFrameAngle F i₀ A) (hs₀ : F.s₀ < π)
    (hE : ∀ p, A p = Circle.exp F.s₀ → p ∈ range F.long) {c : Fin d → Circle}
    (hc : IsLeastTuple F A c) (hV : IsLevelFamily F A k V) (hk : k F.s₀ ≠ 0) (ht : |k F.s₀| < t)
    (ht1 : t < 1) (hτ : IsCrossingTuple (range ∘ F.lower) V τ)
    (hτA : ∀ j, j ≠ F.μ → (A (V j (τ j)) : ℂ).im < 0)
    (hx : SymmetricProductSpace.mk (fun j => V j (τ j)) = x)
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ V)) (torus (range ∘ F.core)) x y v)
    (hpos : ∀ p ∉ circleSet F.lower ∪ circleSet V ∪ circleSet F.core, ∀ n,
      IsTriangleMultiplicity p ψ n → 0 ≤ n)
    (h0 : IsTriangleMultiplicity (F.band F.μ (F.s₀, t)) ψ 0) :
    v = SymmetricProductSpace.mk fun j => F.core j (c j) := by
  have hπ := Real.pi_pos
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u, hu⟩ := u
  obtain ⟨g, hgu, hg⟩ := HS.exists_isTriangleDomain F.isCurveFamily_lower hV.isCurveFamily
    F.isCurveFamily_core hu
  have hmk := mk_torusParam hv.2
  set σ := torusParam F.core v
  have hσ : IsCrossingTuple (range ∘ F.lower) F.core σ := mk_mem_torus_iff.1 (hmk.symm ▸ hv.1)
  have ht0 : 0 < t := (abs_nonneg _).trans_lt ht
  -- the domain on the longitude
  have hoff : ∀ r : ℝ, |r| = t →
      F.band F.μ (F.s₀, r) ∉ circleSet F.lower ∪ circleSet V ∪ circleSet F.core := fun r hr => by
    rintro ((h' | h') | h')
    · exact F.notMem_lower (hr ▸ ht1) h'
    · rw [← hV.eq_of_band_mem (hr ▸ ht1) h', hr] at ht
      exact ht.false
    · exact F.notMem_core (hr ▸ ht1) (abs_pos.1 (hr ▸ ht0)) h'
  have hmult : ∀ r : ℝ, |r| = t → ∀ n, IsTriangleMultiplicity (F.band F.μ (F.s₀, r))
      (Quot.mk _ ⟨u, hu⟩) n ↔ n = g (F.band F.μ (F.s₀, r)) := fun r hr n => by
    have hp := hoff r hr
    have h1 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.lower i) :=
      fun i h' => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h'⟩)))
    have h2 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (V i) :=
      fun i h' => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h'⟩)))
    have h3 : ∀ i, F.band F.μ (F.s₀, r) ∉ range (F.core i) :=
      fun i h' => hp (Or.inr (mem_iUnion.2 ⟨i, h'⟩))
    have h4 := (isTriangleMultiplicity_mk_iff (a := range ∘ F.lower) (b := range ∘ V)
      (c := range ∘ F.core) h1 h2 h3 hu).2 (hgu _ (fun h' => hp (Or.inl (Or.inl h')))
        (fun h' => hp (Or.inl (Or.inr h'))) fun h' => hp (Or.inr h'))
    exact ⟨fun hn => (existsUnique_isTriangleMultiplicity (a := range ∘ F.lower) (b := range ∘ V)
      (c := range ∘ F.core) h1 h2 h3 _).unique hn h4, fun hn => hn ▸ h4⟩
  have habove := (hmult t (abs_of_pos ht0) 0).1 h0
  have hbelow := hpos _ (hoff (-t) (by rw [abs_neg, abs_of_pos ht0])) _
    ((hmult (-t) (by rw [abs_neg, abs_of_pos ht0]) _).2 rfl)
  have key := h.lowerCount_add_eq hE hV hk ht ht1 hτ hσ hx hmk hu hgu hg
  -- the levels in the lower half of the circle
  have hneg : ∀ z : Circle, (z : ℂ).im < 0 → coreLevel F.s₀ z = Complex.arg z ∧
      Complex.arg z < 0 := fun z hz => by
    have h1 := Complex.arg_neg_iff.2 hz
    have h2 := Complex.neg_pi_lt_arg (z : ℂ)
    refine ⟨?_, h1⟩
    conv_lhs => rw [← Circle.exp_arg z]
    exact coreLevel_exp ⟨by linarith, h1.le.trans_lt h.s₀_mem.1⟩
  have hcore : ∀ j, j ≠ F.μ → ∀ u, coreLevel F.s₀ (A (F.core j u)) < 0 →
      (A (F.core j u) : ℂ).im < 0 := fun j hj u hu => by
    have hcc := (F.isSmoothEmbedding_core j).contMDiff.continuous.comp Circle.exp.continuous
    have hne : ∀ u, A (F.core j u) ≠ Circle.exp F.s₀ := fun u h' =>
      h.isLevelFamily_core.notMem_long j hj u (hE _ h')
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have h1 := sub_eq_sub_of_exp_eq isPreconnected_univ
      (P := fun s => coreLevel F.s₀ (A (F.core j (Circle.exp s))))
      (Q := fun s => Complex.arg (A (F.core j (Circle.exp s))))
      ((continuousOn_coreLevel_compl F.s₀).comp_continuous (A.continuous.comp hcc)
        fun s => hne _).continuousOn
      (continuous_iff_continuousAt.2 fun s =>
        (Complex.continuousAt_arg (mem_slitPlane_of_ne (h.core_ne j hj _))).comp
          (f := fun s : ℝ => (A (F.core j (Circle.exp s)) : ℂ)) (continuous_subtype_val.comp
            (A.continuous.comp hcc)).continuousAt).continuousOn
      (fun s _ => (exp_coreLevel _ _).trans (Circle.exp_arg _).symm)
      (mem_univ (Complex.arg (c j))) (mem_univ s)
    rw [Circle.exp_arg, (hneg _ (hc.im_neg j hj)).1, sub_self] at h1
    exact Complex.arg_neg_iff.1 ((sub_nonneg.1 h1.ge).trans_lt hu)
  -- all points are at negative angles
  have hσμ : ¬coreLevel F.s₀ (A (F.core F.μ (σ F.μ))) < 0 := fun h' => by
    obtain ⟨e, he⟩ := hσ
    obtain ⟨h1, h2⟩ := coreLevel_mem F.s₀ (σ F.μ)
    rw [h.core_self] at h'
    have h3 := F.core_self_mem_iff.1 (he F.μ)
    exact h.notMem_level _ _ ⟨lt_of_le_of_ne h1 fun e' =>
      F.level_ne _ h3 (-2) (by rw [← e']; push_cast; ring), h'⟩ h3
  have hσA : ∀ j, j ≠ F.μ → (A (F.core j (σ j)) : ℂ).im < 0 := fun j hj => by
    have hle : (Finset.univ.filter fun j => j ≠ F.μ).card ≤ lowerCount F A V τ :=
      Finset.card_le_card fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [(hneg _ (hτA j hj)).1]
        exact (hneg _ (hτA j hj)).2
    have h1 := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun j =>
      coreLevel F.s₀ (A (F.core j (σ j))) < 0) (t := Finset.univ.filter fun j => j ≠ F.μ)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rintro rfl
        exact hσμ hj) (hle.trans (by
          have : lowerCount F A V τ ≤ lowerCount F A F.core σ := by omega
          exact this))
    have h2 : j ∈ Finset.univ.filter fun j => j ≠ F.μ := by simpa using hj
    rw [← h1] at h2
    exact hcore j hj _ (Finset.mem_filter.1 h2).2
  rw [← hmk]
  refine congrArg _ (funext fun j => congrArg _ ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [h.apply_eq_one hσ hσA, h.apply_eq_one hc.isCrossingTuple hc.im_neg]
  · obtain ⟨e, he⟩ := hσ
    exact hc.eq_of_im_neg j hj (e j) _ (he j) (hσA j hj)

end Triangle

end FurtherProofs.ContactClass

end
