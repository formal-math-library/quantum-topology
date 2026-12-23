/-
Sections with poles at one orbit, and their smooth families.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.SmoothNear

/-!
# Sections with poles at one orbit

A factor of automorphy describes a holomorphic bundle over the quotient of the half-plane by a
cocompact group.  We consider its sections with poles of bounded order at one point of the quotient.

## Main definitions

* `LaszloRoute.IsSmoothPolar`: smooth families of functions with poles at one orbit.
* `LaszloRoute.IsPolarSection`: the sections with a pole of order at most `n`.
* `LaszloRoute.IsPolarFamily`: their smooth families.

## Main results

* `LaszloRoute.exists_radius`: a disc that is disjoint from its translates.
* `LaszloRoute.IsPolePart.isSmoothPolar_average`: averages of functions with a pole.
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff

namespace LaszloRoute

/-- Holomorphic functions on a disc that agree off its centre agree. -/
theorem eqOn_ball_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ} {g g' : ℂ → V}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hg' : DifferentiableOn ℂ g' (Metric.ball 0 r))
    (h : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → g s = g' s) :
    EqOn g g' (Metric.ball 0 r) := fun s hs => by
  rcases eq_or_ne s 0 with rfl | h0
  swap
  · exact h s hs h0
  have hc := Metric.isOpen_ball.mem_nhds hs
  refine tendsto_nhds_unique ((hg.differentiableAt hc).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) ((((hg'.differentiableAt hc).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)).congr' ?_) (l := 𝓝[≠] 0)
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with t ht h0 using (h t ht h0).symm

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A]

/-- A family of functions that is smooth, in the parameter and the point together, but for poles of
order at most `n` at the orbit of `q`: on the disc of radius `r` the functions `G` are the products
with `s ^ n`. -/
structure IsSmoothPolar (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (q : ℂ) (r : ℝ) (n : ℕ)
    (F G : E → ℂ → A) : Prop where
  isSmoothNear : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → IsSmoothNear R x₀ F z
  isSmoothNear_disc : ∀ s ∈ Metric.ball (0 : ℂ) r, IsSmoothNear R x₀ G s
  eq_smul : ∀ᶠ x in 𝓝[R] x₀, ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → G x s = s ^ n • F x (q + s)

/-- The automorphic function `f` is holomorphic off the orbit of `q` and has there a pole of order
at most `n`: on the disc of radius `r` its product with `s ^ n` is the holomorphic function `g`. -/
structure IsPolarSection (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (q : ℂ) (r : ℝ) (n : ℕ)
    (f g : ℂ → A) : Prop where
  isAutomorphic : IsAutomorphic ι j f
  differentiableAt : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) → DifferentiableAt ℂ f z
  differentiableOn : DifferentiableOn ℂ g (Metric.ball 0 r)
  eq_smul : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → g s = s ^ n • f (q + s)

/-- A family of sections with poles of order at most `n` at the orbit of `q` that is smooth at the
parameter `x₀`, in the parameter and the point together. -/
structure IsPolarFamily (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (j : Γ → E → ℂ → A) (q : ℂ)
    (r : ℝ) (n : ℕ) (F G : E → ℂ → A) : Prop extends IsSmoothPolar R x₀ ι q r n F G where
  eventually : ∀ᶠ x in 𝓝[R] x₀, IsPolarSection (ι x) (fun γ => j γ x) q r n (F x) (G x)

/-- The function on the disc is determined by the section. -/
theorem IsPolarSection.eqOn_ball {ι : Γ →* SL(2, ℝ)} {j j' : Γ → ℂ → A} {q : ℂ} {r : ℝ} {n : ℕ}
    {f g f' g' : ℂ → A} (h : IsPolarSection ι j q r n f g) (h' : IsPolarSection ι j' q r n f' g')
    (hf : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → f (q + s) = f' (q + s)) :
    EqOn g g' (Metric.ball 0 r) :=
  eqOn_ball_of_ne h.differentiableOn h'.differentiableOn fun s hs h0 => by
    rw [h.eq_smul s hs h0, h'.eq_smul s hs h0, hf s hs h0]

variable {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A}
  {q z : ℂ} {r : ℝ} {n : ℕ}

/-- **A disc that is disjoint from its translates**, for all parameters near the base point. -/
theorem exists_radius (h : IsFactorFamily R x₀ ι m j) (hq : q ∈ upperHalfPlaneSet)
    (hf : ∀ γ, moebius (ι x₀ γ) q = q → γ = 1) :
    ∃ r > 0, Metric.ball q r ⊆ upperHalfPlaneSet ∧ ∀ᶠ x in 𝓝[R] x₀,
      ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι x γ) w ∈ Metric.ball q r → γ = 1 := by
  classical
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := q))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hq)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hK hKU
  have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.ball q r ⊆ K := by
    obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (hKn rfl))
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr'
    exact (Metric.ball_subset_ball hr'.2.le).trans hrK
  have h1 : ∀ γ ∈ S.erase 1, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ Metric.ball q r,
      moebius (ι x γ) w ∉ Metric.ball q r := fun γ hγ => by
    have h2 : 0 < dist (m γ x₀ q) q := by
      rw [dist_pos, h.eq_moebius x₀ h.mem γ q hq]
      exact fun hn => Finset.ne_of_mem_erase hγ (hf γ hn)
    have h3 : ContinuousAt (fun y : E × ℂ => dist (m γ y.1 y.2) q) (x₀, q) :=
      (h.contDiffAt_moebius γ q hq).continuousAt.dist continuousAt_const
    obtain ⟨r, hr, h4⟩ := eventually_prod_univ (R := R)
      (nhdsWithin_le_nhds (h3.eventually (lt_mem_nhds (half_lt_self h2))))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr (half_pos h2)), h0] with r' hr' hrK
    filter_upwards [h4, self_mem_nhdsWithin] with x hx hxR w hw hn
    have h6 := hx w (Metric.ball_subset_ball (hr'.2.le.trans (min_le_left _ _)) hw)
    rw [h.eq_moebius x hxR γ w (hKU (hrK hw))] at h6
    exact (h6.trans hn).not_ge (hr'.2.le.trans (min_le_right _ _))
  obtain ⟨r, hrK, hrS, hr⟩ := (h0.and (((eventually_all_finset _).2 h1).and
    self_mem_nhdsWithin)).exists
  refine ⟨r, hr, hrK.trans hKU, ?_⟩
  filter_upwards [hS, (eventually_all_finset _).2 hrS] with x hxS hx w hw γ hγ
  by_contra hn
  exact hx γ (Finset.mem_erase.2 ⟨hn, hxS w (hrK hw) γ (hrK hγ)⟩) w hw hγ

/-- The points of such a disc other than the centre are not in the orbit of the centre. -/
theorem moebius_ne_of_mem_ball {ι : Γ →* SL(2, ℝ)} (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι γ) w ∈ Metric.ball q r → γ = 1)
    (hz : z ∈ Metric.ball q r) (hne : z ≠ q) (γ : Γ) : moebius (ι γ) z ≠ q := fun hγ => by
  have h1 := hr z hz γ (by
    rw [hγ]
    exact Metric.mem_ball_self (Metric.pos_of_mem_ball hz))
  rw [h1, map_one, moebius_one (hrU hz)] at hγ
  exact hne hγ

/-- Functions with support in one compact set of the half-plane that are smooth, in the parameter
and the point together, but for a pole of order at most `n` at `q`. -/
structure IsPolePart (x₀ : E) (q : ℂ) (n : ℕ) (V H : E → ℂ → A) : Prop where
  exists_isCompact : ∃ L, IsCompact L ∧ L ⊆ upperHalfPlaneSet ∧ ∀ x, ∀ y ∉ L, V x y = 0
  contDiffAt : ∀ y ≠ q, ContDiffAt ℝ ∞ (Function.uncurry V) (x₀, y)
  contDiffAt_mul : ∀ s, ContDiffAt ℝ ∞ (Function.uncurry H) (x₀, s)
  eq_smul : ∀ x, ∀ s ≠ 0, H x s = s ^ n • V x (q + s)

/-- One function with a pole as a constant family. -/
theorem isPolePart_const {V H : ℂ → A} {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet)
    (hVL : ∀ y ∉ L, V y = 0) (hV : ∀ y ≠ q, ContDiffAt ℝ ∞ V y) (hH : ContDiff ℝ ∞ H)
    (h : ∀ s ≠ 0, H s = s ^ n • V (q + s)) : IsPolePart x₀ q n (fun _ => V) fun _ => H where
  exists_isCompact := ⟨L, hL, hLU, fun _ => hVL⟩
  contDiffAt y hy := (hV y hy).comp (x₀, y) contDiffAt_snd
  contDiffAt_mul s := hH.contDiffAt.comp (x₀, s) contDiffAt_snd
  eq_smul _ := h

/-- `∂̄` of the average of a function with a pole. -/
theorem dzbar_average_eq {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {V D : ℂ → A} {L : Set ℂ}
    (h : IsProperCocompact ι) (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet)
    (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) (hVL : ∀ y ∉ L, V y = 0)
    (hV : ∀ y ≠ q, DifferentiableAt ℝ V y ∧ dzbar V y = D y) (hz : z ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι γ) z ≠ q) :
    dzbar (average ι j V) z = average ι (barFactor ι j) D z := by
  rw [dzbar_average h hL hLU (closure_minimal (fun y hy => by_contra fun hn => hy (hVL y hn))
    hL.isClosed) hjh hz fun γ => (hV _ (hne γ)).1]
  exact finsum_congr fun γ => by rw [(hV _ (hne γ)).2]

/-- The average of a function with a pole, multiplied with a power of the coordinate. -/
def averageMul (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (q : ℂ) (n : ℕ) (V H : ℂ → A) (s : ℂ) : A :=
  s ^ n • (average ι j V (q + s) - V (q + s)) + H s

/-- **Averages of functions with a pole.** -/
theorem IsPolePart.isSmoothPolar_average {V H : E → ℂ → A} (hV : IsPolePart x₀ q n V H)
    (h : IsFactorFamily R x₀ ι m j) (hrU : Metric.ball q r ⊆ upperHalfPlaneSet)
    (hr : ∀ w ∈ Metric.ball q r, ∀ γ, moebius (ι x₀ γ) w ∈ Metric.ball q r → γ = 1) :
    IsSmoothPolar R x₀ ι q r n (fun x => average (ι x) (fun γ => j γ x) (V x))
      fun x => averageMul (ι x) (fun γ => j γ x) q n (V x) (H x) := by
  obtain ⟨L, hL, hLU, hVL⟩ := hV.exists_isCompact
  have hs : ∀ x, Function.support (V x) ⊆ L := fun x y hy => by_contra fun hn => hy (hVL x y hn)
  have hc : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z ≠ q →
      ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Function.uncurry V) (x₀, moebius (ι x₀ γ) w) := fun γ z hz hn =>
    ((differentiableAt_moebius (ι x₀ γ) hz).continuousAt.eventually_ne hn).mono fun w =>
      hV.contDiffAt _
  refine ⟨fun z hz hne => ?_, fun s hs' => ?_, Eventually.of_forall fun x s _ h0 => ?_⟩
  · refine (isSmoothNear_average_sub h (P := 0) hL hLU (Eventually.of_forall hs) hz
      (fun γ _ => hc γ z hz (hne γ)) ?_).congr (Eventually.of_forall fun y => by simp)
    filter_upwards [hc 1 z hz (hne 1), isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw hwU
    rw [map_one, moebius_one hwU] at hw
    exact hw.congr_of_eventuallyEq (Eventually.of_forall fun y => sub_zero _)
  · have hw : q + s ∈ Metric.ball q r := by simpa using hs'
    have h1 := isSmoothNear_average_sub h (P := V) hL hLU (Eventually.of_forall hs) (hrU hw)
      (fun γ hγ => hc γ _ (hrU hw) fun hn => hγ (hr _ hw γ (by
        rw [hn]
        exact Metric.mem_ball_self (Metric.pos_of_mem_ball hw))))
      (Eventually.of_forall fun w => by simpa using contDiffAt_const)
    have h2 := h1.comp_right (φ := fun s => q + s) (Eventually.of_forall fun w => by fun_prop)
    have h3 : IsSmoothNear R x₀ (fun _ s => s ^ n) s :=
      isSmoothNear_of_contDiffAt (Eventually.of_forall fun w =>
        ContDiffAt.pow (f := Prod.snd) contDiffAt_snd n)
    exact (h3.smul h2).add (isSmoothNear_of_contDiffAt (Eventually.of_forall hV.contDiffAt_mul))
  · rw [averageMul, smul_sub, hV.eq_smul x s h0, sub_add_cancel]

end LaszloRoute

end
