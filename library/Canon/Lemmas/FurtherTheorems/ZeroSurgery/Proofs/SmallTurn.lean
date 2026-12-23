/-
Sheets turned by small functions.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FamilyLevel

/-!
# A sheet turned by a small function

A sheet map times the exponential of a function that depends on a parameter and vanishes at the
parameter zero is a sheet map for small parameters, and its sheet moves with the parameter from the
first one, with the boundary on the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_smallTurn`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Piece N} {φ : N → ℂ}

/-- A sheet map turned by a function that vanishes at the parameter zero is one for small
parameters, and its sheet moves from the first one with the boundary on the edge. -/
theorem exists_smallTurn (hφ : P.IsSheet φ) {S : N × V → ℝ}
    (hS : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ S) (h0 : ∀ x, S (x, 0) = 0) :
    ∃ r > (0 : ℝ), ∃ H : P.sheet φ × ball (0 : V) r → N, Continuous H ∧
      (∀ x (p : ball (0 : V) r), (p : V) = 0 → H (x, p) = x) ∧
      ∀ p : ball (0 : V) r, P.IsSheet (fun x => φ x * (Circle.exp (2 * π * S (x, p.1)) : ℂ)) ∧
        (∀ x, P.height (H (x, p)) = 0 ↔ P.height x = 0) ∧
        ∃ h : P.sheet φ ≃ₜ P.sheet fun x => φ x * (Circle.exp (2 * π * S (x, p.1)) : ℂ),
          ∀ x, (h x : N) = H (x, p) := by
  set Φ : N × V → ℂ := fun q => φ q.1 * (Circle.exp (2 * π * S q) : ℂ)
  have hexp : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * ((Circle.exp (2 * π * p.2) : Circle) : ℂ) := by
    simp only [Circle.coe_exp]
    exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
  have hΦ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ∞ Φ :=
    hexp.contMDiff.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk_space hS)
  have hΦ0 (x) : Φ (x, 0) = φ x := by simp [Φ, h0]
  have hn (x : N) (hx : 0 ≤ P.height x) (p : V) : ‖Φ (x, p)‖ = 1 := by
    rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  have him : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ fun q => (Φ q).im :=
    Complex.imCLM.contDiff.contMDiff.comp hΦ
  have hh : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ fun q : N × V => P.height q.1 :=
    P.isCompactSide.contMDiff.comp contMDiff_fst
  have hσ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ fun q : N × V => P.sign q.1 :=
    P.contMDiff_sign.comp contMDiff_fst
  have hone {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) (hi : z.im = 0) : z = 1 := by
    refine Complex.ext ?_ hi
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, hi] at this
    rw [Complex.one_re]
    nlinarith
  set W : Set (N × V) := {q | 0 < (Φ q).re}
  have hW : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp hΦ.continuous)
  set C : Set (N × V) := P.sheet φ ×ˢ {0}
  have hC : C = {q | q ∈ W ∧ 0 ≤ P.height q.1 ∧ (q.2, (Φ q).im) = 0} := by
    ext ⟨x, p⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hx, h1⟩, rfl : p = 0⟩
      exact ⟨by simp [W, hΦ0, h1], hx, by simp [hΦ0, h1]⟩
    · rintro ⟨h1, hx, h2⟩
      obtain ⟨hp, h3⟩ := Prod.ext_iff.1 h2
      obtain rfl : p = 0 := hp
      exact ⟨⟨hx, (hΦ0 x).symm.trans (hone (hn x hx 0) h1 h3)⟩, rfl⟩
  have hCc : IsCompact C := hφ.isCompact_sheet.prod isCompact_singleton
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : N × V → F}
      (hK : ContMDiff ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ K) (q) :
      MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) K q := (hK q).mdifferentiableAt (by simp)
  have hreg (x : N) (hx : x ∈ P.sheet φ) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ (y, 0)).im) x) := by
    rw [show (fun y => (Φ (y, 0)).im) = fun y => (φ y).im from funext fun y => by rw [hΦ0]]
    exact surjective_mfderiv_of_ne_zero (hφ.regular x hx.1 hx.2)
  have hregh (x : N) (hx : x ∈ P.sheet φ) (hx0 : P.height x = 0) : Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (Φ (y, 0)).im)) x) := by
    rw [show (fun y => (P.height y, (Φ (y, 0)).im)) = fun y => (P.height y, (φ y).im) from
      funext fun y => by rw [hΦ0]]
    exact hφ.transverse x hx0 hx.2
  have hregG (q) (hq : q ∈ C) : Surjective
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × ℝ) (fun q => (q.2, (Φ q).im)) q) := by
    obtain ⟨x, p⟩ := q
    obtain ⟨hx, hp⟩ := hq
    obtain rfl : p = 0 := hp
    exact (surjective_snd_prod_iff (hd him _)).2 (hreg x hx)
  have hregf (q) (hq : q ∈ C) (h : P.height q.1 = 0) : Surjective
      (mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, (V × ℝ) × ℝ)
        (fun q => ((q.2, (Φ q).im), P.height q.1)) q) := by
    obtain ⟨x, p⟩ := q
    obtain ⟨hx, hp⟩ := hq
    obtain rfl : p = 0 := hp
    have h1 := (surjective_snd_prod_iff (hd (hh.prodMk_space him) (x, 0))).2 (hregh x hx h)
    let L : V × (ℝ × ℝ) →L[ℝ] (V × ℝ) × ℝ :=
      ((ContinuousLinearMap.fst ℝ V (ℝ × ℝ)).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ V (ℝ × ℝ)))).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ V (ℝ × ℝ)))
    have h2 := (L.hasMFDerivAt.comp (x, (0 : V)) ((contMDiff_snd.prodMk_space
      (hh.prodMk_space him) (x, 0)).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt).mfderiv
    intro c
    obtain ⟨⟨p, a⟩, b⟩ := (show (V × ℝ) × ℝ from c)
    obtain ⟨u, hu⟩ := h1 ((p, b, a) : V × ℝ × ℝ)
    refine ⟨u, (DFunLike.congr_fun h2 u).trans ?_⟩
    exact congrArg L hu
  obtain ⟨O, hO, hCO, hOW, r₀, hr₀, hbox⟩ := exists_productBox_prod (F := V × ℝ)
    (G := fun q => (q.2, (Φ q).im)) (f := fun q => P.height q.1) hW
    (contMDiff_snd.prodMk_space him).contMDiffOn hh.contMDiffOn hC hCc hregG hregf
  -- the conditions on a turned sheet hold near the first one
  set J : Set (N × V) := {q | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Φ (y, q.2)).im) q.1) ∧
    (P.height q.1 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (Φ (y, q.2)).im)) q.1)) ∧
    (P.height q.1 = 0 → P.sign q.1 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (Φ (y, q.2)).im)) q.1)) ∧ q.1 ∉ P.filled}
  have hJ (x) (hx : x ∈ P.sheet φ) : ∀ᶠ q in 𝓝 (x, (0 : V)), q ∈ J := by
    have hfst : Tendsto Prod.fst (𝓝 (x, (0 : V))) (𝓝 x) := continuousAt_fst
    have h1 := eventually_surjective_slice isOpen_univ him.contMDiffOn (q := (x, 0)) trivial
      (hreg x hx)
    have h2 : ∀ᶠ q in 𝓝 (x, (0 : V)), P.height q.1 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (Φ (y, q.2)).im)) q.1) := by
      by_cases h : P.height x = 0
      · exact (eventually_surjective_slice isOpen_univ (hh.prodMk_space him).contMDiffOn
          (q := (x, 0)) trivial (hregh x hx h)).mono fun _ h _ => h
      · filter_upwards [hfst.eventually (P.continuous_height.continuousAt.eventually_ne h)]
          with q hq h' using absurd h' hq
    have h3 : ∀ᶠ q in 𝓝 (x, (0 : V)), P.height q.1 = 0 → P.sign q.1 = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (Φ (y, q.2)).im)) q.1) := by
      by_cases h : P.height x = 0
      · by_cases h' : P.sign x = 0
        · refine (eventually_surjective_slice isOpen_univ
            (hh.prodMk_space (hσ.prodMk_space him)).contMDiffOn (q := (x, 0)) trivial
            ?_).mono fun _ h _ _ => h
          rw [show (fun y => (P.height y, P.sign y, (Φ (y, 0)).im)) =
            fun y => (P.height y, P.sign y, (φ y).im) from funext fun y => by rw [hΦ0]]
          exact hφ.transverse_sutures x h h' hx.2
        · filter_upwards [hfst.eventually (P.continuous_sign.continuousAt.eventually_ne h')]
            with q hq _ h'' using absurd h'' hq
      · filter_upwards [hfst.eventually (P.continuous_height.continuousAt.eventually_ne h)]
          with q hq h' using absurd h' hq
    have h4 : ∀ᶠ q in 𝓝 (x, (0 : V)), q.1 ∉ P.filled := hfst.eventually
      (P.isClosed_filled.isOpen_compl.mem_nhds fun hf => hφ.ne_one_of_filled x hf hx.2)
    filter_upwards [h1, h2, h3, h4] with q h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨r₁, hr₁, hr₁J⟩ : ∃ r₁ > (0 : ℝ), ∀ p ∈ ball (0 : V) r₁, ∀ y ∈ P.side, Φ (y, p) = 1 →
      (y, p) ∈ O ∧ (y, p) ∈ J := by
    refine Metric.eventually_nhds_iff_ball.1
      (P.isCompact_side.eventually_forall_of_forall_eventually fun y hy => ?_)
    have hsw : Tendsto Prod.swap (𝓝 ((0 : V), y)) (𝓝 (y, (0 : V))) := continuous_swap.continuousAt
    by_cases h : φ y = 1
    · filter_upwards [hsw.eventually (hO.mem_nhds (hCO ⟨⟨hy, h⟩, rfl⟩)),
        hsw.eventually (hJ y ⟨hy, h⟩)] with q h1 h2 _ using ⟨h1, h2⟩
    · filter_upwards [hsw.eventually (hΦ.continuous.continuousAt.eventually_ne
        ((hΦ0 y).trans_ne h))] with q hq h' using absurd h' hq
  set r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨e, he, heh, heC⟩ := hbox r ⟨hr, min_le_left _ _⟩
  have hsheet (p : ball (0 : V) r) : P.IsSheet fun x => Φ (x, p) := by
    have h1 (x) (hx : 0 ≤ P.height x) (h : Φ (x, p) = 1) : (x, p.1) ∈ J :=
      (hr₁J p (ball_subset_ball (min_le_right _ _) p.2) x hx h).2
    refine ⟨hΦ.comp (contMDiff_id.prodMk contMDiff_const), fun x hx => hn x hx p,
      fun x hx h h2 => ?_, fun x hx h => (h1 x hx.ge h).2.1 hx,
      fun x hx h3 h => (h1 x hx.ge h).2.2.1 hx h3,
      fun x hx h => (h1 x (Piece.edge_subset_side (P.filled_subset hx).1) h).2.2.2 hx⟩
    obtain ⟨u, hu⟩ := (h1 x hx h).1 (1 : ℝ)
    exact zero_ne_one (α := ℝ) ((DFunLike.congr_fun h2 u).symm.trans hu)
  have hball (p : ball (0 : V) r) : ((p : V), (0 : ℝ)) ∈ ball (0 : V × ℝ) r := by
    have := p.2
    rw [mem_ball_zero_iff] at this ⊢
    simpa [Prod.norm_def] using this
  let m (z : P.sheet φ × ball (0 : V) r) := e.symm (⟨(z.1, 0), z.1.2, rfl⟩, ⟨(z.2, 0), hball z.2⟩)
  have hm (z) : (m z).1.2 = z.2 ∧ (Φ (m z).1).im = 0 := by
    have h := he (m z)
    rw [e.apply_symm_apply] at h
    exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
  have hmp (z) : (m z).1 = ((m z).1.1, (z.2 : V)) := Prod.ext rfl (hm z).1
  have hmΦ (z) : Φ ((m z).1.1, (z.2 : V)) = 1 := by
    rw [← hmp]
    exact hone (hn _ (m z).2.2.1 _) (hOW (m z).2.1) (hm z).2
  have hmem (p : ball (0 : V) r) (y : P.sheet fun x => Φ (x, p)) :
      (y.1, p.1) ∈ {q : N × V | q ∈ O ∧ 0 ≤ P.height q.1 ∧ (q.2, (Φ q).im) ∈ ball (0 : V × ℝ) r} :=
    ⟨(hr₁J p (ball_subset_ball (min_le_right _ _) p.2) y y.2.1 y.2.2).1, y.2.1, by
      rw [show Φ (y.1, p.1) = 1 from y.2.2, Complex.one_im]
      exact hball p⟩
  refine ⟨r, hr, fun z => (m z).1.1, by fun_prop, fun x p hp => ?_, fun p => ⟨hsheet p, fun x => ?_,
    { toFun := fun x => ⟨(m (x, p)).1.1, (m (x, p)).2.2.1, hmΦ (x, p)⟩
      invFun := fun y => ⟨(e ⟨(y.1, p.1), hmem p y⟩).1.1.1, (e ⟨(y.1, p.1), hmem p y⟩).1.2.1⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun x => rfl⟩⟩
  · have hx : (x.1, (0 : V)) ∈ C := ⟨x.2, rfl⟩
    have h : ((0 : V), (Φ (x.1, 0)).im) = 0 := by simp [hΦ0, x.2.2]
    have hz : (x.1, (0 : V)) ∈ {q : N × V | q ∈ O ∧ 0 ≤ P.height q.1 ∧
      (q.2, (Φ q).im) ∈ ball (0 : V × ℝ) r} := ⟨hCO hx, x.2.1, h ▸ mem_ball_self hr⟩
    have : m (x, p) = ⟨_, hz⟩ := e.symm_apply_eq.2 (Prod.ext (Subtype.ext (heC ⟨_, hz⟩ hx).symm)
      (Subtype.ext ((show ((p : V), (0 : ℝ)) = 0 from Prod.ext hp rfl).trans
        (h.symm.trans (he ⟨_, hz⟩).symm))))
    exact congrArg (fun z => z.1.1) this
  · have := heh (m (x, p))
    rwa [e.apply_symm_apply] at this
  · have : (⟨((m (x, p)).1.1, p.1), hmem p ⟨_, (m (x, p)).2.2.1, hmΦ (x, p)⟩⟩ : {q : N × V | _}) =
        m (x, p) := Subtype.ext (hmp (x, p)).symm
    refine Subtype.ext ?_
    simp only [this]
    rw [e.apply_symm_apply]
  · set a := e ⟨(y.1, p.1), hmem p y⟩ with ha
    have h2 := he ⟨(y.1, p.1), hmem p y⟩
    have : m (⟨a.1.1.1, a.1.2.1⟩, p) = ⟨(y.1, p.1), hmem p y⟩ := e.symm_apply_eq.2 (Prod.ext
      (Subtype.ext (Prod.ext rfl (show a.1.1.2 = 0 from a.1.2.2).symm)) (Subtype.ext (by
        rw [← ha, h2, show Φ (y.1, p.1) = 1 from y.2.2, Complex.one_im])))
    exact Subtype.ext (congrArg (fun z => z.1.1) this)

end FurtherTheorems.ZeroSurgery
