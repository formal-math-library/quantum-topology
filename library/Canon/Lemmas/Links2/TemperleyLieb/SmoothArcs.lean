/-
Smooth arcs and circles in connected open subsets of the plane.
-/
import Canon.Lemmas.Khovanov.RaisedCircle
import Canon.Lemmas.Manifold.SupportedMovePoints
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth arcs and circles through given points

A connected open subset of the plane contains a smooth simple closed curve through any finitely many
of its points.  If it contains the part of the open strip `0 < y < 1` near two points of the edges,
these are joined by a smooth simple arc in it, again through any finitely many of its points.

## Main results

* `Published2.Links.TemperleyLieb.exists_circle`: the closed curve.
* `Published2.Links.TemperleyLieb.exists_arc`: the arc.
* `Published2.Links.TemperleyLieb.isPreconnected_thickening_inter`: the part in the open unit square
  of a neighbourhood of a connected subset of the closed square is connected, so that the curves can
  be drawn near such a subset.
-/

open Set Function Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.TemperleyLieb

/-- The last stage of an isotopy with compact support is a diffeomorphism. -/
theorem exists_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {Θ : ℝ → E → E} (h : IsSupportedFamily U Θ) : ∃ G : E ≃ₘ[ℝ] E, ∀ p, G p = Θ 1 p := by
  obtain ⟨Θ', hΘ', hinv⟩ := h.exists_inverse
  exact ⟨⟨⟨Θ 1, Θ' 1, fun p => (hinv 1 p).1, fun p => (hinv 1 p).2⟩, (h.contDiff 1).contMDiff,
    (hΘ'.contDiff 1).contMDiff⟩, fun _ => rfl⟩

/-- Distinct points of a connected open subset of the plane are carried to any others by a
diffeomorphism of the plane which fixes the points outside the subset. -/
theorem exists_diffeomorph_apply_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : IsPreconnected U)
    {ι : Type*} [Finite ι] {x y : ι → ℝ × ℝ} (hx : Injective x) (hy : Injective y)
    (hxU : ∀ i, x i ∈ U) (hyU : ∀ i, y i ∈ U) :
    ∃ G : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), (∀ i, G (x i) = y i) ∧ (∀ p, G p ∈ U ↔ p ∈ U) ∧
      ∀ p ∉ U, G p = p := by
  obtain ⟨Θ, hΘ, hxy⟩ := exists_isSupportedFamily_forall_apply_eq (by simp) hU hc hx hy hxU hyU
  obtain ⟨G, hG⟩ := exists_diffeomorph hΘ
  exact ⟨G, fun i => (hG _).trans (hxy i), fun p => by rw [hG]; exact hΘ.mem_iff 1 p,
    fun p hp => (hG p).trans (hΘ.eq_of_notMem 1 hp)⟩

/-- A diffeomorphism carries regular curves to regular curves. -/
theorem deriv_diffeomorph_comp_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E ≃ₘ[ℝ] E) {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (h : deriv γ t ≠ 0) :
    deriv (fun s => G (γ s)) t ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (fun s => G (γ s)) 0 t :=
    h0 ▸ ((G.contDiff.comp hγ).differentiable (by simp) t).hasDerivAt
  have h2 := (G.symm.contDiff.differentiable (by simp) (G (γ t))).hasFDerivAt.comp_hasDerivAt t h1
  simp only [comp_def, G.symm_apply_apply, map_zero] at h2
  exact h h2.deriv

/-- Finitely many parameters between `0` and `1`. -/
theorem exists_params (ι : Type*) [Finite ι] :
    ∃ t : ι → ℝ, Injective t ∧ ∀ i, t i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨fun i => 1 / ((e i : ℕ) + 2 : ℝ), fun i j h => e.injective (Fin.ext ?_), fun i =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [(e i : ℕ).cast_nonneg (α := ℝ)])⟩⟩
  have := congrArg (·⁻¹) h
  simp only [one_div, inv_inv, add_left_inj, Nat.cast_inj] at this
  exact this

/-- A smooth simple closed curve runs through given points of a connected open subset of the
plane. -/
theorem exists_circle {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : IsConnected U) {ι : Type*} [Finite ι]
    {q : ι → ℝ × ℝ} (hq : Injective q) (hqU : ∀ i, q i ∈ U) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ Periodic γ 1 ∧ (∀ t, deriv γ t ≠ 0) ∧
      (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧ (∀ t, γ t ∈ U) ∧ ∀ i, q i ∈ range γ := by
  obtain ⟨p, hp⟩ := hc.nonempty
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  let D := Khovanov.PlaneDiagram.raisedCircle
  let i₀ : Fin D.n := (0 : Fin 1)
  let κ : ℝ → ℝ × ℝ := fun t => p + r • (D.toFun i₀ t).1
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.add ((D.smooth i₀).fst.const_smul r)
  have hκU : ∀ t, κ t ∈ U := fun t => hrU (by
    have h : ‖(D.toFun i₀ t).1‖ ≤ 1 := by
      simp only [D, Khovanov.PlaneDiagram.raisedCircle_toFun, Prod.norm_def, Real.norm_eq_abs]
      exact max_le (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    simpa [κ, norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le h)
  have hκi : ∀ s t, κ s = κ t → ∃ k : ℤ, t = s + k := fun s t h =>
    (D.eq i₀ i₀ s t (Prod.ext (smul_right_injective _ hr.ne' (add_left_cancel h)) rfl)).2
  obtain ⟨τ, hτ, hτI⟩ := exists_params ι
  have hinj : Injective fun i => κ (τ i) := fun i j h => by
    obtain ⟨k, hk⟩ := hκi _ _ h
    have hk' : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [(hτI i).2, (hτI j).1],
      by linarith [(hτI i).1, (hτI j).2]⟩
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk')
    exact hτ (by simpa [this] using hk.symm)
  obtain ⟨G, hG, hGU, -⟩ := exists_diffeomorph_apply_eq hU hc.isPreconnected hinj hq
    (fun i => hκU _) hqU
  refine ⟨fun t => G (κ t), G.contDiff.comp hκ, fun t => ?_, fun t =>
    deriv_diffeomorph_comp_ne G hκ ?_, fun s t h => hκi s t (G.injective h), fun t =>
    (hGU _).2 (hκU t), fun i => ⟨τ i, hG i⟩⟩
  · simp only [κ, D.periodic i₀ t]
  · have hd : HasDerivAt κ (r • deriv (fun t => (D.toFun i₀ t).1) t) t :=
      (((D.smooth i₀).fst.differentiable (by simp) t).hasDerivAt.const_smul r).const_add p
    rw [hd.deriv]
    exact smul_ne_zero hr.ne' (D.deriv_ne_zero i₀ t)

/-- A point near `(c, l)` is moved along its level to another by a diffeomorphism of the plane which
keeps all levels and moves nothing far from `(c, l)`. -/
theorem exists_levelShift {c l ρ u v : ℝ} (hu : u ∈ ball c ρ) (hv : v ∈ ball c ρ) :
    ∃ G : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), G (u, l) = (v, l) ∧ (∀ p, (G p).2 = p.2) ∧
      ∀ p ∉ ball (c, l) ρ, G p = p := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt hu
  obtain ⟨Θ, hΘ, huv⟩ := exists_isSupportedFamily_apply_eq isOpen_ball
    (convex_ball c ρ).isPreconnected hu hv
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let ψ : ContDiffBump l := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ψ p.2 := ψ.contDiff.comp contDiff_snd
  refine ⟨⟨⟨fun p => (Θ (ψ p.2) p.1, p.2), fun p => (Θ' (ψ p.2) p.1, p.2),
    fun p => Prod.ext (hinv _ _).1 rfl, fun p => Prod.ext (hinv _ _).2 rfl⟩,
    ((hΘ.1.comp (hψ.prodMk contDiff_fst)).prodMk contDiff_snd).contMDiff,
    ((hΘ'.1.comp (hψ.prodMk contDiff_fst)).prodMk contDiff_snd).contMDiff⟩, Prod.ext ?_ rfl,
    fun _ => rfl, fun p hp => Prod.ext ?_ rfl⟩
  · show Θ (ψ l) u = v
    rw [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le), huv]
  · show Θ (ψ p.2) p.1 = p.1
    by_cases h : p.1 ∈ ball c ρ
    · rw [ψ.zero_of_le_dist (not_lt.1 fun h' => hp (max_lt h h')), hΘ.2.1]
    · exact hΘ.eq_of_notMem _ h

/-- A diffeomorphism which moves nothing outside a set maps the set into itself. -/
theorem mem_of_forall_notMem {B : Set (ℝ × ℝ)} {G : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (h : ∀ p ∉ B, G p = p)
    {p : ℝ × ℝ} (hp : p ∈ B) : G p ∈ B := by
  by_contra hne
  have e : G p = p := G.injective (h _ hne)
  exact hne (e.symm ▸ hp)

/-- Two different points `p` and `q` on the edges of a strip are joined by a smooth simple arc whose
interior lies in a given connected open subset of the open strip, if this contains the part of the
open strip near `p` and near `q`; the arc can be led through given points of the subset. -/
theorem exists_arc {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : IsPreconnected U)
    (hUs : ∀ z ∈ U, z.2 ∈ Ioo (0 : ℝ) 1) {p q : ℝ × ℝ} (hpq : p ≠ q) (hp : p.2 = 0 ∨ p.2 = 1)
    (hq : q.2 = 0 ∨ q.2 = 1) (hpU : ∀ᶠ z in 𝓝 p, z.2 ∈ Ioo (0 : ℝ) 1 → z ∈ U)
    (hqU : ∀ᶠ z in 𝓝 q, z.2 ∈ Ioo (0 : ℝ) 1 → z ∈ U) {ι : Type*} [Finite ι] {w : ι → ℝ × ℝ}
    (hw : Injective w) (hwU : ∀ i, w i ∈ U) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Injective γ ∧ γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ U) ∧ ∀ i, ∃ t ∈ Ioo (0 : ℝ) 1, γ t = w i := by
  -- disjoint discs about the ends
  obtain ⟨ρ, hρ, hρ1, hdis, hpU, hqU⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ Disjoint (ball p ρ) (ball q ρ) ∧
      (∀ z ∈ ball p ρ, z.2 ∈ Ioo (0 : ℝ) 1 → z ∈ U) ∧
      ∀ z ∈ ball q ρ, z.2 ∈ Ioo (0 : ℝ) 1 → z ∈ U := by
    obtain ⟨r, hr, hpU⟩ := eventually_nhds_iff_ball.1 hpU
    obtain ⟨r', hr', hqU⟩ := eventually_nhds_iff_ball.1 hqU
    have hd := dist_pos.2 hpq
    obtain ⟨ρ, hρ, h⟩ := exists_between (lt_min (lt_min hr hr') (lt_min one_half_pos (half_pos hd)))
    simp only [lt_min_iff] at h
    exact ⟨ρ, hρ, h.2.1.le, ball_disjoint_ball (by linarith), fun z hz =>
      hpU z (ball_subset_ball h.1.1.le hz), fun z hz => hqU z (ball_subset_ball h.1.2.le hz)⟩
  -- points of the discs inside and outside the strip
  have hpt : ∀ z : ℝ × ℝ, z.2 = 0 ∨ z.2 = 1 → ∃ s : ℝ, |s| = ρ / 2 ∧ z.2 + s ∈ Ioo (0 : ℝ) 1 ∧
      z.2 - s ∉ Ioo (0 : ℝ) 1 := by
    rintro z (h | h)
    · exact ⟨ρ / 2, abs_of_pos (half_pos hρ), by rw [h]; constructor <;> linarith, fun h' => by
        rw [h] at h'
        linarith [h'.1]⟩
    · exact ⟨-(ρ / 2), by rw [abs_neg, abs_of_pos (half_pos hρ)],
        by rw [h]; constructor <;> linarith, fun h' => by
          rw [h] at h'
          linarith [h'.2]⟩
  obtain ⟨s, hs, hs1, hs0⟩ := hpt p hp
  obtain ⟨s', hs', hs1', hs0'⟩ := hpt q hq
  have hball : ∀ (z : ℝ × ℝ) {u v : ℝ}, |u| < ρ → |v| < ρ → (z.1 + u, z.2 + v) ∈ ball z ρ :=
    fun z u v hu hv => by simpa [mem_ball, Prod.dist_eq] using And.intro hu hv
  have hρ2 : ρ / 2 < ρ := half_lt_self hρ
  let V := U ∪ ball p ρ ∪ ball q ρ
  have hV : IsOpen V := (hU.union isOpen_ball).union isOpen_ball
  have hVc : IsPreconnected V := by
    refine (hc.union' ⟨(p.1 + 0, p.2 + s), hpU _ ?_ hs1, ?_⟩
      (convex_ball p ρ).isPreconnected).union' ⟨(q.1 + 0, q.2 + s'), Or.inl (hqU _ ?_ hs1'), ?_⟩
      (convex_ball q ρ).isPreconnected <;>
    exact hball _ (by simpa) (by linarith)
  -- a curve between the outer points
  have ho : (p.1 + 0, p.2 + -s) ∈ ball p ρ := hball p (by simpa) (by rw [abs_neg]; linarith)
  have ho' : (q.1 + 0, q.2 + -s') ∈ ball q ρ := hball q (by simpa) (by rw [abs_neg]; linarith)
  let β : ℝ → ℝ × ℝ := fun t => (p.1 + t * (ρ / 2), p.2 + -s)
  have hβV : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ V := fun t ht => Or.inl (Or.inr (hball p (by
    rw [abs_of_nonneg (by have := ht.1; positivity)]
    nlinarith [ht.2]) (by rw [abs_neg]; linarith)))
  have hβi : Injective β := fun a b h => by
    have := congrArg Prod.fst h
    simpa [β, hρ.ne'] using this
  obtain ⟨G, hG, hGV, -⟩ := exists_diffeomorph_apply_eq hV hVc
    (x := fun b : Bool => β (cond b 1 0))
    (y := fun b : Bool => cond b (q.1 + 0, q.2 + -s') (p.1 + 0, p.2 + -s))
    (hβi.comp fun a b h => by cases a <;> cases b <;> simp_all)
    (fun a b h => by
      cases a <;> cases b
      exacts [rfl, (hdis.ne_of_mem ho ho' h).elim, (hdis.ne_of_mem ho ho' h.symm).elim, rfl])
    (fun b => hβV _ (by cases b <;> simp)) (Bool.rec (Or.inl (Or.inr ho)) (Or.inr ho'))
  have hα : Continuous fun t => G (β t) := G.continuous.comp (by fun_prop)
  have hα0 : G (β 0) = (p.1 + 0, p.2 + -s) := hG false
  have hα1 : G (β 1) = (q.1 + 0, q.2 + -s') := hG true
  have hαV : ∀ t ∈ Icc (0 : ℝ) 1, G (β t) ∈ V := fun t ht => (hGV _).2 (hβV t ht)
  -- the last time at which the curve is outside near `p`, and the first later one near `q`
  have hcomp : ∀ {a : ℝ} {O : Set (ℝ × ℝ)}, IsOpen O →
      IsCompact (Icc a 1 ∩ {t | G (β t) ∉ O}) := fun hO =>
    isCompact_Icc.inter_right (hO.isClosed_compl.preimage hα)
  have h0 : G (β 0) ∉ U ∪ ball q ρ := by
    rw [hα0]
    exact fun h => h.elim (fun h => hs0 (hUs _ h)) fun h => hdis.notMem_of_mem_left ho h
  obtain ⟨t₁, ⟨ht₁, hA⟩, ht₁m⟩ := (hcomp (hU.union isOpen_ball)).exists_isGreatest
    ⟨0, left_mem_Icc.2 zero_le_one, h0⟩
  have h1 : G (β 1) ∉ U ∪ ball p ρ := by
    rw [hα1]
    exact fun h => h.elim (fun h => hs0' (hUs _ h)) fun h => hdis.notMem_of_mem_left h ho'
  obtain ⟨t₂, ⟨ht₂, hB⟩, ht₂m⟩ := (hcomp (hU.union isOpen_ball)).exists_isLeast
    ⟨1, right_mem_Icc.2 ht₁.2, h1⟩
  have hAp : G (β t₁) ∈ ball p ρ := by
    rcases hαV t₁ ht₁ with (h | h) | h
    exacts [(hA (Or.inl h)).elim, h, (hA (Or.inr h)).elim]
  have hBq : G (β t₂) ∈ ball q ρ := by
    rcases hαV t₂ ⟨ht₁.1.trans ht₂.1, ht₂.2⟩ with (h | h) | h
    exacts [(hB (Or.inl h)).elim, (hB (Or.inr h)).elim, h]
  have ht : t₁ < t₂ := lt_of_le_of_ne ht₂.1 fun h => hB (Or.inr (h ▸ hAp))
  have hin : ∀ t ∈ Ioo t₁ t₂, G (β t) ∈ U := fun t h => by
    have h1 : G (β t) ∈ U ∪ ball q ρ := by
      by_contra hne
      exact h.1.not_ge (ht₁m ⟨⟨ht₁.1.trans h.1.le, h.2.le.trans ht₂.2⟩, hne⟩)
    have h2 : G (β t) ∈ U ∪ ball p ρ := by
      by_contra hne
      exact h.2.not_ge (ht₂m ⟨⟨h.1.le, h.2.le.trans ht₂.2⟩, hne⟩)
    exact h1.elim id fun h1 => h2.elim id fun h2 => (hdis.notMem_of_mem_left h2 h1).elim
  -- both points lie on the edges
  have hedge : ∀ {t : ℝ}, t ∈ Icc t₁ t₂ → G (β t) ∉ U → ∀ z : ℝ × ℝ, z.2 = 0 ∨ z.2 = 1 →
      G (β t) ∈ ball z ρ → (∀ w ∈ ball z ρ, w.2 ∈ Ioo (0 : ℝ) 1 → w ∈ U) → (G (β t)).2 = z.2 := by
    intro t htI hn z hz hb hzU
    have hcl : (G (β t)).2 ∈ Icc (0 : ℝ) 1 := by
      have h1 : t ∈ closure (Ioo t₁ t₂) := by rwa [closure_Ioo ht.ne]
      have h2 := map_mem_closure (continuous_snd.comp hα) h1 fun u hu => hUs _ (hin u hu)
      rwa [closure_Ioo zero_ne_one] at h2
    have hne : (G (β t)).2 ∉ Ioo (0 : ℝ) 1 := fun h => hn (hzU _ hb h)
    have hd : |(G (β t)).2 - z.2| < 1 / 2 :=
      ((le_max_right _ _).trans_lt (mem_ball.1 hb)).trans_le hρ1
    rw [abs_lt] at hd
    rcases hcl.1.eq_or_lt with h | h
    · rcases hz with h' | h' <;> linarith
    · have h'' : (G (β t)).2 = 1 := le_antisymm hcl.2 (not_lt.1 fun h' => hne ⟨h, h'⟩)
      rcases hz with h' | h' <;> linarith
  have e₁ := hedge (left_mem_Icc.2 ht.le) (fun h => hA (Or.inl h)) p hp hAp hpU
  have e₂ := hedge (right_mem_Icc.2 ht.le) (fun h => hB (Or.inl h)) q hq hBq hqU
  -- both points are moved along the edges to the ends
  obtain ⟨G₁, hG₁, hG₁l, hG₁f⟩ := exists_levelShift (l := p.2)
    ((le_max_left _ _).trans_lt (mem_ball.1 hAp)) (mem_ball_self hρ)
  obtain ⟨G₂, hG₂, hG₂l, hG₂f⟩ := exists_levelShift (l := q.2)
    ((le_max_left _ _).trans_lt (mem_ball.1 hBq)) (mem_ball_self hρ)
  have hU₁ : ∀ z ∈ U, G₂ (G₁ z) ∈ U := by
    have key : ∀ {z₀ : ℝ × ℝ} {F : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}, (∀ z, (F z).2 = z.2) →
        (∀ z ∉ ball z₀ ρ, F z = z) → (∀ z ∈ ball z₀ ρ, z.2 ∈ Ioo (0 : ℝ) 1 → z ∈ U) →
        ∀ z ∈ U, F z ∈ U := fun {z₀ F} hl hf hz₀ z hz => by
      by_cases h : z ∈ ball z₀ ρ
      · exact hz₀ _ (mem_of_forall_notMem hf h) (by rw [hl]; exact hUs z hz)
      · rwa [hf z h]
    exact fun z hz => key hG₂l hG₂f hqU _ (key hG₁l hG₁f hpU z hz)
  let F := (G.trans G₁).trans G₂
  let κ : ℝ → ℝ × ℝ := fun s => β (t₁ + s * (t₂ - t₁))
  have hκU : ∀ s ∈ Ioo (0 : ℝ) 1, F (κ s) ∈ U := fun s hs => hU₁ _ (hin _
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
  have hκi : Injective κ := fun a b h => by
    have := add_left_cancel (hβi h)
    exact mul_right_cancel₀ (sub_ne_zero.2 ht.ne') this
  have hκ0 : F (κ 0) = p := by
    show G₂ (G₁ (G (β (t₁ + 0 * (t₂ - t₁))))) = p
    rw [zero_mul, add_zero, show G (β t₁) = ((G (β t₁)).1, p.2) from Prod.ext rfl e₁, hG₁]
    exact hG₂f _ (hdis.notMem_of_mem_left (mem_ball_self hρ))
  have hκ1 : F (κ 1) = q := by
    show G₂ (G₁ (G (β (t₁ + 1 * (t₂ - t₁))))) = q
    rw [one_mul, add_sub_cancel, hG₁f _ (hdis.notMem_of_mem_right hBq),
      show G (β t₂) = ((G (β t₂)).1, q.2) from Prod.ext rfl e₂, hG₂]
  obtain ⟨τ, hτ, hτI⟩ := exists_params ι
  obtain ⟨G₃, hG₃, hG₃U, hG₃f⟩ := exists_diffeomorph_apply_eq hU hc
    (F.injective.comp (hκi.comp hτ)) hw (fun i => hκU _ (hτI i)) hwU
  have hn : ∀ z : ℝ × ℝ, z.2 = 0 ∨ z.2 = 1 → G₃ z = z := fun z hz => hG₃f z fun h => by
    have := hUs z h
    rcases hz with h | h
    exacts [this.1.ne' h, this.2.ne h]
  have hκ : ContDiff ℝ ∞ κ := by fun_prop
  refine ⟨fun t => (F.trans G₃) (κ t), (F.trans G₃).contDiff.comp hκ, fun t =>
    deriv_diffeomorph_comp_ne _ hκ ?_, (F.trans G₃).injective.comp hκi, ?_, ?_, fun t ht =>
    (hG₃U _).2 (hκU t ht), fun i => ⟨τ i, hτI i, hG₃ i⟩⟩
  · have h : HasDerivAt (fun t => p.1 + (t₁ + t * (t₂ - t₁)) * (ρ / 2))
        ((t₂ - t₁) * (ρ / 2)) t := by
      simpa using ((((hasDerivAt_id t).mul_const (t₂ - t₁)).const_add t₁).mul_const
        (ρ / 2)).const_add p.1
    have h' : HasDerivAt κ ((t₂ - t₁) * (ρ / 2), 0) t := h.prodMk (hasDerivAt_const t (p.2 + -s))
    rw [h'.deriv]
    exact fun h => (mul_pos (sub_pos.2 ht) (half_pos hρ)).ne' (congrArg Prod.fst h)
  · exact (congrArg G₃ hκ0).trans (hn p hp)
  · exact (congrArg G₃ hκ1).trans (hn q hq)

/-- The open unit square. -/
abbrev openSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

/-- Every point of the closed square is moved by less than `r` into the open square, by a
homothety. -/
theorem exists_shrink {r : ℝ} (hr : 0 < r) : ∃ φ : ℝ × ℝ → ℝ × ℝ, Continuous φ ∧
    ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ p ∈ openSquare ∧ dist (φ p) p < r := by
  obtain ⟨s, hs, hs1, hsr⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s < 2 * r :=
    ⟨min 1 r, lt_min one_pos hr, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have key : ∀ u ∈ Icc (0 : ℝ) 1, u + s * (1 / 2 - u) ∈ Ioo (0 : ℝ) 1 ∧
      |u + s * (1 / 2 - u) - u| < r := fun u hu => by
    have h1 := mul_nonneg (sub_nonneg.2 hs1) hu.1
    have h2 := mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hu.2)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have h3 := mul_nonneg hs.le hu.1
    have h4 := mul_nonneg hs.le (sub_nonneg.2 hu.2)
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨fun p => (p.1 + s * (1 / 2 - p.1), p.2 + s * (1 / 2 - p.2)), by fun_prop, fun p hp =>
    ⟨⟨(key _ hp.1).1, (key _ hp.2).1⟩, max_lt (key _ hp.1).2 (key _ hp.2).2⟩⟩

/-- The part in the open square of a neighbourhood of a connected subset of the closed square is
connected. -/
theorem isPreconnected_thickening_inter {K : Set (ℝ × ℝ)} (hK : IsPreconnected K)
    (hKs : K ⊆ Icc 0 1 ×ˢ Icc 0 1) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (thickening r K ∩ openSquare) := by
  obtain ⟨φ, hφ, hφs⟩ := exists_shrink hr
  have hφK : φ '' K ⊆ thickening r K ∩ openSquare := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_thickening_iff.2 ⟨q, hq, (hφs q (hKs hq)).2⟩, (hφs q (hKs hq)).1⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp [isPreconnected_empty]
  refine isPreconnected_of_forall (φ q₀) fun y hy => ?_
  obtain ⟨q, hq, hyq⟩ := mem_thickening_iff.1 hy.1
  refine ⟨φ '' K ∪ (ball q r ∩ openSquare), union_subset hφK fun z hz =>
    ⟨mem_thickening_iff.2 ⟨q, hq, hz.1⟩, hz.2⟩, Or.inl ⟨q₀, hq₀, rfl⟩, Or.inr ⟨hyq, hy.2⟩,
    (hK.image φ hφ.continuousOn).union (φ q) ⟨q, hq, rfl⟩ ⟨(hφs q (hKs hq)).2, (hφs q (hKs hq)).1⟩
      ((convex_ball q r).inter ((convex_Ioo 0 1).prod (convex_Ioo 0 1))).isPreconnected⟩

/-- Finitely many points of the open square near a compact subset `K` of the closed square, such
that each point of `K` is near one of them. -/
theorem exists_finite_near {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ Icc 0 1 ×ˢ Icc 0 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ W ⊆ thickening r K ∩ openSquare, W.Finite ∧ ∀ p ∈ K, ∃ w ∈ W, dist p w < 2 * r := by
  obtain ⟨φ, -, hφs⟩ := exists_shrink hr
  obtain ⟨t, htK, ht, hcov⟩ := hK.finite_cover_balls hr
  refine ⟨φ '' t, ?_, ht.image φ, fun p hp => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨mem_thickening_iff.2 ⟨q, htK hq, (hφs q (hKs (htK hq))).2⟩, (hφs q (hKs (htK hq))).1⟩
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov hp)
    refine ⟨φ q, ⟨q, hq, rfl⟩, ?_⟩
    have := dist_triangle_right p (φ q) q
    linarith [mem_ball.1 hpq, (hφs q (hKs (htK hq))).2]

end Published2.Links.TemperleyLieb
