/-
Small level curves under an exact map are switched loops.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Exact
import Canon.Lemmas.Knot.RectSurface.Surface.LocalInterior
import Canon.Lemmas.Knot.RectSurface.Surface.LocalJoint
import Canon.Lemmas.Knot.RectSurface.Surface.LocalVertex
import Canon.Lemmas.Knot.RectSurface.Surface.TileLines

/-!
# The level curves near the spine are switched

The switched neighbourhoods of the joints, of the vertices and of the other points of the spine
cover it, so for small levels the curves are switched loops with one switch at every mark
(`Knot.SpineModel.eventually_isSwitched`); hence levelled, sign framed data carry switched loops of
the same type (`Knot.SpineModel.exists_switched`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {η : ℝ}

/-- In `U` a mark is a switch of the level curves at most once and, for small levels, at least
once. -/
def HasSwitchAt (g : ℕ) (a : ℕ → ℝ) (d : SpineData) (r : ℕ → Rail) (η : ℝ)
    (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) (U : Set (ℂ × ℂ)) (M : ℝ × ℝ) : Prop :=
  (∀ u > 0, ∀ θ φ, level g a u θ ∈ U → level g a u φ ∈ U →
    f (level g a u θ) 2 = 0 → f (level g a u φ) 2 = 0 →
    IsColumn g d r η (f (level g a u θ)) M.1 → IsRow g d r η (f (level g a u θ)) M.2 →
    IsColumn g d r η (f (level g a u φ)) M.1 → IsRow g d r η (f (level g a u φ)) M.2 →
    level g a u θ = level g a u φ) ∧
  ∀ᶠ u in 𝓝[>] 0, ∃ θ, level g a u θ ∈ U ∧ f (level g a u θ) 2 = 0 ∧
    IsColumn g d r η (f (level g a u θ)) M.1 ∧ IsRow g d r η (f (level g a u θ)) M.2

theorem IsLocallySwitched.hasSwitchAt {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {U : Set (ℂ × ℂ)}
    {ι : Type*} {M : ι → ℝ × ℝ} {up : ι → Prop} (h : IsLocallySwitched g a d r η f U M up)
    (j : ι) : HasSwitchAt g a d r η f U (M j) :=
  ⟨fun u hu θ φ => h.unique u hu θ φ j, h.exists_switch j⟩

theorem loop_ofReal_add_int_mul (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) (n : ℤ) :
    loop g a k ((θ + n * (2 * π) : ℝ) : ℂ) = loop g a k θ := by
  push_cast
  exact (show Function.Periodic (loop g a k) (2 * π) from loop_add_two_pi g a k).int_mul n θ

/-- **The level curves under an exact map are switched.** -/
theorem eventually_isSwitched (hr : IsRoots g a) (hδ : IsWindow g a δ)
    (h : IsRectilinear g a δ d r) (hl : IsLevelled g a d r) (hf : IsSignFramed g d r)
    (hη : IsGap g r η) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set (ℂ × ℂ)}
    (hO : IsOpen O) (hsO : spine g a ⊆ O) (hfs : ContDiffOn ℝ ∞ f O)
    (hjet : ∀ k < 2 * g, ∀ θ : ℝ, f (loop g a k θ) = d.c k θ ∧
      fderiv ℝ (f ∘ loop g a k) θ = tangentMap (deriv (d.c k) θ) (d.ν k θ))
    (hjoint : ∀ k < 2 * g, ∀ i ∈ Finset.range (2 * (r k).m), ∃ N : EuclideanSpace ℝ (Fin 3),
      N 2 = 0 ∧ d.ν k ((r k).τ i) = jointSpeed a k ((r k).τ i) • N ∧
      ∀ᶠ q in 𝓝 (loop g a k ((r k).τ i)),
        f q = jointExact a k ((r k).τ i) (d.c k) N q.1)
    (hvert : ∀ k, k + 1 < 2 * g → ∀ᶠ q in 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)),
      f q = vertexMap (d.p k) (d.A k) (d.B k) (d.D k) k q) :
    ∀ᶠ u in 𝓝[>] 0, IsSwitched g d r η fun θ => f (level g a u θ) := by
  classical
  -- the neighbourhoods of the joints and of the vertices
  have hJ : ∀ x : Σ k : Fin (2 * g), Fin (r k).m × Bool,
      ∃ U ∈ 𝓝 (loop g a x.1 ((r x.1).τ (jointIndex (x.2.1 : ℤ) x.2.2))),
        IsLocallySwitched g a d r η f U
          (fun s : Bool => markAt g d r η (.inl (x, s)))
          (fun s => IsMarkX g d r (.inl (x, s))) := by
    rintro ⟨k, q, b⟩
    obtain ⟨i₀, hi₀, e⟩ : ∃ i₀ ∈ Finset.range (2 * (r k).m), jointIndex (q : ℤ) b = (i₀ : ℕ) :=
      ⟨2 * q + b.toNat, Finset.mem_range.2 (by have := b.toNat_le; omega),
        by cases b <;> simp [jointIndex]⟩
    obtain ⟨N, hN2, hN, hfe⟩ := hjoint k k.isLt i₀ hi₀
    rw [← e] at hN hfe
    exact exists_isLocallySwitched_joint hr hδ h hl hf hη k.isLt _ hN2
      (fun l _ => by rw [hN, PiLp.smul_apply, smul_eq_mul]) hfe
  choose UJ hUJ hJs using hJ
  have hV : ∀ l : Fin (2 * g - 1), ∃ U ∈ 𝓝 (((a (l + 1) : ℝ) : ℂ), (0 : ℂ)),
      IsLocallySwitched g a d r η f U
        (fun s : Bool × Bool => markAt g d r η (.inr (l, s)))
        (fun s => IsMarkX g d r (.inr (l, s))) := fun l =>
    exists_isLocallySwitched_vertex hr hδ h hl hη (by omega) (hvert l (by omega))
  choose UV hUV hVs using hV
  obtain ⟨UM, hUM⟩ : ∃ UM : MarkIndex g r → Set (ℂ × ℂ),
      UM = Sum.elim (fun x => UJ x.1) (fun y => UV y.1) := ⟨_, rfl⟩
  have hsw : ∀ μ, HasSwitchAt g a d r η f (UM μ) (markAt g d r η μ) := by
    rw [hUM]
    rintro (⟨x, s⟩ | ⟨l, s⟩)
    exacts [(hJs x).hasSwitchAt s, (hVs l).hasSwitchAt s]
  -- what holds at a point of the spine
  have hgood : ∀ p ∈ spine g a, ∀ᶠ q in 𝓝 p, ∀ u > 0, ∀ θ, level g a u θ = q →
      (0 ≤ f q 2 → ∃ A, IsColumn g d r η (f q) A) ∧
      (f q 2 ≤ 0 → ∃ B, IsRow g d r η (f q) B) ∧
      (0 < f q 2 → deriv (fun t => f (level g a u t)) θ 1 ≠ 0) ∧
      (f q 2 < 0 → deriv (fun t => f (level g a u t)) θ 0 ≠ 0) ∧
      (f q 2 = 0 → ∃ μ, q ∈ UM μ ∧ IsColumn g d r η (f q) (markAt g d r η μ).1 ∧
        IsRow g d r η (f q) (markAt g d r η μ).2 ∧
        (0 < deriv (fun t => f (level g a u t)) θ 2 ∧ IsMarkX g d r μ ∨
          deriv (fun t => f (level g a u t)) θ 2 < 0 ∧ ¬ IsMarkX g d r μ)) := by
    intro p hp
    suffices hU : ∃ U ∈ 𝓝 p, ∃ (ι : Type) (μ : ι → MarkIndex g r) (M : ι → ℝ × ℝ)
        (up : ι → Prop), IsLocallySwitched g a d r η f U M up ∧
          ∀ j, UM (μ j) = U ∧ markAt g d r η (μ j) = M j ∧ (IsMarkX g d r (μ j) ↔ up j) by
      obtain ⟨U, hU, ι, μ, M, up, hS, hμ⟩ := hU
      filter_upwards [hU] with q hq u hu θ hθ
      subst hθ
      refine ⟨hS.column u hu θ hq, hS.row u hu θ hq, hS.deriv_one u hu θ hq,
        hS.deriv_zero u hu θ hq, fun h0 => ?_⟩
      obtain ⟨j, hc, hrw, hsgn⟩ := hS.switch u hu θ hq h0
      obtain ⟨e1, e2, e3⟩ := hμ j
      exact ⟨μ j, e1.symm ▸ hq, e2.symm ▸ hc, e2.symm ▸ hrw, by rw [e3]; exact hsgn⟩
    obtain ⟨k, hk, θ, rfl⟩ := exists_loop_eq hr hp
    by_cases h0 : k ≠ 0 ∧ ∃ n : ℤ, θ = n * (2 * π)
    · obtain ⟨hk0, n, rfl⟩ := h0
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      set l : Fin (2 * g - 1) := ⟨j, by omega⟩ with hldef
      refine ⟨UV l, ?_, Bool × Bool, fun s => .inr (l, s), _, _, hVs l, fun s =>
        ⟨by rw [hUM]; rfl, rfl, Iff.rfl⟩⟩
      have e := loop_ofReal_add_int_mul g a (j + 1) 0 n
      rw [zero_add, loop_zero] at e
      rw [e]
      exact hUV l
    by_cases h1 : k + 1 < 2 * g ∧ ∃ n : ℤ, θ = π + n * (2 * π)
    · obtain ⟨hk1, n, rfl⟩ := h1
      set l : Fin (2 * g - 1) := ⟨k, by omega⟩ with hldef
      refine ⟨UV l, ?_, Bool × Bool, fun s => .inr (l, s), _, _, hVs l, fun s =>
        ⟨by rw [hUM]; rfl, rfl, Iff.rfl⟩⟩
      rw [loop_ofReal_add_int_mul, loop_pi]
      exact hUV l
    by_cases h2 : ∃ i, θ = (r k).τ i
    · obtain ⟨i, rfl⟩ := h2
      obtain ⟨q, b, n, rfl⟩ := h.exists_jointIndex hk i
      set x : Σ k : Fin (2 * g), Fin (r k).m × Bool := ⟨⟨k, hk⟩, q, b⟩ with hx
      refine ⟨UJ x, ?_, Bool, fun s => .inl (x, s), _, _, hJs x, fun s =>
        ⟨by rw [hUM]; rfl, rfl, Iff.rfl⟩⟩
      rw [(h.rail k hk).period_int, loop_ofReal_add_int_mul]
      exact hUJ x
    push Not at h0 h1 h2
    obtain ⟨U, hU, hS⟩ := exists_isLocallySwitched_interior hr hδ h hl hf hη hk
      (or_iff_not_imp_left.2 h0) (or_iff_not_imp_left.2 fun hne => h1 (by omega)) h2 hO
      (hsO hp) hfs (hjet k hk)
    exact ⟨U, hU, Empty, fun j => j.elim, _, _, hS, fun j => j.elim⟩
  obtain ⟨u₀, hu₀, hsmall⟩ := exists_level_mem hr
    (eventually_nhdsSet_iff_forall.2 fun p hp => (hgood p hp).and (hO.mem_nhds (hsO hp)))
  filter_upwards [Ioc_mem_nhdsGT hu₀, eventually_all.2 fun μ => (hsw μ).2] with u hu hex
  have hG := fun θ => (hsmall u hu θ).1 u hu.1 θ rfl
  have hfwd : ∀ μ, ∃ θ, f (level g a u θ) 2 = 0 ∧
      IsColumn g d r η (f (level g a u θ)) (markAt g d r η μ).1 ∧
      IsRow g d r η (f (level g a u θ)) (markAt g d r η μ).2 ∧
      (0 < deriv (fun t => f (level g a u t)) θ 2 ∧ IsMarkX g d r μ ∨
        deriv (fun t => f (level g a u t)) θ 2 < 0 ∧ ¬ IsMarkX g d r μ) := by
    intro μ
    obtain ⟨θ, -, h0, hc, hrw⟩ := hex μ
    obtain ⟨ν, -, hc', hrw', hsgn⟩ := (hG θ).2.2.2.2 h0
    obtain rfl : μ = ν := h.markAt_injective hη hf hr hδ.1.le
      (Prod.ext (hc.unique hη h hc') (hrw.unique hη h hrw'))
    exact ⟨θ, h0, hc, hrw, hsgn⟩
  refine ⟨contDiff_iff_contDiffAt.2 fun θ => ?_, fun θ => ?_, fun θ => (hG θ).1,
    fun θ => (hG θ).2.1, fun θ => (hG θ).2.2.1, fun θ => (hG θ).2.2.2.1, fun θ h0 => ?_,
    fun M hM => ?_, fun M hM => ?_, fun θ φ M h0 h0' hc hrw hc' hrw' => ?_⟩
  · exact ContDiffAt.comp (g := f) θ (hfs.contDiffAt (hO.mem_nhds (hsmall u hu θ).2))
      (contDiff_level hu.1).contDiffAt
  · simp only [periodic_level g a u θ]
  · obtain ⟨μ, -, hc, hrw, hsgn⟩ := (hG θ).2.2.2.2 h0
    refine ⟨_, hc, hrw, ?_⟩
    rcases hsgn with ⟨hs, hx⟩ | ⟨hs, hx⟩
    · exact Or.inl ⟨hs, (xMarks_eq h).symm ▸ mem_image_of_mem _ hx⟩
    · exact Or.inr ⟨hs, (oMarks_eq h).symm ▸ mem_image_of_mem _ hx⟩
  · rw [xMarks_eq h] at hM
    obtain ⟨μ, hμ, rfl⟩ := hM
    obtain ⟨θ, h0, hc, hrw, hs⟩ := hfwd μ
    rcases hs with ⟨hs, -⟩ | ⟨-, hx⟩
    exacts [⟨θ, h0, hs, hc, hrw⟩, absurd hμ hx]
  · rw [oMarks_eq h] at hM
    obtain ⟨μ, hμ, rfl⟩ := hM
    obtain ⟨θ, h0, hc, hrw, hs⟩ := hfwd μ
    rcases hs with ⟨-, hx⟩ | ⟨hs, -⟩
    exacts [absurd hx hμ, ⟨θ, h0, hs, hc, hrw⟩]
  · obtain ⟨μ, hq, hc₁, hrw₁, -⟩ := (hG θ).2.2.2.2 h0
    obtain ⟨ν, hq', hc₂, hrw₂, -⟩ := (hG φ).2.2.2.2 h0'
    obtain rfl : μ = ν := h.markAt_injective hη hf hr hδ.1.le
      (Prod.ext ((hc₁.unique hη h hc).trans (hc'.unique hη h hc₂))
        ((hrw₁.unique hη h hrw).trans (hrw'.unique hη h hrw₂)))
    obtain ⟨n, hn⟩ := level_eq_level hu.1 ((hsw μ).1 u hu.1 θ φ hq hq' h0 h0' hc₁ hrw₁ hc₂ hrw₂)
    exact ⟨n, by linarith⟩

/-- **Levelled, sign framed data carry switched loops of the same type.** -/
theorem exists_switched (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (hf : IsSignFramed g d r) (hη : IsGap g r η) :
    ∃ d' : SpineData, IsRectilinear g a δ d' r ∧ IsSignFramed g d' r ∧
      ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∃ K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ θ, K 0 θ = realise g a δ d (level g a u θ)) ∧ K.IsotopicB L ∧
          IsSwitched g d' r η (L 0) := by
  obtain ⟨ν', f, O, ρ, N, hrect, hframe, hO, hsO, hfs, hρ, hρπ, hiso, -, hjet, hone, hex, hvtx⟩ :=
    exists_exact hr hδ h hf
  have hl' : IsLevelled g a { d with ν := ν' } r :=
    ⟨hl.joint, hl.vertical, hl.horizontal, hl.axis⟩
  have hev := eventually_isSwitched hr hδ hrect hl' hframe hη hO hsO hfs hjet
    (fun k hk i hi => by
      obtain ⟨hz, hN2, hν⟩ := hone k hk i hi ((r k).τ i) (by simp [hρ.le])
      refine ⟨N k i, hN2, hν, ?_⟩
      set p := loop g a k (((r k).τ i : ℝ) : ℂ) with hp
      obtain ⟨w1, w2⟩ := h.window_lt hk i
      have hx := re_loopX_mem hr hk ((r k).τ i)
      have hre : Tendsto (fun q : ℂ × ℂ => q.1.re) (𝓝 p) (𝓝 (loopX a k ((r k).τ i)).re) :=
        (continuous_re.comp continuous_fst).tendsto p
      have hzone : ∀ᶠ q in 𝓝 p, q.1.re ∈ edgeZone g a δ k := by
        refine Filter.Eventually.and ?_ ?_
        · refine eventually_or_distrib_left.2 (or_iff_not_imp_left.2 fun h0 => ?_)
          suffices hlt : a k + δ < (loopX a k ((r k).τ i)).re by
            exact (hre.eventually (eventually_gt_nhds hlt)).mono fun q hq => le_of_lt hq
          have := w2 (Nat.pos_of_ne_zero h0)
          rw [abs_of_nonneg (sub_nonneg.2 hx.1)] at this
          linarith
        · refine eventually_or_distrib_left.2 (or_iff_not_imp_left.2 fun h1 => ?_)
          suffices hlt : (loopX a k ((r k).τ i)).re < a (k + 1) - δ by
            exact (hre.eventually (eventually_lt_nhds hlt)).mono fun q hq => le_of_lt hq
          have := w1 (by omega)
          rw [abs_of_nonpos (sub_nonpos.2 hx.2)] at this
          linarith
      have heta : eta g a k p = exp (((r k).τ i : ℝ) * I) := eta_loop hr hk _
      have hang : ∀ᶠ q in 𝓝 p, Real.cos ρ ≤ angleCos ((r k).τ i) (eta g a k q) := by
        have hc := ContinuousAt.comp (g := angleCos ((r k).τ i))
          (contDiffAt_angleCos _ (heta ▸ exp_ne_zero _)).continuousAt
          (contDiffAt_eta hr hk (q := p) (ofReal_mem_loopDomain hr hk _)).continuousAt
        refine (hc.eventually (eventually_gt_nhds ?_)).mono fun q hq => hq.le
        rw [comp_apply, heta, angleCos_exp_mul_I, sub_self, Real.cos_zero]
        calc Real.cos ρ < Real.cos 0 :=
              Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hρ
          _ = 1 := Real.cos_zero
      filter_upwards [hO.mem_nhds (hsO (loop_mem_spine hr hk _)), hzone, hang] with q hq hz' ha
      exact hex k hk i hi q hq hz' ha)
    (fun k hk => by
      have hp : ((((a (k + 1) : ℝ) : ℂ), (0 : ℂ)) : ℂ × ℂ) ∈ O :=
        hsO (vertex_mem_spine hr hk)
      have hre : ∀ᶠ q in 𝓝 (((a (k + 1) : ℝ) : ℂ), (0 : ℂ)), |q.1.re - a (k + 1)| < δ / 2 :=
        ((((continuous_re.comp continuous_fst).tendsto _).sub_const _).abs).eventually
          (eventually_lt_nhds (by simpa using half_pos hδ.1))
      filter_upwards [hO.mem_nhds hp, hre] with q hq hq'
      exact hvtx k hk q hq hq')
  obtain ⟨u₁, hu₁, hu₁'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  obtain ⟨u₂, hu₂, hu₂'⟩ := hiso
  refine ⟨_, hrect, hframe, min (u₁ / 2) u₂, lt_min (half_pos hu₁) hu₂, fun u hu => ?_⟩
  obtain ⟨K, L, hK, hL, hKL⟩ := hu₂' u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  refine ⟨K, L, hK, hKL, ?_⟩
  rw [show (L 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = fun θ => f (level g a u θ) from funext hL]
  exact hu₁' ⟨hu.1, by linarith [hu.2.trans (min_le_left (u₁ / 2) u₂)]⟩

end Knot.SpineModel

end
