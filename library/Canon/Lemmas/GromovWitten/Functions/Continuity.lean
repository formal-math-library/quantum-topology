/-
Continuity of functions with given polar parts in families.
-/
import Canon.Lemmas.GromovWitten.Functions.Limit
import Canon.Lemmas.GromovWitten.Functions.SpecialPoints

/-!
# Continuity of polar functions in families

Functions on model curves `D(w)` whose polar parts at the marks converge, and whose values at one
point of the core converge, are bounded: else multiples of them would have a limit without poles
which is not constant.  So they converge to the function on `D(w₀)` with the limiting polar parts,
also at the nodes, smoothed or not, and where a pole vanishes in the limit.

## Main results

* `GromovWitten.PolarPartsTendsto.exists_bound_of_point`.
* `GromovWitten.PolarPartsTendsto.tendstoUniformlyOn_core`,
  `GromovWitten.PolarPartsTendsto.tendstoUniformlyOn_regular`,
  `GromovWitten.PolarPartsTendsto.tendsto_sum_specialPoint`: convergence on the core, at the marks,
  at critical points and nodes.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff
open StableMappingClass.Moduli StableMappingClass.Moduli.CoverDiscs

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {α : Type*}
  {w : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8}
  {w₀ : Param F.crit C.nodes n} {R : α → Fin n → ℂ → ℂ} {R₀ : Fin n → ℂ → ℂ} {ρ : ℝ}

namespace PolarPartsTendsto

/-- A finer filter. -/
theorem mono {l l' : Filter α} (h : PolarPartsTendsto l w w₀ R R₀ ρ) (hl : l' ≤ l) :
    PolarPartsTendsto l' w w₀ R R₀ ρ where
  tendsto := h.tendsto.mono_left hl
  pos := h.pos
  le_one := h.le_one
  differentiableOn i := (h.differentiableOn i).filter_mono hl
  differentiableOn_limit := h.differentiableOn_limit
  tendstoUniformlyOn i K hKs hK U hU := (h.tendstoUniformlyOn i K hKs hK U hU).filter_mono hl

/-- Polar parts divided by numbers that tend to infinity tend to `0`. -/
theorem smul_zero {l : Filter α} (h : PolarPartsTendsto l w w₀ R R₀ ρ) {c : α → ℂ}
    (hc : Tendsto c l (𝓝 0)) : PolarPartsTendsto l w w₀ (fun a i ζ => c a * R a i ζ) 0 ρ where
  tendsto := h.tendsto
  pos := h.pos
  le_one := h.le_one
  differentiableOn i := (h.differentiableOn i).mono fun a ha => ha.const_mul (c a)
  differentiableOn_limit i := differentiableOn_const 0
  tendstoUniformlyOn i K hKs hK := by
    obtain ⟨M, hM⟩ := h.exists_bound hK hKs
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : ∀ᶠ a in l, ‖c a‖ * (|M| + 1) < ε := by
      have h2 := (hc.norm.mul_const (|M| + 1))
      rw [norm_zero, zero_mul] at h2
      exact h2.eventually (gt_mem_nhds hε)
    filter_upwards [hM, h1] with a ha h1 ζ hζ
    rw [dist_comm, dist_eq_norm, Pi.zero_apply, Pi.zero_apply, sub_zero, norm_mul]
    refine (mul_le_mul_of_nonneg_left ((ha ζ hζ).trans ?_) (norm_nonneg _)).trans_lt h1
    linarith [le_abs_self M]

variable {u : Ultrafilter α} (h : PolarPartsTendsto (u : Filter α) w w₀ R R₀ ρ) (hw₀ : ‖w₀‖ < 1 / 8)
  {hN : ∃ f P r, F.Normalises f P r} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  (hΦ : ∀ᶠ a in (u : Filter α), IsPolarFunction (F.curve (w a) hN (hw a))
    (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a)) {y : F.core}
  (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)

include h hw₀ hΦ hy

/-- **Functions with converging polar parts that are bounded at one point are bounded** on the
control set: else their multiples with maximum `1` there have a limit without poles, which is
constant, and `0` at the point. -/
theorem exists_bound_of_point {A : ℝ}
    (hA : ∀ᶠ a in (u : Filter α), ‖Φ a (F.ofCore (w a) (hw a) y)‖ ≤ A) :
    ∃ B : ℝ, ∀ᶠ a in (u : Filter α), ∀ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ →
      ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ B := by
  by_contra hcon
  have hbig : ∀ B : ℝ, ∀ᶠ a in (u : Filter α), ∃ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ ∧
      B < ‖Φ a (F.ofCore (w a) (hw a) x)‖ := fun B => by
    refine (Ultrafilter.eventually_not.2 fun h' => hcon ⟨B, h'⟩).mono fun a ha => ?_
    push Not at ha
    exact ha
  set K : Set F.core := Subtype.val ⁻¹' controlSet F w₀ ρ
  have hK : IsCompact K := Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_controlSet hw₀ h.le_one).1 (by simpa using (isCompact_controlSet hw₀ h.le_one).2)
  -- the functions have a maximum on the control set
  have hmax : ∀ᶠ a in (u : Filter α), ∃ x ∈ K, ∀ z ∈ K,
      ‖Φ a (F.ofCore (w a) (hw a) z)‖ ≤ ‖Φ a (F.ofCore (w a) (hw a) x)‖ := by
    have h1 : ∀ᶠ a in (u : Filter α), ∀ i, (w a).2.2 i ∈ ball (w₀.2.2 i) (ρ / 2) :=
      eventually_all.2 fun i => h.tendsto_mark i (ball_mem_nhds _ (half_pos h.pos))
    filter_upwards [hΦ, h1, hbig 0] with a ha h1 ⟨x₀, hx₀, _⟩
    refine hK.exists_isMaxOn (f := fun x : F.core => ‖Φ a (F.ofCore (w a) (hw a) x)‖) ⟨x₀, hx₀⟩
      fun x hx => ?_
    have h2 := (ha.mdifferentiableAt (F.ofCore (w a) (hw a) x) fun i hi => hx.2 i
      ⟨_, h1 i, congrArg Subtype.val ((F.model (w a) (hw a)).inl_injective hi)⟩).continuousAt
    exact (ContinuousAt.comp (f := F.ofCore (w a) (hw a)) (x := x) h2
      (F.model (w a) (hw a)).isOpenEmbedding_inl.continuous.continuousAt).norm.continuousWithinAt
  have hex : ∀ a, ∃ x : F.core, (∃ x ∈ K, ∀ z ∈ K,
      ‖Φ a (F.ofCore (w a) (hw a) z)‖ ≤ ‖Φ a (F.ofCore (w a) (hw a) x)‖) → x ∈ K ∧ ∀ z ∈ K,
      ‖Φ a (F.ofCore (w a) (hw a) z)‖ ≤ ‖Φ a (F.ofCore (w a) (hw a) x)‖ := fun a => by
    by_cases hx : ∃ x ∈ K, ∀ z ∈ K,
      ‖Φ a (F.ofCore (w a) (hw a) z)‖ ≤ ‖Φ a (F.ofCore (w a) (hw a) x)‖
    exacts [hx.imp fun x hx _ => hx, ⟨y, fun h' => absurd h' hx⟩]
  choose x hx using hex
  set M : α → ℝ := fun a => ‖Φ a (F.ofCore (w a) (hw a) (x a))‖ with hM
  have hMtop : Tendsto M (u : Filter α) atTop := tendsto_atTop.2 fun B => by
    filter_upwards [hbig B, hmax] with a ⟨z, hz, hB⟩ ha
    exact hB.le.trans ((hx a ha).2 z hz)
  have hc : Tendsto (fun a => ((M a)⁻¹ : ℂ)) (u : Filter α) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hMtop)
    simpa [comp_def] using this
  -- the multiples with maximum `1`
  set Ψ : ∀ a, F.Carrier (w a) (hw a) → ℂ := fun a P => ((M a)⁻¹ : ℂ) * Φ a P with hΨ
  have hpos : ∀ᶠ a in (u : Filter α), 0 < M a := hMtop.eventually_gt_atTop 0
  have hnorm : ∀ᶠ a in (u : Filter α), ∀ P, ‖Ψ a P‖ = ‖Φ a P‖ / M a := hpos.mono fun a ha P => by
    rw [hΨ, norm_mul, norm_inv, Complex.norm_of_nonneg ha.le, inv_mul_eq_div]
  have h' := h.smul_zero hc
  have hΨp : ∀ᶠ a in (u : Filter α), IsPolarFunction (F.curve (w a) hN (hw a))
      (fun i P => (M a : ℂ)⁻¹ * R a i (markCoord F (w a) (hw a) i P)) (Ψ a) :=
    hΦ.mono fun a ha => ha.const_mul _
  have hΨB : ∀ᶠ a in (u : Filter α), ∀ z : F.core, (z : C.carrier) ∈ controlSet F w₀ ρ →
      ‖Ψ a (F.ofCore (w a) (hw a) z)‖ ≤ 1 := by
    filter_upwards [hnorm, hmax, hpos] with a ha hm hp z hz
    rw [ha, div_le_one hp]
    exact (hx a hm).2 z hz
  -- have a constant limit
  have hL := h'.isPolarFunction_polarLim hw₀ hΨp hΨB
  set L := polarLim u Ψ (fun a i ζ => (M a : ℂ)⁻¹ * R a i ζ) 0 w₀ hw₀
  have hconst : ∀ P Q, L P = L Q := fun P Q => by
    refine eq_of_mdifferentiable (F.curve w₀ hN hw₀) (fun z => ?_) hL.node_eq P Q
    by_cases hz : ∃ i, (F.curve w₀ hN hw₀).mark i = z
    · obtain ⟨i, rfl⟩ := hz
      exact (hL.sub i).congr_of_eventuallyEq (Eventually.of_forall fun _ => (sub_zero _).symm)
    · exact hL.mdifferentiableAt z fun i hi => hz ⟨i, hi⟩
  have hy0 : L (F.ofCore w₀ hw₀ y) = 0 := by
    have h1 := (h'.tendstoUniformlyOn_polarLim hw₀ hΨp hΨB (isCompact_singleton (x := y))
      fun i hi => hy i hi).tendsto_at (mem_singleton y)
    refine tendsto_nhds_unique h1 (squeeze_zero_norm' (a := fun a => A / M a) ?_
      (hMtop.const_div_atTop A))
    filter_upwards [hnorm, hpos, hA] with a ha hp hA
    rw [ha]
    gcongr
  have h2 := Metric.tendstoUniformlyOn_iff.1 (h'.tendstoUniformlyOn_polarLim hw₀ hΨp hΨB hK
    fun i hi => hi.2 i ⟨_, mem_ball_self (half_pos h.pos), rfl⟩) 1 one_pos
  obtain ⟨a, h2, hm, hp, hn⟩ := (h2.and (hmax.and (hpos.and hnorm))).exists
  have h3 := h2 (x a) (hx a hm).1
  change dist (L (F.ofCore w₀ hw₀ (x a))) _ < 1 at h3
  rw [hconst _ (F.ofCore w₀ hw₀ y), hy0, dist_zero_left, hn, div_self hp.ne'] at h3
  exact lt_irrefl _ h3

end PolarPartsTendsto

/-- Uniform convergence along all ultrafilters of a filter is uniform convergence along it. -/
theorem tendstoUniformlyOn_of_ultrafilter {β : Type*} {l : Filter α} {G : α → β → ℂ} {g : β → ℂ}
    {K : Set β} (h : ∀ u : Ultrafilter α, (u : Filter α) ≤ l →
      TendstoUniformlyOn G g (u : Filter α) K) : TendstoUniformlyOn G g l K :=
  fun U hU => mem_iff_ultrafilter.2 fun u hu => h u hu U hU

namespace PolarPartsTendsto

variable {l : Filter α} (h : PolarPartsTendsto l w w₀ R R₀ ρ) {hw₀ : ‖w₀‖ < 1 / 8}
  {hN : ∃ f P r, F.Normalises f P r} {Φ : ∀ a, F.Carrier (w a) (hw a) → ℂ}
  (hΦ : ∀ᶠ a in l, IsPolarFunction (F.curve (w a) hN (hw a))
    (fun i P => R a i (markCoord F (w a) (hw a) i P)) (Φ a))
  {Φ₀ : F.Carrier w₀ hw₀ → ℂ} (hΦ₀ : IsPolarFunction (F.curve w₀ hN hw₀)
    (fun i P => R₀ i (markCoord F w₀ hw₀ i P)) Φ₀) {y : F.core}
  (hy : ∀ i, markCore F w₀ hw₀ i ≠ y)
  (hlim : Tendsto (fun a => Φ a (F.ofCore (w a) (hw a) y)) l (𝓝 (Φ₀ (F.ofCore w₀ hw₀ y))))

include h hΦ hΦ₀ hy hlim

/-- Along an ultrafilter the limit is the polar function with the right value at one point. -/
theorem exists_polarLim_eq {u : Ultrafilter α} (hu : (u : Filter α) ≤ l) :
    (∃ B : ℝ, ∀ᶠ a in (u : Filter α), ∀ x : F.core, (x : C.carrier) ∈ controlSet F w₀ ρ →
      ‖Φ a (F.ofCore (w a) (hw a) x)‖ ≤ B) ∧ polarLim u Φ R R₀ w₀ hw₀ = Φ₀ := by
  have hu' := h.mono hu
  obtain ⟨B, hB⟩ := hu'.exists_bound_of_point hw₀ (hΦ.filter_mono hu) hy
    (A := ‖Φ₀ (F.ofCore w₀ hw₀ y)‖ + 1)
    ((hlim.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono hu)
  refine ⟨⟨B, hB⟩, ?_⟩
  obtain ⟨c, hc⟩ := (hu'.isPolarFunction_polarLim hw₀ (hΦ.filter_mono hu) hB).exists_eq_add hΦ₀
  have h1 := (hu'.tendstoUniformlyOn_polarLim hw₀ (hΦ.filter_mono hu) hB
    (isCompact_singleton (x := y)) fun i hi => hy i hi).tendsto_at (mem_singleton y)
  have h2 := tendsto_nhds_unique h1 (hlim.mono_left hu)
  have h3 := hc (F.ofCore w₀ hw₀ y)
  rw [h2, left_eq_add] at h3
  exact funext fun P => by rw [hc P, h3, add_zero]

/-- **Continuity on the core**: on compact sets without the marks the functions converge
uniformly. -/
theorem tendstoUniformlyOn_core {K : Set F.core} (hK : IsCompact K)
    (hK₀ : ∀ i, markCore F w₀ hw₀ i ∉ K) :
    TendstoUniformlyOn (fun a x => Φ a (F.ofCore (w a) (hw a) x))
      (fun x => Φ₀ (F.ofCore w₀ hw₀ x)) l K :=
  tendstoUniformlyOn_of_ultrafilter fun u hu => by
    obtain ⟨⟨B, hB⟩, he⟩ := h.exists_polarLim_eq hΦ hΦ₀ hy hlim hu
    rw [← he]
    exact (h.mono hu).tendstoUniformlyOn_polarLim hw₀ (hΦ.filter_mono hu) hB hK hK₀

/-- **Continuity at the marks**: the regular parts converge uniformly near each mark. -/
theorem tendstoUniformlyOn_regular (i : Fin n) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ ball (w₀.2.2 i) ρ) :
    TendstoUniformlyOn (fun a ζ => Φ a (discPoint F (w a) (hw a) i ζ) - R a i ζ)
      (fun ζ => Φ₀ (discPoint F w₀ hw₀ i ζ) - R₀ i ζ) l K :=
  tendstoUniformlyOn_of_ultrafilter fun u hu => by
    obtain ⟨⟨B, hB⟩, he⟩ := h.exists_polarLim_eq hΦ hΦ₀ hy hlim hu
    refine (((h.mono hu).tendstoUniformlyOn_regularLim hw₀ (hΦ.filter_mono hu) hB i).2 K hKs
      hK).congr_right fun ζ hζ => ?_
    rw [← he, (h.mono hu).polarLim_discPoint hw₀ (hΦ.filter_mono hu) hB (hKs hζ),
      add_sub_cancel_right]

/-- **Continuity at critical points and nodes**: the values at all special points together
converge. -/
theorem tendsto_sum_specialPoint {G : ℂ → ℂ} (hG : Continuous G) :
    Tendsto (fun a => ∑ s, G (Φ a (F.specialPoint (w a) (hw a) s))) l
      (𝓝 (∑ s, G (Φ₀ (F.specialPoint w₀ hw₀ s)))) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun u hu => ?_
  obtain ⟨⟨B, hB⟩, he⟩ := h.exists_polarLim_eq hΦ hΦ₀ hy hlim hu
  have h1 : ∀ s, limitFun u Φ w₀ hw₀ (markCore F w₀ hw₀) (F.specialPoint w₀ hw₀ s) =
      Φ₀ (F.specialPoint w₀ hw₀ s) := fun s => by
    rw [← he, polarLim_of_ne fun i => F.specialPoint_ne_ofCore w₀ hw₀ _ _]
  have h2 := ((h.mono hu).isHolomorphicFamily hw₀ (hΦ.filter_mono hu)
    hB).tendsto_sum_specialPoint (hw₀ := hw₀) hG
  simpa only [h1] using h2

end PolarPartsTendsto

end GromovWitten
