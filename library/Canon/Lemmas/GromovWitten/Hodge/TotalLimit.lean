/-
Converging sequences of the total space of the Hodge bundle.
-/
import Canon.Lemmas.GromovWitten.Hodge.Total

/-!
# Converging sequences of the total space of the Hodge bundle

The total space of a curve bundle is first countable.  A converging sequence of the total space of
the Hodge bundle is given in the end by converging differentials on converging curves.
So a map out of this space is continuous when it carries such differentials to converging points.

## Main results

* `GromovWitten.CurveBundle.nhds_ofChart`: neighbourhoods in the total space.
* `GromovWitten.exists_isNearLimit_of_tendsto`: converging sequences of differentials.
* `GromovWitten.continuous_of_isNearLimit`: continuous maps out of the total space.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

namespace CurveBundle

variable {ι : Type} [Fintype ι] {w : ι → ℕ} (V : CurveBundle g n w)

/-- A chart of curves gives the neighbourhoods of a point of the total space. -/
theorem nhds_ofChart {d : ℕ} {c : OrbifoldChart d (StableNodalCurve.Moduli g n)} (X : CurveChart c)
    {q : (Fin d → ℂ) × (ι → ℂ)} (hq : q.1 ∈ V.chartBase X) :
    𝓝 (V.ofChart X q) = Filter.map (V.ofChart X) (𝓝 q) := by
  have hO := (V.isOpen_chartBase X).prod (isOpen_univ (X := ι → ℂ))
  have hqO : V.chartBase X ×ˢ univ ∈ 𝓝 q := hO.mem_nhds ⟨hq, mem_univ _⟩
  refine le_antisymm (fun s hs => ?_) ((V.continuousOn_ofChart X).continuousAt hqO)
  obtain ⟨U, hU, hUo, hqU⟩ := mem_nhds_iff.1 (inter_mem hs hqO)
  exact mem_of_superset ((V.isOpen_image_ofChart X hUo fun x hx => (hU hx).2).mem_nhds
    (mem_image_of_mem _ hqU)) (image_subset_iff.2 fun x hx => (hU hx).1)

omit [Fintype ι] in
/-- Each point of the total space lies over the centre of a chart of curves. -/
theorem exists_ofChart_eq (x : V.Total) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)) (X : CurveChart c)
      (y : ι → ℂ), 0 ∈ V.chartBase X ∧ V.ofChart X (0, y) = x := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  have hg : 2 < 2 * g + n := by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (StableNodalCurve.Moduli.mk C)
  obtain ⟨c, hc, -, -, -, ⟨X⟩⟩ := exists_curveChart hg C
  obtain ⟨e, he⟩ := mk_eq_mk_iff.1 (hc.symm.trans (X.apply_eq 0 c.zero_mem))
  refine ⟨c, X, V.frame _ _ _ (V.map e he v), ⟨c.zero_mem, X.param_zero ▸ V.zero_mem_domain _ _⟩,
    Total.mk_eq_mk_iff.2 ⟨_, he.symm, ?_⟩⟩
  rw [LinearEquiv.symm_apply_apply, V.map_symm_map]

instance : FirstCountableTopology V.Total := ⟨fun x => by
  obtain ⟨c, X, y, h0, rfl⟩ := V.exists_ofChart_eq x
  rw [V.nhds_ofChart X h0]
  infer_instance⟩

end CurveBundle

/-- A sequence that tends to the image of a filter is in the end the image of one that tends to the
filter. -/
theorem exists_tendsto_of_tendsto_map {α β : Type*} {l : Filter α} [l.IsCountablyGenerated]
    [Nonempty α] {f : α → β} {x : ℕ → β} (hx : Tendsto x atTop (Filter.map f l)) :
    ∃ q : ℕ → α, Tendsto q atTop l ∧ ∀ᶠ k in atTop, f (q k) = x k := by
  classical
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  have hev : ∀ i, ∀ᶠ k in atTop, x k ∈ f '' B i := fun i => hx.eventually (image_mem_map (hB.mem i))
  let m : ℕ → ℕ := fun k => Nat.findGreatest (fun i => x k ∈ f '' B i) k
  have hq : ∀ k, ∃ q, x k ∈ f '' B 0 → q ∈ B (m k) ∧ f q = x k := fun k => by
    by_cases h : x k ∈ f '' B 0
    · obtain ⟨q, hq⟩ := Nat.findGreatest_spec (P := fun i => x k ∈ f '' B i) k.zero_le h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨Classical.arbitrary α, fun h' => (h h').elim⟩
  choose q hq using hq
  refine ⟨q, hB.tendsto_right_iff.2 fun i _ => ?_, (hev 0).mono fun k hk => (hq k hk).2⟩
  filter_upwards [hev 0, hev i, eventually_ge_atTop i] with k h0 hi hk
  exact hB.antitone (Nat.le_findGreatest hk hi) (hq k h0).1

/-- **A converging sequence of the total space of the Hodge bundle** consists in the end of
converging differentials on converging curves. -/
theorem exists_isNearLimit_of_tendsto {x : ℕ → (hodgeBundle g n).Total}
    {x₀ : (hodgeBundle g n).Total} (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ (C : StableNodalCurve g n) (D : ℕ → StableNodalCurve g n)
      (h : ∀ k, C.carrier → (D k).carrier) (θ : ∀ k, regularOneForms (D k).node)
      (θ₀ : regularOneForms C.node), IsNearLimit C D h ∧
        TendsToForm atTop h (range (specialPoint C))
          (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ ∧
        (∀ᶠ k in atTop, CurveBundle.Total.mk (V := hodgeBundle g n) (θ k) = x k) ∧
        CurveBundle.Total.mk (V := hodgeBundle g n) θ₀ = x₀ := by
  obtain ⟨c, X, y, h0, rfl⟩ := (hodgeBundle g n).exists_ofChart_eq x₀
  rw [(hodgeBundle g n).nhds_ofChart X h0] at hx
  obtain ⟨q, hq, hqx⟩ := exists_tendsto_of_tendsto_map hx
  obtain ⟨h, H⟩ := X.exists_isModelLimit c.zero_mem ((continuous_fst.tendsto _).comp hq)
  exact ⟨_, _, h, _, _, H.isNearLimit,
    tendsToForm_hodgeFrame H h0.2 ((continuous_snd.tendsto _).comp hq), hqx, rfl⟩

/-- **A map out of the total space of the Hodge bundle is continuous** when it carries converging
differentials on converging curves to converging points. -/
theorem continuous_of_isNearLimit {Z : Type*} [TopologicalSpace Z] {f : (hodgeBundle g n).Total → Z}
    (hf : ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
      {h : ∀ k, C.carrier → (D k).carrier} {θ : ∀ k, regularOneForms (D k).node}
      {θ₀ : regularOneForms C.node}, IsNearLimit C D h →
        TendsToForm atTop h (range (specialPoint C))
          (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ →
        Tendsto (fun k => f (CurveBundle.Total.mk (V := hodgeBundle g n) (θ k))) atTop
          (𝓝 (f (CurveBundle.Total.mk (V := hodgeBundle g n) θ₀)))) : Continuous f := by
  refine continuous_iff_seqContinuous.2 fun x x₀ hx => ?_
  obtain ⟨C, D, h, θ, θ₀, H, hθ, hk, rfl⟩ := exists_isNearLimit_of_tendsto hx
  exact (hf H hθ).congr' (hk.mono fun k hk => congrArg f hk)

end GromovWitten
