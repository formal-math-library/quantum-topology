/-
The crossings of bands with a level that they cross transversally.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherNotions.FlatCrossing.Lengthwise
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.Skein.BandLengthwise
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The crossings with a level

The cores of the bands of a framed link cross a level of finitely many tubes transversally.  Then
there are finitely many crossings, and the bands may be parametrised so that their cores run through
them with constant vertical speed.

## Main results

* `FurtherNotions.FlatCrossing.exists_isCrossing`
-/

open Filter Set Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- A function of the line with a derivative different from zero has a smooth inverse near a
point. -/
theorem exists_inverse_near {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {τ : ℝ} (h' : deriv h τ ≠ 0) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ S (h τ) = τ ∧ deriv S (h τ) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (h τ), h (S z) = z := by
  have hd : ∀ x, HasDerivAt h (deriv h x) x := fun x => (hh.differentiable (by simp) x).hasDerivAt
  let Φ := hh.contDiffAt.toOpenPartialHomeomorph h ((hd τ).hasFDerivAt_equiv h') (by simp)
  have hΦ : ∀ x, Φ x = h x := fun _ => rfl
  have hτ : τ ∈ Φ.source := hh.contDiffAt.mem_toOpenPartialHomeomorph_source _ _
  have hc : h τ ∈ Φ.target := Φ.map_source hτ
  have hs : Φ.symm (h τ) = τ := Φ.left_inv hτ
  have hev : ∀ᶠ z in 𝓝 (h τ), z ∈ Φ.target ∧ deriv h (Φ.symm z) ≠ 0 :=
    (Φ.open_target.eventually_mem hc).and (((hh.continuous_deriv (by simp)).continuousAt.comp
      (Φ.continuousAt_symm hc)).eventually_ne (by rwa [Function.comp_apply, hs]))
  obtain ⟨S, hS, hSe⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := Φ.symm)
    (p := h τ) (hev.mono fun z hz => Φ.contDiffAt_symm_deriv hz.2 hz.1 (hd _) hh.contDiffAt)
  have hSz : ∀ᶠ z in 𝓝 (h τ), h (S z) = z := by
    filter_upwards [hSe, hev] with z hz hz'
    rw [hz]
    exact Φ.right_inv hz'.1
  have hSτ : S (h τ) = τ := hSe.self_of_nhds.trans hs
  refine ⟨S, hS, hSτ, fun h0 => ?_, hSz⟩
  have h1 := (hd (S (h τ))).comp (h τ) (hS.differentiable (by simp) (h τ)).hasDerivAt
  have h2 := (hasDerivAt_id (h τ)).congr_of_eventuallyEq hSz
  rw [h0, mul_zero] at h1
  exact zero_ne_one (h1.unique h2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve through a point of a tube, read in the tube near this point. -/
theorem exists_reading {f : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ f) {T : ℂ × ℝ → M} {q : ℂ × ℝ}
    (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) I ∞ T q) {τ : ℝ} (h : f τ = T q) :
    ∃ g : ℝ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ g τ = q ∧ ∀ᶠ τ' in 𝓝 τ, f τ' = T (g τ') := by
  obtain ⟨Φ, hq, hTΦ⟩ := hT
  have ht : f τ ∈ Φ.target := by
    rw [h, hTΦ hq]
    exact Φ.map_source hq
  have hev : ∀ᶠ τ' in 𝓝 τ, f τ' ∈ Φ.target :=
    hf.continuous.continuousAt (Φ.open_target.mem_nhds ht)
  obtain ⟨g, hg, hge⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun τ' => Φ.symm (f τ')) (p := τ) (hev.mono fun τ' h1 => contMDiffAt_iff_contDiffAt.1
      ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds h1)).comp τ' hf.contMDiffAt))
  refine ⟨g, hg, hge.self_of_nhds.trans ?_, ?_⟩
  · change Φ.symm (f τ) = q
    rw [h, hTΦ hq]
    exact Φ.left_inv hq
  · filter_upwards [hge, hev] with τ' h1 h2
    rw [h1]
    exact ((hTΦ (Φ.map_target h2)).trans (Φ.right_inv h2)).symm

variable [T2Space M] {ι : Type*}

/-- Bands cross a level finitely many times if they do it transversally. -/
theorem finite_crossings {D : Set ℂ} (hD : IsOpen D) {B c : ℝ} (hc : c ∈ Ioo (-B) B)
    {e : ι → ℂ × ℝ → M} (he : IsTubes I (D ×ˢ Ioo (-B) B) e) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hreg : IsTransverse D e c b) {Q : Set ℂ} (hQ : IsCompact Q)
    (hQD : Q ⊆ D) (hbQ : ∀ i, ∀ v ∈ D, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ bandSet b → v ∈ Q) (i : ι) :
    (crossings D e c b i).Finite := by
  have hfin : ∀ j, {τ ∈ Ico (0 : ℝ) 1 | ∃ v ∈ D, b j (τ, 0) = e i (v, c)}.Finite := fun j => by
    by_contra hinf
    obtain ⟨τ₀, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun τ hτ => Ico_subset_Icc_self hτ.1
    have hbj : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun τ : ℝ => b j (τ, 0) :=
      (hb.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff
    -- the limit is a crossing as well
    have hQc : IsClosed (e i '' (Q ×ˢ {c})) := by
      refine ((hQ.prod isCompact_singleton).image_of_continuousOn fun q hq => ?_).isClosed
      obtain ⟨h1, h2⟩ := hq
      exact (he.isLocalDiffeomorphAt i q
        ⟨hQD h1, h2 ▸ hc⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hmem : b j (τ₀, 0) ∈ e i '' (Q ×ˢ {c}) := by
      refine closure_minimal (fun τ hτ => ?_) (hQc.preimage hbj.continuous)
        (mem_closure_iff_clusterPt.2 hacc.clusterPt)
      obtain ⟨-, v, hv, h⟩ := hτ
      exact ⟨(v, c), ⟨hbQ i v hv c hc (h ▸ ⟨j, τ, 0, by simp, rfl⟩), rfl⟩, h.symm⟩
    obtain ⟨⟨v₀, c'⟩, ⟨hv₀, hc'⟩, hτ₀⟩ := hmem
    obtain rfl : c' = c := hc'
    obtain ⟨g, hg, hgτ, hge⟩ := exists_reading hbj
      (he.isLocalDiffeomorphAt i (v₀, c') ⟨hQD hv₀, hc⟩) hτ₀.symm
    have hgd := (hg.differentiable (by simp) τ₀).hasDerivAt
    have hne := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt τ₀ hgd).eventually_ne
      (c := c') (hreg i v₀ (hQD hv₀) j τ₀ g _ hτ₀.symm hgτ hge hgd)
    have hgO : ∀ᶠ τ in 𝓝 τ₀, g τ ∈ D ×ˢ Ioo (-B) B := hg.continuous.continuousAt.eventually_mem
      ((hD.prod isOpen_Ioo).mem_nhds (hgτ ▸ ⟨hQD hv₀, hc⟩))
    obtain ⟨τ, ⟨-, v, hv, h1⟩, h2, h3, h4⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually
      (hne.and ((hge.and hgO).filter_mono nhdsWithin_le_nhds))).exists
    exact h2 (congrArg Prod.snd (he.eq_of_eq i i _ h4 (v, c') ⟨hv, hc⟩ (h3.symm.trans h1)).2)
  refine (finite_iUnion fun j => (finite_singleton j).prod (hfin j)).subset fun p hp => ?_
  exact mem_iUnion.2 ⟨p.1, rfl, hp⟩

/-- **The crossings with a level.**  Let the cores of the bands `b` cross the level `c` of finitely
many tubes transversally.  Then there are finitely many crossings in every tube, and the bands have
a parametrisation `b'` in which the cores run through the crossings with constant vertical speed.
The crossings of a tube are in the order of their distances from the centre line, and near the
crossing `k` the core is the graph of `ν k`. -/
theorem exists_isCrossing [Finite ι] {D : Set ℂ} (hD : IsOpen D) {B c : ℝ} (hc : c ∈ Ioo (-B) B)
    {e : ι → ℂ × ℝ → M} (he : IsTubes I (D ×ˢ Ioo (-B) B) e) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hreg : IsTransverse D e c b) {Q : Set ℂ} (hQ : IsCompact Q)
    (hQD : Q ⊆ D) (hbQ : ∀ i, ∀ v ∈ D, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ bandSet b → v ∈ Q) :
    ∃ (N : ι → ℕ) (band : (Σ i, Fin (N i)) → Fin n) (s κ : (Σ i, Fin (N i)) → ℝ)
      (ν : (Σ i, Fin (N i)) → ℝ → ℂ) (b' : Fin n → ℝ × ℝ → M),
      (∀ i, N i = (crossings D e c b i).ncard) ∧
      IsBandFamily I b' ∧ bandSet b' = bandSet b ∧ IsCrossing D e c b' Sigma.fst band s κ ∧
      (∀ k, ContDiff ℝ ∞ (ν k) ∧ ν k c ∈ D ∧
        ∀ᶠ z in 𝓝 c, b' (band k) (time c s κ k z, 0) = e k.1 (ν k z, z)) ∧
      ∀ i, Monotone fun k : Fin (N i) => ‖ν ⟨i, k⟩ c‖ := by
  -- the core near a crossing, as a function of the height
  have hloc : ∀ i (p : crossings D e c b i), ∃ (ν : ℝ → ℂ) (S : ℝ → ℝ), ContDiff ℝ ∞ ν ∧
      ν c ∈ D ∧ ContDiff ℝ ∞ S ∧ S c = p.1.2 ∧ deriv S c ≠ 0 ∧
        ∀ᶠ z in 𝓝 c, b p.1.1 (S z, 0) = e i (ν z, z) := by
    rintro i ⟨⟨j, τ⟩, -, v, hv, h⟩
    obtain ⟨g, hg, hgτ, hge⟩ := exists_reading (f := fun τ : ℝ => b j (τ, 0))
      ((hb.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff)
      (he.isLocalDiffeomorphAt i (v, c) ⟨hv, hc⟩) h
    have hgd := (hg.differentiable (by simp) τ).hasDerivAt
    have hd := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt τ hgd
    have hgc : (g τ).2 = c := congrArg Prod.snd hgτ
    obtain ⟨S, hS, hSτ, hS', hSe⟩ := exists_inverse_near (h := fun τ => (g τ).2) (τ := τ) hg.snd
      (hd.deriv ▸ hreg i v hv j τ g _ h hgτ hge hgd)
    simp only [hgc] at hSτ hS' hSe
    refine ⟨fun z => (g (S z)).1, S, (hg.comp hS).fst, ?_, hS, hSτ, hS', ?_⟩
    · change (g (S c)).1 ∈ D
      rw [hSτ, hgτ]
      exact hv
    · have h1 : Tendsto S (𝓝 c) (𝓝 τ) := hS.continuous.tendsto' _ _ hSτ
      filter_upwards [h1.eventually hge, hSe] with z h1 h2
      rw [h1]
      exact congrArg (e i) (Prod.ext rfl h2)
  choose ν S hν hνD hS hSc hS' hνe using hloc
  -- the crossings of every tube in the order of their distances from the centre line
  have := fun i => (finite_crossings hD hc he hb hreg hQ hQD hbQ i).to_subtype
  obtain ⟨E, hE⟩ : ∃ E : ∀ i, Fin (crossings D e c b i).ncard ≃ crossings D e c b i,
      ∀ i, Monotone fun k => ‖ν i (E i k) c‖ := by
    let E₀ : ∀ i, Fin (crossings D e c b i).ncard ≃ crossings D e c b i := fun i =>
      (Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)).symm
    exact ⟨fun i => (Tuple.sort fun k => ‖ν i (E₀ i k) c‖).trans (E₀ i),
      fun i => Tuple.monotone_sort fun k => ‖ν i (E₀ i k) c‖⟩
  let K := Σ i, Fin (crossings D e c b i).ncard
  let band : K → Fin n := fun k => (E k.1 k.2).1.1
  let s : K → ℝ := fun k => (E k.1 k.2).1.2
  let κ : K → ℝ := fun k => deriv (S k.1 (E k.1 k.2)) c
  have hsep : ∀ k l, band k = band l → ∀ m : ℤ, s k = s l + m → k = l := by
    rintro ⟨i, k⟩ ⟨i', l⟩ hkl m hm
    obtain ⟨⟨h0, h1⟩, v, hv, h⟩ := (E i k).2
    obtain ⟨⟨h0', h1'⟩, v', hv', h'⟩ := (E i' l).2
    have hm0 : m = 0 := by
      have hm' : (E i k).1.2 = (E i' l).1.2 + m := hm
      have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h3 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      omega
    have hp : (E i k).1 = (E i' l).1 := Prod.ext hkl (by simpa [hm0] using hm)
    obtain ⟨rfl, -⟩ := he.eq_of_eq i i' (v, c) ⟨hv, hc⟩ (v', c) ⟨hv', hc⟩
      (h.symm.trans ((congrArg (fun p => b p.1 (p.2, 0)) hp).trans h'))
    exact congrArg _ ((E i).injective (Subtype.ext hp))
  -- the lengthwise change
  have hρ : ∀ j, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      ∀ k, band k = j → ρ =ᶠ[𝓝 (s k)] fun u => S k.1 (E k.1 k.2) (c + (u - s k) / κ k) := by
    intro j
    have hd : ∀ k : K, HasDerivAt (fun u => S k.1 (E k.1 k.2) (c + (u - s k) / κ k)) 1 (s k) := by
      intro k
      have h1 : HasDerivAt (fun u => c + (u - s k) / κ k) (1 / κ k) (s k) :=
        (((hasDerivAt_id (s k)).sub_const (s k)).div_const (κ k)).const_add c
      have h2 : HasDerivAt (S k.1 (E k.1 k.2)) (κ k) (c + (s k - s k) / κ k) := by
        rw [sub_self, zero_div, add_zero]
        exact ((hS _ _).differentiable (by simp) c).hasDerivAt
      have h3 := h2.comp (s k) h1
      rwa [mul_one_div_cancel (hS' _ _)] at h3
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_lengthwise_germs (K := {k : K // band k = j})
      (s := fun k => s k) (φ := fun k u => S k.1.1 (E k.1.1 k.1.2) (c + (u - s k) / κ k))
      (fun k l m h => Subtype.ext (hsep k l (k.2.trans l.2.symm) m h))
      (fun k => (hS _ _).comp (by fun_prop)) (fun k => by simpa using hSc _ _)
      (fun k => by rw [(hd k).deriv]; exact one_pos)
    exact ⟨ρ, h1, h2, h3, fun k hk => h4 ⟨k, hk⟩⟩
  choose ρ hρ hρpos hρper hρe using hρ
  refine ⟨fun i => (crossings D e c b i).ncard, band, s, κ, fun k => ν k.1 (E k.1 k.2),
    fun j q => b j (ρ j q.1, q.2), fun i => rfl, hb.comp_lengthwise hρ hρper hρpos,
    bandSet_comp_lengthwise b (fun j => (hρ j).continuous) hρper, ⟨fun k => hS' _ _, hsep, ?_⟩,
    fun k => ⟨hν _ _, hνD _ _, ?_⟩, hE⟩
  · intro i v hv j τ h
    obtain ⟨k, hk⟩ := (E i).surjective ⟨(j, Int.fract (ρ j τ)),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, v, hv, by
        rw [← h, ← hb.apply_add_int j _ _ ⌊ρ j τ⌋, Int.fract_add_floor]⟩
    have hkj : band ⟨i, k⟩ = j := congrArg (fun p => p.1.1) hk
    have hks : s ⟨i, k⟩ = Int.fract (ρ j τ) := congrArg (fun p => p.1.2) hk
    refine ⟨⟨i, k⟩, ⌊ρ j τ⌋, rfl, hkj, (strictMono_of_deriv_pos (hρpos j)).injective ?_⟩
    have h1 : ρ j (s ⟨i, k⟩) = s ⟨i, k⟩ := by
      rw [(hρe j _ hkj).self_of_nhds]
      simpa using hSc _ _
    rw [SmoothReparam.apply_add_intCast (hρper j), h1, hks, Int.fract_add_floor]
  · have h1 : Tendsto (time c s κ k) (𝓝 c) (𝓝 (s k)) :=
      (by unfold time; fun_prop : Continuous (time c s κ k)).tendsto' _ _ (by simp [time])
    filter_upwards [h1.eventually (hρe _ k rfl), hνe k.1 (E k.1 k.2)] with z h1 h2
    rw [← h2, h1]
    have h3 : c + (time c s κ k z - s k) / κ k = z := by
      rw [time, add_sub_cancel_left, mul_div_cancel_left₀ _ (hS' _ _), add_sub_cancel]
    rw [h3]

end FurtherNotions.FlatCrossing
