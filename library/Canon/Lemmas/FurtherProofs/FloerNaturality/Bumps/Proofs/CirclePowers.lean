/-
Local cocycles of a surface that are trivial off a circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Cocycles that are trivial off a circle

A local cocycle of a surface that is trivial off a circle has a potential near the circle, constant
on both sides of it, so up to a potential it is given by one element of the group. So every such
cocycle is a power of an integral one which jumps by one across the circle.

## Main results

* `FurtherProofs.FloerNaturality.exists_potential_band_off`: the potential near the circle.
* `FurtherProofs.FloerNaturality.Cut.exists_gauge_zpow`: powers of an integral cocycle.
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff Topology unitInterval

namespace FurtherProofs.FloerNaturality

variable {F : BasedSurface} {G : Type*} [Group G] {α : F → F → G} {γ : SimpleClosedCurve (𝓡 2) F}

/-- A local cocycle that is trivial off a circle has a potential on every band about it which is `1`
on one side and constant on the other. -/
theorem exists_potential_band_off (hα : IsLocalCocycle α)
    (h1 : ∀ x ∉ γ.range, ∀ᶠ y in 𝓝 x, α x y = 1) {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b)
    (hbγ : ∀ t, b (t, 0) = γ t) :
    ∃ (u : F → G) (g : G), (∀ x ∈ range b, ∀ᶠ y in 𝓝 x, u x = α x y * u y) ∧
      ∀ t s, (0 < s → u (b (t, s)) = 1) ∧ (s < 0 → u (b (t, s)) = g) := by
  have hbc : Continuous b := hb.contMDiff.continuous
  obtain ⟨ν, hν, hν1⟩ : ∃ ν : ℝ × ℝ → G, Follows α b ν ∧ ν (0, 1) = 1 := by
    obtain ⟨ν, hν⟩ := exists_follows_of_homotopy hα
      (K := fun q : I × (ℝ × ℝ) => b ((q.1 : ℝ) • q.2)) (by fun_prop) (ν := fun _ => 1) fun z =>
        Eventually.of_forall fun z' => by simp [hα.self]
    refine ⟨fun q => ν q * (ν (0, 1))⁻¹, fun q => (hν q).mono fun q' hq' => ?_, mul_inv_cancel _⟩
    simp only [one_smul, Set.Icc.coe_one, smul_eq_mul] at hq' ⊢
    rw [hq', mul_assoc]
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → b q ∉ γ.range := by
    rintro q hq ⟨t, ht⟩
    exact hq (hb.injective_mod (t, 0) q ((hbγ t).trans ht)).1.symm
  -- the values are constant on both sides
  have hside : ∀ {S : Set ℝ}, Convex ℝ S → 0 ∉ S → ∀ {s₀}, s₀ ∈ S → ∀ q : ℝ × ℝ, q.2 ∈ S →
      ν q = ν (0, s₀) := by
    intro S hS h0 s₀ hs₀ q hq
    have : PreconnectedSpace {q : ℝ × ℝ | q.2 ∈ S} :=
      Subtype.preconnectedSpace (hS.linear_preimage (LinearMap.snd ℝ ℝ ℝ)).isPreconnected
    have h2 : Follows α (b ∘ ((↑) : {q : ℝ × ℝ | q.2 ∈ S} → ℝ × ℝ)) fun _ => ν (0, s₀) :=
        fun q => by
      filter_upwards [((hbc.comp continuous_subtype_val).tendsto q).eventually
        (h1 _ (hoff q fun h => h0 (h ▸ q.2)))] with q' hq'
      simp only [comp_apply] at hq' ⊢
      rw [hq', one_smul]
    exact congrFun ((hν.comp continuous_subtype_val).eq h2 (s₀ := ⟨(0, s₀), hs₀⟩) rfl) ⟨q, hq⟩
  have hup : ∀ t s, 0 < s → ν (t, s) = 1 := fun t s hs =>
    (hside (convex_Ioi 0) (by simp) (s₀ := 1) (mem_Ioi.2 one_pos) (t, s) hs).trans hν1
  have hper : ∀ q : ℝ × ℝ, ν (q.1 + 1, q.2) = ν q := by
    have h2 := hν.comp (f := fun q : ℝ × ℝ => (q.1 + 1, q.2)) (by fun_prop)
    rw [show b ∘ (fun q : ℝ × ℝ => (q.1 + 1, q.2)) = b from funext fun q => hb.periodic _ _] at h2
    exact congrFun (h2.eq hν (s₀ := (0, 1)) ((hup _ _ one_pos).trans (hup _ _ one_pos).symm))
  have hf : ν.FactorsThrough b := fun q q' hq => by
    obtain ⟨h2, m, hm⟩ := hb.injective_mod _ _ hq
    have h3 : Periodic (fun x => ν (x, q.2)) 1 := fun x => hper (x, q.2)
    rw [show q' = (q.1 + m, q.2) from Prod.ext hm h2.symm]
    simpa using (h3.int_mul m q.1).symm
  refine ⟨extend b ν 1, ν (0, -1), ?_, fun t s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rintro _ ⟨q, rfl⟩
    rw [← hb.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq, eventually_map, hf.extend_apply]
    exact (hν q).mono fun q' hq' => by rwa [hf.extend_apply]
  · rw [hf.extend_apply, hup t s hs]
  · rw [hf.extend_apply]
    exact hside (convex_Iio 0) (by simp) (s₀ := -1) (by norm_num) (t, s) hs

/-- **Cocycles that are trivial off a circle** are, up to a potential, powers of an integral one,
when only trivial powers of the latter have a potential. -/
theorem Cut.exists_gauge_zpow (K : Cut F) (hα : IsLocalCocycle α)
    (hα1 : ∀ x ∉ K.curve.range, ∀ᶠ y in 𝓝 x, α x y = 1) {β : F → F → Multiplicative ℤ}
    (hβ : IsLocalCocycle β) (hβ1 : ∀ x ∉ K.curve.range, ∀ᶠ y in 𝓝 x, β x y = 1)
    (hp : ∀ {G : Type} [Group G] (g : G), Killed (fun x y => zpowersHom G g (β x y)) univ → g = 1) :
    ∃ (g : G) (u : F → G), (∀ x ∉ K.curve.range, u x = 1) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, α x y = u x * zpowersHom G g (β x y) * (u y)⁻¹ := by
  classical
  set b := K.cap.band
  have hb := K.cap.isAnnularBand_band
  obtain ⟨v, j, hv, hvj⟩ := exists_potential_band_off hα hα1 hb K.cap.band_core
  obtain ⟨l, k, hl, hlk⟩ := exists_potential_band_off hβ hβ1 hb K.cap.band_core
  have hO : IsOpen (range b) := hb.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range
  have hc : IsOpen K.curve.rangeᶜ := K.curve.isCompact_range.isClosed.isOpen_compl
  have hoff : ∀ x ∈ range b, x ∉ K.curve.range → v x = 1 ∧ l x = 1 ∨ v x = j ∧ l x = k := by
    rintro _ ⟨⟨t, s⟩, rfl⟩ hx
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact .inr ⟨(hvj t s).2 h, (hlk t s).2 h⟩
    · exact absurd ⟨t, (K.cap.band_core t).symm⟩ hx
    · exact .inl ⟨(hvj t s).1 h, (hlk t s).1 h⟩
  have hcb : K.curve.range ⊆ range b := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(t, 0), K.cap.band_core t⟩
  -- the integral cocycle jumps by one
  have hk : k.toAdd * k.toAdd = 1 := by
    let n := k.toAdd.natAbs
    let g : Multiplicative (ZMod n) := .ofAdd 1
    have hgk : zpowersHom _ g k = 1 := by
      show g ^ k.toAdd = 1
      rw [← ofAdd_zsmul, zsmul_one, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.2 dvd_rfl
    have h := hp g ⟨fun x => if x ∈ range b then zpowersHom _ g (l x) else 1, fun x _ => by
      rw [nhdsWithin_univ]
      by_cases hx : x ∈ range b
      · filter_upwards [hl x hx, hO.mem_nhds hx] with y hy hyb
        rw [if_pos hx, if_pos hyb, hy, map_mul]
      · filter_upwards [hβ1 x fun h => hx (hcb h), hc.mem_nhds fun h => hx (hcb h)] with y hy hyc
        rw [if_neg hx, hy, map_one, one_mul]
        split_ifs with hyb
        · rcases hoff y hyb hyc with h | h
          · rw [h.2, map_one]
          · rw [h.2, hgk]
        · rfl⟩
    have hn : n = 1 := ZMod.one_eq_zero_iff.1 (ofAdd_eq_one.1 h)
    rcases Int.natAbs_eq_iff.1 hn with h | h <;> rw [h] <;> rfl
  have hj : zpowersHom G (j ^ k.toAdd) k = j := by
    show (j ^ k.toAdd) ^ k.toAdd = j
    rw [← zpow_mul, hk, zpow_one]
  set e := zpowersHom G (j ^ k.toAdd)
  have hu : ∀ x ∉ K.curve.range, (if x ∈ range b then v x * (e (l x))⁻¹ else 1) = 1 := by
    intro x hx
    split_ifs with h
    · rcases hoff x h hx with h | h
      · rw [h.1, h.2, map_one, inv_one, one_mul]
      · rw [h.1, h.2, hj, mul_inv_cancel]
    · rfl
  refine ⟨j ^ k.toAdd, fun x => if x ∈ range b then v x * (e (l x))⁻¹ else 1, hu, fun x => ?_⟩
  by_cases hx : x ∈ range b
  · filter_upwards [hv x hx, hl x hx, hO.mem_nhds hx] with y h1 h2 hy
    change α x y = _ * e (β x y) * _
    rw [if_pos hx, if_pos hy, h1, h2, map_mul]
    group
  · have hxc : x ∉ K.curve.range := fun h => hx (hcb h)
    filter_upwards [hα1 x hxc, hβ1 x hxc, hc.mem_nhds hxc] with y h1 h2 hy
    rw [hu x hxc, hu y hy, h1, h2, map_one]
    group

end FurtherProofs.FloerNaturality

end
