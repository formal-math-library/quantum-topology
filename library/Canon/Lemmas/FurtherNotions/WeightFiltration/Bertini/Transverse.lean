/-
General linear combinations of functions without common zeros are transverse on a submanifold.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Bertini.Local
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Transverse

/-!
# Bertini's theorem

## Main results

* `FurtherNotions.WeightFiltration.exists_isTransverseAt`: given finitely many families of functions on
  a submanifold, each without common zeros, some linear combinations of them are transverse, also
  together with further given functions where these are transverse.
-/

open Set Filter Topology MeasureTheory Function

namespace FurtherNotions.WeightFiltration

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Bertini's theorem** near a point: almost every linear combination of functions which do not
all vanish there is transverse to the given ones. -/
theorem exists_nhds_ae_isTransverseAt [FiniteDimensional ℂ E] {κ ι : Type} [Finite κ] [Fintype ι]
    {Y : Set E} {h : κ → E → ℂ} (hh : ∀ k, ContDiff ℂ 1 (h k)) {q : ι → E → ℂ}
    (hq : ∀ i, ContDiff ℂ 1 (q i)) {y : E} (hyY : y ∈ Y) (hy : IsTransverseAt Y h y)
    (hne : ∃ i, q i y ≠ 0) :
    ∃ U ∈ 𝓝 y, ∀ᵐ c : ι → ℂ, ∀ x ∈ U, x ∈ Y → IsTransverseAt Y
      (fun k : Option κ => k.elim (fun x => ∑ i, c i * q i x) h) x := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨r, g, hg, hgY, hs⟩ := hy
  obtain ⟨i₀, hi₀⟩ := hne
  have hg0 : g y = 0 := hgY.self_of_nhds.1 hyY
  -- the equations of the intersection with some of the hypersurfaces
  let G (B : Set κ) : E → (Fin r → ℂ) × (B → ℂ) := fun x => (g x, fun k => h k x)
  have hG : ∀ B, ContDiffAt ℂ 1 (G B) y := fun B =>
    hg.prodMk (contDiffAt_pi.2 fun k => (hh k).contDiffAt)
  have hGd : ∀ (B : Set κ) x, DifferentiableAt ℂ g x → ∀ v,
      fderiv ℂ (G B) x v = (fderiv ℂ g x v, fun k : B => fderiv ℂ (h k) x v) := by
    intro B x hx v
    have h1 : HasFDerivAt (G B) ((fderiv ℂ g x).prod
        (ContinuousLinearMap.pi fun k : B => fderiv ℂ (h k) x)) x :=
      hx.hasFDerivAt.prodMk (hasFDerivAt_pi.2 fun k =>
        ((hh k).differentiable one_ne_zero x).hasFDerivAt)
    rw [h1.fderiv]
    rfl
  have hgy := hg.differentiableAt one_ne_zero
  have hGs : ∀ B : Set κ, B ⊆ {k | h k y = 0} → Surjective (fderiv ℂ (G B) y) := by
    rintro B hB ⟨a, b⟩
    obtain ⟨v, hv, hvb⟩ := hs a fun k => if hk : k ∈ B then b ⟨k, hk⟩ else 0
    refine ⟨v, ?_⟩
    rw [hGd B y hgy, hv]
    refine Prod.ext rfl (funext fun k => ?_)
    simpa using hvb k (hB k.2)
  have hU : ∀ B : Set κ, B ⊆ {k | h k y = 0} → ∃ U ∈ 𝓝 y, ∀ᵐ c : ι → ℂ, ∀ x ∈ U, G B x = 0 →
      ∑ i, c i * q i x = 0 → ∃ w, fderiv ℂ (G B) x w = 0 ∧
        fderiv ℂ (fun x => ∑ i, c i * q i x) x w ≠ 0 := fun B hB =>
    exists_nhds_ae_exists_fderiv_ne_zero (hG B) (hGs B hB)
      (Prod.ext hg0 (funext fun k => hB k.2)) (fun i => (hq i).contDiffAt) hi₀
  choose! U hUy hUc using hU
  have hev : ∀ᶠ x in 𝓝 y, (∀ B : Set κ, B ⊆ {k | h k y = 0} → x ∈ U B) ∧ ContDiffAt ℂ 1 g x ∧
      (∀ᶠ x' in 𝓝 x, x' ∈ Y ↔ g x' = 0) ∧ (∀ k, h k y ≠ 0 → h k x ≠ 0) ∧
        Surjective (fderiv ℂ (G {k | h k y = 0}) x) := by
    refine (Filter.eventually_all.2 fun B => ?_).and ((hg.eventually (by simp)).and
      ((_root_.eventually_eventually_nhds.2 hgY).and
        ((Filter.eventually_all.2 fun k => ?_).and ?_)))
    · by_cases hB : B ⊆ {k | h k y = 0}
      · filter_upwards [hUy B hB] with x hx _ using hx
      · exact Filter.Eventually.of_forall fun x hx => absurd hx hB
    · by_cases hk : h k y = 0
      · exact Filter.Eventually.of_forall fun x hx => absurd hk hx
      · filter_upwards [(hh k).continuous.continuousAt.eventually_ne hk] with x hx _ using hx
    · exact ((hG _).fderiv_right (m := 0) le_rfl).continuousAt.eventually
        ((FloerAnalysis.MorseSard.isOpen_setOf_surjective.preimage
          (ContinuousLinearMap.continuous_restrictScalars ℝ)).mem_nhds (hGs _ subset_rfl))
  refine ⟨_, hev, ?_⟩
  have hae : ∀ᵐ c : ι → ℂ, ∀ B : Set κ, B ⊆ {k | h k y = 0} → ∀ x ∈ U B, G B x = 0 →
      ∑ i, c i * q i x = 0 → ∃ w, fderiv ℂ (G B) x w = 0 ∧
        fderiv ℂ (fun x => ∑ i, c i * q i x) x w ≠ 0 := by
    refine ae_all_iff.2 fun B => ?_
    by_cases hB : B ⊆ {k | h k y = 0}
    · filter_upwards [hUc B hB] with c hc _ using hc
    · exact Filter.Eventually.of_forall fun x hx => absurd hx hB
  filter_upwards [hae] with c hc x hx hxY
  obtain ⟨hxU, hgx, hgYx, hhx, hsx⟩ := hx
  refine ⟨r, g, hgx, hgYx, fun a b => ?_⟩
  have hgx' := hgx.differentiableAt one_ne_zero
  obtain ⟨v, hv⟩ := hsx (a, fun k => b (some k))
  rw [hGd _ x hgx', Prod.mk.injEq] at hv
  have hvb : ∀ k, h k x = 0 → fderiv ℂ (h k) x v = b (some k) := fun k hk =>
    congrFun hv.2 ⟨k, by_contra fun h => hhx k h hk⟩
  by_cases hcx : ∑ i, c i * q i x = 0
  · have hB : {k | h k x = 0} ⊆ {k | h k y = 0} := fun k hk => by_contra fun h => hhx k h hk
    obtain ⟨w, hw, hw'⟩ := hc _ hB x (hxU _ hB)
      (Prod.ext (hgYx.self_of_nhds.1 hxY) (funext fun k => k.2)) hcx
    rw [hGd _ x hgx', Prod.mk_eq_zero] at hw
    have hwk : ∀ k, h k x = 0 → fderiv ℂ (h k) x w = 0 := fun k hk => congrFun hw.2 ⟨k, hk⟩
    refine ⟨v + ((b none - fderiv ℂ (fun x => ∑ i, c i * q i x) x v) /
      fderiv ℂ (fun x => ∑ i, c i * q i x) x w) • w, ?_, ?_⟩
    · rw [map_add, map_smul, hw.1, hv.1, smul_zero, add_zero]
    · rintro (_ | k) hk
      · simp only [Option.elim_none, map_add, map_smul, smul_eq_mul]
        rw [div_mul_cancel₀ _ hw', add_sub_cancel]
      · simp only [Option.elim_some, map_add, map_smul] at hk ⊢
        rw [hwk k hk, hvb k hk, smul_zero, add_zero]
  · refine ⟨v, hv.1, ?_⟩
    rintro (_ | k) hk
    · exact absurd hk hcx
    · exact hvb k hk

/-- **Bertini's theorem**: almost every linear combination of functions without common zeros is
transverse to the given ones wherever these are transverse. -/
theorem ae_isTransverseAt [FiniteDimensional ℂ E] {κ ι : Type} [Finite κ] [Fintype ι]
    {Y : Set E} {h : κ → E → ℂ} (hh : ∀ k, ContDiff ℂ 1 (h k)) {q : ι → E → ℂ}
    (hq : ∀ i, ContDiff ℂ 1 (q i)) (hne : ∀ y ∈ Y, ∃ i, q i y ≠ 0) :
    ∀ᵐ c : ι → ℂ, ∀ y ∈ Y, IsTransverseAt Y h y → IsTransverseAt Y
      (fun k : Option κ => k.elim (fun x => ∑ i, c i * q i x) h) y := by
  have := FiniteDimensional.proper ℂ E
  let Z := {y ∈ Y | IsTransverseAt Y h y}
  choose! U hU hUc using fun y (hy : y ∈ Z) =>
    exists_nhds_ae_isTransverseAt hh hq hy.1 hy.2 (hne y hy.1)
  obtain ⟨t, htZ, ht, hZt⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (fun y hy => mem_nhdsWithin_of_mem_nhds (hU y hy) : ∀ y ∈ Z, U y ∈ 𝓝[Z] y)
  filter_upwards [(ae_ball_iff ht).2 fun y hy => hUc y (htZ hy)] with c hc x hx hxh
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hZt ⟨hx, hxh⟩)
  exact hc y hy x hxy hx

/-- **Bertini's theorem** for finitely many families `q k` of functions on a submanifold, each
without common zeros: there are linear combinations, one in each family, which are transverse
together with any of the functions `e i` wherever these are transverse. -/
theorem exists_isTransverseAt [FiniteDimensional ℂ E] {κ τ : Type} [Finite κ] [Finite τ]
    {ι : κ → Type} [∀ k, Fintype (ι k)] {Y : Set E} {e : τ → E → ℂ}
    (he : ∀ i, ContDiff ℂ 1 (e i)) {q : ∀ k, ι k → E → ℂ} (hq : ∀ k i, ContDiff ℂ 1 (q k i))
    (hne : ∀ k, ∀ y ∈ Y, ∃ i, q k i y ≠ 0) :
    ∃ h : κ → E → ℂ, (∀ k, ∃ c : ι k → ℂ, h k = fun x => ∑ i, c i * q k i x) ∧
      ∀ y ∈ Y, ∀ I : Set τ, IsTransverseAt Y (fun i : I => e i) y →
        IsTransverseAt Y (Sum.elim (fun i : I => e i) h) y := by
  induction κ using Finite.induction_empty_option with
  | of_equiv f ih =>
    obtain ⟨h, hc, hh⟩ := ih (ι := fun k => ι (f k)) (q := fun k => q (f k)) (fun k => hq (f k))
      fun k => hne (f k)
    refine ⟨fun k => h (f.symm k), fun k => ?_, fun y hy I hI => ?_⟩
    · obtain ⟨k, rfl⟩ := f.surjective k
      obtain ⟨c, hc⟩ := hc k
      exact ⟨c, by simpa using hc⟩
    · exact (hh y hy I hI).of_injective (injective_id.sumMap f.symm.injective)
        (Sum.rec (fun _ => rfl) fun _ => rfl)
  | h_empty =>
    refine ⟨fun k => k.elim, fun k => k.elim, fun y hy I hI => ?_⟩
    exact hI.of_injective (Equiv.sumEmpty I PEmpty).injective (Sum.rec (fun _ => rfl) nofun)
  | h_option ih =>
    obtain ⟨h, hc, hh⟩ := ih (ι := fun k => ι (some k)) (q := fun k => q (some k))
      (fun k => hq (some k)) fun k => hne (some k)
    have hsm : ∀ k, ContDiff ℂ 1 (h k) := fun k => by
      obtain ⟨c, hc⟩ := hc k
      rw [hc]
      exact ContDiff.sum fun i _ => contDiff_const.mul (hq _ i)
    obtain ⟨c, hc'⟩ := (ae_all_iff.2 fun I : Set τ => ae_isTransverseAt
      (h := Sum.elim (fun i : I => e i) h) (Sum.rec (fun i => he i) hsm) (hq none)
      (hne none)).exists
    refine ⟨fun k => k.elim (fun x => ∑ i, c i * q none i x) h, fun k => k.rec ⟨c, rfl⟩ hc,
      fun y hy I hI => ?_⟩
    refine (hc' I y hy (hh y hy I hI)).of_injective (f := Sum.elim (fun i => some (Sum.inl i))
      (Option.map Sum.inr)) ?_ ?_
    · rintro (i | _ | k) (i' | _ | k') <;> simp
    · rintro (i | _ | k) <;> rfl

end FurtherNotions.WeightFiltration
