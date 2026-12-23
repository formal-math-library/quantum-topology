/-
Holomorphic differentials with removable singularities, and equivariant matrices.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Basic
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Forms
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Residue

/-!
# Removable singularities on a closed quotient of the half-plane

An invariant form that is holomorphic except for removable singularities at the translates of
finitely many points is a holomorphic differential.

## Main results

* `FurtherTheory.Faithful.Szego.exists_differential`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Finset ℂ} {z : ℂ}

/-- Near a point there are no translates of finitely many points, except possibly itself. -/
theorem eventually_nhdsNE_forall_moebius_ne (h : IsProperCocompact ι)
    (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    ∀ᶠ v in 𝓝[≠] z, ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ v := by
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset F.finite_toSet.isCompact hU hK hKU
  have h1 : ∀ᶠ v in 𝓝[≠] z, ∀ x ∈ F, ∀ γ ∈ S, moebius (ι γ) x ≠ v :=
    (eventually_all_finset F).2 fun x _ => (eventually_all_finset S).2 fun γ _ => by
      by_cases he : moebius (ι γ) x = z
      · filter_upwards [self_mem_nhdsWithin] with v hv h0
        exact hv (h0.symm.trans he)
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm he))] with v hv h0
        exact hv h0.symm
  filter_upwards [h1, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hzK rfl))] with v hv hvK x hx
    γ he
  exact hv x hx γ (hS x hx γ (he ▸ hvK)) he

/-- The factor of a transformation is holomorphic. -/
theorem analyticAt_automorphyFactor (a : SL(2, ℝ)) (z : ℂ) :
    AnalyticAt ℂ (automorphyFactor a) z := by
  change AnalyticAt ℂ (fun z => (a 1 0 : ℂ) * z + (a 1 1 : ℂ)) z
  fun_prop

/-- **An invariant form with removable singularities is a holomorphic differential.** -/
theorem exists_differential (h : IsProperCocompact ι) (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    {q : ℂ → ℂ}
    (hq : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → AnalyticAt ℂ q z)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) →
      q (moebius (ι γ) z) = automorphyFactor (ι γ) z ^ 2 * q z)
    (hrem : ∀ x ∈ F, ∃ s, AnalyticAt ℂ s x ∧ ∀ᶠ z in 𝓝[≠] x, q z = s z) :
    ∃ w ∈ differentials ι, ∀ z ∈ upperHalfPlaneSet, Tendsto q (𝓝[≠] z) (𝓝 (w z)) ∧
      ((∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → w z = q z) := by
  have hloc : ∀ z ∈ upperHalfPlaneSet, ∃ s, AnalyticAt ℂ s z ∧ ∀ᶠ v in 𝓝[≠] z, q v = s v :=
      fun z hz => by
    by_cases hn : ∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z
    · exact ⟨q, hq z hz hn, Eventually.of_forall fun _ => rfl⟩
    push Not at hn
    obtain ⟨x, hx, γ, rfl⟩ := hn
    have hxU := hU x hx
    obtain ⟨s, hs, hs'⟩ := hrem x hx
    have hd : DifferentiableOn ℂ (moebius (ι γ⁻¹)) upperHalfPlaneSet :=
      differentiableOn_halfPlane_moebius _
    have hx' : moebius (ι γ⁻¹) (moebius (ι γ) x) = x := by
      rw [map_inv, moebius_inv_moebius _ hxU]
    have hm := hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have ht : Tendsto (moebius (ι γ⁻¹)) (𝓝[≠] moebius (ι γ) x) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hm.continuousAt.tendsto
        rw [hx'] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (isOpen_upperHalfPlaneSet.mem_nhds hz)] with v hv hvU he
        refine hv ?_
        rw [mem_singleton_iff, ← (mem_singleton_iff.1 he : moebius (ι γ⁻¹) v = x), map_inv,
          moebius_moebius_inv _ hvU]
    refine ⟨fun v => automorphyFactor (ι γ) (moebius (ι γ⁻¹) v) ^ 2 * s (moebius (ι γ⁻¹) v), ?_, ?_⟩
    · exact (((analyticAt_automorphyFactor (ι γ) _).comp hm).pow 2).mul (hs.comp_of_eq hm hx')
    · filter_upwards [ht.eventually hs',
        ht.eventually (eventually_nhdsNE_forall_moebius_ne h hU hxU),
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with v hv hvF hvU
      rw [← hv, ← hinv γ _ (moebius_mem _ hvU) hvF, map_inv, moebius_moebius_inv _ hvU]
  choose! s hs hqs using hloc
  have hlim : ∀ z ∈ upperHalfPlaneSet, Tendsto q (𝓝[≠] z) (𝓝 (s z z)) := fun z hz =>
    ((hs z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((hqs z hz).mono fun _ hv => hv.symm)
  set w : ℂ → ℂ := upperHalfPlaneSet.indicator fun z => s z z with hw
  have hwz : ∀ z ∈ upperHalfPlaneSet, w z = s z z := fun z hz => indicator_of_mem hz _
  have hev : ∀ z ∈ upperHalfPlaneSet, w =ᶠ[𝓝 z] s z := fun z hz => by
    have h1 : ∀ᶠ v in 𝓝[≠] z, ∀ᶠ u in 𝓝 v, q u = s z u := by
      have := eventually_eventually_nhdsWithin.2 (hqs z hz)
      filter_upwards [this, self_mem_nhdsWithin] with v hv hvz
      rwa [isOpen_compl_singleton.nhdsWithin_eq hvz] at hv
    filter_upwards [eventually_nhdsWithin_iff.1 h1, (hs z hz).eventually_analyticAt,
      isOpen_upperHalfPlaneSet.mem_nhds hz] with v hv hva hvU
    rw [hwz v hvU]
    by_cases hvz : v = z
    · rw [hvz]
    exact tendsto_nhds_unique (hlim v hvU) ((hva.continuousAt.tendsto.congr'
      ((hv hvz).mono fun _ hu => hu.symm)).mono_left nhdsWithin_le_nhds)
  have hwa : ∀ z ∈ upperHalfPlaneSet, AnalyticAt ℂ w z := fun z hz =>
    (hs z hz).congr (hev z hz).symm
  have hwq : ∀ z ∈ upperHalfPlaneSet, (∀ x ∈ F, ∀ γ, moebius (ι γ) x ≠ z) → w z = q z :=
    fun z hz hn => by
      rw [hwz z hz]
      exact tendsto_nhds_unique (hlim z hz)
        ((hq z hz hn).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨w, ⟨fun z hz => (hwa z hz).differentiableAt.differentiableWithinAt, fun γ z hz => ?_,
    fun z hz => indicator_of_notMem hz _⟩, fun z hz => ⟨hwz z hz ▸ hlim z hz, hwq z hz⟩⟩
  have hm := (differentiableOn_halfPlane_moebius (ι γ)).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h1 : Tendsto (fun v => w (moebius (ι γ) v)) (𝓝[≠] z) (𝓝 (w (moebius (ι γ) z))) :=
    ((hwa _ (moebius_mem _ hz)).comp hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : AnalyticAt ℂ (fun v => automorphyFactor (ι γ) v ^ 2 * w v) z :=
    ((analyticAt_automorphyFactor _ z).pow 2).mul (hwa z hz)
  refine tendsto_nhds_unique h1 ((h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [eventually_nhdsNE_forall_moebius_ne h hU hz, nhdsWithin_le_nhds
    (isOpen_upperHalfPlaneSet.mem_nhds hz)] with v hv hvU
  rw [hwq v hvU hv, hwq _ (moebius_mem _ hvU) fun x hx δ he => hv x hx (γ⁻¹ * δ) ?_,
    hinv γ v hvU hv]
  rw [map_mul, moebius_mul _ _ (hU x hx), he, map_inv, moebius_inv_moebius _ hvU]

end FurtherTheory.Faithful.Szego
