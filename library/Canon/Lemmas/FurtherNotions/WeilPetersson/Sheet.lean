/-
Integrals over a hyperbolic surface.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.PlaneArea
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.FurtherNotions.WeilPetersson
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Integrals over a hyperbolic surface

A function on the hyperbolic plane that is invariant under the deck transformations of a covering
`p : ℍ → S` is integrated over the surface `S` by integrating it over a measurable set that `p` maps
bijectively onto `S`. Such sets exist, and all of them give the same integral.

## Main results

* `FurtherNotions.WeilPetersson.isUniformization_deckGroup`: the deck transformations uniformise the
  surface; in particular they form a discrete group.
* `FurtherNotions.WeilPetersson.isFundamentalDomain`: a measurable set with one point over each point of
  the surface is a fundamental domain.
* `FurtherNotions.WeilPetersson.sheet_spec`: the set `sheet p` is one.
* `FurtherNotions.WeilPetersson.setIntegral_sheet`: the integral does not depend on the set.
* `FurtherNotions.WeilPetersson.volume_sheet_lt_top`: the set `sheet p` has finite area.
* `FurtherNotions.WeilPetersson.coMetric_eq`, `FurtherNotions.WeilPetersson.pairing_eq`: the co-metric and
  the pairing in terms of the hyperbolic area.
-/

open UpperHalfPlane MeasureTheory Topology
open scoped MatrixGroups

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S : Type*} {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- The co-metric is an integral for the hyperbolic area. -/
theorem coMetric_eq (φ ψ : QuadraticDifferential p) :
    coMetric p φ ψ = ∫ z in sheet p, petersson 4 ψ φ z := by
  rw [coMetric, setIntegral_comap_coe]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [petersson, zpow_ofNat]
  ring

/-- The pairing is an integral for the hyperbolic area. -/
theorem pairing_eq (W : ℍ → ℂ) (φ : QuadraticDifferential p) :
    pairing p W φ = -2 * Complex.I * ∫ z in sheet p, beltrami W z * φ z * z.im ^ 2 :=
  congrArg (-2 * Complex.I * ·) (setIntegral_comap_coe _ _)

variable [TopologicalSpace S]

/-- A surjective local homeomorphism has a measurable set with one point over each point. -/
theorem exists_measurableSet_bijOn (hp : IsLocalHomeomorph p) (hs : Function.Surjective p) :
    ∃ D : Set ℍ, MeasurableSet D ∧ Set.BijOn p D Set.univ := by
  choose e he hpe using id hp
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun z => (e z).open_source.mem_nhds (he z)
  obtain ⟨u, rfl⟩ := hT.exists_eq_range (by
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hcov ▸ Set.mem_univ I)
    exact ⟨z, hz⟩)
  have hU (s : S) : ∃ n, s ∈ p '' (e (u n)).source := by
    obtain ⟨z, rfl⟩ := hs s
    obtain ⟨_, ⟨n, rfl⟩, hz⟩ := Set.mem_iUnion₂.1 (hcov ▸ Set.mem_univ z)
    exact ⟨n, z, hz, rfl⟩
  have hV (n : ℕ) : IsOpen (p ⁻¹' (p '' (e (u n)).source)) :=
    (hp.isOpenMap _ (e (u n)).open_source).preimage hp.continuous
  refine ⟨⋃ n, (e (u n)).source ∩ ⋂ m : Fin n, (p ⁻¹' (p '' (e (u m)).source))ᶜ,
    MeasurableSet.iUnion fun n => (e (u n)).open_source.measurableSet.inter
      (MeasurableSet.iInter fun m => (hV m).measurableSet.compl), fun _ _ => Set.mem_univ _,
    fun z hz w hw h => ?_, fun s _ => ?_⟩
  · obtain ⟨n, hn, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨m, hm, hw⟩ := Set.mem_iUnion.1 hw
    rcases lt_trichotomy n m with hnm | rfl | hnm
    · exact absurd ⟨z, hn, h⟩ (Set.mem_iInter.1 hw ⟨n, hnm⟩)
    · refine (e (u n)).injOn hn hm ?_
      rw [← hpe]
      exact h
    · exact absurd ⟨w, hm, h.symm⟩ (Set.mem_iInter.1 hz ⟨m, hnm⟩)
  · classical
    obtain ⟨z, hz, hzs⟩ := Nat.find_spec (hU s)
    refine ⟨z, Set.mem_iUnion.2 ⟨_, hz, Set.mem_iInter.2 fun m hm => ?_⟩, hzs⟩
    exact Nat.find_min (hU s) m.2 (hzs ▸ hm)

/-- The deck transformations of a local homeomorphism form a discrete group: near `1` there are only
`1` and `-1`. -/
theorem discreteTopology_deckGroup (hp : IsLocalHomeomorph p) : DiscreteTopology (deckGroup p) := by
  obtain ⟨U, hU, hI, hinj⟩ := hp.isLocallyInjective I
  have hV : IsOpen {g : deckGroup p | (g : SL(2, ℝ)) • I ∈ U} :=
    hU.preimage (continuous_subtype_val.smul continuous_const)
  have hf : {g : deckGroup p | (g : SL(2, ℝ)) • I ∈ U}.Finite := by
    refine ((Set.toFinite {1, -1}).preimage Subtype.val_injective.injOn).subset fun g hg => ?_
    exact sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp g g.2 I (hinj hg hI (g.2 I))
  refine discreteTopology_of_isOpen_singleton_one ?_
  have h := hV.sdiff (hf.subset (Set.sdiff_subset (t := {1}))).isClosed
  rwa [Set.sdiff_sdiff_cancel_left (by simpa using hI)] at h

/-- The deck transformations uniformise the surface. -/
theorem isUniformization_deckGroup (hu : IsUniformization Δ p) :
    IsUniformization (deckGroup p) p :=
  ⟨discreteTopology_deckGroup hu.2.2.1, hu.2.1, hu.2.2.1, fun z w =>
    ⟨fun h => ((hu.2.2.2 z w).1 h).imp fun _ hg => ⟨hu.apply_smul hg.1, hg.2⟩,
      fun ⟨_, hg, h⟩ => h ▸ (hg z).symm⟩⟩

/-- The Möbius maps of a group of matrices, as a group of permutations of the hyperbolic plane. -/
noncomputable abbrev moebiusGroup (Δ : Subgroup SL(2, ℝ)) : Subgroup (Equiv.Perm ℍ) :=
  (MulAction.toPermHom Δ ℍ).range

instance : MeasurableConstSMul (moebiusGroup Δ) ℍ :=
  ⟨by rintro ⟨_, g, rfl⟩; exact measurable_const_smul (g : SL(2, ℝ))⟩

instance : SMulInvariantMeasure (moebiusGroup Δ) ℍ volume :=
  ⟨by rintro ⟨_, g, rfl⟩ s hs; exact SMulInvariantMeasure.measure_preimage_smul (g : SL(2, ℝ)) hs⟩

/-- A measurable set with one point over each point of the surface is a fundamental domain of the
group of Möbius maps. -/
theorem isFundamentalDomain (hu : IsUniformization Δ p) {D : Set ℍ} (hD : MeasurableSet D)
    (hp : Set.BijOn p D Set.univ) : IsFundamentalDomain (moebiusGroup Δ) D := by
  refine .mk' hD.nullMeasurableSet fun z => ?_
  obtain ⟨d, hd, hdz⟩ := hp.surjOn (Set.mem_univ (p z))
  obtain ⟨g, hg, rfl⟩ := (hu.2.2.2 z d).1 hdz.symm
  refine ⟨⟨_, ⟨g, hg⟩, rfl⟩, hd, ?_⟩
  rintro ⟨_, ⟨g', rfl⟩⟩ hg'
  refine Subtype.ext (Equiv.ext fun w => hu.smul_eq_smul g'.2 hg (z := z) ?_ w)
  exact hp.injOn hg' hd ((hu.apply_smul g'.2 z).trans hdz.symm)

/-- **Integrals over the surface**: an invariant function has the same integral over all measurable
sets with one point over each point of the surface. -/
theorem setIntegral_eq (hu : IsUniformization Δ p) {D D' : Set ℍ} (hD : MeasurableSet D)
    (hp : Set.BijOn p D Set.univ) (hD' : MeasurableSet D') (hp' : Set.BijOn p D' Set.univ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℍ → E}
    (hf : ∀ g ∈ Δ, ∀ z, f (g • z) = f z) : ∫ z in D, f z = ∫ z in D', f z := by
  have := hu.countable
  have : Countable (moebiusGroup Δ) := (Set.countable_range _).to_subtype
  exact (isFundamentalDomain hu hD hp).setIntegral_eq (isFundamentalDomain hu hD' hp')
    (by rintro ⟨_, g, rfl⟩ z; exact hf g g.2 z)

/-- The set `sheet p` is measurable and has one point over each point of the surface. -/
theorem sheet_spec (hu : IsUniformization Δ p) :
    MeasurableSet (sheet p) ∧ Set.BijOn p (sheet p) Set.univ :=
  Classical.epsilon_spec (exists_measurableSet_bijOn hu.2.2.1 hu.2.1.surjective)

/-- An invariant function has the same integral over `sheet p` as over any other measurable set with
one point over each point of the surface. -/
theorem setIntegral_sheet (hp : IsFiniteAreaUniformization p) {D : Set ℍ} (hD : MeasurableSet D)
    (hb : Set.BijOn p D Set.univ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℍ → E}
    (hf : ∀ g ∈ deckGroup p, ∀ z, f (g • z) = f z) : ∫ z in sheet p, f z = ∫ z in D, f z := by
  obtain ⟨Δ, hu⟩ := hp.1
  exact setIntegral_eq (isUniformization_deckGroup hu) (sheet_spec hu).1 (sheet_spec hu).2 hD hb hf

/-- A surface of finite area has a sheet of finite area. -/
theorem volume_sheet_lt_top (hp : IsFiniteAreaUniformization p) : volume (sheet p) < ⊤ := by
  obtain ⟨⟨Δ, hu⟩, D, hD, hv⟩ := hp
  refine lt_of_le_of_lt (hu.volume_le (measurableSet_toMeasurable volume D) ?_ (sheet_spec hu).1
    (sheet_spec hu).2.injOn) ((measure_toMeasurable D).trans_lt hv)
  exact Set.eq_univ_of_univ_subset (hD.symm.subset.trans (Set.image_mono (subset_toMeasurable _ _)))

end FurtherNotions.WeilPetersson
