/-
Continuity of maps on the Hodge bundle from limits of smooth curves.
-/
import Canon.Lemmas.GromovWitten.Hodge.Total
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ForgetContinuity

/-!
# Limits of smooth curves with a differential

The smooth curves of a model family are dense.  So a map from the total space of a curve bundle to
a regular space is continuous as soon as it is so along sequences of vectors over smooth curves.

## Main results

* `GromovWitten.CurveBundle.continuous_of_smooth`: for curve bundles.
* `GromovWitten.continuous_hodgeBundle_of_smooth`: for the Hodge bundle.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- **The smooth curves of a model family are dense.** -/
theorem mem_closure_smooth {C : StableNodalCurve g n} (F : CoverDiscs C)
    (hN : ∃ f P r, F.Normalises f P r) {a : Fin F.paramDim → ℂ} (ha : ‖F.paramEquiv a‖ < 1 / 8) :
    a ∈ closure {b | (F.curveFamily hN b).nodes = 0} := by
  set v : Fin F.paramDim → ℂ := F.paramEquiv.symm (0, fun _ => (0, 1), 0)
  have hlim : Tendsto (fun t : ℂ => a + t • v) (𝓝[≠] 0) (𝓝 a) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun t : ℂ => a + t • v).tendsto'
      0 a (by simp))
  refine mem_closure_of_tendsto hlim ?_
  have hopen : IsOpen {a : Fin F.paramDim → ℂ | ‖F.paramEquiv a‖ < 1 / 8} :=
    isOpen_lt F.paramEquiv.continuous.norm continuous_const
  have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k, ((F.paramEquiv a).2.1 k).2 + t ≠ 0 :=
    eventually_all.2 fun k => by
      rcases eq_or_ne ((F.paramEquiv a).2.1 k).2 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rwa [h, zero_add]
      · refine nhdsWithin_le_nhds ?_
        filter_upwards [(isOpen_compl_singleton (x := -((F.paramEquiv a).2.1 k).2)).mem_nhds
          (neg_ne_zero.2 h).symm] with t ht h0
        exact ht (eq_neg_of_add_eq_zero_right h0)
  filter_upwards [hlim.eventually (hopen.mem_nhds ha), hne] with t ht ht0
  refine (CoverDiscs.isModelCurve_curve hN (F.norm_familyParam_lt _)).nodes_eq_zero fun k => ?_
  rw [F.familyParam_eq ht, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  simpa using ht0 k

/-- **Continuity from smooth curves**, for maps from a curve bundle to a regular space. -/
theorem CurveBundle.continuous_of_smooth {ι : Type} [Finite ι] {w : ι → ℕ} (V : CurveBundle g n w)
    {Y : Type*} [TopologicalSpace Y] [RegularSpace Y] {f : V.Total → Y}
    (hf : ∀ {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
      (q : ℕ → (Fin F.paramDim → ℂ) × (ι → ℂ)) (q₀ : (Fin F.paramDim → ℂ) × (ι → ℂ)),
      q₀.1 ∈ V.base F hN → Tendsto q atTop (𝓝 q₀) →
      (∀ k, (F.curveFamily hN (q k).1).nodes = 0) →
        ∃ φ : ℕ → ℕ, Tendsto (fun k => f (Total.ofFrame V F hN (q (φ k)))) atTop
          (𝓝 (f (Total.ofFrame V F hN q₀)))) : Continuous f := by
  refine Total.continuous_iff.2 fun C F hN => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hopen : IsOpen (V.base F hN ×ˢ (univ : Set (ι → ℂ))) := ((V.isOpen_domain F hN).inter
    (isOpen_lt F.paramEquiv.continuous.norm continuous_const)).prod isOpen_univ
  refine continuous_of_tendsto_nhdsWithin_dense
    (A := {q | (F.curveFamily hN q.1.1).nodes = 0}) (fun q => ?_) fun q => ?_
  · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono (fun p hp => ?_) (hopen.inter_closure
      (t := Prod.fst ⁻¹' {b | (F.curveFamily hN b).nodes = 0}) ⟨q.2, ?_⟩)
    · exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩
    · rw [← isOpenMap_fst.preimage_closure_eq_closure_preimage continuous_fst]
      exact mem_closure_smooth F hN q.2.1.2
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨hq, hs⟩ := tendsto_nhdsWithin_iff.1 hns
    obtain ⟨N, hN'⟩ := eventually_atTop.1 hs
    obtain ⟨φ, hφ⟩ := hf F hN (fun k => (ns (k + N)).1) q.1 q.2.1
      (((continuous_subtype_val.tendsto q).comp hq).comp (tendsto_add_atTop_nat N))
      fun k => hN' _ (Nat.le_add_left N k)
    exact ⟨fun k => φ k + N, hφ⟩

/-- **Continuity from smooth curves**, for maps from the Hodge bundle to a regular space: converging
differentials on smooth curves have converging values. -/
theorem continuous_hodgeBundle_of_smooth {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {f : (hodgeBundle g n).Total → Y}
    (hf : ∀ {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
      {h : ∀ k, C.carrier → (D k).carrier} (θ : ∀ k, regularOneForms (D k).node)
      (θ₀ : regularOneForms C.node), IsNearLimit C D h → (∀ k, (D k).nodes = 0) →
      TendsToForm atTop h (range (specialPoint C))
        (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ →
      ∃ φ : ℕ → ℕ, Tendsto (fun k => f (CurveBundle.Total.mk (V := hodgeBundle g n) (C := D (φ k))
        (θ (φ k)))) atTop (𝓝 (f (CurveBundle.Total.mk (V := hodgeBundle g n) (C := C) θ₀)))) :
    Continuous f :=
  (hodgeBundle g n).continuous_of_smooth fun F hN q q₀ hq₀ hq hs => by
    obtain ⟨h, H⟩ := exists_isModelLimit hN hq₀.2 hq.fst_nhds
    exact hf _ _ H.isNearLimit hs (tendsToForm_hodgeFrame H hq₀.1 hq.snd_nhds)

end GromovWitten
