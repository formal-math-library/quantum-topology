/-
Fundamental sets for a group and for a subgroup acting on open sets of the plane.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.Theta
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# Fundamental sets in the plane

An action of a countable group by holomorphic maps of an open set, of finite multiplicity and
with null fixed sets, has a measurable fundamental set.  For a subgroup acting on a smaller open
set a fundamental set is cut out of the translates of the old one by coset representatives.  The
second fact is how a skinning map sees the fundamental set of the whole group.

## Main results

* `Kleinian.Skinning.exists_isTiling`: existence of a fundamental set.
* `Kleinian.Skinning.isTiling_subgroup`: the fundamental set of a subgroup.
-/

open MeasureTheory Set Topology
open Kleinian.PoincareSeries

noncomputable section

namespace Kleinian.Skinning

variable {Γ : Type*} [Group Γ] {T : Γ → ℂ → ℂ} {U F : Set ℂ}

/-- **A fundamental set exists** for an action of finite multiplicity with null fixed sets. -/
theorem exists_isTiling [Countable Γ] (hU : IsOpen U)
    (hd : ∀ a, DifferentiableOn ℂ (T a) U) (hmaps : ∀ a, MapsTo (T a) U U)
    (hone : ∀ z ∈ U, T 1 z = z) (hmul : ∀ a b, ∀ z ∈ U, T (a * b) z = T a (T b z))
    (hfin : ∀ c ∈ U, ∃ V ∈ 𝓝 c, {a | (T a '' (V ∩ U) ∩ V).Nonempty}.Finite)
    (hfix : ∀ a, a ≠ 1 → volume {z | z ∈ U ∧ T a z = z} = 0) :
    ∃ F, IsTiling T U F := by
  classical
  set N := ⋃ a : {a : Γ // a ≠ 1}, {z | z ∈ U ∧ T a z = z}
  have hN : volume N = 0 := measure_iUnion_null fun a => hfix a a.2
  have hNm : MeasurableSet N := MeasurableSet.iUnion fun a => by
    have hc : IsClosed {u : U | T a u = u} :=
      isClosed_eq ((hd a).continuousOn.domRestrict) continuous_subtype_val
    convert hU.measurableSet.subtype_image hc.measurableSet using 1
    ext z
    simp [and_comm]
  set P := U \ N
  have hfree : ∀ z ∈ P, ∀ a, T a z = z → a = 1 := fun z hz a ha => by
    by_contra h
    exact hz.2 (mem_iUnion.2 ⟨⟨a, h⟩, hz.1, ha⟩)
  have hPmaps : ∀ a, MapsTo (T a) P P := fun a z hz => ⟨hmaps a hz.1, fun hb => by
    obtain ⟨⟨b, hb1⟩, -, hbz⟩ := mem_iUnion.1 hb
    suffices h : a⁻¹ * b * a = 1 from hb1 (by rwa [mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul, mul_inv_cancel] at h)
    refine hfree z hz _ ?_
    rw [hmul _ _ z hz.1, hmul _ _ _ (hmaps a hz.1), hbz, ← hmul _ _ z hz.1, inv_mul_cancel,
      hone z hz.1]⟩
  let act : MulAction Γ P :=
    { smul := fun a z => ⟨T a z, hPmaps a z.2⟩
      one_smul := fun z => Subtype.ext (hone z z.2.1)
      mul_smul := fun a b z => Subtype.ext (hmul a b z z.2.1) }
  have hcont : ContinuousConstSMul Γ P :=
    ⟨fun a => (((hd a).continuousOn.mono sdiff_subset).domRestrict).subtype_mk _⟩
  have hsep : ∀ e : P, ∃ W ∈ 𝓝 e, ∀ a : Γ, ((fun p => a • p) '' W ∩ W).Nonempty → a = 1 := by
    intro e
    obtain ⟨V, hV, hVfin⟩ := hfin e e.2.1
    have hW : ∀ a : Γ, a ≠ 1 → ∃ W ∈ 𝓝 e, Disjoint ((fun p => a • p) '' W) W := fun a ha => by
      have hne : a • e ≠ e := fun h => ha (hfree e e.2 a (congrArg Subtype.val h))
      obtain ⟨A, B, hA, hB, hAB⟩ := t2_separation_nhds hne
      refine ⟨B ∩ (fun p => a • p) ⁻¹' A,
        Filter.inter_mem hB ((continuous_const_smul a).continuousAt.preimage_mem_nhds hA),
        Set.disjoint_left.2 ?_⟩
      rintro _ ⟨p, hp, rfl⟩ hpB
      exact Set.disjoint_left.1 hAB hp.2 hpB.1
    choose W hWn hWd using hW
    refine ⟨Subtype.val ⁻¹' V ∩ ⋂ a ∈ hVfin.toFinset, if h : a = 1 then univ else W a h,
      Filter.inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)
        ((Filter.biInter_finset_mem _).2 fun a _ => by
          split
          · exact Filter.univ_mem
          · exact hWn a _), fun a ha => ?_⟩
    by_contra h
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := ha
    have hmem : a ∈ hVfin.toFinset :=
      hVfin.mem_toFinset.2 ⟨T a p, ⟨p, ⟨hp.1, p.2.1⟩, rfl⟩, hq.1⟩
    have h1 := mem_iInter₂.1 hp.2 a hmem
    have h2 := mem_iInter₂.1 hq.2 a hmem
    rw [dif_neg h] at h1 h2
    exact Set.disjoint_left.1 (hWd a h) ⟨p, h1, rfl⟩ h2
  obtain ⟨F₀, hF₀, huniq⟩ := MulAction.exists_measurableSet_forall_existsUnique_smul_mem hsep
  refine ⟨Subtype.val '' F₀, ⟨hU, (hU.measurableSet.diff hNm).subtype_image hF₀,
    fun z ⟨p, _, hp⟩ => hp ▸ p.2.1, hd, hmaps, hone, hmul, ?_, ?_, hfin⟩⟩
  · refine ae_le_set.2 (measure_mono_null (fun z hz => ?_) hN)
    by_contra hzN
    obtain ⟨a, ha, -⟩ := huniq ⟨z, hz.1, hzN⟩
    refine hz.2 (mem_iUnion.2 ⟨a⁻¹, _, ⟨_, ha, rfl⟩, ?_⟩)
    change T a⁻¹ (T a z) = z
    rw [← hmul _ _ z hz.1, inv_mul_cancel, hone z hz.1]
  · intro a b hab
    refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hpq⟩
    have h : (a⁻¹ * b) • q = p := by
      rw [mul_smul, show b • q = a • p from Subtype.ext hpq, inv_smul_smul]
    exact hab (inv_mul_eq_one.1 ((huniq q).unique (h ▸ hp) (by rwa [one_smul])))

/-- **The fundamental set of a subgroup**: the translates of a fundamental set of the group by
representatives of its right cosets, cut down to the smaller open set. -/
theorem isTiling_subgroup [Countable Γ] (h : IsTiling T U F) (H : Subgroup Γ) {U' : Set ℂ}
    (hopen : IsOpen U') (hsub : U' ⊆ U) (hinv : ∀ a ∈ H, MapsTo (T a) U' U') {R : Set Γ}
    (hR : Subgroup.IsComplement (H : Set Γ) R) :
    IsTiling (fun a : H => T a) U' (U' ∩ ⋃ t ∈ R, T t '' F) where
  isOpen := hopen
  measurableSet := hopen.measurableSet.inter
    (MeasurableSet.biUnion (to_countable R) fun t _ =>
      h.measurableSet_image t h.measurableSet h.subset)
  subset := inter_subset_left
  differentiableOn a := (h.differentiableOn a).mono hsub
  mapsTo a := hinv a a.2
  map_one z hz := by simpa using h.map_one z (hsub hz)
  map_mul a b z hz := by simpa using h.map_mul a b z (hsub hz)
  cover := by
    have hae : U' ≤ᵐ[volume] ⋃ a, T a '' F :=
      (LE.le.eventuallyLE hsub).trans h.cover
    refine ae_le_set.2 (measure_mono_null ?_ (ae_le_set.1 hae))
    refine fun z hz => ⟨hz.1, fun hzF => hz.2 ?_⟩
    obtain ⟨a, f, hf, rfl⟩ := mem_iUnion.1 hzF
    obtain ⟨⟨k, t⟩, hkt, -⟩ := hR.existsUnique a
    refine mem_iUnion.2 ⟨⟨k, k.2⟩, T t f, ⟨?_, mem_iUnion₂.2 ⟨t, t.2, mem_image_of_mem _ hf⟩⟩, ?_⟩
    · have := hinv _ (inv_mem k.2) hz.1
      rw [← hkt, ← h.map_mul _ _ f (h.subset hf), inv_mul_cancel_left] at this
      exact this
    · change T k (T t f) = T a f
      rw [← h.map_mul _ _ f (h.subset hf), hkt]
  aedisjoint a b hab := by
    have hle : ∀ c : H, T c '' (U' ∩ ⋃ t ∈ R, T t '' F) ⊆ ⋃ t : R, T (c * t) '' F := by
      rintro c _ ⟨_, ⟨-, hy⟩, rfl⟩
      obtain ⟨t, ht, f, hf, rfl⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion.2 ⟨⟨t, ht⟩, f, hf, h.map_mul _ _ f (h.subset hf)⟩
    refine AEDisjoint.mono ?_ (hle a) (hle b)
    refine AEDisjoint.iUnion_left_iff.2 fun s => AEDisjoint.iUnion_right_iff.2 fun t => ?_
    refine h.aedisjoint fun he => hab ?_
    exact congrArg Prod.fst (hR.1 (a₁ := (a, s)) (a₂ := (b, t)) he)
  exists_finite c hc := by
    obtain ⟨V, hV, hfin⟩ := h.exists_finite c (hsub hc)
    refine ⟨V, hV, (hfin.preimage Subtype.val_injective.injOn).subset fun a ha => ?_⟩
    exact ha.mono (inter_subset_inter_left _ (image_mono (inter_subset_inter_right _ hsub)))

end Kleinian.Skinning
