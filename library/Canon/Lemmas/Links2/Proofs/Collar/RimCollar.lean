/-
Collars of the rim of a part of a surface, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Canon.Published2.Bicollars.Between

/-!
# Parts with a collared rim

In the proofs the rim of a part `Q` of a space is parametrised by a space `R`, and its collar is an
open product `R × ℝ` in which `Q` is the upper half.  Officially it is a bicollar of the set of the
points of `Q` that are not interior, between the closure of the complement of `Q` and `Q`.

## Main results

* `Published2.Links.Collar.rimCollar_iff`
-/

open Set Topology

namespace Published2.Links.Collar

variable {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R] {κ : R × ℝ → Y} {Q : Set Y}

/-- The rim of a part with a collar consists of the points that are not interior. -/
theorem apply_zero_mem_rim (h : Canon.RimCollar κ Q) (p : R) : κ (p, 0) ∈ closure Qᶜ ∩ Q := by
  refine ⟨?_, (h.mem_iff _).2 le_rfl⟩
  have hc : Continuous fun t : ℝ => κ (p, t) :=
    h.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : (0 : ℝ) ∈ closure (Iio 0) := by simp
  exact map_mem_closure (f := fun t => κ (p, t)) hc h0 fun t ht hQ =>
    not_le.2 ht ((h.mem_iff _).1 hQ)

/-- **The collars agree**: the map `κ` is a collar of the rim of `Q` in the proofs exactly if the
space `R` is homeomorphic to the set of the points of `Q` that are not interior, in such a way that
`κ` becomes an official bicollar of this set between the outside and `Q`. -/
theorem rimCollar_iff : Canon.RimCollar κ Q ↔ ∃ e : R ≃ₜ ↥(closure Qᶜ ∩ Q),
    Bicollars.IsBicollarBetween (closure Qᶜ) Q (κ ∘ Prod.map e.symm id) := by
  constructor
  · intro h
    let f : R → ↥(closure Qᶜ ∩ Q) := fun p => ⟨κ (p, 0), apply_zero_mem_rim h p⟩
    have hf : IsEmbedding f := .of_comp
      ((h.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
      continuous_subtype_val (h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    have hs : Function.Surjective f := by
      rintro ⟨y, hy, hyQ⟩
      rcases h.mem_or y hyQ with hi | ⟨p, hp⟩
      · rw [closure_compl] at hy
        exact absurd hi hy
      · exact ⟨p, Subtype.ext hp⟩
    let e : R ≃ₜ ↥(closure Qᶜ ∩ Q) := hf.toHomeomorphOfSurjective hs
    have he : ∀ x, κ (e.symm x, 0) = x := fun x => congrArg Subtype.val (e.apply_symm_apply x)
    refine ⟨e, h.isOpenEmbedding.comp (e.symm.prodCongr (.refl ℝ)).isOpenEmbedding, he,
      fun x t ht => ?_, fun x t => (h.mem_iff (e.symm x, t)).2⟩
    rcases ht.lt_or_eq with ht | rfl
    · exact subset_closure fun hQ => ht.not_ge ((h.mem_iff _).1 hQ)
    · exact (he x).symm.subst (motive := (· ∈ closure Qᶜ)) x.2.1
  · rintro ⟨e, h⟩
    have he : ∀ q, κ q = (κ ∘ Prod.map e.symm id) (e q.1, q.2) := fun q => by simp
    refine ⟨?_, fun q => ⟨fun hq => ?_, fun hq => he q ▸ h.mem_right _ _ hq⟩, fun y hy => ?_⟩
    · exact (funext he : κ = _) ▸
        h.isOpenEmbedding.comp (e.prodCongr (.refl ℝ)).isOpenEmbedding
    · by_contra! hlt
      have h0 := h.apply_zero ⟨κ q, he q ▸ h.mem_left _ _ hlt.le, hq⟩
      exact hlt.ne' (congrArg Prod.snd (h.isOpenEmbedding.injective (h0.trans (he q))))
    · by_cases hi : y ∈ interior Q
      · exact .inl hi
      · have hr : y ∈ closure Qᶜ ∩ Q := ⟨by rwa [closure_compl], hy⟩
        exact .inr ⟨e.symm ⟨y, hr⟩, h.apply_zero ⟨y, hr⟩⟩

end Published2.Links.Collar
