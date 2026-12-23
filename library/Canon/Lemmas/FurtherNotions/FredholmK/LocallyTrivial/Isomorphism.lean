import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Embedding
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Injective
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Surjective

/-!
# Fredholm families on locally trivial bundles

Over a paracompact Hausdorff space, families of odd Fredholm operators on locally trivial twisted
Hilbert bundles, continuous in the sense of Atiyah and Segal, have the same group as norm continuous
families on product bundles.

## Main results

* `FurtherNotions.FredholmK.bijective_toLocal`: the map between the two groups is an isomorphism.
-/

open KTheory

namespace FurtherNotions

variable {τ : EquivariantTwist}

/-- **The group of Fredholm families on product bundles is that of the families on locally trivial
bundles.** -/
theorem FredholmK.bijective_toLocal [T2Space τ.space] [ParacompactSpace τ.space]
    [τ.kernel.FiniteIndex] : Function.Bijective (toLocal τ) := by
  refine ⟨injective_toLocal fun E => ?_, fun a => ?_⟩
  · obtain ⟨H, κ, _⟩ := E.exists_embedding
    exact ⟨H, ⟨κ⟩⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of P =>
      obtain ⟨H, κ, hκ⟩ := P.bundle.exists_embedding
      exact κ.exists_toLocal_eq P.operator hκ
    | neg P h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨-b, by rw [map_neg, hb]; rfl⟩
    | add a b ha hb =>
      obtain ⟨a', ha⟩ := ha
      obtain ⟨b', hb⟩ := hb
      exact ⟨a' + b', by rw [map_add, ha, hb]; rfl⟩

end FurtherNotions
