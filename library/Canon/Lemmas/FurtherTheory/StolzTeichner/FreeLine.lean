import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.Partition

/-!
# Families of lines

Maps from a family that is free on one section are given by the image of this section.

## Main results

* `FurtherTheory.ModuleSheaf.IsFreeOn.exists_hom`, `FurtherTheory.ModuleSheaf.IsFreeOn.hom_ext`:
  maps from a family of lines.
* `FurtherTheory.ModuleSheaf.exists_isFreeOn`: there are even and odd families of lines.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{u}}

namespace ModuleSheaf

variable {V : ModuleSheaf S}

/-- A family that is isomorphic to a free one is free. -/
theorem IsFreeOn.of_comp_eq {O : ModuleSheaf S} {e : O.sections ⊤} (he : O.IsFreeOn e)
    {M : Hom (.id S) O V} {L : Hom (.id S) V O} (h₁ : M.comp L = .id V) (h₂ : L.comp M = .id O) :
    V.IsFreeOn (M.app ⊤ e) := fun U => by
  let := S.functionsTopology U
  let φ : O.sections U ≃ₜ V.sections U :=
    { toFun := M.app U
      invFun := L.app U
      left_inv := fun a => congrArg (fun L => L.app U a) h₂
      right_inv := fun a => congrArg (fun L => L.app U a) h₁
      continuous_toFun := M.continuous U
      continuous_invFun := L.continuous U }
  have e : (fun a : S.functions U => a • V.restrict (le_top : U ≤ ⊤) (M.app ⊤ e)) =
      φ ∘ fun a => a • O.restrict le_top e := funext fun a => by
    rw [← M.app_restrict]
    exact (M.app_smul U a _).symm
  rw [e]
  exact φ.isHomeomorph.comp (he U)

/-- The map from a free family that sends the generator to a given section of the same degree. -/
theorem IsFreeOn.exists_hom {O : ModuleSheaf S} {e : O.sections ⊤} (he : O.IsFreeOn e) {k : ℕ}
    (hk : O.HasDegree e k) {v : V.sections ⊤} (hv : V.HasDegree v k) :
    ∃ M : Hom (.id S) O V, M.app ⊤ e = v := by
  have hb : ∀ U : Opens S.space, Function.Bijective
      (LinearMap.toSpanSingleton (S.functions U) (O.sections U) (O.restrict le_top e)) :=
    fun U => by
      let := S.functionsTopology U
      exact (he U).bijective
  let φ := fun U => (LinearMap.toSpanSingleton (S.functions U) (V.sections U)
    (V.restrict le_top v)).comp (LinearEquiv.ofBijective _ (hb U)).symm.toLinearMap
  have hφ : ∀ U (a : S.functions U), φ U (a • O.restrict le_top e) = a • V.restrict le_top v :=
    fun U a => congrArg (fun c : S.functions U => c • V.restrict (le_top : U ≤ ⊤) v)
      ((LinearEquiv.ofBijective _ (hb U)).symm_apply_apply a)
  refine ⟨.ofLinear φ (fun U => ?_) (fun {U U'} h x => ?_) fun U x => ?_, ?_⟩
  · let := S.functionsTopology U
    refine (he U).isQuotientMap.continuous_iff.2 ?_
    exact ((V.continuous_smul U).comp (continuous_id.prodMk continuous_const)).congr
      fun a => (hφ U a).symm
  · obtain ⟨a, ha⟩ := (hb U').2 x
    obtain rfl : a • O.restrict le_top e = x := ha
    rw [O.restrict_smul, O.restrict_restrict, hφ, hφ, V.restrict_smul, V.restrict_restrict]
  · obtain ⟨a, ha⟩ := (hb U).2 x
    obtain rfl : a • O.restrict le_top e = x := ha
    rw [O.parity_smul, ← O.restrict_parity, hφ, V.parity_smul, ← V.restrict_parity]
    rcases k.even_or_odd with h | h
    · rw [HasDegree, h.neg_one_pow, one_smul] at hk hv
      rw [hk, hv, hφ]
    · rw [HasDegree, h.neg_one_pow, neg_one_smul] at hk hv
      rw [hk, hv, map_neg, map_neg, smul_neg, smul_neg, map_neg, hφ]
  · have h := hφ ⊤ 1
    rwa [one_smul, one_smul, O.restrict_refl, V.restrict_refl] at h

/-- Maps from a free family are determined by the value at the generator. -/
theorem IsFreeOn.hom_ext {O : ModuleSheaf S} {e : O.sections ⊤} (he : O.IsFreeOn e)
    {L L' : Hom (.id S) O V} (h : L.app ⊤ e = L'.app ⊤ e) : L = L' := by
  refine Hom.ext_app fun U x => ?_
  let := S.functionsTopology U
  obtain ⟨a, rfl⟩ := (he U).surjective x
  refine (L.app_smul U a _).trans (Eq.trans ?_ (L'.app_smul U a _).symm)
  rw [L.app_restrict, L'.app_restrict, h]

/-- A map of a line to itself that divides the generator by a number divides everything. -/
theorem IsFreeOn.app_eq_inv_smul {v : V.sections ⊤} (hv : V.IsFreeOn v)
    {L : BaseChange (.id S) V V} {c : ℂ} (hc : c ≠ 0) (h : L.app ⊤ (c • v) = v)
    (x : V.sections ⊤) : L.app ⊤ x = (c⁻¹ • x : V.sections ⊤) := by
  let := S.functionsTopology ⊤
  obtain ⟨a, ha⟩ := (hv ⊤).surjective x
  obtain rfl : a • v = x := (congrArg (a • ·) (V.restrict_refl ⊤ v)).symm.trans ha
  have e : a • v = (c⁻¹ • a) • c • v := by
    rw [smul_assoc, smul_comm a c v, inv_smul_smul₀ hc]
  refine (congrArg (L.app ⊤) e).trans ((L.app_smul ⊤ _ _).trans ?_)
  exact (congrArg (fun x : V.sections ⊤ => (c⁻¹ • a) • x) h).trans (smul_assoc _ _ _)

theorem IsFreeOn.coordinate_smul_self {v : V.sections ⊤} (hv : V.IsFreeOn v)
    (hp : V.parity ⊤ v = v) (c : S.functions ⊤) :
    (hv.coordinate hp).app ⊤ (c • v) = c := by
  refine (hv.bijective hp ⊤).1 ((hv.coordinate_smul hp _).trans ?_)
  exact congrArg (c • ·) (V.restrict_refl ⊤ v).symm

end ModuleSheaf

/-- There are free families of both degrees. -/
theorem ModuleSheaf.exists_isFreeOn (S : CSManifold.{u}) (k : ℕ) :
    ∃ (O : ModuleSheaf S) (e : O.sections ⊤), O.IsFreeOn e ∧ O.HasDegree e k := by
  rcases k.even_or_odd with h | h
  · refine ⟨functionsSheaf S, (1 : S.functions ⊤), isFreeOn_functionsSheaf S, ?_⟩
    refine (map_one (S.functions ⊤).parity).trans ?_
    rw [h.neg_one_pow]
    exact (one_smul ℤ (1 : S.functions ⊤)).symm
  · refine ⟨reversed (functionsSheaf S), (1 : S.functions ⊤), isFreeOn_functionsSheaf S, ?_⟩
    refine (congrArg Neg.neg (map_one (S.functions ⊤).parity)).trans ?_
    rw [h.neg_one_pow]
    exact (neg_one_smul ℤ (1 : S.functions ⊤)).symm

end FurtherTheory

end
