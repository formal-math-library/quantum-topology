import Canon.Lemmas.AlgebraicGeometry.Grassmannian.DoubleSubmodule
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Equations of composed relations over a field

Over a field a subspace of a coordinate space is cut out by its orthogonal. The orthogonal of the
image of a subspace under a relation is the image of its orthogonal under the orthogonal relation,
and relations compose likewise, up to a sign on the middle coordinates.

## Main results

* `LanglandsSatake.orth_orth`, `LanglandsSatake.orth_inf`.
* `LanglandsSatake.mem_orth_relationImage_iff`: images.
* `LanglandsSatake.mem_orth_relationComp_iff`: composites.
-/

open Grassmannian
open scoped Matrix

universe u

namespace LanglandsSatake

variable {K : Type*} [Field K] {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The orthogonal is the annihilator, read through the dot product. -/
theorem orth_eq_comap_dualAnnihilator [DecidableEq ι] (S : Submodule K (ι → K)) :
    orth S = S.dualAnnihilator.comap (dotProductEquiv K ι).toLinearMap := by
  refine SetLike.ext fun w => ?_
  simp [mem_orth, Submodule.mem_dualAnnihilator]

/-- A subspace is cut out by its orthogonal. -/
theorem orth_orth (S : Submodule K (ι → K)) : orth (orth S) = S := by
  classical
  refine le_antisymm (fun v hv => ?_) fun v hv w hw => by rw [dotProduct_comm]; exact hw v hv
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S), Submodule.mem_dualCoannihilator]
  intro φ hφ
  obtain ⟨w, rfl⟩ := (dotProductEquiv K ι).surjective φ
  rw [dotProductEquiv_apply_apply, dotProduct_comm]
  exact hv w (by rw [orth_eq_comap_dualAnnihilator]; exact hφ)

/-- The orthogonal of an intersection is the sum of the orthogonals. -/
theorem orth_inf (P Q : Submodule K (ι → K)) : orth (P ⊓ Q) = orth P ⊔ orth Q := by
  refine (congrArg orth ?_).trans (orth_orth _)
  refine le_antisymm (fun v hv w hw => ?_) fun v hv => ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    rw [dotProduct_add, dotProduct_comm v a, dotProduct_comm v b, ha v hv.1, hb v hv.2, add_zero]
  · exact (orth_orth P).le fun w hw => hv w (Submodule.mem_sup_left hw)
  · exact (orth_orth Q).le fun w hw => hv w (Submodule.mem_sup_right hw)

/-- The orthogonal of a subspace given by a condition on some of the coordinates. -/
theorem mem_orth_comap_funLeft_iff {e : κ → ι} (he : Function.Injective e)
    {S : Submodule K (κ → K)} {η : ι → K} :
    η ∈ orth (S.comap (LinearMap.funLeft K K e)) ↔
      (∀ i, i ∉ Set.range e → η i = 0) ∧ η ∘ e ∈ orth S := by
  classical
  have hsum : ∀ w : ι → K, (∀ i, i ∉ Set.range e → η i * w i = 0) →
      η ⬝ᵥ w = (η ∘ e) ⬝ᵥ (w ∘ e) := fun w hw => by
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun i _ hi => ?_).symm.trans
      (Finset.sum_image fun a _ b _ h => he h)
    exact hw i fun ⟨a, ha⟩ => hi (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩)
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · have := h (Pi.single i 1) (by
        rw [Submodule.mem_comap]
        convert S.zero_mem
        exact funext fun a => Pi.single_eq_of_ne (fun ha => hi ⟨a, ha⟩) 1)
      rwa [dotProduct_single_one] at this
    · have := h (Function.extend e v 0) (by
        rw [Submodule.mem_comap]
        convert hv
        exact funext fun a => he.extend_apply v 0 a)
      rw [hsum _ fun i hi => by
        rw [Function.extend_apply' _ _ _ (by simpa using hi), Pi.zero_apply, mul_zero],
        Function.extend_comp he] at this
      exact this
  · rintro ⟨h0, h⟩ w hw
    rw [hsum w fun i hi => by rw [h0 i hi, zero_mul]]
    exact h _ hw

/-- The orthogonal of the image of a subspace under a relation. -/
theorem mem_orth_relationImage_iff {Γ : Submodule K (ι ⊕ κ → K)} {V : Submodule K (ι → K)}
    {T : Submodule K (κ → K)} (hT : ∀ w, w ∈ T ↔ ∃ v ∈ V, Sum.elim v w ∈ Γ) {η : κ → K} :
    η ∈ orth T ↔ ∃ ξ ∈ orth V, Sum.elim ξ η ∈ orth Γ := by
  constructor
  · intro h
    have h1 : Sum.elim (0 : ι → K) η ∈
        orth (Γ ⊓ V.comap (LinearMap.funLeft K K (Sum.inl : ι → ι ⊕ κ))) := fun x hx => by
      conv_lhs => rw [← Sum.elim_comp_inl_inr x]
      rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add]
      exact h _ ((hT _).2 ⟨x ∘ Sum.inl, hx.2, by rw [Sum.elim_comp_inl_inr]; exact hx.1⟩)
    rw [orth_inf, Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨hb0, hbl⟩ := (mem_orth_comap_funLeft_iff Sum.inl_injective).1 hb
    refine ⟨-(b ∘ Sum.inl), neg_mem hbl, ?_⟩
    convert ha using 1
    funext p
    rcases p with p | p
    · exact (eq_neg_of_add_eq_zero_left (congrFun hab (Sum.inl p))).symm
    · have := congrFun hab (Sum.inr p)
      rw [Pi.add_apply, hb0 _ (by simp), add_zero] at this
      exact this.symm
  · rintro ⟨ξ, hξ, hΓ⟩ w hw
    obtain ⟨v, hv, hvw⟩ := (hT w).1 hw
    have := hΓ _ hvw
    rwa [sumElim_dotProduct_sumElim, hξ v hv, zero_add] at this

/-- The orthogonal of a composite of relations. -/
theorem mem_orth_relationComp_iff {Γ : Submodule K (ι ⊕ κ → K)} {Γ' : Submodule K (κ ⊕ ν → K)}
    {T : Submodule K (ι ⊕ ν → K)}
    (hT : ∀ u w, Sum.elim u w ∈ T ↔ ∃ v, Sum.elim u v ∈ Γ ∧ Sum.elim v w ∈ Γ')
    {α : ι → K} {γ : ν → K} :
    Sum.elim α γ ∈ orth T ↔ ∃ β, Sum.elim α β ∈ orth Γ ∧ Sum.elim (-β) γ ∈ orth Γ' := by
  let e₁ : ι ⊕ κ → ι ⊕ κ ⊕ ν := Sum.map id Sum.inl
  let e₂ : κ ⊕ ν → ι ⊕ κ ⊕ ν := Sum.inr
  have he₁ : Function.Injective e₁ := Sum.map_injective.2 ⟨fun _ _ h => h, Sum.inl_injective⟩
  constructor
  · intro h
    have h1 : Sum.elim α (Sum.elim (0 : κ → K) γ) ∈
        orth (Γ.comap (LinearMap.funLeft K K e₁) ⊓ Γ'.comap (LinearMap.funLeft K K e₂)) :=
      fun x hx => by
        conv_lhs => rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr (x ∘ Sum.inr)]
        rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, zero_dotProduct, zero_add,
          ← sumElim_dotProduct_sumElim]
        refine h _ ((hT _ _).2 ⟨(x ∘ Sum.inr) ∘ Sum.inl, ?_, ?_⟩)
        · have h' : x ∘ e₁ ∈ Γ := hx.1
          convert h' using 1
          funext p
          rcases p with p | p <;> rfl
        · rw [Sum.elim_comp_inl_inr]
          exact hx.2
    rw [orth_inf, Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    obtain ⟨ha0, hae⟩ := (mem_orth_comap_funLeft_iff he₁).1 ha
    obtain ⟨hb0, hbe⟩ := (mem_orth_comap_funLeft_iff (e := e₂) Sum.inr_injective).1 hb
    refine ⟨fun p => a (Sum.inr (Sum.inl p)), ?_, ?_⟩
    · convert hae using 1
      funext p
      rcases p with p | p
      · have := congrFun hab (Sum.inl p)
        rw [Pi.add_apply, hb0 _ (by simp [e₂]), add_zero] at this
        exact this.symm
      · rfl
    · convert hbe using 1
      funext p
      rcases p with p | p
      · exact (eq_neg_of_add_eq_zero_right (congrFun hab (Sum.inr (Sum.inl p)))).symm
      · have := congrFun hab (Sum.inr (Sum.inr p))
        rw [Pi.add_apply, ha0 _ (by simp [e₁]), zero_add] at this
        exact this.symm
  · rintro ⟨β, h1, h2⟩ x hx
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    obtain ⟨v, hv, hv'⟩ := (hT _ _).1 hx
    have e1 := h1 _ hv
    have e2 := h2 _ hv'
    rw [sumElim_dotProduct_sumElim] at e1 e2 ⊢
    rw [neg_dotProduct] at e2
    linear_combination e1 + e2

end LanglandsSatake
