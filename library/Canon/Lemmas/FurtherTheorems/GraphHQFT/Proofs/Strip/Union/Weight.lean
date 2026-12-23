/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched

/-!
# The weight of a dressed graph of two pieces

The weight of a dressed graph that consists of two parts is the product of their weights.

## Main results

* `FurtherTheory.GraphHQFT.Dress.openWeight_union`, `FurtherTheory.GraphHQFT.Dress.weight_union`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function

universe w w' v v'' u u'

noncomputable section

/-- A product over a set of two parts. -/
theorem finprod_of_bijective_elim {M α β δ : Type*} [CommMonoid M] [Finite δ] {f : α → δ}
    {g : β → δ} (h : Bijective (Sum.elim f g)) (F : δ → M) :
    ∏ᶠ d, F d = (∏ᶠ a, F (f a)) * ∏ᶠ b, F (g b) := by
  have : Finite (α ⊕ β) := Finite.of_injective _ h.injective
  have : Finite α := Finite.of_injective _ (Sum.inl_injective (β := β))
  have : Finite β := Finite.of_injective _ (Sum.inr_injective (α := α))
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [← finprod_comp_equiv (Equiv.ofBijective _ h), finprod_eq_prod_of_fintype,
    Fintype.prod_sum_type, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  rfl

namespace FurtherTheory.GraphHQFT.Dress

open RibbonGraph

variable {V₀ V₁ W : HQFT.Cobordism.{0} 2} {Γ₀ : RibbonGraph V₀} {Γ₁ : RibbonGraph V₁}
  {Γ : RibbonGraph W} {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'}
  [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C}
  {ι₀ ι₁ ι : Type} {tip₀ : ι₀ → Fin Γ₀.arcs × Bool} {tip₁ : ι₁ → Fin Γ₁.arcs × Bool}
  {tip : ι → Fin Γ.arcs × Bool} {d₀ : Dress F Γ₀ tip₀} {d₁ : Dress F Γ₁ tip₁} {d : Dress F Γ tip}
  {f₀ : Fin Γ₀.arcs → Fin Γ.arcs} {f₁ : Fin Γ₁.arcs → Fin Γ.arcs}
  {g₀ : Fin Γ₀.coupons → Fin Γ.coupons} {g₁ : Fin Γ₁.coupons → Fin Γ.coupons} {e₀ : ι₀ → ι}
  {e₁ : ι₁ → ι} {h₀ : ∀ c top, Γ.legs (g₀ c) top = (Γ₀.legs c top).map (Prod.map f₀ id)}
  {h₁ : ∀ c top, Γ.legs (g₁ c) top = (Γ₁.legs c top).map (Prod.map f₁ id)}
  (I₀ : d₀.Part d h₀ (.inr ∘ e₀)) (I₁ : d₁.Part d h₁ (.inr ∘ e₁))
  (hf : Bijective (Sum.elim f₀ f₁)) (hg : Bijective (Sum.elim g₀ g₁))
  (he : Bijective (Sum.elim e₀ e₁)) (hn₀ : ∀ a, ∃ e, I₀.near (.inr a) = eqToIso e)
  (hn₁ : ∀ a, ∃ e, I₁.near (.inr a) = eqToIso e)
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [F.Monoidal] (out : ι → Bool) (b : ι → ℕ) {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
  (hm : IsMatched fun l => ob (.inl l))

include hg he hn₀ hn₁ in
/-- The value of vectors of the strands of two pieces. -/
theorem value_union [Finite ι] (y : ∀ h, d.Strand ob h) : d.value (k := k) out b hm y =
    d₀.value (ob := fun h => ob (mapPlace h₀ (.inr ∘ e₀) h)) (out ∘ e₀) (b ∘ e₀) hm.comp_mapLeg
      (fun h => y (mapPlace h₀ (.inr ∘ e₀) h) ≫ I₀.nearHom h ▷ _) *
    d₁.value (ob := fun h => ob (mapPlace h₁ (.inr ∘ e₁) h)) (out ∘ e₁) (b ∘ e₁) hm.comp_mapLeg
      (fun h => y (mapPlace h₁ (.inr ∘ e₁) h) ≫ I₁.nearHom h ▷ _) := by
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (mul_mul_mul_comm _ _ _ _)
  · refine (Fintype.prod_equiv (Equiv.ofBijective _ hg) _ _ fun _ => rfl).symm.trans
      ((Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
        (Finset.prod_congr rfl fun c _ => ?_)))
    · exact I₀.couponWeight_eq hm hm.comp_mapLeg y c
    · exact I₁.couponWeight_eq hm hm.comp_mapLeg y c
  · refine (finprod_of_bijective_elim he _).trans (congrArg₂ (· * ·) (finprod_congr fun a => ?_)
      (finprod_congr fun a => ?_))
    · exact endTrace_eq (hn₀ a) (congrArg Prod.snd (I₀.endOf_eq (.inr a))) _ (y (.inr (e₀ a))) _ _
    · exact endTrace_eq (hn₁ a) (congrArg Prod.snd (I₁.endOf_eq (.inr a))) _ (y (.inr (e₁ a))) _ _

variable {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) (ρ : Γ.Flank → Bool)
  {L R : Fin Γ.arcs → C} (hj : IsJoined tip ρ ob L R) (ht₀ : Bijective (endOf tip₀))
  (ht₁ : Bijective (endOf tip₁)) (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ)

include hf hg he hn₀ hn₁ hγ hj ht₀ ht₁ hm in
/-- **The weight of a dressed graph of two pieces** is the product of their weights. -/
theorem openWeight_union [Finite ι] : d.openWeight (k := k) ρ out b ob s =
    d₀.openWeight (fun a => ρ (Prod.map f₀ id a.1, a.2)) (out ∘ e₀) (b ∘ e₀)
      (fun h => ob (mapPlace h₀ (.inr ∘ e₀) h)) (fun h => s (mapPlace h₀ (.inr ∘ e₀) h)) *
    d₁.openWeight (fun a => ρ (Prod.map f₁ id a.1, a.2)) (out ∘ e₁) (b ∘ e₁)
      (fun h => ob (mapPlace h₁ (.inr ∘ e₁) h)) fun h => s (mapPlace h₁ (.inr ∘ e₁) h) := by
  have : Finite (ι₀ ⊕ ι₁) := Finite.of_injective _ he.injective
  have : Finite ι₀ := Finite.of_injective _ (Sum.inl_injective (β := ι₁))
  have : Finite ι₁ := Finite.of_injective _ (Sum.inr_injective (α := ι₀))
  rw [d.openWeight_eq ρ out b s hm hγ, d₀.openWeight_eq _ _ _ _ hm.comp_mapLeg hγ,
    d₁.openWeight_eq _ _ _ _ hm.comp_mapLeg hγ,
    d₀.sum_mid_iso _ _ _ hm.comp_mapLeg hγ (I₀.isJoined hj) ht₀ fun r => I₀.mid r (f₀ r) rfl,
    d₁.sum_mid_iso _ _ _ hm.comp_mapLeg hγ (I₁.isJoined hj) ht₁ fun r => I₁.mid r (f₁ r) rfl,
    ← finsum_prod_mul_eq_finsum_mul_finsum]
  let E : (Fin Γ₀.arcs → ℕ) × (Fin Γ₁.arcs → ℕ) ≃ (Fin Γ.arcs → ℕ) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((Equiv.ofBijective _ hf).arrowCongr (.refl ℕ))
  have hE (m r) : E m (Sum.elim f₀ f₁ r) = Sum.elim m.1 m.2 r :=
    congrArg (Sum.elim m.1 m.2) ((Equiv.ofBijective _ hf).symm_apply_apply r)
  refine (finsum_comp_equiv E).symm.trans (finsum_congr fun m =>
    (value_union I₀ I₁ hg he hn₀ hn₁ out b hm _).trans (congrArg₂ (· * ·) ?_ ?_))
  · refine congrArg _ (funext fun h => (I₀.strandVec_comp ρ s _ h).trans ?_)
    rw [show E m (f₀ (endOf tip₀ h).1) = m.1 (endOf tip₀ h).1 from hE m (.inl _)]
  · refine congrArg _ (funext fun h => (I₁.strandVec_comp ρ s _ h).trans ?_)
    rw [show E m (f₁ (endOf tip₁ h).1) = m.2 (endOf tip₁ h).1 from hE m (.inr _)]

include hf hg he hn₀ hn₁ hγ ht₀ ht₁ in
/-- **The weight of a dressed graph of two pieces** for labels and states on its sheets. -/
theorem weight_union [Finite ι] (R : Reps k γ) (A : Γ.StripMap)
    {tri₀ : Γ₀.Flank × Bool → C(stdSimplex ℝ (Fin 3), V₀.W)}
    {tri₁ : Γ₁.Flank × Bool → C(stdSimplex ℝ (Fin 3), V₁.W)} {u₀ : V₀.W → W.W} {u₁ : V₁.W → W.W}
    (hu₀ : ∀ a q, A.face ρ ((Prod.map f₀ id a.1.1, a.1.2), a.2) q = u₀ (tri₀ a q))
    (hu₁ : ∀ a q, A.face ρ ((Prod.map f₁ id a.1.1, a.1.2), a.2) q = u₁ (tri₁ a q))
    (χ : W.W → R.Label) (s : W.W → ℕ) : d.weight ρ out b R (A.face ρ) χ s =
      d₀.weight (fun a => ρ (Prod.map f₀ id a.1, a.2)) (out ∘ e₀) (b ∘ e₀) R tri₀ (χ ∘ u₀)
        (s ∘ u₀) *
      d₁.weight (fun a => ρ (Prod.map f₁ id a.1, a.2)) (out ∘ e₁) (b ∘ e₁) R tri₁ (χ ∘ u₁)
        (s ∘ u₁) := by
  refine (openWeight_union I₀ I₁ hf hg he hn₀ hn₁ out b (isMatched R.obj χ A ρ) hγ ρ
    (isJoined R.obj χ A ρ tip) ht₀ ht₁ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · have h (l near o q) : A.face ρ ((endOf tip (mapPlace h₀ (.inr ∘ e₀) l), !o), near) q =
        u₀ (tri₀ ((endOf tip₀ l, !o), near) q) := by
      rw [I₀.endOf_eq l, ← hu₀]
    simp only [h]
    rfl
  · have h (l near o q) : A.face ρ ((endOf tip (mapPlace h₁ (.inr ∘ e₁) l), !o), near) q =
        u₁ (tri₁ ((endOf tip₁ l, !o), near) q) := by
      rw [I₁.endOf_eq l, ← hu₁]
    simp only [h]
    rfl

end FurtherTheory.GraphHQFT.Dress

end
