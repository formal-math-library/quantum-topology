/-
Columns of tetrahedra of a coloured system become straight.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.PrismColours
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Slide

/-!
# Straight columns of a coloured system

The coupon of a tetrahedron with units at its faces `1` and `2` is a morphism beside a unit.  This
morphism slides through the face `3` into the next tetrahedron, and an identity stays.  So columns
of such tetrahedra become straight, one tetrahedron after the other, with the same pair of maps.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isStraight`: a tetrahedron becomes straight.
* `FurtherTheorems.GeneralisedOrbifolds.exists_forall_isStraight`: columns become straight.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Coupons

variable {A B E F A' B' E' F' : C}

/-- A coupon with other colours below. -/
private theorem exists_natural {a : A' ⟶ A} {b : B' ⟶ B} {e : E' ⟶ E} {g : F' ⟶ F}
    (he : Arrow.mk e = Arrow.mk (𝟙 E)) (hg : Arrow.mk g = Arrow.mk (𝟙 F)) (f : A ⊗ B ⟶ E ⊗ F) :
    ∃ f' : A' ⊗ B' ⟶ E' ⊗ F', (a ⊗ₘ b) ≫ f = f' ≫ (e ⊗ₘ g) ∧
      (Arrow.mk a = Arrow.mk (𝟙 A) → Arrow.mk b = Arrow.mk (𝟙 B) → Arrow.mk f' = Arrow.mk f) := by
  obtain rfl : E' = E := congrArg Comma.left he
  obtain rfl : F' = F := congrArg Comma.left hg
  obtain rfl := Arrow.mk_injective _ _ he
  obtain rfl := Arrow.mk_injective _ _ hg
  refine ⟨(a ⊗ₘ b) ≫ f, by simp, fun ha hb => ?_⟩
  obtain rfl : A' = A := congrArg Comma.left ha
  obtain rfl : B' = B := congrArg Comma.left hb
  obtain rfl := Arrow.mk_injective _ _ ha
  obtain rfl := Arrow.mk_injective _ _ hb
  simp

/-- A coupon with other colours above. -/
private theorem exists_natural' {a : A ⟶ A'} {b : B ⟶ B'} {e : E ⟶ E'} {g : F ⟶ F'}
    (ha : Arrow.mk a = Arrow.mk (𝟙 A')) (hb : Arrow.mk b = Arrow.mk (𝟙 B')) (f : A ⊗ B ⟶ E ⊗ F) :
    ∃ f' : A' ⊗ B' ⟶ E' ⊗ F', (a ⊗ₘ b) ≫ f' = f ≫ (e ⊗ₘ g) ∧
      (Arrow.mk e = Arrow.mk (𝟙 E') → Arrow.mk g = Arrow.mk (𝟙 F') →
        Arrow.mk f' = Arrow.mk f) := by
  obtain rfl : A = A' := congrArg Comma.left ha
  obtain rfl : B = B' := congrArg Comma.left hb
  obtain rfl := Arrow.mk_injective _ _ ha
  obtain rfl := Arrow.mk_injective _ _ hb
  refine ⟨f ≫ (e ⊗ₘ g), by simp, fun he hg => ?_⟩
  obtain rfl : E = E' := congrArg Comma.left he
  obtain rfl : F = F' := congrArg Comma.left hg
  obtain rfl := Arrow.mk_injective _ _ he
  obtain rfl := Arrow.mk_injective _ _ hg
  simp

/-- A coupon beside a unit. -/
private theorem exists_whiskerLeft_eq (hA : A = 𝟙_ C) (hE : E = 𝟙_ C) (f : A ⊗ B ⟶ E ⊗ F) :
    ∃ h : B ⟶ F, Arrow.mk f = Arrow.mk (𝟙_ C ◁ h) := by
  subst hA hE
  exact ⟨(λ_ B).inv ≫ f ≫ (λ_ F).hom, by simp⟩

/-- A coupon beside a unit becomes straight, and its map goes up. -/
private theorem exists_straight {a : A' ⟶ A} {b : B' ⟶ B} {e : E' ⟶ E} {g : F' ⟶ F} {h : B ⟶ F}
    (hA : A = 𝟙_ C) (hE : E = 𝟙_ C) (ha : Arrow.mk a = Arrow.mk (𝟙 A))
    (hb : Arrow.mk b = Arrow.mk (𝟙 B)) (he : Arrow.mk e = Arrow.mk (𝟙 E))
    (hg : Arrow.mk g = Arrow.mk h) {f : A ⊗ B ⟶ E ⊗ F} (hf : Arrow.mk f = Arrow.mk (𝟙_ C ◁ h)) :
    ∃ f' : A' ⊗ B' ⟶ E' ⊗ F', (a ⊗ₘ b) ≫ f = f' ≫ (e ⊗ₘ g) ∧ Arrow.mk f' = straightCoupon B := by
  obtain rfl : A' = A := congrArg Comma.left ha
  obtain rfl : B' = B := congrArg Comma.left hb
  obtain rfl : E' = E := congrArg Comma.left he
  obtain rfl : F' = B' := congrArg Comma.left hg
  obtain rfl := Arrow.mk_injective _ _ ha
  obtain rfl := Arrow.mk_injective _ _ hb
  obtain rfl := Arrow.mk_injective _ _ he
  obtain rfl := Arrow.mk_injective _ _ hg
  subst hA hE
  obtain rfl := Arrow.mk_injective _ _ hf
  exact ⟨𝟙 _, by simp, rfl⟩

/-- A coupon beside a unit becomes straight, and its map goes down. -/
private theorem exists_straight' {a : A ⟶ A'} {b : B ⟶ B'} {e : E ⟶ E'} {g : F ⟶ F'} {h : B ⟶ F}
    (hA : A = 𝟙_ C) (hE : E = 𝟙_ C) (ha : Arrow.mk a = Arrow.mk (𝟙 A'))
    (hb : Arrow.mk b = Arrow.mk h) (he : Arrow.mk e = Arrow.mk (𝟙 E'))
    (hg : Arrow.mk g = Arrow.mk (𝟙 F')) {f : A ⊗ B ⟶ E ⊗ F}
    (hf : Arrow.mk f = Arrow.mk (𝟙_ C ◁ h)) :
    ∃ f' : A' ⊗ B' ⟶ E' ⊗ F', (a ⊗ₘ b) ≫ f' = f ≫ (e ⊗ₘ g) ∧ Arrow.mk f' = straightCoupon F := by
  obtain rfl : A = A' := congrArg Comma.left ha
  obtain rfl : B' = F := congrArg Comma.right hb
  obtain rfl : E = E' := congrArg Comma.left he
  obtain rfl : B' = F' := congrArg Comma.left hg
  obtain rfl := Arrow.mk_injective _ _ ha
  obtain rfl := Arrow.mk_injective _ _ hb
  obtain rfl := Arrow.mk_injective _ _ he
  obtain rfl := Arrow.mk_injective _ _ hg
  subst hA hE
  obtain rfl := Arrow.mk_injective _ _ hf
  exact ⟨𝟙 _, by simp, rfl⟩

end Coupons

section Data

variable {W : Type} [TopologicalSpace W] {K : Set W} {T : TetraSystem W K}

variable {d : T.DualData C} {t : Fin T.card} {b : Fin T.card × Fin 4}

/-- New colours of a glued pair of faces. -/
private theorem exists_update (hb : T.mate (t, 3) = some b) (Y : C) :
    ∃ X : Fin T.card × Fin 4 → C, X (t, 3) = Y ∧ X b = Y ∧
      (∀ c, c ≠ (t, 3) → c ≠ b → X c = d.obj c) ∧ ∀ a a', T.mate a = some a' → X a = X a' := by
  classical
  have hb' := T.mate_symm _ _ hb
  refine ⟨fun c => if c = (t, 3) ∨ c = b then Y else d.obj c, if_pos (Or.inl rfl),
    if_pos (Or.inr rfl), fun c h h' => if_neg (not_or.2 ⟨h, h'⟩), fun a a' h => ?_⟩
  have h' := T.mate_symm _ _ h
  have e : (a = (t, 3) ∨ a = b) ↔ (a' = (t, 3) ∨ a' = b) := by
    constructor <;> rintro (rfl | rfl)
    · exact Or.inr (Option.some.inj (h.symm.trans hb))
    · exact Or.inl (Option.some.inj (h.symm.trans hb'))
    · exact Or.inr (Option.some.inj (h'.symm.trans hb))
    · exact Or.inl (Option.some.inj (h'.symm.trans hb'))
  simp only [e, d.obj_mate _ _ h]

/-- A positive tetrahedron with units at its sides gives its coupon away. -/
theorem exists_isSlide_of_positive (hb : T.mate (t, 3) = some b) (hne : t ≠ b.1)
    (h₁ : d.obj (t, 1) = 𝟙_ C) (h₂ : d.obj (t, 2) = 𝟙_ C) (ht : T.positive t = true) :
    ∃ (d' : T.DualData C) (φ : ∀ x, d'.obj x ⟶ d.obj x), IsSlide d d' φ ∧
      IsStraight d' t (d.obj (t, 0)) ∧ (∀ c, c ≠ (t, 3) → c ≠ b → d'.obj c = d.obj c) ∧
        ∀ s, s ≠ t → s ≠ b.1 → Arrow.mk (d'.coupon s) = Arrow.mk (d.coupon s) := by
  have e₀ : T.port t false 0 = 2 := by simp [TetraSystem.port, ht]
  have e₁ : T.port t false 1 = 0 := by simp [TetraSystem.port, ht]
  have e₂ : T.port t true 0 = 1 := by simp [TetraSystem.port, ht]
  have e₃ : T.port t true 1 = 3 := by simp [TetraSystem.port, ht]
  obtain ⟨h, hh⟩ := exists_whiskerLeft_eq (by rw [e₀, h₂]) (by rw [e₂, h₁]) (d.coupon t)
  obtain ⟨X, hXt, hXb, hX, hmate⟩ := exists_update (d := d) hb (d.obj (t, T.port t false 1))
  have hφ : ∀ c, ∃ φ : X c ⟶ d.obj c, (c = (t, 3) ∨ c = b → Arrow.mk φ = Arrow.mk h) ∧
      (c ≠ (t, 3) → c ≠ b → Arrow.mk φ = Arrow.mk (𝟙 (d.obj c))) := fun c => by
    by_cases hc : c = (t, 3) ∨ c = b
    · have h' : X c = d.obj (t, T.port t false 1) := by rcases hc with rfl | rfl <;> assumption
      have h'' : d.obj (t, T.port t true 1) = d.obj c := by
        rw [e₃]
        rcases hc with rfl | rfl
        exacts [rfl, d.obj_mate _ _ hb]
      exact ⟨eqToHom h' ≫ h ≫ eqToHom h'', fun _ => by
        rw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom],
        fun n n' => absurd hc (not_or.2 ⟨n, n'⟩)⟩
    · exact ⟨eqToHom (hX c (not_or.1 hc).1 (not_or.1 hc).2), fun n => absurd n hc, fun _ _ => by
        rw [← Category.comp_id (eqToHom _), Arrow.arrow_mk_eqToHom_comp]⟩
  choose φ hφ hφ' using hφ
  have hcoupon : ∀ s, ∃ f : X (s, T.port s false 0) ⊗ X (s, T.port s false 1) ⟶
      X (s, T.port s true 0) ⊗ X (s, T.port s true 1),
      (φ (s, T.port s false 0) ⊗ₘ φ (s, T.port s false 1)) ≫ d.coupon s =
        f ≫ (φ (s, T.port s true 0) ⊗ₘ φ (s, T.port s true 1)) ∧
      (s = t → Arrow.mk f = straightCoupon (d.obj (t, 0))) ∧
        (s ≠ t → s ≠ b.1 → Arrow.mk f = Arrow.mk (d.coupon s)) := fun s => by
    by_cases hs : s = t
    · subst hs
      have hid : ∀ j, j ≠ 3 → Arrow.mk (φ (s, j)) = Arrow.mk (𝟙 (d.obj (s, j))) := fun j hj =>
        hφ' _ (fun e => hj (congrArg Prod.snd e)) fun e => hne (congrArg Prod.fst e)
      obtain ⟨f, hf, hf'⟩ := exists_straight (by rw [e₀, h₂]) (by rw [e₂, h₁])
        (hid (T.port s false 0) (by rw [e₀]; decide)) (hid (T.port s false 1) (by rw [e₁]; decide))
        (hid (T.port s true 0) (by rw [e₂]; decide)) (hφ (s, T.port s true 1) (by rw [e₃]; simp)) hh
      exact ⟨f, hf, fun _ => by rw [hf', e₁], fun n => absurd rfl n⟩
    · have hid : ∀ i, Arrow.mk (φ (s, T.port s true i)) =
          Arrow.mk (𝟙 (d.obj (s, T.port s true i))) := fun i =>
        hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => by
          have h₃ := T.outgoing_mate hb
          have h₄ := T.outgoing_port t true 1
          have h₅ := T.outgoing_port s true i
          rw [e] at h₅
          rw [e₃, h₃, h₅] at h₄
          exact Bool.noConfusion h₄
      obtain ⟨f, hf, hf'⟩ := exists_natural (a := φ (s, T.port s false 0))
        (b := φ (s, T.port s false 1)) (hid 0) (hid 1) (d.coupon s)
      exact ⟨f, hf, fun e => absurd e hs, fun _ n => hf'
        (hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => n (congrArg Prod.fst e))
        (hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => n (congrArg Prod.fst e))⟩
  choose g hg hg' hg'' using hcoupon
  refine ⟨⟨X, hmate, g⟩, φ, isSlide_of_face hb hne ((hφ _ (Or.inl rfl)).trans
    (hφ _ (Or.inr rfl)).symm) hφ' hg, ⟨funext fun j => ?_, hg' t rfl⟩, hX, hg''⟩
  fin_cases j
  · exact hX _ (by simp) fun e => hne (congrArg Prod.fst e)
  · exact (hX _ (by simp) fun e => hne (congrArg Prod.fst e)).trans h₁
  · exact (hX _ (by simp) fun e => hne (congrArg Prod.fst e)).trans h₂
  · exact hXt.trans (by rw [e₁]; rfl)

/-- A negative tetrahedron with units at its sides gives its coupon away. -/
theorem exists_isSlide_of_negative (hb : T.mate (t, 3) = some b) (hne : t ≠ b.1)
    (h₁ : d.obj (t, 1) = 𝟙_ C) (h₂ : d.obj (t, 2) = 𝟙_ C) (ht : T.positive t = false) :
    ∃ (d' : T.DualData C) (φ : ∀ x, d.obj x ⟶ d'.obj x), IsSlide d' d φ ∧
      IsStraight d' t (d.obj (t, 0)) ∧ (∀ c, c ≠ (t, 3) → c ≠ b → d'.obj c = d.obj c) ∧
        ∀ s, s ≠ t → s ≠ b.1 → Arrow.mk (d'.coupon s) = Arrow.mk (d.coupon s) := by
  have e₀ : T.port t false 0 = 1 := by simp [TetraSystem.port, ht]
  have e₁ : T.port t false 1 = 3 := by simp [TetraSystem.port, ht]
  have e₂ : T.port t true 0 = 2 := by simp [TetraSystem.port, ht]
  have e₃ : T.port t true 1 = 0 := by simp [TetraSystem.port, ht]
  obtain ⟨h, hh⟩ := exists_whiskerLeft_eq (by rw [e₀, h₁]) (by rw [e₂, h₂]) (d.coupon t)
  obtain ⟨X, hXt, hXb, hX, hmate⟩ := exists_update (d := d) hb (d.obj (t, T.port t true 1))
  have hφ : ∀ c, ∃ φ : d.obj c ⟶ X c, (c = (t, 3) ∨ c = b → Arrow.mk φ = Arrow.mk h) ∧
      (c ≠ (t, 3) → c ≠ b → Arrow.mk φ = Arrow.mk (𝟙 (X c))) := fun c => by
    by_cases hc : c = (t, 3) ∨ c = b
    · have h' : X c = d.obj (t, T.port t true 1) := by rcases hc with rfl | rfl <;> assumption
      have h'' : d.obj (t, T.port t false 1) = d.obj c := by
        rw [e₁]
        rcases hc with rfl | rfl
        exacts [rfl, d.obj_mate _ _ hb]
      exact ⟨eqToHom h''.symm ≫ h ≫ eqToHom h'.symm, fun _ => by
        rw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom],
        fun n n' => absurd hc (not_or.2 ⟨n, n'⟩)⟩
    · exact ⟨eqToHom (hX c (not_or.1 hc).1 (not_or.1 hc).2).symm, fun n => absurd n hc,
        fun _ _ => by rw [← Category.comp_id (eqToHom _), Arrow.arrow_mk_eqToHom_comp]⟩
  choose φ hφ hφ' using hφ
  have hcoupon : ∀ s, ∃ f : X (s, T.port s false 0) ⊗ X (s, T.port s false 1) ⟶
      X (s, T.port s true 0) ⊗ X (s, T.port s true 1),
      (φ (s, T.port s false 0) ⊗ₘ φ (s, T.port s false 1)) ≫ f =
        d.coupon s ≫ (φ (s, T.port s true 0) ⊗ₘ φ (s, T.port s true 1)) ∧
      (s = t → Arrow.mk f = straightCoupon (d.obj (t, 0))) ∧
        (s ≠ t → s ≠ b.1 → Arrow.mk f = Arrow.mk (d.coupon s)) := fun s => by
    by_cases hs : s = t
    · subst hs
      have hid : ∀ j, j ≠ 3 → Arrow.mk (φ (s, j)) = Arrow.mk (𝟙 (X (s, j))) := fun j hj =>
        hφ' _ (fun e => hj (congrArg Prod.snd e)) fun e => hne (congrArg Prod.fst e)
      obtain ⟨f, hf, hf'⟩ := exists_straight' (by rw [e₀, h₁]) (by rw [e₂, h₂])
        (hid (T.port s false 0) (by rw [e₀]; decide)) (hφ (s, T.port s false 1) (by rw [e₁]; simp))
        (hid (T.port s true 0) (by rw [e₂]; decide)) (hid (T.port s true 1) (by rw [e₃]; decide)) hh
      exact ⟨f, hf, fun _ => by rw [hf', e₃], fun n => absurd rfl n⟩
    · have hid : ∀ i, Arrow.mk (φ (s, T.port s false i)) = Arrow.mk (𝟙 (X (s, T.port s false i))) :=
        fun i => hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => by
          have h₃ := T.outgoing_mate hb
          have h₄ := T.outgoing_port t false 1
          have h₅ := T.outgoing_port s false i
          rw [e] at h₅
          rw [e₁, h₃, h₅] at h₄
          exact Bool.noConfusion h₄
      obtain ⟨f, hf, hf'⟩ := exists_natural' (e := φ (s, T.port s true 0))
        (g := φ (s, T.port s true 1)) (hid 0) (hid 1) (d.coupon s)
      exact ⟨f, hf, fun e => absurd e hs, fun _ n => hf'
        (hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => n (congrArg Prod.fst e))
        (hφ' _ (fun e => hs (congrArg Prod.fst e)) fun e => n (congrArg Prod.fst e))⟩
  choose g hg hg' hg'' using hcoupon
  refine ⟨⟨X, hmate, g⟩, φ, isSlide_of_face hb hne ((hφ _ (Or.inl rfl)).trans
    (hφ _ (Or.inr rfl)).symm) hφ' hg, ⟨funext fun j => ?_, hg' t rfl⟩, hX, hg''⟩
  fin_cases j
  · exact hX _ (by simp) fun e => hne (congrArg Prod.fst e)
  · exact (hX _ (by simp) fun e => hne (congrArg Prod.fst e)).trans h₁
  · exact (hX _ (by simp) fun e => hne (congrArg Prod.fst e)).trans h₂
  · exact hXt.trans (by rw [e₃]; rfl)

end Data

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

include hθ hr hθ' hr'

/-- **A tetrahedron with units at its sides becomes straight.** -/
theorem exists_isStraight {d : T.DualData D.CrossingObject} {t : Fin T.card}
    {b : Fin T.card × Fin 4} (hb : T.mate (t, 3) = some b) (hne : t ≠ b.1)
    (h₁ : d.obj (t, 1) = 𝟙_ _) (h₂ : d.obj (t, 2) = 𝟙_ _) {p}
    (hp : IsStrandPair (S := S) (S' := S') Z Z' n d p) :
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') Z Z' n d' p ∧
      IsStraight d' t (d.obj (t, 0)) ∧ (∀ c, c ≠ (t, 3) → c ≠ b → d'.obj c = d.obj c) ∧
        ∀ s, s ≠ t → s ≠ b.1 → Arrow.mk (d'.coupon s) = Arrow.mk (d.coupon s) := by
  cases ht : T.positive t
  · obtain ⟨d', φ, h, hd'⟩ := exists_isSlide_of_negative hb hne h₁ h₂ ht
    exact ⟨d', (h.isStrandPair_iff hθ hr hθ' hr').2 hp, hd'⟩
  · obtain ⟨d', φ, h, hd'⟩ := exists_isSlide_of_positive hb hne h₁ h₂ ht
    exact ⟨d', (h.isStrandPair_iff hθ hr hθ' hr').1 hp, hd'⟩

/-- **Columns of tetrahedra with units at their sides become straight**, from above to below. -/
theorem exists_forall_isStraight (A : Finset (Fin T.card)) (rank : Fin T.card → ℕ)
    (hA : ∀ t ∈ A, ∃ b, T.mate (t, 3) = some b ∧ t ≠ b.1 ∧ (b.1 ∈ A → b.2 = 0 ∧ rank t < rank b.1))
    {d : T.DualData D.CrossingObject} (hd : ∀ t ∈ A, d.obj (t, 1) = 𝟙_ _ ∧ d.obj (t, 2) = 𝟙_ _) {p}
    (hp : IsStrandPair (S := S) (S' := S') Z Z' n d p) :
    ∃ d' : T.DualData D.CrossingObject, IsStrandPair (S := S) (S' := S') Z Z' n d' p ∧
      ∀ t ∈ A, IsStraight d' t (d'.obj (t, 0)) := by
  suffices key : ∀ B ⊆ A, ∃ d' : T.DualData D.CrossingObject,
      IsStrandPair (S := S) (S' := S') Z Z' n d' p ∧ (∀ t ∈ B, IsStraight d' t (d'.obj (t, 0))) ∧
        ∀ t ∈ A, d'.obj (t, 1) = 𝟙_ _ ∧ d'.obj (t, 2) = 𝟙_ _ by
    obtain ⟨d', hp', h, -⟩ := key A subset_rfl
    exact ⟨d', hp', h⟩
  intro B
  induction B using Finset.induction_on_max_value rank with
  | empty => exact fun _ => ⟨d, hp, by simp, hd⟩
  | insert a B ha hmax ih =>
    intro hB
    obtain ⟨d', hp', hd', hw⟩ := ih ((Finset.subset_insert _ _).trans hB)
    have haA := hB (Finset.mem_insert_self _ _)
    obtain ⟨b, hb, hne, hbA⟩ := hA a haA
    obtain ⟨d'', hp'', hs, hobj, hcoupon⟩ :=
      exists_isStraight hθ hr hθ' hr' hb hne (hw a haA).1 (hw a haA).2 hp'
    have h₀ : d''.obj (a, 0) = d'.obj (a, 0) :=
      hobj _ (by simp) fun e => hne (congrArg Prod.fst e)
    have hbB : b.1 ∉ B := fun h =>
      absurd (hbA (hB (Finset.mem_insert_of_mem h))).2 (hmax _ h).not_gt
    refine ⟨d'', hp'', fun t ht => ?_, fun t ht => ?_⟩
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · rwa [h₀]
      · have hta : t ≠ a := fun e => ha (e ▸ ht)
        have htb : t ≠ b.1 := fun e => hbB (e ▸ ht)
        have e : ∀ j, d''.obj (t, j) = d'.obj (t, j) := fun j =>
          hobj _ (fun e => hta (congrArg Prod.fst e)) fun e => htb (congrArg Prod.fst e)
        refine ⟨?_, (hcoupon t hta htb).trans ?_⟩
        · simp only [e]
          exact (hd' t ht).1
        · rw [e]
          exact (hd' t ht).2
    · have hne' : ∀ j, j ≠ 0 → (t, j) ≠ b := fun j hj e => by
        subst e
        exact hj (hbA ht).1
      exact ⟨(hobj _ (by simp) (hne' 1 (by decide))).trans (hw t ht).1,
        (hobj _ (by simp) (hne' 2 (by decide))).trans (hw t ht).2⟩

end FurtherTheorems.GeneralisedOrbifolds

end
