/-
Morphisms slide along the glued faces of a coloured system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Collar.Retracts
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.OnePair
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PillowStrands

/-!
# Sliding morphisms along glued faces

Let a glued face of a system of tetrahedra have the colour `X`, and let the coupon on one side of
it end with a morphism `φ : Y ⟶ X`.  The morphism slides along the face: the system with the colour
`Y` at the face, whose coupon on the other side begins with `φ`, has the same map.  Both colours are
retracts of `Y ⊞ X`, in such a way that `φ` is the inclusion of the one followed by the projection
to the other, so both systems have the map of a third one.  In `C_A` this holds for both maps of a
pair.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.Hull`: a common object of both ends of a morphism.
* `FurtherTheorems.GeneralisedOrbifolds.IsSlide`: coloured systems that differ by sliding morphisms.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isSlide_of_face`: the slide along one face.
* `FurtherTheorems.GeneralisedOrbifolds.IsSlide.isGraphMap_iff`: they have one map.
* `FurtherTheorems.GeneralisedOrbifolds.IsSlide.isStrandPair_iff`: in `C_A` they have one pair.
-/

open CategoryTheory Limits MonoidalCategory DGGPR
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-! ### Hulls of morphisms -/

/-- An object that has both ends of a morphism as retracts, such that the morphism is the inclusion
of its source followed by the projection to its target. -/
structure Hull {C : Type u} [Category.{v} C] (f : Arrow C) where
  /-- The object. -/
  obj : C
  /-- The source as a retract. -/
  left : Retract f.left obj
  /-- The target as a retract. -/
  right : Retract f.right obj
  fac : left.i ≫ right.r = f.hom

/-- **Every morphism has a hull**, which is trivial for an isomorphism. -/
theorem exists_hull {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    (f : Arrow C) : ∃ H : Hull f, (IsIso f.hom → IsIso H.left.i ∧ IsIso H.right.i ∧
      H.left.r ≫ f.hom = H.right.r ∧ f.hom ≫ H.right.i = H.left.i) ∧
        ∀ X, f = Arrow.mk (𝟙 X) → (⟨f.left, H.obj, H.left⟩ : RetractPair C) =
            RetractPair.const.obj f.left ∧
          (⟨f.right, H.obj, H.right⟩ : RetractPair C) = RetractPair.const.obj f.right := by
  by_cases hf : IsIso f.hom
  · refine ⟨⟨f.right, ⟨f.hom, inv f.hom, by simp⟩, .refl _, by simp⟩, fun _ => ⟨hf, ?_, ?_, ?_⟩, ?_⟩
    · exact inferInstanceAs (IsIso (𝟙 f.right))
    · exact IsIso.inv_hom_id f.hom
    · exact Category.comp_id f.hom
    · rintro X rfl
      exact ⟨RetractPair.ext_retract rfl (by simp), rfl⟩
  · refine ⟨⟨f.left ⊞ f.right, ⟨biprod.lift (𝟙 _) f.hom, biprod.fst, by simp⟩,
      ⟨biprod.inr, biprod.snd, by simp⟩, by simp⟩, fun h => absurd h hf, ?_⟩
    rintro X rfl
    exact absurd (inferInstanceAs (IsIso (𝟙 X))) hf

/-! ### Slides -/

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : Type} [TopologicalSpace W]
  {B : Set W} {T : TetraSystem W B}

/-- **Sliding morphisms along glued faces**: morphisms `φ` at the faces, equal at glued faces and
identities at free ones, that pass the coupons.  Every tetrahedron has isomorphisms at both incoming
or at both outgoing faces. -/
structure IsSlide (d d' : T.DualData C) (φ : ∀ a, d'.obj a ⟶ d.obj a) : Prop where
  mate : ∀ a b, T.mate a = some b → Arrow.mk (φ a) = Arrow.mk (φ b)
  free : ∀ a, T.mate a = none → Arrow.mk (φ a) = Arrow.mk (𝟙 (d.obj a))
  isIso : ∀ t, ∃ top, ∀ i, IsIso (φ (t, T.port t top i))
  natural : ∀ t, (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ d.coupon t =
    d'.coupon t ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1))

variable {d d' : T.DualData C} {φ : ∀ a, d'.obj a ⟶ d.obj a}

/-- The slide along one face between two different tetrahedra. -/
theorem isSlide_of_face {a b : Fin T.card × Fin 4} (hab : T.mate a = some b) (hne : a.1 ≠ b.1)
    (hφ : Arrow.mk (φ a) = Arrow.mk (φ b))
    (hid : ∀ x, x ≠ a → x ≠ b → Arrow.mk (φ x) = Arrow.mk (𝟙 (d.obj x)))
    (hnat : ∀ t, (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ d.coupon t =
      d'.coupon t ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1))) : IsSlide d d' φ := by
  have hba := T.mate_symm _ _ hab
  have hiso (x) (hx : x ≠ a) (hx' : x ≠ b) : IsIso (φ x) := by
    have e : ∀ g : Arrow C, g = Arrow.mk (𝟙 (d.obj x)) → IsIso g.hom := by
      rintro _ rfl
      exact inferInstanceAs (IsIso (𝟙 (d.obj x)))
    exact e _ (hid x hx hx')
  have hport (x : Fin T.card × Fin 4) (i) : (x.1, T.port x.1 (!T.outgoing x) i) ≠ x := fun h => by
    have := T.outgoing_port x.1 (!T.outgoing x) i
    rw [h] at this
    simp at this
  refine ⟨fun x y hxy => ?_, fun x hx => hid x ?_ ?_, fun t => ?_, hnat⟩
  · by_cases hx : x = a
    · subst hx
      obtain rfl : b = y := Option.some_injective _ (hab.symm.trans hxy)
      exact hφ
    · by_cases hx' : x = b
      · subst hx'
        obtain rfl : a = y := Option.some_injective _ (hba.symm.trans hxy)
        exact hφ.symm
      · have hyx := T.mate_symm _ _ hxy
        have hy : y ≠ a := by
          rintro rfl
          exact hx' (Option.some_injective _ (hyx.symm.trans hab))
        have hy' : y ≠ b := by
          rintro rfl
          exact hx (Option.some_injective _ (hyx.symm.trans hba))
        rw [hid x hx hx', hid y hy hy', d.obj_mate x y hxy]
  · rintro rfl
    simp [hx] at hab
  · rintro rfl
    simp [hx] at hba
  · by_cases ht : t = a.1
    · subst ht
      exact ⟨!T.outgoing a, fun i => hiso _ (hport a i) fun h => hne (Prod.ext_iff.1 h).1⟩
    · by_cases ht' : t = b.1
      · subst ht'
        exact ⟨!T.outgoing b, fun i => hiso _ (fun h => ht (Prod.ext_iff.1 h).1) (hport b i)⟩
      · exact ⟨true, fun i => hiso _ (fun h => ht (Prod.ext_iff.1 h).1)
          fun h => ht' (Prod.ext_iff.1 h).1⟩

/-- The coupons of both systems are one morphism, followed or preceded by the sliding ones. -/
theorem IsSlide.exists_factor (h : IsSlide d d' φ) (t : Fin T.card) :
    ∃ f, d.coupon t = f ≫ (φ (t, T.port t true 0) ⊗ₘ φ (t, T.port t true 1)) ∧
      d'.coupon t = (φ (t, T.port t false 0) ⊗ₘ φ (t, T.port t false 1)) ≫ f := by
  obtain ⟨top, ht⟩ := h.isIso t
  have h₀ := ht 0
  have h₁ := ht 1
  have hn := h.natural t
  cases top
  · exact ⟨inv (φ _ ⊗ₘ φ _) ≫ d'.coupon t, by simp [← hn], by simp⟩
  · exact ⟨d.coupon t ≫ inv (φ _ ⊗ₘ φ _), by simp, by simp [reassoc_of% hn]⟩

/-- A glued face without an isomorphism leaves a tetrahedron with isomorphisms at its incoming
faces, and enters one with isomorphisms at its outgoing faces. -/
theorem IsSlide.exists_isIso (h : IsSlide d d' φ) {a b : Fin T.card × Fin 4}
    (hab : T.mate a = some b) (ha : ¬ IsIso (φ a)) (top : Bool) :
    (∀ i, IsIso (φ (a.1, T.port a.1 top i))) ∨ ∀ i, IsIso (φ (b.1, T.port b.1 top i)) := by
  have key : ∀ c, ¬ IsIso (φ c) → ∀ i, IsIso (φ (c.1, T.port c.1 (!T.outgoing c) i)) := by
    intro c hc
    obtain ⟨e, he⟩ := h.isIso c.1
    by_cases hce : e = T.outgoing c
    · obtain ⟨i, hi⟩ := T.exists_port c
      have := he i
      rw [hce, hi] at this
      exact absurd this hc
    · rwa [Bool.eq_not.2 hce] at he
  have hb : ¬ IsIso (φ b) := fun hb => ha (by
    have e : ∀ g : Arrow C, g = Arrow.mk (φ b) → IsIso g.hom := by
      rintro _ rfl
      exact hb
    exact e _ (h.mate a b hab))
  have ho := T.outgoing_mate hab
  by_cases hta : T.outgoing a = !top
  · have := key a ha
    rw [hta, Bool.not_not] at this
    exact Or.inl this
  · have htb : T.outgoing b = !top := by
      revert ho hta
      cases T.outgoing a <;> cases T.outgoing b <;> cases top <;> decide
    have := key b hb
    rw [htb, Bool.not_not] at this
    exact Or.inr this

end Slide

section Maps

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d d' : T.DualData C}
  {φ : ∀ a, d'.obj a ⟶ d.obj a}

open RetractPair

/-- **Sliding morphisms along glued faces keeps the map.** -/
theorem IsSlide.isGraphMap_iff (h : IsSlide d d' φ) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) {n : ℤ}
    {m : Z.obj S ⟶ Z.obj S'} : d.IsGraphMap Z.map n m ↔ d'.IsGraphMap Z.map n m := by
  have hfus := hθ.1.1
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k C
  have := hasBinaryBiproducts_of_finite_biproducts C
  choose f hd hd' using h.exists_factor
  obtain ⟨A, Y, X, hYX, hiso, hmate, hfree⟩ : ∃ (A : Fin T.card × Fin 4 → C)
      (Y : ∀ a, Retract (d'.obj a) (A a)) (X : ∀ a, Retract (d.obj a) (A a)),
      (∀ a, (Y a).i ≫ (X a).r = φ a) ∧
      (∀ a, IsIso (φ a) → IsIso (Y a).i ∧ IsIso (X a).i ∧ (Y a).r ≫ φ a = (X a).r ∧
        φ a ≫ (X a).i = (Y a).i) ∧
      (∀ a b, T.mate a = some b → (⟨_, _, Y a⟩ : RetractPair C) = ⟨_, _, Y b⟩ ∧
        (⟨_, _, X a⟩ : RetractPair C) = ⟨_, _, X b⟩) ∧
      ∀ a, T.mate a = none → (⟨_, _, Y a⟩ : RetractPair C) = const.obj (d'.obj a) ∧
        (⟨_, _, X a⟩ : RetractPair C) = const.obj (d.obj a) := by
    choose H hH hH' using exists_hull (C := C)
    refine ⟨fun a => (H (Arrow.mk (φ a))).obj, fun a => (H (Arrow.mk (φ a))).left,
      fun a => (H (Arrow.mk (φ a))).right, fun a => (H _).fac, fun a ha => hH _ ha,
      fun a b hab => ⟨?_, ?_⟩, fun a ha => hH' _ _ (h.free a ha)⟩
    · exact congrArg (fun g : Arrow C => (⟨g.left, (H g).obj, (H g).left⟩ : RetractPair C))
        (h.mate a b hab)
    · exact congrArg (fun g : Arrow C => (⟨g.right, (H g).obj, (H g).right⟩ : RetractPair C))
        (h.mate a b hab)
  let F (t : Fin T.card) := ((X (t, T.port t false 0)).r ⊗ₘ (X (t, T.port t false 1)).r) ≫ f t ≫
    ((Y (t, T.port t true 0)).i ⊗ₘ (Y (t, T.port t true 1)).i)
  let L : T.DualData (RetractPair C) :=
    { obj a := ⟨_, _, Y a⟩
      obj_mate a b hab := (hmate a b hab).1
      coupon t := (d'.coupon t, F t) }
  let R : T.DualData (RetractPair C) :=
    { obj a := ⟨_, _, X a⟩
      obj_mate a b hab := (hmate a b hab).2
      coupon t := (d.coupon t, F t) }
  have hL : (smallData L).IsGraphMap Z.map n m ↔ (bigData L).IsGraphMap Z.map n m := by
    have hext (t) (ht : ∀ i, IsIso (φ (t, T.port t false i))) : IsExtended (L.coupon t) := by
      change F t = ((Y _).r ⊗ₘ (Y _).r) ≫ d'.coupon t ≫ ((Y _).i ⊗ₘ (Y _).i)
      simp [F, hd', (hiso _ (ht _)).2.2.1]
    refine isGraphMap_smallData_iff hθ hr Z (fun t => ?_) (fun a ha => (hfree a ha).1)
      fun a b hab hi => (h.exists_isIso hab (fun hφ => hi (hiso _ hφ).1) false).imp
        (hext _) (hext _)
    change d'.coupon t = ((Y _).i ⊗ₘ (Y _).i) ≫ F t ≫ ((Y _).r ⊗ₘ (Y _).r)
    simp [F, hd', hYX]
  have hR : (smallData R).IsGraphMap Z.map n m ↔ (bigData R).IsGraphMap Z.map n m := by
    have hext (t) (ht : ∀ i, IsIso (φ (t, T.port t true i))) : IsExtended (R.coupon t) := by
      change F t = ((X _).r ⊗ₘ (X _).r) ≫ d.coupon t ≫ ((X _).i ⊗ₘ (X _).i)
      simp [F, hd, (hiso _ (ht _)).2.2.2]
    refine isGraphMap_smallData_iff hθ hr Z (fun t => ?_) (fun a ha => (hfree a ha).2)
      fun a b hab hi => (h.exists_isIso hab (fun hφ => hi (hiso _ hφ).2.1) true).imp
        (hext _) (hext _)
    change d.coupon t = ((X _).i ⊗ₘ (X _).i) ≫ F t ≫ ((X _).r ⊗ₘ (X _).r)
    simp [F, hd, hYX]
  exact hR.trans hL.symm

end Maps

/-! ### Slides in `C_A` -/

section Strands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y U U' X' Y' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

variable (p : Bool) (m : Fin 4 → Fin 4 → ℤ)

/-- Morphisms of `C_A` on the legs below a point move into its coupon. -/
theorem tensorHom_strandPoint (t : U ⟶ X) (t' : U' ⟶ Y) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    ((strandLine D).map t ⊗ₘ (strandLine D).map t') ≫ strandPoint f p m =
      strandPoint ((t ⊗ₘ t') ≫ f) p m := by
  change (t.1 ▷ D.T ⊗ₘ t'.1 ▷ D.T) ≫ _ = _
  simp only [strandPoint, strandLegs, bareLabel]
  rw [← tensorHom_strandLabel, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    whiskerRight_strandWeight, whiskerRight_strandWeight,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

/-- Morphisms of `C_A` on the legs above a point move into its coupon. -/
theorem strandPoint_tensorHom (t : X' ⟶ U) (t' : Y' ⟶ U') (f : X ⊗ Y ⟶ X' ⊗ Y') :
    strandPoint f p m ≫ ((strandLine D).map t ⊗ₘ (strandLine D).map t') =
      strandPoint (f ≫ (t ⊗ₘ t')) p m := by
  change _ ≫ (t.1 ▷ D.T ⊗ₘ t'.1 ▷ D.T) = _
  simp only [strandPoint, strandLegs, bareLabel]
  rw [← strandLabel_tensorHom]
  simp only [Category.assoc]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    whiskerRight_strandWeight, whiskerRight_strandWeight]

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
  {d d' : T.DualData D.CrossingObject} {φ : ∀ a, d'.obj a ⟶ d.obj a}

/-- **Morphisms of `C_A` slide beside lines.** -/
theorem IsSlide.strandData (h : IsSlide d d' φ) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) :
    IsSlide (GeneralisedOrbifolds.strandData d w) (GeneralisedOrbifolds.strandData d' w)
      fun a => (strandLine D).map (φ a) where
  mate a b hab := congrArg (strandLine D).mapArrow.obj (h.mate a b hab)
  free a ha := (congrArg (strandLine D).mapArrow.obj (h.free a ha)).trans
    (congrArg Arrow.mk ((strandLine D).map_id _))
  isIso t := by
    obtain ⟨top, ht⟩ := h.isIso t
    exact ⟨top, fun i => have := ht i; Functor.map_isIso (strandLine D) (φ (t, T.port t top i))⟩
  natural t := (tensorHom_strandPoint _ _ _ _ _).trans
    ((congrArg (fun g => strandPoint g (T.positive t) fun x y => (w t x y : ℤ)) (h.natural t)).trans
      (strandPoint_tensorHom _ _ _ _ _).symm)

end Strands

section Pairs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
  {d d' : T.DualData D.CrossingObject} {φ : ∀ a, d'.obj a ⟶ d.obj a}

/-- **Sliding morphisms of `C_A` along glued faces keeps the pair.** -/
theorem IsSlide.isStrandPair_iff (h : IsSlide d d' φ) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D))
    {p : (Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')} :
    IsStrandPair Z Z' n d p ↔ IsStrandPair Z Z' n d' p := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hobj (a) (ha : T.mate a = none) : d'.obj a = d.obj a :=
    congrArg Comma.left (h.free a ha)
  refine exists_congr fun w => and_congr_right fun _ => and_congr ⟨fun hd => ?_, fun hd => ?_⟩
    (and_congr (h.isGraphMap_iff hθ' hr' Z') (exists_congr fun g => and_congr_left fun _ =>
      (h.strandData w).isGraphMap_iff (S := strandSurface D S) (S' := strandSurface D S') hθ hr Z))
  · refine ⟨hd.free_smooth, fun a ha => ?_, hd.marksMatch.bottom, hd.marksMatch.top⟩
    exact hobj a ha ▸ hd.marksMatch.free a ha
  · refine ⟨hd.free_smooth, fun a ha => ?_, hd.marksMatch.bottom, hd.marksMatch.top⟩
    exact hobj a ha ▸ hd.marksMatch.free a ha

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
