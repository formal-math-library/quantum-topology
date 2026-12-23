/-
Changes of the colours and directions of legs.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence

/-!
# Changes of legs

Isomorphisms from the objects of the legs of one family of colours to those of another, compatible
with the caps of opposite legs and with the square roots of the twists, carry dual families of
germs to dual families and keep the values at the vertices.  So they keep the vertex-and-edge
factor of a triangulated polyhedron.  In particular the factor does not depend on the objects that
represent the colours, nor on the orientations of the regions when the colours of the regions that
are turned round are replaced by their duals.

## Main definitions

* `FurtherTheory.ShadowFrames.LegChange`: changes of legs.

## Main results

* `FurtherTheory.ShadowFrames.LegChange.vertexEdgeFactor_eq`: a change of legs keeps the factor.
* `FurtherTheory.ShadowFrames.exists_legChange`: isomorphisms give changes of legs.
* `FurtherTheory.ShadowFrames.vertexEdgeFactor_eq_of_iso`: other objects and other orientations.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A cap beside a third object is natural. -/
theorem tensorHom_comp_cap {X Y X' Y' W W' : C} (u : X ⟶ Y) (u' : X' ⟶ Y') (w : W ⟶ W')
    (c : Y ⊗ Y' ⟶ 𝟙_ C) :
    (u ⊗ₘ (u' ⊗ₘ w)) ≫ (α_ _ _ _).inv ≫ c ▷ W' ≫ (λ_ W').hom =
      (α_ _ _ _).inv ≫ ((u ⊗ₘ u') ≫ c) ▷ W ≫ (λ_ W).hom ≫ w := by
  rw [← leftUnitor_naturality, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_assoc, tensorHom_def (u ⊗ₘ u') w, Category.assoc]

/-- Bending the first factor of a vector is natural. -/
theorem comp_bend {X Y X' Y' W W' : C} (u : X ⟶ Y) (u' : X' ⟶ Y') (w : W ⟶ W')
    (c : Y ⊗ Y' ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X' ⊗ W) :
    u ≫ (ρ_ Y).inv ≫ Y ◁ (g ≫ (u' ⊗ₘ w)) ≫ (α_ _ _ _).inv ≫ c ▷ W' ≫ (λ_ W').hom =
      ((ρ_ X).inv ≫ X ◁ g ≫ (α_ _ _ _).inv ≫ ((u ⊗ₘ u') ≫ c) ▷ W ≫ (λ_ W).hom) ≫ w := by
  simp only [Category.assoc, ← tensorHom_comp_cap]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, tensorHom_def' u]
  simp

/-- What slides past one morphism slides past it beside a further object. -/
theorem tensorHom_comp_whiskerLeft {X X' S S' T T' : C} (x : X ⟶ X') {t : S ⟶ S'} {p' : S' ⟶ T'}
    {p : S ⟶ T} {s : T ⟶ T'} (h : t ≫ p' = p ≫ s) :
    (x ⊗ₘ t) ≫ X' ◁ p' = X ◁ p ≫ (x ⊗ₘ s) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, h]

/-- If the second ends of two exact caps are isomorphic, so are the first ends, with equal caps. -/
theorem exists_iso_of_isExactCap {A B A' B' : C} {c : A ⊗ B ⟶ 𝟙_ C} {c' : A' ⊗ B' ⟶ 𝟙_ C}
    (hc : IsExactCap c) (hc' : IsExactCap c') (e : B ≅ B') :
    ∃ j : A ≅ A', (j.hom ⊗ₘ e.hom) ≫ c' = c := by
  obtain ⟨p, hp⟩ := hc'.whiskerLeft_comp e
  obtain ⟨q, rfl⟩ := hc
  refine ⟨rightDualIso q p, ?_⟩
  have h := @rightAdjointMate_comp_evaluation C _ _ B B ⟨A'⟩ ⟨A⟩ (𝟙 B)
  rw [tensorHom_def, Category.assoc, ← hp]
  exact h.trans (by simp; rfl)

variable [BraidedCategory C]

/-- Turning a cap is natural. -/
theorem turnCap_comp (θ : 𝟭 C ≅ 𝟭 C) {X X' Y Y' : C} (u : X ⟶ Y) (u' : X' ⟶ Y')
    (c : Y ⊗ Y' ⟶ 𝟙_ C) : turnCap θ ((u ⊗ₘ u') ≫ c) = (u' ⊗ₘ u) ≫ turnCap θ c := by
  have h := θ.hom.naturality u'
  dsimp only [Functor.id_obj, Functor.id_map] at h
  simp only [turnCap, ← tensorHom_id]
  dsimp only [Functor.id_obj]
  rw [tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [RightRigidCategory C] {k : Type w} {ι ι' : Type*}

/-- A change of legs: each leg of the colours `V` goes to a leg of the colours `V'` with an
isomorphism of their objects, opposite legs to opposite legs with the same cap, and the roots of
the twists agree. -/
structure LegChange (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (V' : ι' → C) (r : ι → k) (r' : ι' → k) where
  /-- The leg that a leg goes to. -/
  leg : ι × Bool → ι' × Bool
  /-- Opposite legs go to opposite legs. -/
  leg_neg : ∀ x, leg (negLeg x) = negLeg (leg x)
  /-- The isomorphism of the objects. -/
  iso : ∀ x, legObj V x ≅ legObj V' (leg x)
  /-- The caps agree. -/
  cap : ∀ x, ((iso x).hom ⊗ₘ ((iso (negLeg x)).hom ≫
    eqToHom (congrArg (legObj V') (leg_neg x)))) ≫ legPairing θ V' (leg x) = legPairing θ V x
  /-- The roots of the twists agree. -/
  root : ∀ x, r' (leg x).1 = r x.1

namespace LegChange

variable {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {V' : ι' → C} {r : ι → k} {r' : ι' → k}
  (Φ : LegChange θ V V' r r') {x y z : ι × Bool} {x' y' z' : ι' × Bool}

/-- The isomorphism to a leg equal to the image. -/
def isoTo (hx : Φ.leg x = x') : legObj V x ≅ legObj V' x' :=
  Φ.iso x ≪≫ eqToIso (congrArg (legObj V') hx)

/-- The leg opposite to a leg goes to the leg opposite to its image. -/
theorem neg_eq (hx : Φ.leg x = x') : Φ.leg (negLeg x) = negLeg x' :=
  (Φ.leg_neg x).trans (congrArg negLeg hx)

/-- The caps agree on legs equal to the images. -/
theorem isoTo_comp_legPairing (hx : Φ.leg x = x') (hx' : Φ.leg (negLeg x) = negLeg x') :
    ((Φ.isoTo hx).hom ⊗ₘ (Φ.isoTo hx').hom) ≫ legPairing θ V' x' = legPairing θ V x := by
  subst hx
  simpa [isoTo] using Φ.cap x

/-- A vector carried by the isomorphisms of its legs. -/
def move (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z')
    (f : multiplicitySpace V x y z) : multiplicitySpace V' x' y' z' :=
  f ≫ ((Φ.isoTo hx).hom ⊗ₘ ((Φ.isoTo hy).hom ⊗ₘ (Φ.isoTo hz).hom))

/-- Every vector is carried from one. -/
theorem move_surjective (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z') :
    Function.Surjective (Φ.move hx hy hz) := fun g =>
  ⟨g ≫ ((Φ.isoTo hx).inv ⊗ₘ ((Φ.isoTo hy).inv ⊗ₘ (Φ.isoTo hz).inv)), by simp [move]⟩

/-- Bending a leg of a carried vector. -/
theorem isoTo_comp_bendLeg (hx : Φ.leg x = x') (hx' : Φ.leg (negLeg x) = negLeg x')
    (hy : Φ.leg y = y') (hz : Φ.leg z = z') (g : multiplicitySpace V (negLeg x) y z) :
    (Φ.isoTo hx).hom ≫ bendLeg θ V' (Φ.move hx' hy hz g) =
      bendLeg θ V g ≫ ((Φ.isoTo hy).hom ⊗ₘ (Φ.isoTo hz).hom) := by
  simp only [bendLeg, move, ← Φ.isoTo_comp_legPairing hx hx']
  exact comp_bend _ _ _ _ _

/-- The cap of two opposite legs beside further objects. -/
theorem isoTo_comp_capLeg (hx : Φ.leg x = x') (hx' : Φ.leg (negLeg x) = negLeg x') {S S' : C}
    (t : S ⟶ S') :
    ((Φ.isoTo hx).hom ⊗ₘ ((Φ.isoTo hx').hom ⊗ₘ t)) ≫ capLeg θ V' x' S' = capLeg θ V x S ≫ t := by
  simp only [capLeg, ← Φ.isoTo_comp_legPairing hx hx', Category.assoc]
  exact tensorHom_comp_cap _ _ _ _

variable [Field k] [Preadditive C] [Linear k C]

/-- Carried vectors have the same pairing. -/
theorem multiplicityPairing_move (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z')
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V' (Φ.move hx hy hz f)
        (Φ.move (Φ.neg_eq hz) (Φ.neg_eq hy) (Φ.neg_eq hx) g) =
      multiplicityPairing k θ V f g := by
  refine congrArg (endScalar k) ?_
  have h₁ := Φ.isoTo_comp_bendLeg hz (Φ.neg_eq hz) (Φ.neg_eq hy) (Φ.neg_eq hx) g
  have h₂ := Φ.isoTo_comp_capLeg hy (Φ.neg_eq hy) (Φ.isoTo (Φ.neg_eq hx)).hom
  conv_lhs => rw [move]
  rw [Category.assoc, reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo hx).hom
    (tensorHom_comp_whiskerLeft (Φ.isoTo hy).hom h₁),
    reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo hx).hom h₂,
    Φ.isoTo_comp_legPairing hx (Φ.neg_eq hx)]

/-- Carried vectors have the same 6j-symbol. -/
theorem normalisedSixJ_move {a b c d e l : ι × Bool} {a' b' c' d' e' l' : ι' × Bool}
    (ha : Φ.leg a = a') (hb : Φ.leg b = b') (hc : Φ.leg c = c') (hd : Φ.leg d = d')
    (he : Φ.leg e = e') (hl : Φ.leg l = l')
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) l (negLeg a))
    (f₃ : multiplicitySpace V (negLeg l) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V' (Φ.move ha hb hc f₀) (Φ.move (Φ.neg_eq hc) hd he f₁)
        (Φ.move (Φ.neg_eq he) hl (Φ.neg_eq ha) f₂)
        (Φ.move (Φ.neg_eq hl) (Φ.neg_eq hd) (Φ.neg_eq hb) f₃) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  refine congrArg (endScalar k) ?_
  have h₁ := Φ.isoTo_comp_bendLeg hc (Φ.neg_eq hc) hd he f₁
  have h₂ := Φ.isoTo_comp_bendLeg he (Φ.neg_eq he) hl (Φ.neg_eq ha) f₂
  have h₃ := Φ.isoTo_comp_bendLeg hl (Φ.neg_eq hl) (Φ.neg_eq hd) (Φ.neg_eq hb) f₃
  have h₃' : ((Φ.isoTo hl).hom ⊗ₘ (Φ.isoTo (Φ.neg_eq ha)).hom) ≫
      bendLeg θ V' (Φ.move (Φ.neg_eq hl) (Φ.neg_eq hd) (Φ.neg_eq hb) f₃) ▷ legObj V' (negLeg a') ≫
        (α_ _ _ _).hom = (bendLeg θ V f₃ ▷ legObj V (negLeg a) ≫ (α_ _ _ _).hom) ≫
          ((Φ.isoTo (Φ.neg_eq hd)).hom ⊗ₘ ((Φ.isoTo (Φ.neg_eq hb)).hom ⊗ₘ
            (Φ.isoTo (Φ.neg_eq ha)).hom)) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, h₃,
      Category.assoc, ← associator_naturality, Category.id_comp]
  have h₄ := Φ.isoTo_comp_capLeg hd (Φ.neg_eq hd)
    ((Φ.isoTo (Φ.neg_eq hb)).hom ⊗ₘ (Φ.isoTo (Φ.neg_eq ha)).hom)
  have h₅ := Φ.isoTo_comp_capLeg hb (Φ.neg_eq hb) (Φ.isoTo (Φ.neg_eq ha)).hom
  conv_lhs => rw [move]
  rw [Category.assoc, reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo ha).hom
      (tensorHom_comp_whiskerLeft (Φ.isoTo hb).hom h₁),
    reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo ha).hom (tensorHom_comp_whiskerLeft
      (Φ.isoTo hb).hom (tensorHom_comp_whiskerLeft (Φ.isoTo hd).hom h₂)),
    reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo ha).hom (tensorHom_comp_whiskerLeft
      (Φ.isoTo hb).hom (tensorHom_comp_whiskerLeft (Φ.isoTo hd).hom h₃')),
    reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo ha).hom
      (tensorHom_comp_whiskerLeft (Φ.isoTo hb).hom h₄),
    reassoc_of% tensorHom_comp_whiskerLeft (Φ.isoTo ha).hom h₅,
    Φ.isoTo_comp_legPairing ha (Φ.neg_eq ha)]

/-- The transposition of the first two legs. -/
theorem swapFirst_move (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z')
    (f : multiplicitySpace V x y z) :
    swapFirst k V' r' (Φ.move hx hy hz f) = Φ.move hy hx hz (swapFirst k V r f) := by
  subst hx hy hz
  simp only [swapFirst, move, Φ.root, Linear.smul_comp, Category.assoc]
  congr 2
  rw [associator_inv_naturality_assoc, ← associator_naturality, ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]

/-- The transposition of the last two legs. -/
theorem swapLast_move (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z')
    (f : multiplicitySpace V x y z) :
    swapLast k V' r' (Φ.move hx hy hz f) = Φ.move hx hz hy (swapLast k V r f) := by
  subst hx hy hz
  simp only [swapLast, move, Φ.root, Linear.smul_comp, Category.assoc]
  congr 2
  exact tensorHom_comp_whiskerLeft _ (BraidedCategory.braiding_naturality _ _)

omit [Field k] [Linear k C] in
/-- A carried vector moved to equal legs. -/
theorem recast_move {a b c : ι × Bool} {a' b' c' : ι' × Bool} (hx : Φ.leg x = x')
    (hy : Φ.leg y = y') (hz : Φ.leg z = z') (ha : Φ.leg a = a') (hb : Φ.leg b = b')
    (hc : Φ.leg c = c') (ex : x = a) (ey : y = b) (ez : z = c) (f : multiplicitySpace V x y z) :
    (recast V' (Φ.move hx hy hz f) : multiplicitySpace V' a' b' c') =
      Φ.move ha hb hc (recast V f) := by
  subst ex ey ez hx hy hz ha hb hc
  rw [recast_self, recast_self]

/-- A carried vector relisted. -/
theorem relist_move {E : Type*} [DecidableEq E] {l : E → ι × Bool} {l' : E → ι' × Bool}
    {p q : Fin 3 → E} (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i, q i ∈ Set.range p) (h : ∀ i, Φ.leg (l (p i)) = l' (p i))
    (h' : ∀ i, Φ.leg (l (q i)) = l' (q i))
    (f : multiplicitySpace V (l (p 0)) (l (p 1)) (l (p 2))) :
    relist k V' r' l' p q (Φ.move (h 0) (h 1) (h 2) f) =
      Φ.move (h' 0) (h' 1) (h' 2) (relist k V r l p q f) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hq hpq <;>
    simp [relist, funext_iff, Fin.forall_fin_succ, hp.eq_iff, recast_self, swapFirst_move,
      swapLast_move]

/-- Vectors are carried linearly. -/
theorem isLinearMap_move (hx : Φ.leg x = x') (hy : Φ.leg y = y') (hz : Φ.leg z = z') :
    IsLinearMap k (Φ.move hx hy hz) := by
  constructor <;> intros <;> simp [move, Preadditive.add_comp, Linear.smul_comp]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ε ε' : T.RegionOrientation} {F : T.GermFrame} {col : Finset E → ι} {col' : Finset E → ι'}
  (hleg : ∀ w x y, T.IsOrderedFace ![w, x, y] →
    Φ.leg (germLeg ε col w x y) = germLeg ε' col' w x y)

omit [Field k] [Preadditive C] [Linear k C] in
include hleg in
/-- The legs of a germ of a frame. -/
theorem leg_side {w x : E} (hs : T.IsSingularEdge w x) (i : Fin 3) :
    Φ.leg (germLeg ε col w x (F.side w x i)) = germLeg ε' col' w x (F.side w x i) :=
  hleg _ _ _ (isOrderedFace_side F hs i)

/-- A vector at the first end of an edge. -/
def edgeFirst (e : FirstEnds F) : firstSpace V ε F col e →ₗ[k] firstSpace V' ε' F col' e :=
  (Φ.isLinearMap_move (Φ.leg_side hleg e.2.1 0) (Φ.leg_side hleg e.2.1 1)
    (Φ.leg_side hleg e.2.1 2)).mk'

/-- A vector at the second end of an edge. -/
def edgeSecond (e : FirstEnds F) : secondSpace V ε F col e →ₗ[k] secondSpace V' ε' F col' e :=
  (Φ.isLinearMap_move (Φ.neg_eq (Φ.leg_side hleg e.2.1 2)) (Φ.neg_eq (Φ.leg_side hleg e.2.1 1))
    (Φ.neg_eq (Φ.leg_side hleg e.2.1 0))).mk'

/-- Carried dual families at an edge are dual families. -/
theorem isDualPair_edge [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (e : FirstEnds F) {κ : Type*} [Fintype κ] {b : κ → firstSpace V ε F col e}
    {b' : κ → secondSpace V ε F col e} (hb : IsDualPair (edgeForm k θ V ε F col e) b b') :
    IsDualPair (edgeForm k θ V' ε' F col' e) (fun i => Φ.edgeFirst hleg e (b i))
      fun i => Φ.edgeSecond hleg e (b' i) := by
  refine isDualPair_of_surjective hb _ _ (Φ.move_surjective _ _ _) (Φ.move_surjective _ _ _)
    fun f g => ?_
  simp only [edgeForm, ← multiplicityPairing_eq_pairForm]
  exact Φ.multiplicityPairing_move (Φ.leg_side hleg e.2.1 0) (Φ.leg_side hleg e.2.1 1)
    (Φ.leg_side hleg e.2.1 2) f g

/-- The vectors at the germs. -/
theorem germVectorOf_edge (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e)
    {w x : E} (hs : T.IsSingularEdge w x) :
    germVectorOf k V' r' ε' F col' (fun e => Φ.edgeFirst hleg e (u e))
        (fun e => Φ.edgeSecond hleg e (u' e)) w x =
      Φ.move (Φ.leg_side hleg hs 0) (Φ.leg_side hleg hs 1) (Φ.leg_side hleg hs 2)
        (germVectorOf k V r ε F col u u' w x) := by
  classical
  by_cases hF : F.isFirst w x
  · simp only [germVectorOf]
    rw [dif_pos ⟨hs, hF⟩, dif_pos ⟨hs, hF⟩]
    rfl
  · have hF' : F.isFirst x w := by
      by_contra hc
      exact hF ((F.isFirst_spec _ _ hs).2 hc)
    have hs' := isSingularEdge_symm hs
    simp only [germVectorOf]
    rw [dif_neg (fun hh => hF hh.2), dif_pos ⟨hs', hF'⟩, dif_neg (fun hh => hF hh.2),
      dif_pos ⟨hs', hF'⟩]
    have hmem : ∀ i, F.side x w i ∈ Set.range (F.side w x) := side_mem_swap F F hs'
    have hp : ∀ i, Φ.leg (germLeg ε col w x (F.side x w i)) = germLeg ε' col' w x (F.side x w i) :=
      fun i => by
        obtain ⟨j, hj⟩ := hmem i
        rw [← hj]
        exact Φ.leg_side hleg hs j
    have hsw : ∀ i, negLeg (germLeg ε col x w (F.side x w i)) = germLeg ε col w x (F.side x w i) :=
      fun i => (germLeg_swap ε col (isOrderedFace_side F hs' i)).symm
    refine Eq.trans (congrArg (relist k V' r' _ _ _) (Φ.recast_move _ _ _ (hp 2) (hp 1) (hp 0)
      (hsw 2) (hsw 1) (hsw 0) _)) (Φ.relist_move
        (injective_revListing (F.side_spec x w hs').1) (F.side_spec w x hs).1 (fun i => ?_)
        (fun i => ?_) (Φ.leg_side hleg hs) _)
    · rw [range_revListing]
      exact side_mem_swap F F hs i
    · fin_cases i <;> exact hp _

/-- The values at the vertices. -/
theorem nodeValue_edge (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)
    {vec : ∀ w x, germSpace V ε F col w x} {vec' : ∀ w x, germSpace V' ε' F col' w x}
    (hvec : ∀ w x (hs : T.IsSingularEdge w x), vec' w x =
      Φ.move (Φ.leg_side hleg hs 0) (Φ.leg_side hleg hs 1) (Φ.leg_side hleg hs 2) (vec w x))
    (n : Nodes T) : nodeValue k θ V' ε' F col' vec' n = nodeValue k θ V ε F col vec n := by
  rcases n with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hs : ∀ i, T.IsSingularEdge w (F.pairNumbering w i) := fun i =>
      (F.pair_spec w hw).1.subset ⟨i, rfl⟩
    have hn := germLeg_pairNumbering ε F hcol hw
    simp only [nodeValue, pairValueOf, hvec _ _ (hs _)]
    refine Eq.trans (congrArg (multiplicityPairing k θ V' _) (Φ.recast_move _ _ _
      (Φ.neg_eq (Φ.leg_side hleg (hs 0) 2)) (Φ.neg_eq (Φ.leg_side hleg (hs 0) 1))
      (Φ.neg_eq (Φ.leg_side hleg (hs 0) 0)) (hn 2) (hn 1) (hn 0) _)) ?_
    exact Φ.multiplicityPairing_move _ _ _ _ _
  · have hs : ∀ i, T.IsSingularEdge w (F.quadNumbering w i) := fun i =>
      (F.quad_spec w hw).1.subset ⟨i, rfl⟩
    have hn := fun {p q : Fin 4} {i j : Fin 3} (hp : planarTarget p i = q)
      (hq : planarTarget q j = p) => germLeg_quadNumbering ε F hcol hw hp hq
    have hl := fun p i => Φ.leg_side (F := F) hleg (hs p) i
    simp only [nodeValue, quadValueOf, hvec _ _ (hs _)]
    have h₁ := Φ.recast_move (hl 1 0) (hl 1 1) (hl 1 2) (Φ.neg_eq (hl 0 2)) (hl 1 1) (hl 1 2)
      (hn (p := 0) (q := 1) (i := 2) (j := 0) rfl rfl) rfl rfl
      (vec w (F.quadNumbering w 1))
    have h₂ := Φ.recast_move (hl 2 0) (hl 2 1) (hl 2 2) (Φ.neg_eq (hl 1 2)) (hl 2 1)
      (Φ.neg_eq (hl 0 0)) (hn (p := 1) (q := 2) (i := 2) (j := 0) rfl rfl) rfl
      (hn (p := 0) (q := 2) (i := 0) (j := 2) rfl rfl) (vec w (F.quadNumbering w 2))
    have h₃ := Φ.recast_move (hl 3 0) (hl 3 1) (hl 3 2) (Φ.neg_eq (hl 2 1)) (Φ.neg_eq (hl 1 1))
      (Φ.neg_eq (hl 0 1)) (hn (p := 2) (q := 3) (i := 1) (j := 0) rfl rfl)
      (hn (p := 1) (q := 3) (i := 1) (j := 1) rfl rfl)
      (hn (p := 0) (q := 3) (i := 1) (j := 2) rfl rfl) (vec w (F.quadNumbering w 3))
    rw [h₁, h₂, h₃]
    exact Φ.normalisedSixJ_move _ _ _ _ _ _ _ _ _ _

include hleg in
/-- **A change of legs keeps the vertex-and-edge factor.** -/
theorem vertexEdgeFactor_eq [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) :
    vertexEdgeFactor k θ V' r' ε' F col' = vertexEdgeFactor k θ V r ε F col := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (FirstEnds F)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds F =>
    exists_dual_multiplicityPairing V k θ (Module.Free.chooseBasis k (firstSpace V ε F col e))
  let b := fun e : FirstEnds F => Module.Free.chooseBasis k (firstSpace V ε F col e)
  rw [vertexEdgeFactor_eq_sum hval (fun e => b e) b' hb,
    vertexEdgeFactor_eq_sum hval (fun e i => Φ.edgeFirst hleg e (b e i))
      (fun e i => Φ.edgeSecond hleg e (b' e i)) (fun e => Φ.isDualPair_edge hleg e (hb e))]
  refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun n _ => ?_
  exact Φ.nodeValue_edge hleg hcol (fun w x hs => Φ.germVectorOf_edge hleg
    (fun e => b e (p e)) (fun e => b' e (p e)) hs) n

end LegChange

/-- An isomorphism of the object of one leg gives one of the opposite leg, with equal caps. -/
theorem exists_legIso {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V : ι → C) (V' : ι' → C) (i : ι) (j : ι')
    (s : Bool) (e : legObj V (i, s) ≅ V' j) :
    ∃ iso : ∀ b, legObj V (i, b) ≅ legObj V' (j, b == s), ∀ b,
      ((iso b).hom ⊗ₘ ((iso !b).hom ≫ eqToHom (congrArg (fun t => legObj V' (j, t))
        (by cases b <;> cases s <;> rfl)))) ≫ legPairing θ V' (j, b == s) =
          legPairing θ V (i, b) := by
  obtain _ | _ := s
  · obtain ⟨m, hm⟩ := exists_iso_of_isExactCap (isExactCap_legPairing V θ (i, true))
      (isExactCap_legPairing V' θ (j, false)) e
    have h := congrArg (turnCap θ) hm
    rw [turnCap_comp, turnCap_legPairing_true _ hθ] at h
    refine ⟨Bool.rec e m, Bool.rec ?_ ?_⟩ <;> simp only [eqToHom_refl, Category.comp_id]
    exacts [h, hm]
  · obtain ⟨m, hm⟩ := exists_iso_of_isExactCap (isExactCap_legPairing V θ (i, false))
      (isExactCap_legPairing V' θ (j, false)) e
    have h := congrArg (turnCap θ) hm
    rw [turnCap_comp] at h
    refine ⟨Bool.rec m e, Bool.rec ?_ ?_⟩ <;> simp only [eqToHom_refl, Category.comp_id]
    exacts [hm, h]

/-- **Isomorphisms give a change of legs**: for each colour `i` one of the object of its leg in
the direction `s i` to that of the forward leg of the colour `f i`. -/
theorem exists_legChange {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V : ι → C} {V' : ι' → C} {r : ι → k}
    {r' : ι' → k} (f : ι → ι') (s : ι → Bool) (e : ∀ i, Nonempty (legObj V (i, s i) ≅ V' (f i)))
    (hr : ∀ i, r' (f i) = r i) :
    ∃ Φ : LegChange θ V V' r r', ∀ x, Φ.leg x = (f x.1, x.2 == s x.1) := by
  choose iso h using fun i => exists_legIso hθ V V' i (f i) (s i) (e i).some
  exact ⟨{
    leg := fun x => (f x.1, x.2 == s x.1)
    leg_neg := fun x => by
      obtain ⟨i, b⟩ := x
      cases b <;> cases s i <;> simp [negLeg]
    iso := fun x => iso x.1 x.2
    cap := fun x => h x.1 x.2
    root := fun x => hr x.1 }, fun x => rfl⟩

section Orientations

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  (ε ε' : T.RegionOrientation)

open Classical in
/-- Whether two orientations of the regions agree on a triangle. -/
def agree (t : Finset E) : Bool :=
  decide (∃ v, T.IsOrderedFace v ∧ Finset.univ.image v = t ∧ ε'.toFun v = ε.toFun v)

/-- Orientations that agree on one listing of a triangle agree on every other. -/
theorem agree_eq {w x y : E} (h : T.IsOrderedFace ![w, x, y]) :
    agree ε ε' {w, x, y} = decide (ε'.toFun ![w, x, y] = ε.toFun ![w, x, y]) := by
  have hi : Finset.univ.image ![w, x, y] = ({w, x, y} : Finset E) := by
    ext u
    simp [Fin.exists_fin_succ, eq_comm]
  rw [agree, decide_eq_decide]
  refine ⟨fun ⟨v, hv, hvt, e⟩ => ?_, fun e => ⟨_, h, hi, e⟩⟩
  have hmem : ∀ i, ∃ j, v j = ![w, x, y] i := fun i => by
    have : ![w, x, y] i ∈ Finset.univ.image v := by
      rw [hvt, ← hi]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simpa using this
  choose π hπ using hmem
  have hinj : Function.Injective π := fun i j e => h.1 (by rw [← hπ, ← hπ, e])
  have e' : ![w, x, y] = v ∘ Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj) :=
    funext fun i => (hπ i).symm
  rw [e', ε.toFun_comp_perm, ε'.toFun_comp_perm, e]

/-- Whether two orientations agree is the same for the triangles of a corner. -/
theorem agree_eq_of_sameCorner {u : E} {s t : Finset E} (h : T.SameCorner u s t) :
    agree ε ε' s = agree ε ε' t := by
  induction h with
  | refl => rfl
  | @tail s t _ hst ih =>
    refine ih.trans ?_
    obtain ⟨hs, ht, hsc, htc, z, hz, huz, hns⟩ := hst
    have hm : ∀ a ∈ ({u, z} : Finset E), a ∈ s ∧ a ∈ t := fun a ha =>
      Finset.mem_inter.1 (hz ▸ ha)
    obtain ⟨p, hpu, hpz, rfl⟩ := exists_third hsc (hm u (by simp)).1 (hm z (by simp)).1 huz
    obtain ⟨q, hqu, hqz, rfl⟩ := exists_third htc (hm u (by simp)).2 (hm z (by simp)).2 huz
    obtain rfl | hpq := eq_or_ne p q
    · rfl
    have hrot : ∀ a : E, ({u, z, a} : Finset E) = {a, u, z} := fun a => by
      ext b
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hrot] at hs ht ⊢
    rw [hrot q]
    have hp := isOrderedFace_triple.2 ⟨hpu, hpz, huz, hs⟩
    have hq := isOrderedFace_triple.2 ⟨hqu, hqz, huz, ht⟩
    rw [agree_eq ε ε' hp, agree_eq ε ε' hq, decide_eq_decide, ε.opposite p q u z hpq hns hp hq,
      ε'.opposite p q u z hpq hns hp hq, neg_inj]

variable {ε ε'} {F : T.GermFrame} {col : Finset E → ι} {col' : Finset E → ι'} {θ : 𝟭 C ≅ 𝟭 C}
  {V : ι → C} {V' : ι' → C} {r : ι → k} {r' : ι' → k} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- **Other representatives and other orientations.**  The vertex-and-edge factor is the same for
any two families of colours and any two orientations of the regions, if the colours of each
triangle are isomorphic where the orientations agree and dual where they do not. -/
theorem vertexEdgeFactor_eq_of_iso (hθ : IsTwist θ) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t)
    (hcol' : ∀ u s t, T.SameCorner u s t → col' s = col' t)
    (h : ∀ w x y, T.IsOrderedFace ![w, x, y] → r' (col' {w, x, y}) = r (col {w, x, y}) ∧
      Nonempty (legObj V (col {w, x, y}, decide (ε'.toFun ![w, x, y] = ε.toFun ![w, x, y])) ≅
        V' (col' {w, x, y}))) :
    vertexEdgeFactor k θ V' r' ε' F col' = vertexEdgeFactor k θ V r ε F col := by
  classical
  let P := {p : ι × ι' × Bool // r' p.2.1 = r p.1 ∧ Nonempty (legObj V (p.1, p.2.2) ≅ V' p.2.1)}
  let c : Finset E → ι × ι' × Bool := fun t => (col t, col' t, agree ε ε' t)
  by_cases hne : Nonempty P
  · obtain ⟨p₀⟩ := hne
    let c' : Finset E → P := fun t => if ht : _ then ⟨c t, ht⟩ else p₀
    have hc' : ∀ u s t, T.SameCorner u s t → c' s = c' t := fun u s t hst => by
      have : c s = c t := by
        simp only [c, hcol u s t hst, hcol' u s t hst, agree_eq_of_sameCorner ε ε' hst]
      simp only [c', this]
    have hc : ∀ {w x y}, T.IsOrderedFace ![w, x, y] → (c' {w, x, y}).1 = c {w, x, y} :=
      fun {w x y} hf => by
        have := h w x y hf
        rw [← agree_eq ε ε' hf] at this
        simp only [c', c, dif_pos this]
    obtain ⟨Φ, hΦ⟩ := exists_legChange hθ (V := fun p : P => V p.1.1) (V' := V)
      (r := fun p => r p.1.1) (r' := r) (fun p => p.1.1) (fun _ => true) (fun p => ⟨Iso.refl _⟩)
      fun p => rfl
    obtain ⟨Φ', hΦ'⟩ := exists_legChange hθ (V := fun p : P => V p.1.1) (V' := V')
      (r := fun p => r p.1.1) (r' := r') (fun p => p.1.2.1) (fun p => p.1.2.2)
      (fun p => by obtain ⟨⟨i, j, _ | _⟩, hp⟩ := p <;> exact hp.2) fun p => p.2.1
    rw [Φ.vertexEdgeFactor_eq (ε := ε) (col := c') (fun w x y hf => ?_) hT hval hc',
      Φ'.vertexEdgeFactor_eq (ε := ε) (col := c') (fun w x y hf => ?_) hT hval hc']
    · rw [hΦ']
      simp only [germLeg, hc hf, c, agree_eq ε ε' hf]
      rcases ε.toFun_eq_one_or _ hf with e | e <;> rcases ε'.toFun_eq_one_or _ hf with e' | e' <;>
        simp [e, e']
    · rw [hΦ]
      simp [germLeg, hc hf, c]
  · have hn : ∀ w x, ¬T.IsSingularEdge w x := fun w x hs => hne (by
      obtain ⟨t, ht, htc, hw, hx⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hs.2)
      obtain ⟨y, hyw, hyx, rfl⟩ := exists_third htc hw hx hs.1
      have hf := isOrderedFace_triple.2 ⟨hs.1, hyw.symm, hyx.symm, ht⟩
      exact ⟨⟨(_, _, _), h w x y hf⟩⟩)
    have hb : ∀ w, (T.branches w).ncard = 0 := fun w => by
      rw [show T.branches w = ∅ from Set.eq_empty_of_forall_notMem (hn w), Set.ncard_empty]
    have : IsEmpty (FirstEnds F) := ⟨fun e => hn _ _ e.2.1⟩
    have he : ∀ n ≠ 0, IsEmpty {w : E // (T.branches w).ncard = n} := fun n h0 =>
      ⟨fun w => h0 (w.2.symm.trans (hb w))⟩
    have := he 2 (by norm_num)
    have := he 4 (by norm_num)
    simp only [vertexEdgeFactor, finprod_of_isEmpty, finsum_unique]

end Orientations

end FurtherTheory.ShadowFrames

end
