/-
Pseudofunctors that commute with a weak action carry equivariant objects.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Lift
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# Endomorphisms of a weak action

A pseudofunctor `L` with transformations `T g ⋙ L ⟶ L ⋙ T g` and cells against the
transformations of products, natural and compatible with the associativity cells, carries
equivariant objects to equivariant objects.

* `HigherFusion.Reduction.MergeData.Endo`: the endomorphisms of a weak action.
* `HigherFusion.Reduction.MergeData.Endo.obj`: the image of an equivariant object.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The two ways of pasting three squares along ends differ by associators of the legs. -/
theorem sqVPaste_assoc_legs {a a' b b' c c' d d' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c}
    {v' : b' ⟶ c'} {t : c ⟶ d} {t' : c' ⟶ d'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {o : d ⟶ d'} (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (υ : t ≫ o ≅ z ≫ t') :
    LegsComm (sqVPaste σ (sqVPaste τ υ)) (sqVPaste (sqVPaste σ τ) υ) (α_ u v t).inv
      (α_ u' v' t').inv := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Commuting 2-cells between legs extend by an unchanged square. -/
theorem LegsComm.sqVPaste_left {a a' b b' c c' : B} {r : a ⟶ b} {l : a' ⟶ b'} {p p₂ : b ⟶ c}
    {q q₂ : b' ⟶ c'} {k : a ⟶ a'} {k' : b ⟶ b'} {o : c ⟶ c'} (σ : r ≫ k' ≅ k ≫ l)
    {τ : p ≫ o ≅ k' ≫ q} {τ₂ : p₂ ≫ o ≅ k' ≫ q₂} {s : p ⟶ p₂} {t : q ⟶ q₂}
    (h : LegsComm τ τ₂ s t) :
    LegsComm (Bicategory.sqVPaste σ τ) (Bicategory.sqVPaste σ τ₂) (r ◁ s) (l ◁ t) := by
  simpa using (LegsComm.refl σ).sqVPaste h

/-- Commuting 2-cells between legs, fixed on the second one, extend by an unchanged square. -/
theorem LegsComm.sqVPaste_left_id {a a' b b' c c' : B} {r : a ⟶ b} {l : a' ⟶ b'} {p p₂ : b ⟶ c}
    {q : b' ⟶ c'} {k : a ⟶ a'} {k' : b ⟶ b'} {o : c ⟶ c'} (σ : r ≫ k' ≅ k ≫ l)
    {τ : p ≫ o ≅ k' ≫ q} {τ₂ : p₂ ≫ o ≅ k' ≫ q} {s : p ⟶ p₂} (h : LegsComm τ τ₂ s (𝟙 q)) :
    LegsComm (Bicategory.sqVPaste σ τ) (Bicategory.sqVPaste σ τ₂) (r ◁ s) (𝟙 (l ≫ q)) := by
  simpa using LegsComm.sqVPaste_left σ h

/-- Commuting 2-cells between legs compose, the first fixed on the second leg. -/
theorem LegsComm.comp_left {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ u₃ : a ⟶ a'}
    {v v₃ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v} {k : u₃ ≫ x' ≅ x ≫ v₃}
    {s : u ⟶ u₂} {s' : u₂ ⟶ u₃} {t : v ⟶ v₃} (h : LegsComm n m s (𝟙 v))
    (h' : LegsComm m k s' t) : LegsComm n k (s ≫ s') t := by
  simpa using h.comp h'

/-- A square against its pasting with a unit square. -/
theorem LegsComm.sqVPaste_unit {a a' b b' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} (σ : u ≫ y ≅ x ≫ u') {e : b ⟶ b} {e' : b' ⟶ b'} {υ : e ≫ y ≅ y ≫ e'}
    {i : 𝟙 b ⟶ e} {j : 𝟙 b' ⟶ e'} (h : LegsComm (λ_ y ≪≫ (ρ_ y).symm) υ i j) :
    LegsComm σ (Bicategory.sqVPaste σ υ) ((ρ_ u).inv ≫ u ◁ i) ((ρ_ u').inv ≫ u' ◁ j) := by
  have hu : LegsComm σ (Bicategory.sqVPaste σ (λ_ y ≪≫ (ρ_ y).symm)) (ρ_ u).inv
      (ρ_ u').inv := by
    simp only [LegsComm, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  exact hu.comp (LegsComm.sqVPaste_left σ h)

/-- Lifted 2-cells out of identity legs determine the 2-cells below. -/
theorem eq_of_squareComm_id {a b b' : B} {x y : a ⟶ b} {x' y' : a ⟶ b'} {v : b ⟶ b'}
    {n : 𝟙 a ≫ x' ≅ x ≫ v} {m : 𝟙 a ≫ y' ≅ y ≫ v} {σ : x ⟶ y} {σ' τ' : x' ⟶ y'}
    (h₁ : SquareComm n m σ σ') (h₂ : SquareComm n m σ τ') : σ' = τ' := by
  unfold SquareComm at h₁ h₂
  exact (whiskerLeft_iff _ _).1 ((cancel_mono m.hom).1 (h₁.trans h₂.symm))

/-- Two ways of introducing the images of identities under two pseudofunctors. -/
theorem whiskerLeft_nest_unit {a : B} {b c : B} (S T : B ⥤ᵖ B) (c₁ : a ⟶ T.obj b)
    (c₂ : b ⟶ S.obj c) :
    c₁ ◁ T.map₂ ((ρ_ c₂).inv ≫ c₂ ◁ (S.mapId c).inv) ≫
        c₁ ◁ (T.mapComp c₂ (S.map (𝟙 c))).hom ≫
        (α_ c₁ (T.map c₂) (T.map (S.map (𝟙 c)))).inv =
      (ρ_ (c₁ ≫ T.map c₂)).inv ≫ (c₁ ≫ T.map c₂) ◁ ((S.comp T).mapId c).inv := by
  change _ = _ ≫ (c₁ ≫ T.map c₂) ◁ ((T.mapId (S.obj c)).inv ≫ T.map₂ (S.mapId c).inv)
  have h : T.map₂ (ρ_ c₂).inv =
      (ρ_ _).inv ≫ T.map c₂ ◁ (T.mapId _).inv ≫ (T.mapComp c₂ (𝟙 _)).inv := by
    rw [← cancel_epi (T.map₂ (ρ_ c₂).hom), ← T.map₂_comp, Iso.hom_inv_id, T.map₂_id,
      T.map₂_right_unitor]
    simp
  simp [T.map₂_comp, T.map₂_whisker_left, h]

/-- A square with its first leg replaced along an isomorphism. -/
theorem LegsComm.trans_left {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v : b ⟶ b'} (s : u ≅ u₂) (n : u₂ ≫ x' ≅ x ≫ v) :
    LegsComm (whiskerRightIso s x' ≪≫ n) n s.hom (𝟙 v) := by
  simp [LegsComm]

/-- A cell out of an identity leg against the unitor. -/
theorem squareComm_leftUnitor {a b b' : B} {x y : a ⟶ b} {x' : a ⟶ b'} {v : b ⟶ b'}
    (n : 𝟙 a ≫ x' ≅ x ≫ v) (σ : x ≅ y) :
    SquareComm n (λ_ (y ≫ v)) σ.hom ((λ_ x').symm ≪≫ n ≪≫ whiskerRightIso σ v).hom := by
  simp [SquareComm]

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] {L : M ⥤ᵖ M} {T : M ⥤ᵖ M}
  (χ : T.comp L ⟶ L.comp T)

/-- A leg against one followed by the image of an identity. -/
def unitLeg (X : M) : χ.app X ≅ χ.app X ≫ T.map (𝟙 (L.obj X)) :=
  (ρ_ (χ.app X)).symm ≪≫ whiskerLeftIso (χ.app X) (T.mapId (L.obj X)).symm

/-- The image of a lift out of an identity leg. -/
def liftMapUnit {X Y : M} {x : X ⟶ Y} {q : M} {v : L.obj Y ⟶ q} {x' : L.obj X ⟶ q}
    (n : 𝟙 (L.obj X) ≫ x' ≅ L.map x ≫ v) :
    χ.app X ≫ T.map x' ≅ L.map (T.map x) ≫ (χ.app Y ≫ T.map v) :=
  whiskerRightIso (unitLeg χ X) (T.map x') ≪≫ liftMap L χ n

/-- The image of a lift out of an identity leg against the image. -/
theorem liftMapUnit_legs {X Y : M} {x : X ⟶ Y} {q : M} {v : L.obj Y ⟶ q} {x' : L.obj X ⟶ q}
    (n : 𝟙 (L.obj X) ≫ x' ≅ L.map x ≫ v) :
    LegsComm (liftMapUnit χ n) (liftMap L χ n) (unitLeg χ X).hom (𝟙 _) :=
  LegsComm.trans_left (unitLeg χ X) (liftMap L χ n)

section Conj

variable {X Y Z Y₂ : M} {P Q R Q₂ : M} {x : X ⟶ Y} {y : Y ⟶ Z} {x₂ : X ⟶ Y₂} {y₂ : Y₂ ⟶ Z}
  {u : L.obj X ⟶ P} {v : L.obj Y ⟶ Q} {v₂ : L.obj Y₂ ⟶ Q₂} {t : L.obj Z ⟶ R} {x' : P ⟶ Q}
  {y' : Q ⟶ R} {x₂' : P ⟶ Q₂} {y₂' : Q₂ ⟶ R} {n : u ≫ x' ≅ L.map x ≫ v}
  {m : v ≫ y' ≅ L.map y ≫ t} {n₂ : u ≫ x₂' ≅ L.map x₂ ≫ v₂} {m₂ : v₂ ≫ y₂' ≅ L.map y₂ ≫ t}
  {σ : x ≫ y ⟶ x₂ ≫ y₂} {σ' : x' ≫ y' ⟶ x₂' ≫ y₂'}

/-- A lifted 2-cell between pastings, on the pasted squares. -/
theorem pasteNat_of_lift
    (h : SquareComm (liftPaste L n m) (liftPaste L n₂ m₂) (L.map₂ σ) σ') :
    SquareComm (pasteNat n m) (pasteNat n₂ m₂)
      ((L.mapComp x y).inv ≫ L.map₂ σ ≫ (L.mapComp x₂ y₂).hom) σ' := by
  simpa using (pasteNat_liftPaste L n m).comp (h.comp (liftPaste_pasteNat L n₂ m₂))

/-- A 2-cell between pasted squares, as a lifted one. -/
theorem lift_of_pasteNat
    (h : SquareComm (pasteNat n m) (pasteNat n₂ m₂)
      ((L.mapComp x y).inv ≫ L.map₂ σ ≫ (L.mapComp x₂ y₂).hom) σ') :
    SquareComm (liftPaste L n m) (liftPaste L n₂ m₂) (L.map₂ σ) σ' := by
  simpa using (liftPaste_pasteNat L n m).comp (h.comp (pasteNat_liftPaste L n₂ m₂))

end Conj

namespace MergeData

variable {K : Type} [Mul K] (D : MergeData K M)

/-- A pseudofunctor commuting with the pseudofunctors of a weak action, compatibly with the
products and the associativity cells. -/
structure Endo where
  /-- The pseudofunctor. -/
  L : M ⥤ᵖ M
  /-- The commutations. -/
  χ (g : K) : (D.T g).comp L ⟶ L.comp (D.T g)
  /-- The components of the commutations are equivalences. -/
  χ_isEquivalence (g : K) (X : M) : Bicategory.IsEquivalence ((χ g).app X)
  /-- The cells against the transformations of products. -/
  θ {g h u : K} (p : g * h = u) (X : M) :
    ((χ h).app ((D.T g).obj X) ≫ (D.T h).map ((χ g).app X)) ≫ D.mApp p (L.obj X) ≅
      L.map (D.mApp p X) ≫ (χ u).app X
  /-- These cells are natural. -/
  θ_natural {g h u : K} (p : g * h = u) {X Y : M} (x : X ⟶ Y) :
    SquareComm (liftPaste L (liftMap L (χ h) ((χ g).naturality x).symm) (θ p Y))
      (liftPaste L (θ p X) ((χ u).naturality x).symm)
      (L.map₂ ((D.m p).naturality x).hom) ((D.m p).naturality (L.map x)).hom
  /-- They are compatible with the associativity cells. -/
  θ_assoc {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
    (X : M) :
    SquareComm (liftPaste L (liftMap L (χ l) (θ p X)) (θ r X))
      (liftPaste L
        (whiskerRightIso (whiskerLeftIso ((χ l).app ((D.T h).obj ((D.T g).obj X)))
            ((D.T l).mapComp _ _) ≪≫ (α_ _ _ _).symm) _ ≪≫
          sqVPaste (θ q ((D.T g).obj X)) ((D.m q).naturality ((χ g).app X)))
        (θ s X))
      (L.map₂ (D.α p q r s X).hom) (D.α p q r s (L.obj X)).hom

namespace Endo

variable {D} (E : D.Endo)

/-- The leg of a merged pair against that of its two steps. -/
def nestIso (h l : K) {X : M} {Q : M} (u : E.L.obj X ⟶ Q) :
    (E.χ l).app ((D.T h).obj X) ≫ (D.T l).map ((E.χ h).app X ≫ (D.T h).map u) ≅
      ((E.χ l).app ((D.T h).obj X) ≫ (D.T l).map ((E.χ h).app X)) ≫
        (D.T l).map ((D.T h).map u) :=
  whiskerLeftIso _ ((D.T l).mapComp _ _) ≪≫ (α_ _ _ _).symm

/-- An image of an image of a lift, as one pasting along ends. -/
theorem nested_legs (h l : K) {X Y P Q : M} {x : X ⟶ Y} {x' : P ⟶ Q} {u : E.L.obj X ⟶ P}
    {v : E.L.obj Y ⟶ Q} (n : u ≫ x' ≅ E.L.map x ≫ v) :
    LegsComm (liftMap E.L (E.χ l) (liftMap E.L (E.χ h) n))
      (sqVPaste (liftMap E.L (E.χ l) ((E.χ h).naturality x).symm)
        (((D.T h).comp (D.T l)).mapSquare n))
      (E.nestIso h l u).hom (E.nestIso h l v).hom := by
  rw [Pseudofunctor.mapSquare_comp]
  have h₁ := LegsComm.inv (((D.T l).mapComp _ _).symm) (((D.T l).mapComp _ _).symm)
    ((D.T l).mapSquare_sqVPaste ((E.χ h).naturality x).symm ((D.T h).mapSquare n))
  exact (LegsComm.sqVPaste_left ((E.χ l).naturality ((D.T h).map x)).symm h₁).comp
    (sqVPaste_assoc_legs _ _ _)

/-- The naturality of the transformation of a product at a lift. -/
theorem naturality_lift {g h u : K} (p : g * h = u) {X Y P Q : M} {x : X ⟶ Y} {x' : P ⟶ Q}
    {s : E.L.obj X ⟶ P} {t : E.L.obj Y ⟶ Q} (n : s ≫ x' ≅ E.L.map x ≫ t) :
    SquareComm
      (liftPaste E.L
        (sqVPaste (liftMap E.L (E.χ h) ((E.χ g).naturality x).symm)
          (((D.T g).comp (D.T h)).mapSquare n))
        (sqVPaste (E.θ p Y) ((D.m p).naturality t)))
      (liftPaste E.L (sqVPaste (E.θ p X) ((D.m p).naturality s)) (liftMap E.L (E.χ u) n))
      (E.L.map₂ ((D.m p).naturality x).hom) ((D.m p).naturality x').hom := by
  have h₁ := pasteNat_of_lift (E.θ_natural p x)
  have h₂ := h₁.sqVPaste ((D.m p).naturality_squareComm n)
  erw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at h₂
  exact lift_of_pasteNat h₂

/-- The lift out of the identity leg of a given 1-morphism. -/
abbrev ptLift (a : Pointed D.T) (g : K) :
    𝟙 (E.L.obj a.obj) ≫ (E.L.map (a.pt g) ≫ (E.χ g).app a.obj) ≅
      E.L.map (a.pt g) ≫ (E.χ g).app a.obj :=
  λ_ _

/-- The image of a pointed object. -/
abbrev pointedObj (a : Pointed D.T) : Pointed D.T where
  obj := E.L.obj a.obj
  pt g := E.L.map (a.pt g) ≫ (E.χ g).app a.obj

/-- The lift of a merged pair. -/
def pathLift (a : Pointed D.T) {g h u : K} (p : g * h = u) :
    𝟙 (E.L.obj a.obj) ≫ D.prodPath (E.pointedObj a) p ≅
      E.L.map (D.prodPath a p) ≫ (E.χ u).app a.obj :=
  liftPaste E.L (liftPaste E.L (E.ptLift a h) (liftMapUnit (E.χ h) (E.ptLift a g)))
    (E.θ p a.obj)

/-- The merging cell of the image. -/
def imageμ (a : D.Equivariant) {g h u : K} (p : g * h = u) :
    D.prodPath (E.pointedObj a.toPointed) p ≅ (E.pointedObj a.toPointed).pt u :=
  (λ_ _).symm ≪≫ E.pathLift a.toPointed p ≪≫
    whiskerRightIso (E.L.map₂Iso (a.μ p)) ((E.χ u).app a.obj)

/-- The merging cells of an object are lifted to those of the image. -/
theorem imageμ_lift (a : D.Equivariant) {g h u : K} (p : g * h = u) :
    SquareComm (E.pathLift a.toPointed p) (E.ptLift a.toPointed u) (E.L.map₂ (a.μ p).hom)
      (E.imageμ a p).hom := by
  exact squareComm_leftUnitor (E.pathLift a.toPointed p) (E.L.map₂Iso (a.μ p))

/-- The image of an equivariant object is coherent. -/
theorem image_coherence (a : D.Equivariant) {g h l u v n : K} (p : g * h = u) (q : h * l = v)
    (r : u * l = n) (s : g * v = n) :
    wayFirst (D.T l) (E.imageμ a p) (E.imageμ a r) =
      waySecond (D.α p q r s (E.L.obj a.obj))
        ((D.m q).naturality (E.L.map (a.pt g) ≫ (E.χ g).app a.obj)) (E.imageμ a q)
        (E.imageμ a s) := by
  have h₁ := wayFirst_lift E.L E.L (E.χ l) (unitLeg (E.χ l) a.obj) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (liftMapUnit_legs (E.χ l) (E.ptLift a.toPointed h))
    (LegsComm.refl (liftMap E.L (E.χ l) (liftMapUnit (E.χ h) (E.ptLift a.toPointed g))))
    (LegsComm.refl (liftMap E.L (E.χ l) (E.θ p a.obj)))
    (liftMapUnit_legs (E.χ l) (E.ptLift a.toPointed u)) (E.imageμ_lift a p) (E.imageμ_lift a r)
  have hb : LegsComm (liftMap E.L (E.χ l) (liftMapUnit (E.χ h) (E.ptLift a.toPointed g)))
      (sqVPaste (liftMap E.L (E.χ l) ((E.χ h).naturality (a.pt g)).symm)
        (((D.T h).comp (D.T l)).mapSquare (E.ptLift a.toPointed g)))
      ((whiskerLeftIso _ ((D.T l).map₂Iso (unitLeg (E.χ h) a.obj))).hom ≫
        (E.nestIso h l (𝟙 _)).hom)
      (E.nestIso h l ((E.χ g).app a.obj)).hom := by
    have hm := (D.T l).mapSquare_legsComm (liftMapUnit_legs (E.χ h) (E.ptLift a.toPointed g))
    rw [(D.T l).map₂_id] at hm
    have hp := LegsComm.sqVPaste_left_id ((E.χ l).naturality ((D.T h).map (a.pt g))).symm hm
    exact hp.comp_left (E.nested_legs h l (E.ptLift a.toPointed g))
  have hq : LegsComm (E.θ q a.obj)
      (sqVPaste (E.θ q a.obj) ((D.m q).naturality (𝟙 (E.L.obj a.obj))))
      ((whiskerLeftIso _ ((D.T l).map₂Iso (unitLeg (E.χ h) a.obj))).hom ≫
        (E.nestIso h l (𝟙 _)).hom)
      (unitLeg (E.χ v) a.obj).hom := by
    have hu := LegsComm.sqVPaste_unit (E.θ q a.obj)
      (LegsComm.inv (((D.T h).comp (D.T l)).mapId (E.L.obj a.obj))
        ((D.T v).mapId (E.L.obj a.obj))
        ((D.m q).legsComm_mapId (E.L.obj a.obj)))
    have he : (whiskerLeftIso _ ((D.T l).map₂Iso (unitLeg (E.χ h) a.obj))).hom ≫
          (E.nestIso h l (𝟙 (E.L.obj a.obj))).hom =
        (ρ_ ((E.χ l).app ((D.T h).obj a.obj) ≫ (D.T l).map ((E.χ h).app a.obj))).inv ≫
          _ ◁ (((D.T h).comp (D.T l)).mapId (E.L.obj a.obj)).inv :=
      whiskerLeft_nest_unit (D.T h) (D.T l) _ _
    exact (congrArg (fun z => LegsComm _ _ z _) he).mpr hu
  have hq₁ : LegsComm
      (whiskerRightIso (E.nestIso h l ((E.χ g).app a.obj)) (D.mApp q _) ≪≫
        sqVPaste (E.θ q ((D.T g).obj a.obj)) ((D.m q).naturality ((E.χ g).app a.obj)))
      (sqVPaste (E.θ q ((D.T g).obj a.obj)) ((D.m q).naturality ((E.χ g).app a.obj)))
      (E.nestIso h l ((E.χ g).app a.obj)).hom (𝟙 _) :=
    LegsComm.trans_left _ _
  have hN := SquareComm.of_split_legs (r := 𝟙 _) (Category.comp_id _)
    (liftPaste_legs E.L hb hq₁)
    (liftPaste_legs E.L hq (liftMapUnit_legs (E.χ v) (E.ptLift a.toPointed g)))
    (E.naturality_lift q (E.ptLift a.toPointed g))
  have h₂ := waySecond_lift E.L (E.θ_assoc p q r s a.obj) hN (E.imageμ_lift a q)
    (E.imageμ_lift a s)
  rw [a.coherence p q r s] at h₁
  exact Iso.ext (eq_of_squareComm_id h₁ h₂)

/-- The image of an equivariant object. -/
def obj (a : D.Equivariant) : D.Equivariant where
  toPointed := E.pointedObj a.toPointed
  pt_isEquivalence g :=
    ((a.pt_isEquivalence g).map' E.L).comp (E.χ_isEquivalence g a.obj)
  μ p := E.imageμ a p
  coherence p q r s := E.image_coherence a p q r s

end Endo

end MergeData

end HigherFusion.Reduction
