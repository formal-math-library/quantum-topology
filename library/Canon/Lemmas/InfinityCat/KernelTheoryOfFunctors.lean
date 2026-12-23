import Canon.Lemmas.CategoryTheory.FourierMukai.Basic
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.KanPairExtension
import Canon.Lemmas.InfinityCat.Monadicity.Precomposition
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

/-!
# The calculus of kernels on functors into a family of quasicategories

Let `D X` be quasicategories indexed by a category `S`, with pullbacks, pushforwards, tensor
products and units satisfying the axioms of a kernel theory up to natural equivalence.  Then for
every simplicial set `K` the homotopy categories of the functors out of `K` into the `D X` form a
kernel theory, with pullback and pushforward by composition and the pointwise tensor product.
Its isomorphisms are natural equivalences of functors.

## Main definitions

* `InfinityCat.KernelFunctors`: the data, with axioms up to natural equivalence.
* `InfinityCat.KernelFunctors.theory`: the kernel theory on functors out of `K`.

## Main results

* `InfinityCat.nonempty_mapHoObj_iso_iff`: isomorphisms are natural equivalences.
* `InfinityCat.Adjunction.areNaturallyEquivalent_right_comp`: the pushforwards compose as soon as
  the pullbacks left adjoint to them do.
-/

universe u v₁ u₁

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open SimplexCategory.Truncated SimplicialObject.Truncated
open SSet.Truncated.HomotopyCategory (BinaryProduct.inverse BinaryProduct.equivalence)

noncomputable section

namespace InfinityCat

/-- The homotopy category of a simplicial set. -/
abbrev HoOf (A : SSet.{u}) : Type u := ((truncation 2).obj A).HomotopyCategory

/-- The functor of homotopy categories of a map. -/
abbrev hoOfMap {A B : SSet.{u}} (f : A ⟶ B) : HoOf A ⥤ HoOf B :=
  Truncated.mapHomotopyCategory ((truncation 2).map f)

/-- The homotopy category functor respects composition. -/
theorem hoOfMap_comp {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    hoOfMap (f ≫ g) = hoOfMap f ⋙ hoOfMap g := by
  show (hoFunctor.map (f ≫ g)).toFunctor = _
  rw [Functor.map_comp]
  rfl

/-- The homotopy category functor respects identities. -/
theorem hoOfMap_id (A : SSet.{u}) : hoOfMap (𝟙 A) = 𝟭 (HoOf A) := by
  show (hoFunctor.map (𝟙 A)).toFunctor = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- An edge with the simplex of a degenerate edge has the class of an equality. -/
theorem homMk_eq_eqToHom {V : Truncated.{u} 2} {p q b : V _⦋0⦌₂} (hp : p = b) (hq : q = b)
    (e : Truncated.Edge p q) (he : e.edge = (Truncated.Edge.id b).edge) :
    Truncated.HomotopyCategory.homMk e = eqToHom (by rw [hp, hq]) := by
  subst hp hq
  rw [Truncated.Edge.ext he]
  exact Truncated.HomotopyCategory.homMk_id _

/-- A constant map gives a constant functor. -/
def hoOfMapConst {A B : SSet.{u}} (b : B _⦋0⦌) :
    (Functor.const (HoOf A)).obj (Truncated.HomotopyCategory.mk b) ≅
      hoOfMap (SSet.const (X := A) b) :=
  Truncated.HomotopyCategory.mkNatIso
    (fun x => eqToIso (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj B))
      (const_app_vertex b x).symm)) fun {x y} e => by
    refine (Category.id_comp _).trans (Eq.symm ?_)
    have h : (hoOfMap (SSet.const (X := A) b)).map (Truncated.HomotopyCategory.homMk e) =
        eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj B))
          ((const_app_vertex b x).trans (const_app_vertex b y).symm)) :=
      homMk_eq_eqToHom (V := (truncation 2).obj B) (const_app_vertex b x) (const_app_vertex b y)
        (e.map ((truncation 2).map (SSet.const b)))
        (congrArg (fun t => B.map t b) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
    have aux : ∀ {P Q R : HoOf B} (a : P = Q) (a' : Q = R) (c : P = R),
        (eqToIso a).hom ≫ eqToHom a' = (eqToIso c).hom := by
      intro P Q R a a' c
      subst a a'
      exact Category.id_comp _
    refine (congrArg (_ ≫ ·) h).trans ?_
    exact aux (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj B))
      (const_app_vertex b x).symm) _ _

variable (K : SSet.{u}) {A B C A' B' : SSet.{u}}

/-- The object given by a functor out of `K`. -/
abbrev mapHoObj (f : K ⟶ A) : HoOf ((ihom K).obj A) :=
  Truncated.HomotopyCategory.mk (mapVertex f)

/-- Two functors out of `K` give isomorphic objects exactly when they are naturally equivalent. -/
theorem nonempty_mapHoObj_iso_iff [Quasicategory A] {f g : K ⟶ A} :
    Nonempty (mapHoObj K f ≅ mapHoObj K g) ↔ AreNaturallyEquivalent f g :=
  areNaturallyEquivalent_iff_nonempty_iso.symm

/-- Every object is given by a functor out of `K`. -/
theorem exists_eq_mapHoObj (a : HoOf ((ihom K).obj A)) : ∃ f : K ⟶ A, a = mapHoObj K f := by
  obtain ⟨v, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨f, rfl⟩ := (mapVertex_bijective (X := K) (W := A)).2 v
  exact ⟨f, rfl⟩

/-- Composition on the outside sends the object of a functor to that of the composite. -/
theorem hoOfMap_obj_mapHoObj (φ : A ⟶ B) (f : K ⟶ A) :
    (hoOfMap ((ihom K).map φ)).obj (mapHoObj K f) = mapHoObj K (f ≫ φ) :=
  congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj B)))
    (ihom_map_app_mapVertex φ f)

/-- A constant functor out of `K`, as a map of functor categories. -/
theorem const_mapVertex_const (b : B _⦋0⦌) :
    SSet.const (X := (ihom K).obj A) (mapVertex (SSet.const (X := K) b)) =
      (ihom K).map (SSet.const b) := by
  have h : SSet.const (X := (ihom K).obj A) (mapVertex (SSet.const (X := K) b)) =
      stdSimplex.isTerminalObj₀.from _ ≫
        MonoidalClosed.curry (fst K Δ[0] ≫ SSet.const b) := by
    have e : SSet.const (X := Δ[0]) (mapVertex (SSet.const (X := K) b)) =
        MonoidalClosed.curry (fst K Δ[0] ≫ SSet.const b) :=
      SSet.yonedaEquiv.injective ((const_app_vertex (X := Δ[0])
        (mapVertex (SSet.const (X := K) b)) (stdSimplex.objEquiv.symm (𝟙 _))).trans rfl)
    rw [← e]
    exact (comp_const _ _).symm
  rw [h, ← MonoidalClosed.curry_natural_left]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_ihom_map]
  simp

variable (A B) in
/-- The pair of two functors out of `K`, as a map of functor categories. -/
def funPairing : (ihom K).obj A ⊗ (ihom K).obj B ⟶ (ihom K).obj (A ⊗ B) :=
  (prodComparisonIso (ihom K) A B).inv

/-- The first component of the pairing. -/
@[reassoc]
theorem funPairing_fst : funPairing K A B ≫ (ihom K).map (fst A B) = fst _ _ := by
  rw [funPairing, ← CartesianMonoidalCategory.prodComparison_fst]
  exact Iso.inv_hom_id_assoc _ _

/-- The second component of the pairing. -/
@[reassoc]
theorem funPairing_snd : funPairing K A B ≫ (ihom K).map (snd A B) = snd _ _ := by
  rw [funPairing, ← CartesianMonoidalCategory.prodComparison_snd]
  exact Iso.inv_hom_id_assoc _ _

/-- Maps to the functors into a product are determined by their components. -/
theorem ext_funPairing {P : SSet.{u}} {g g' : P ⟶ (ihom K).obj (A ⊗ B)}
    (h₁ : g ≫ (ihom K).map (fst A B) = g' ≫ (ihom K).map (fst A B))
    (h₂ : g ≫ (ihom K).map (snd A B) = g' ≫ (ihom K).map (snd A B)) : g = g' := by
  rw [← cancel_mono (prodComparisonIso (ihom K) A B).hom]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simpa) (by simpa)

/-- The pairing of postcomposites. -/
theorem lift_comp_funPairing {P : SSet.{u}} (a : P ⟶ (ihom K).obj A) (b : P ⟶ (ihom K).obj B)
    (f : A ⟶ A') (g : B ⟶ B') :
    lift (a ≫ (ihom K).map f) (b ≫ (ihom K).map g) ≫ funPairing K A' B' =
      lift a b ≫ funPairing K A B ≫ (ihom K).map (f ⊗ₘ g) := by
  refine ext_funPairing K ?_ ?_ <;>
    simp [funPairing_fst, funPairing_snd, ← Functor.map_comp] <;>
    simp [Functor.map_comp, funPairing_fst_assoc, funPairing_snd_assoc]

/-- The pairing of two composites is composition with the pair. -/
theorem lift_map_funPairing (f : C ⟶ A) (g : C ⟶ B) :
    lift ((ihom K).map f) ((ihom K).map g) ≫ funPairing K A B = (ihom K).map (lift f g) := by
  refine ext_funPairing K ?_ ?_ <;> simp [funPairing_fst, funPairing_snd, ← Functor.map_comp]

/-- The pairing is associative. -/
theorem lift_funPairing_associator {P : SSet.{u}} (a : P ⟶ (ihom K).obj A)
    (b : P ⟶ (ihom K).obj B) (c : P ⟶ (ihom K).obj C) :
    lift a (lift b c ≫ funPairing K B C) ≫ funPairing K A (B ⊗ C) =
      lift (lift a b ≫ funPairing K A B) c ≫ funPairing K (A ⊗ B) C ≫
        (ihom K).map (α_ A B C).hom := by
  refine ext_funPairing K ?_ (ext_funPairing K ?_ ?_) <;>
    simp [funPairing_fst, funPairing_snd, ← Functor.map_comp] <;>
    simp [Functor.map_comp, funPairing_fst, funPairing_snd, funPairing_fst_assoc]

/-- The pairing is symmetric. -/
theorem lift_funPairing_braiding {P : SSet.{u}} (a : P ⟶ (ihom K).obj A)
    (b : P ⟶ (ihom K).obj B) :
    lift b a ≫ funPairing K B A = lift a b ≫ funPairing K A B ≫ (ihom K).map (β_ A B).hom := by
  refine ext_funPairing K ?_ ?_ <;> simp [funPairing_fst, funPairing_snd, ← Functor.map_comp]

/-- The pairing sends a pair of functors to the functor to the product. -/
theorem funPairing_app_mapVertex (f : K ⟶ A) (g : K ⟶ B) :
    (funPairing K A B).app _ (mapVertex f, mapVertex g) =
      mapVertex (lift f g) := by
  refine congrArg ((funPairing K A B).app _) (Prod.ext ?_ ?_) |>.trans
    (congrArg (fun φ => φ.app _ (mapVertex (lift f g)))
      (prodComparisonIso (ihom K) A B).hom_inv_id)
  · exact (congrArg mapVertex (lift_fst f g)).symm.trans
      (ihom_map_app_mapVertex (fst A B) (lift f g)).symm
  · exact (congrArg mapVertex (lift_snd f g)).symm.trans
      (ihom_map_app_mapVertex (snd A B) (lift f g)).symm

/-- The pointwise application of a functor of two variables. -/
def pointwiseHo (T : A ⊗ B ⟶ C) :
    HoOf ((ihom K).obj A) × HoOf ((ihom K).obj B) ⥤ HoOf ((ihom K).obj C) :=
  BinaryProduct.inverse _ _ ⋙ hoOfMap (funPairing K A B ≫ (ihom K).map T)

/-- A functor of two variables is applied pointwise. -/
theorem pointwiseHo_obj (T : A ⊗ B ⟶ C) (f : K ⟶ A) (g : K ⟶ B) :
    (pointwiseHo K T).obj (mapHoObj K f, mapHoObj K g) = mapHoObj K (lift f g ≫ T) :=
  congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj C)))
    ((congrArg (((ihom K).map T).app _) (funPairing_app_mapVertex K f g)).trans
      (ihom_map_app_mapVertex T (lift f g)))

/-- A map into a product, in homotopy categories. -/
def hoOfMapLift {P : SSet.{u}} (a : P ⟶ A) (b : P ⟶ B) :
    (hoOfMap a).prod' (hoOfMap b) ⋙ BinaryProduct.inverse _ _ ≅ hoOfMap (lift a b) :=
  Functor.isoWhiskerRight (eqToIso (show (hoOfMap a).prod' (hoOfMap b) =
      hoOfMap (lift a b) ⋙ (BinaryProduct.equivalence ((truncation 2).obj A)
        ((truncation 2).obj B)).functor by
    show (hoOfMap a).prod' (hoOfMap b) = (hoOfMap (lift a b) ⋙ hoOfMap (fst A B)).prod'
      (hoOfMap (lift a b) ⋙ hoOfMap (snd A B))
    rw [← hoOfMap_comp, ← hoOfMap_comp, lift_fst, lift_snd])) _ ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (BinaryProduct.equivalence ((truncation 2).obj A)
        ((truncation 2).obj B)).unitIso.symm ≪≫
        Functor.rightUnitor _

/-- Pointwise application to functors given by maps. -/
def pointwiseHoIso (T : A ⊗ B ⟶ C) {P : SSet.{u}} {F : HoOf P ⥤ HoOf ((ihom K).obj A)}
    {G : HoOf P ⥤ HoOf ((ihom K).obj B)} {a : P ⟶ (ihom K).obj A} {b : P ⟶ (ihom K).obj B}
    (eF : F ≅ hoOfMap a) (eG : G ≅ hoOfMap b) :
    F.prod' G ⋙ pointwiseHo K T ≅ hoOfMap (lift a b ≫ funPairing K A B ≫ (ihom K).map T) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun x => Iso.prod (eF.app x) (eG.app x))
      fun {_ _} φ => Prod.ext (eF.hom.naturality φ) (eG.hom.naturality φ)) _ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (hoOfMapLift a b) _ ≪≫
      eqToIso (hoOfMap_comp _ _).symm

/-- Naturally equivalent functors give isomorphic functors of homotopy categories after
composition on the outside. -/
def hoOfMapCongr [Quasicategory A] [Quasicategory B] {P : SSet.{u}} (z : P ⟶ (ihom K).obj A)
    {f g : A ⟶ B} (h : AreNaturallyEquivalent f g) :
    hoOfMap (z ≫ (ihom K).map f) ≅ hoOfMap (z ≫ (ihom K).map g) :=
  eqToIso (hoOfMap_comp _ _) ≪≫
    Functor.isoWhiskerLeft (hoOfMap z) (h.ihom_map K).nonempty_iso_hoFunctor.some ≪≫
      eqToIso (hoOfMap_comp _ _).symm

/-- Naturally equivalent functors give isomorphic composition functors. -/
def hoOfPostcompCongr [Quasicategory A] [Quasicategory B]
    {f g : A ⟶ B} (h : AreNaturallyEquivalent f g) :
    hoOfMap ((ihom K).map f) ≅ hoOfMap ((ihom K).map g) :=
  (h.ihom_map K).nonempty_iso_hoFunctor.some

/-- Functors out of a category are isomorphic if they are so after an equivalence. -/
def isoOfEquivalenceComp {X Y Z : Type u} [Category.{u} X] [Category.{u} Y] [Category.{u} Z]
    (e : X ≌ Y) {L R : Y ⥤ Z} (i : e.functor ⋙ L ≅ e.functor ⋙ R) : L ≅ R :=
  (e.invFunIdAssoc L).symm ≪≫ Functor.isoWhiskerLeft e.inverse i ≪≫ e.invFunIdAssoc R

/-- Invertible edges give naturally equivalent constant maps. -/
theorem areNaturallyEquivalent_const_of_edge {P : SSet.{u}} {x y : A _⦋0⦌} (e : SSet.Edge x y)
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent (SSet.const (X := P) x) (SSet.const y) := by
  refine ⟨snd P Δ[1] ≫ yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
  · rw [← Category.assoc, ι₀_snd, const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_one_id, δ_naturality_apply]
    exact (congrArg (A.δ 1) (yonedaEquiv.apply_symm_apply e.edge)).trans e.src_eq
  · rw [← Category.assoc, ι₁_snd, const_comp]
    refine congrArg SSet.const ?_
    rw [← stdSimplex_δ_zero_id, δ_naturality_apply]
    exact (congrArg (A.δ 0) (yonedaEquiv.apply_symm_apply e.edge)).trans e.tgt_eq
  · refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
    simp

/-- Right adjoints of functors that compose up to natural equivalence compose. -/
theorem Adjunction.areNaturallyEquivalent_right_comp {X Y Z : SSet.QCat.{u}} {F : X ⟶ Y}
    {G : Y ⟶ X} {F' : Y ⟶ Z} {G' : Z ⟶ Y} {F'' : X ⟶ Z} {G'' : Z ⟶ X}
    (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G')
    (adj'' : InfinityCat.Adjunction F'' G'')
    (h : AreNaturallyEquivalent (F.hom ≫ F'.hom) F''.hom) :
    AreNaturallyEquivalent (G'.hom ≫ G.hom) G''.hom :=
  (InfinityCat.Adjunction.nonempty_comp adj adj').some.areNaturallyEquivalent_right adj'' h

/-- A right adjoint of a functor equivalent to the identity is equivalent to the identity. -/
theorem Adjunction.areNaturallyEquivalent_right_id {X : SSet.QCat.{u}} {F G : X ⟶ X}
    (adj : InfinityCat.Adjunction F G) (h : AreNaturallyEquivalent F.hom (𝟙 X.obj)) :
    AreNaturallyEquivalent G.hom (𝟙 X.obj) :=
  adj.areNaturallyEquivalent_right (InfinityCat.Adjunction.identity X) h

variable {S : Type u₁} [Category.{v₁} S]

/-- Pullback, pushforward, tensor product and unit on a family of quasicategories, satisfying
the axioms of a kernel theory up to natural equivalence. -/
structure KernelFunctors (W : MorphismProperty S) (D : S → SSet.{u}) where
  /-- The pullback along a morphism. -/
  pull {X Y : S} (f : X ⟶ Y) : D Y ⟶ D X
  /-- The pushforward along a morphism. -/
  push {X Y : S} (f : X ⟶ Y) : D X ⟶ D Y
  /-- The tensor product. -/
  tensor (X : S) : D X ⊗ D X ⟶ D X
  /-- The unit of the tensor product. -/
  unit (X : S) : (D X) _⦋0⦌
  /-- Pullback along an identity. -/
  pullId (X : S) : AreNaturallyEquivalent (pull (𝟙 X)) (𝟙 (D X))
  /-- Pullback along a composite. -/
  pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    AreNaturallyEquivalent (pull g ≫ pull f) (pull (f ≫ g))
  /-- Pushforward along an identity. -/
  pushId (X : S) : AreNaturallyEquivalent (push (𝟙 X)) (𝟙 (D X))
  /-- Pushforward along a composite. -/
  pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    AreNaturallyEquivalent (push f ≫ push g) (push (f ≫ g))
  /-- Associativity of the tensor product. -/
  assoc (X : S) : AreNaturallyEquivalent (tensor X ▷ D X ≫ tensor X)
    ((α_ (D X) (D X) (D X)).hom ≫ D X ◁ tensor X ≫ tensor X)
  /-- Commutativity of the tensor product. -/
  comm (X : S) : AreNaturallyEquivalent (tensor X) ((β_ (D X) (D X)).hom ≫ tensor X)
  /-- The unit is neutral on the left. -/
  leftUnit (X : S) :
    AreNaturallyEquivalent (lift (SSet.const (unit X)) (𝟙 (D X)) ≫ tensor X) (𝟙 (D X))
  /-- Pullback commutes with tensor products. -/
  pullTensor {X Y : S} (f : X ⟶ Y) :
    AreNaturallyEquivalent (tensor Y ≫ pull f) ((pull f ⊗ₘ pull f) ≫ tensor X)
  /-- Pullback preserves the unit. -/
  pullUnit {X Y : S} (f : X ⟶ Y) :
    ∃ e : SSet.Edge ((pull f).app _ (unit Y)) (unit X), IsInvertibleEdge e
  /-- The projection formula. -/
  projection {X Y : S} (f : X ⟶ Y) :
    AreNaturallyEquivalent (pull f ▷ D X ≫ tensor X ≫ push f) (D Y ◁ push f ≫ tensor Y)
  /-- Base change along a morphism in `W`. -/
  baseChange {P X Z Z' : S} {a : P ⟶ X} {b : P ⟶ Z'} {f : X ⟶ Z} {g : Z' ⟶ Z}
    (h : IsPullback a b f g) (hg : W g) :
    AreNaturallyEquivalent (push f ≫ pull g) (pull a ≫ push b)

namespace KernelFunctors

variable {W : MorphismProperty S} {D : S → SSet.{u}} [∀ X, Quasicategory (D X)]

/-- The kernel theory on the homotopy categories of functors out of `K`. -/
def theory (T : KernelFunctors W D) :
    FourierMukai.KernelTheory W fun X => HoOf ((ihom K).obj (D X)) where
  pull f := hoOfMap ((ihom K).map (T.pull f))
  push f := hoOfMap ((ihom K).map (T.push f))
  tensor X := pointwiseHo K (T.tensor X)
  unit X := mapHoObj K (SSet.const (T.unit X))
  pullId X := hoOfPostcompCongr K (T.pullId X) ≪≫
    eqToIso (by rw [CategoryTheory.Functor.map_id, hoOfMap_id])
  pullComp f g := eqToIso (by rw [← hoOfMap_comp, ← Functor.map_comp]) ≪≫
    hoOfPostcompCongr K (T.pullComp f g)
  pushId X := hoOfPostcompCongr K (T.pushId X) ≪≫
    eqToIso (by rw [CategoryTheory.Functor.map_id, hoOfMap_id])
  pushComp f g := eqToIso (by rw [← hoOfMap_comp, ← Functor.map_comp]) ≪≫
    hoOfPostcompCongr K (T.pushComp f g)
  assoc X := by
    let F := (ihom K).obj (D X)
    let t := pointwiseHo K (T.tensor X)
    haveI : Quasicategory (D X ⊗ D X : SSet.{u}) := quasicategory_tensorObj _ _
    haveI : Quasicategory ((D X ⊗ D X) ⊗ D X : SSet.{u}) := quasicategory_tensorObj _ _
    refine isoOfEquivalenceComp (X := HoOf ((F ⊗ F) ⊗ F)) ((BinaryProduct.equivalence
      ((truncation 2).obj (F ⊗ F)) ((truncation 2).obj F)).trans
        (Equivalence.prod (BinaryProduct.equivalence ((truncation 2).obj F)
          ((truncation 2).obj F)) (CategoryTheory.Equivalence.refl : HoOf F ≌ HoOf F))) ?_
    let a : (F ⊗ F) ⊗ F ⟶ F := fst _ _ ≫ fst _ _
    let b : (F ⊗ F) ⊗ F ⟶ F := fst _ _ ≫ snd _ _
    let c : (F ⊗ F) ⊗ F ⟶ F := snd _ _
    let p : (F ⊗ F) ⊗ F ⟶ (ihom K).obj ((D X ⊗ D X) ⊗ D X) :=
      lift (lift a b ≫ funPairing K _ _) c ≫ funPairing K _ _
    show (hoOfMap (fst (F ⊗ F) F) ⋙ (hoOfMap (fst F F)).prod' (hoOfMap (snd F F)) ⋙ t).prod'
        (hoOfMap (snd (F ⊗ F) F)) ⋙ t ≅
      (hoOfMap (fst (F ⊗ F) F) ⋙ hoOfMap (fst F F)).prod'
        ((hoOfMap (fst (F ⊗ F) F) ⋙ hoOfMap (snd F F)).prod'
          (hoOfMap (snd (F ⊗ F) F)) ⋙ t) ⋙ t
    refine pointwiseHoIso K _ (Functor.isoWhiskerLeft _ (pointwiseHoIso K _ (Iso.refl _)
        (Iso.refl _)) ≪≫ eqToIso (hoOfMap_comp _ _).symm) (Iso.refl _) ≪≫ ?_ ≪≫
      (pointwiseHoIso K _ (eqToIso (hoOfMap_comp _ _).symm)
        (pointwiseHoIso K _ (eqToIso (hoOfMap_comp _ _).symm) (Iso.refl _))).symm
    refine eqToIso (congrArg hoOfMap ?_) ≪≫ hoOfMapCongr K p (T.assoc X) ≪≫
      eqToIso (congrArg hoOfMap ?_)
    · have h := lift_comp_funPairing K (lift a b ≫ funPairing K (D X) (D X)) c (T.tensor X) (𝟙 _)
      simp only [p, a, b, c, tensorHom_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.assoc, comp_lift_assoc] at h ⊢
      simp only [Functor.map_comp, reassoc_of% h]
    · have h := lift_comp_funPairing K a (lift b c ≫ funPairing K (D X) (D X)) (𝟙 _) (T.tensor X)
      simp only [p, a, b, c, id_tensorHom, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.assoc] at h ⊢
      simp only [Functor.map_comp, reassoc_of% h]
      have h' := lift_funPairing_associator K a b c
      simp only [a, b, c] at h'
      simp only [reassoc_of% h']
  comm X := by
    haveI : Quasicategory (D X ⊗ D X : SSet.{u}) := quasicategory_tensorObj _ _
    refine isoOfEquivalenceComp (BinaryProduct.equivalence _ _) ?_
    show (hoOfMap (fst _ _)).prod' (hoOfMap (snd _ _)) ⋙ pointwiseHo K (T.tensor X) ≅
      (hoOfMap (snd _ _)).prod' (hoOfMap (fst _ _)) ⋙ pointwiseHo K (T.tensor X)
    refine pointwiseHoIso K _ (Iso.refl _) (Iso.refl _) ≪≫ ?_ ≪≫
      (pointwiseHoIso K _ (Iso.refl _) (Iso.refl _)).symm
    refine eqToIso (congrArg hoOfMap (Category.assoc _ _ _).symm) ≪≫
      hoOfMapCongr K _ (T.comm X) ≪≫ eqToIso (congrArg hoOfMap ?_)
    have h := lift_funPairing_braiding K (fst ((ihom K).obj (D X)) ((ihom K).obj (D X))) (snd _ _)
    simp [reassoc_of% h]
  leftUnit X := by
    refine pointwiseHoIso K _ (hoOfMapConst _) (eqToIso (hoOfMap_id _).symm) ≪≫
      eqToIso (congrArg hoOfMap ?_) ≪≫ hoOfPostcompCongr K (T.leftUnit X) ≪≫
        eqToIso (by rw [CategoryTheory.Functor.map_id, hoOfMap_id])
    rw [const_mapVertex_const K, ← CategoryTheory.Functor.map_id (ihom K) (D X),
      ← Category.assoc, lift_map_funPairing, ← Functor.map_comp]
  pullTensor {X Y} f := by
    haveI : Quasicategory (D Y ⊗ D Y : SSet.{u}) := quasicategory_tensorObj _ _
    refine isoOfEquivalenceComp (BinaryProduct.equivalence _ _) ?_
    show ((hoOfMap (fst _ _)).prod' (hoOfMap (snd _ _)) ⋙ pointwiseHo K (T.tensor Y)) ⋙
        hoOfMap ((ihom K).map (T.pull f)) ≅
      ((hoOfMap (fst _ _)) ⋙ hoOfMap ((ihom K).map (T.pull f))).prod'
        ((hoOfMap (snd _ _)) ⋙ hoOfMap ((ihom K).map (T.pull f))) ⋙ pointwiseHo K (T.tensor X)
    refine Functor.isoWhiskerRight (pointwiseHoIso K _ (Iso.refl _) (Iso.refl _)) _ ≪≫
      eqToIso (hoOfMap_comp _ _).symm ≪≫ ?_ ≪≫
      (pointwiseHoIso K _ (eqToIso (hoOfMap_comp _ _).symm)
        (eqToIso (hoOfMap_comp _ _).symm)).symm
    refine eqToIso (congrArg hoOfMap ?_) ≪≫
      hoOfMapCongr K (lift (fst _ _) (snd _ _) ≫ funPairing K (D Y) (D Y)) (T.pullTensor f) ≪≫
        eqToIso (congrArg hoOfMap ?_)
    · simp
    · rw [← Category.assoc (lift (fst _ _ ≫ _) _) (funPairing K _ _), lift_comp_funPairing]
      simp
  pullUnit {X Y} f :=
    eqToIso ((hoOfMap_obj_mapHoObj K _ _).trans (congrArg (mapHoObj K) (const_comp _ _))) ≪≫
      ((nonempty_mapHoObj_iso_iff K).2 (areNaturallyEquivalent_const_of_edge
        (T.pullUnit f).choose (T.pullUnit f).choose_spec)).some
  projection {X Y} f := by
    haveI : Quasicategory (D Y ⊗ D X : SSet.{u}) := quasicategory_tensorObj _ _
    refine isoOfEquivalenceComp (BinaryProduct.equivalence _ _) ?_
    show (((hoOfMap (fst _ _)) ⋙ hoOfMap ((ihom K).map (T.pull f))).prod'
        (hoOfMap (snd _ _)) ⋙ pointwiseHo K (T.tensor X)) ⋙
          hoOfMap ((ihom K).map (T.push f)) ≅
      (hoOfMap (fst _ _)).prod' (hoOfMap (snd _ _) ⋙ hoOfMap ((ihom K).map (T.push f))) ⋙
        pointwiseHo K (T.tensor Y)
    refine Functor.isoWhiskerRight
      (pointwiseHoIso K _ (eqToIso (hoOfMap_comp _ _).symm) (Iso.refl _)) _ ≪≫
      eqToIso (hoOfMap_comp _ _).symm ≪≫ ?_ ≪≫
      (pointwiseHoIso K _ (Iso.refl _) (eqToIso (hoOfMap_comp _ _).symm)).symm
    refine eqToIso (congrArg hoOfMap ?_) ≪≫
      hoOfMapCongr K (lift (fst _ _) (snd _ _) ≫ funPairing K (D Y) (D X)) (T.projection f) ≪≫
        eqToIso (congrArg hoOfMap ?_)
    · have h := lift_comp_funPairing K (fst ((ihom K).obj (D Y)) ((ihom K).obj (D X))) (snd _ _)
        (T.pull f) (𝟙 (D X))
      simp only [tensorHom_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
      simp [reassoc_of% h]
    · have h := lift_comp_funPairing K (fst ((ihom K).obj (D Y)) ((ihom K).obj (D X))) (snd _ _)
        (𝟙 (D Y)) (T.push f)
      simp only [id_tensorHom, CategoryTheory.Functor.map_id, Category.comp_id] at h
      simp [reassoc_of% h]
  baseChange h hg := eqToIso (by rw [← hoOfMap_comp, ← Functor.map_comp]) ≪≫
    hoOfPostcompCongr K (T.baseChange h hg) ≪≫
      eqToIso (by rw [← hoOfMap_comp, ← Functor.map_comp])

end KernelFunctors

end InfinityCat
