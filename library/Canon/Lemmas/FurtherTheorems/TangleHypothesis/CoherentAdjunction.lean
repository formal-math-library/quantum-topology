import Canon.Lemmas.Checks.FunctorSpace.DirectionSpace
import Canon.Lemmas.HigherCat.CoherentRan
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.Links2.NUpleSegal.StrictMaps

/-!
# Adjunctions for coherent transformations

Let `Φ` be a functor from diagrams on `C` to diagrams on `D`.  If the coherent families out of `Φ Q`
into `G` are the natural transformations from `Q` to `X`, naturally in `Q`, then the coherent
transformations from `Φ Q` to `G` are equivalent to those from `Q` to `X`: both are natural
transformations out of a bar resolution.

## Main definitions

* `FurtherTheorems.TangleHypothesis.Represents Φ G X`: the diagram `X` represents the coherent
  families out of the values of `Φ` into `G`.
* `FurtherTheorems.TangleHypothesis.Represents.transpose`: the natural map from the coherent
  transformations out of `Φ Q` to those out of `Q`.
* `FurtherTheorems.TangleHypothesis.representsRan`: restriction along a functor.
* `FurtherTheorems.TangleHypothesis.representsDirection`: restriction followed by a product.

## Main results

* `FurtherTheorems.TangleHypothesis.Represents.isWeakEquivalence_transpose`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open Checks.FunctorSpace (directionSpace)
open Published2.NUpleSegal (barMap barMap_counit)

namespace FurtherTheorems.TangleHypothesis

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The diagram `X` on `C` represents the coherent families out of the diagrams `Φ Q` into `G`. -/
structure Represents (Φ : (C ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u}) (G : D ⥤ SSet.{u})
    (X : C ⥤ SSet.{u}) where
  /-- Natural transformations into `X` are coherent families into `G`. -/
  equiv (Q : C ⥤ SSet.{u}) (K : SSet.{u}) : (Q ⊗ (Functor.const C).obj K ⟶ X) ≃
    {φ : CoherentFamily (Φ.obj Q) G K // φ.IsCoherent}
  equiv_comap (Q : C ⥤ SSet.{u}) {K K' : SSet.{u}} (κ : K' ⟶ K)
    (ψ : Q ⊗ (Functor.const C).obj K ⟶ X) :
    (equiv Q K' (Q ◁ (Functor.const C).map κ ≫ ψ)).1 = (equiv Q K ψ).1.comap κ
  equiv_precomp {Q Q' : C ⥤ SSet.{u}} (f : Q' ⟶ Q) {K : SSet.{u}}
    (ψ : Q ⊗ (Functor.const C).obj K ⟶ X) :
    (equiv Q' K (f ▷ _ ≫ ψ)).1 = (equiv Q K ψ).1.precomp (Φ.map f)

namespace Represents

variable {Φ : (C ⥤ SSet.{u}) ⥤ D ⥤ SSet.{u}} {G : D ⥤ SSet.{u}} {X : C ⥤ SSet.{u}}
  (R : Represents Φ G X)

/-- Coherent transformations into `X` are those out of the image of the bar resolution. -/
def barIso (Q : C ⥤ SSet.{u}) : coherentNat Q X ≅ coherentNat (Φ.obj (coherentBar Q)) G :=
  NatIso.ofComponents (fun q => ((coherentBar.familyEquiv Q X (SSet.stdSimplex.obj q.unop)).trans
    (R.equiv (coherentBar Q) _)).toIso) fun {q q'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
      exact R.equiv_comap _ (SSet.stdSimplex.map θ.unop) (coherentBar.toNatTrans φ.2)

/-- The identification is natural. -/
theorem precomp_barIso {Q Q' : C ⥤ SSet.{u}} (f : Q' ⟶ Q) :
    coherentNat.precomp f X ≫ (R.barIso Q').hom =
      (R.barIso Q).hom ≫ coherentNat.precomp (Φ.map (barMap f)) G := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
  exact R.equiv_precomp (barMap f) (coherentBar.toNatTrans φ.2)

/-- The coherent transformations out of `Φ Q` into `G` as coherent transformations into `X`. -/
def transpose (Q : C ⥤ SSet.{u}) : coherentNat (Φ.obj Q) G ⟶ coherentNat Q X :=
  coherentNat.precomp (Φ.map (coherentBar.counit Q)) G ≫ (R.barIso Q).inv

/-- The passage is natural. -/
theorem precomp_transpose {Q Q' : C ⥤ SSet.{u}} (f : Q' ⟶ Q) :
    coherentNat.precomp (Φ.map f) G ≫ R.transpose Q' =
      R.transpose Q ≫ coherentNat.precomp f X := by
  have h : coherentNat.precomp (Φ.map (barMap f)) G ≫ (R.barIso Q').inv =
      (R.barIso Q).inv ≫ coherentNat.precomp f X := by
    rw [Iso.comp_inv_eq, Category.assoc, R.precomp_barIso, Iso.inv_hom_id_assoc]
  rw [transpose, transpose, Category.assoc, ← h, ← Category.assoc, ← Category.assoc,
    ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, ← Functor.map_comp,
    ← Functor.map_comp, barMap_counit]

/-- **Coherent transformations out of `Φ Q`** into `G` are those out of `Q` into `X` when `G` has
Kan levels and `Φ` preserves levelwise weak homotopy equivalences. -/
theorem isWeakEquivalence_transpose (hG : ∀ d, SSet.KanComplex (G.obj d)) {Q : C ⥤ SSet.{u}}
    (hΦ : ∀ d, IsWeakEquivalence ((Φ.map (coherentBar.counit Q)).app d)) :
    IsWeakEquivalence (R.transpose Q) :=
  (HigherFusion.coherentNat.isWeakEquivalence_precomp _ hΦ hG).comp (isWeakEquivalence_of_isIso _)

end Represents

/-- The coherent right Kan extension along `p` represents the coherent families out of the
restrictions along `p`. -/
def representsRan (p : D ⥤ C) (H : D ⥤ SSet.{u}) :
    Represents ((Functor.whiskeringLeft D C SSet.{u}).obj p) H (coherentRan p H) where
  equiv Q K := coherentRan.homEquiv p Q H K
  equiv_comap _ _ _ _ _ := rfl
  equiv_precomp _ _ _ := rfl

section Direction

variable {p : D ⥤ C} {F G : D ⥤ SSet.{u}} {Q : C ⥤ SSet.{u}} {K : SSet.{u}}

/-- The family of a natural transformation into the diagram of coherent transformations out of
products. -/
def directionFamily (ψ : Q ⊗ (Functor.const C).obj K ⟶ directionSpace p F G) :
    CoherentFamily (F ⊗ (p ⋙ Q)) G K := fun n τ =>
  { app := fun Δ => ↾fun x => (((ψ.app (p.obj τ.left)).app Δ ⟨x.1.2, x.2.2⟩).1 n τ).app Δ
      ⟨⟨x.1.1, ULift.up (𝟙 (p.obj τ.left))⟩, x.2.1, genericSimplex Δ⟩
    naturality := fun Δ Δ' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, t, κ⟩ => ?_
      refine (congrArg (fun s => (s.1 n τ).app Δ' (⟨⟨(F.obj τ.left).map θ a,
        ULift.up (𝟙 (p.obj τ.left))⟩, (Δ[n] : SSet.{u}).map θ t, genericSimplex Δ'⟩ :
          ((F ⊗ (p ⋙ corepresented.{u} (p.obj τ.left) ⋙ discrete)).obj τ.left ⊗ Δ[n] ⊗
            SSet.stdSimplex.obj Δ'.unop).obj Δ'))
        (NatTrans.naturality_apply (ψ.app (p.obj τ.left)) θ
          (⟨b, κ⟩ : (Q.obj (p.obj τ.left) ⊗ K).obj Δ))).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply
        (((ψ.app (p.obj τ.left)).app Δ ⟨b, κ⟩).1 n τ) θ
        (⟨⟨a, ULift.up (𝟙 (p.obj τ.left))⟩, t, genericSimplex Δ⟩ :
          ((F ⊗ (p ⋙ corepresented.{u} (p.obj τ.left) ⋙ discrete)).obj τ.left ⊗ Δ[n] ⊗
            SSet.stdSimplex.obj Δ.unop).obj Δ))
      refine congrArg (fun v => (((ψ.app (p.obj τ.left)).app Δ ⟨b, κ⟩).1 n τ).app Δ'
        ⟨⟨(F.obj τ.left).map θ a, ULift.up (𝟙 (p.obj τ.left))⟩, (Δ[n] : SSet.{u}).map θ t, v⟩) ?_
      exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) θ.unop).symm.trans
        ((congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (SSet.stdSimplex.map_objEquiv_symm (𝟙 Δ.unop) θ).symm) }

/-- The family of a natural transformation is coherent. -/
theorem directionFamily_isCoherent (ψ : Q ⊗ (Functor.const C).obj K ⟶ directionSpace p F G) :
    (directionFamily ψ).IsCoherent := fun k n θ τ => by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, t, κ⟩ => ?_
  let g := p.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))
  have hψ := congrArg (fun m => m.app Δ ⟨b, κ⟩) (ψ.naturality g)
  let s := (ψ.app (p.obj τ.left)).app Δ ⟨b, κ⟩
  refine Eq.trans ?_ (s.2.app_apply θ τ ⟨a, ULift.up (𝟙 (p.obj τ.left))⟩ t (genericSimplex Δ))
  refine congrArg (fun y => (G.map (τ.map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ y) ?_
  refine (congrArg (fun r => (r.1 k ((nerve D).map θ.op τ)).app Δ
    ⟨⟨(F.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ a,
      ULift.up (𝟙 (p.obj (τ.obj (θ.toOrderHom 0))))⟩, t, genericSimplex Δ⟩) hψ).trans ?_
  exact congrArg (fun e => (s.1 k ((nerve D).map θ.op τ)).app Δ
    ⟨⟨(F.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app Δ a, ULift.up e⟩, t,
      genericSimplex Δ⟩) ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- The value of the transformation of a family at an element. -/
def directionAt (φ : CoherentFamily (F ⊗ (p ⋙ Q)) G K) {c : C} {Δ : SimplexCategoryᵒᵖ}
    (b : (Q.obj c).obj Δ) (κ : K.obj Δ) :
    CoherentFamily (F ⊗ (p ⋙ corepresented.{u} c ⋙ discrete)) G (SSet.stdSimplex.obj Δ.unop) :=
  fun n τ =>
  { app := fun Δ' => ↾fun x => (φ n τ).app Δ'
      ⟨⟨x.1.1, (Q.map (ULift.down x.1.2 : c ⟶ p.obj τ.left)).app Δ'
          ((Q.obj c).map (SSet.stdSimplex.objEquiv x.2.2).op b)⟩,
        x.2.1, K.map (SSet.stdSimplex.objEquiv x.2.2).op κ⟩
    naturality := fun Δ' Δ'' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨⟨a, h⟩, t, v⟩ => ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (φ n τ) θ _)
      refine congrArg (fun y => (φ n τ).app Δ'' y) (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
      · refine Eq.trans ?_ (NatTrans.naturality_apply
          (Q.map (ULift.down h : c ⟶ p.obj τ.left)) θ _)
        exact congrArg _ (ConcreteCategory.congr_hom ((Q.obj c).map_comp
          (SSet.stdSimplex.objEquiv v).op θ) b)
      · exact ConcreteCategory.congr_hom (K.map_comp (SSet.stdSimplex.objEquiv v).op θ) κ }

/-- The value at an element is coherent. -/
theorem directionAt_isCoherent {φ : CoherentFamily (F ⊗ (p ⋙ Q)) G K} (hφ : φ.IsCoherent) {c : C}
    {Δ : SimplexCategoryᵒᵖ} (b : (Q.obj c).obj Δ) (κ : K.obj Δ) :
    (directionAt φ b κ).IsCoherent := fun k n θ τ => by
  refine SSet.hom_ext fun Δ' => ConcreteCategory.hom_ext _ _ fun ⟨⟨a, h⟩, t, v⟩ => ?_
  refine Eq.trans ?_ (hφ.app_apply θ τ
    ⟨a, (Q.map (ULift.down h : c ⟶ p.obj τ.left)).app Δ'
      ((Q.obj c).map (SSet.stdSimplex.objEquiv v).op b)⟩ t
    (K.map (SSet.stdSimplex.objEquiv v).op κ))
  refine congrArg (fun y => (G.map (τ.map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ'
      ((φ k ((nerve D).map θ.op τ)).app Δ' ⟨⟨(F.map (τ.map (homOfLE
        (Fin.zero_le (θ.toOrderHom 0))))).app Δ' a, y⟩, t,
          K.map (SSet.stdSimplex.objEquiv v).op κ⟩)) ?_
  exact ConcreteCategory.congr_hom (congrArg (fun m => NatTrans.app m Δ')
    (Q.map_comp (ULift.down h : c ⟶ p.obj τ.left)
      (p.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))))) _

/-- The natural transformation of a family. -/
def ofDirectionFamily {φ : CoherentFamily (F ⊗ (p ⋙ Q)) G K} (hφ : φ.IsCoherent) :
    Q ⊗ (Functor.const C).obj K ⟶ directionSpace p F G where
  app c :=
    { app := fun Δ => ↾fun x => ⟨directionAt φ x.1 x.2, directionAt_isCoherent hφ x.1 x.2⟩
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_
        refine funext fun n => funext fun τ => SSet.hom_ext fun Δ'' =>
          ConcreteCategory.hom_ext _ _ fun ⟨⟨a, h⟩, t, v⟩ => ?_
        refine congrArg (fun y => (φ n τ).app Δ'' y)
          (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
        · exact congrArg ((Q.map (ULift.down h : c ⟶ p.obj τ.left)).app Δ'')
            (ConcreteCategory.congr_hom ((Q.obj c).map_comp θ
              (SSet.stdSimplex.objEquiv v).op) b).symm
        · exact (ConcreteCategory.congr_hom (K.map_comp θ
            (SSet.stdSimplex.objEquiv v).op) κ).symm }
  naturality c c' g := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_
    refine funext fun n => funext fun τ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨⟨a, h⟩, t, v⟩ => ?_
    refine congrArg (fun y => (φ n τ).app Δ'
      ⟨⟨a, y⟩, t, K.map (SSet.stdSimplex.objEquiv v).op κ⟩) ?_
    refine (congrArg _ (NatTrans.naturality_apply (Q.map g)
      (SSet.stdSimplex.objEquiv v).op b).symm).trans ?_
    exact coherentBar.map_app_map_app Q _ _ _

end Direction

/-- The coherent transformations out of the products of `F` with the restrictions of corepresented
diagrams represent the coherent families out of the products of `F` with restrictions. -/
def representsDirection (p : D ⥤ C) (F G : D ⥤ SSet.{u}) :
    Represents ((Functor.whiskeringLeft D C SSet.{u}).obj p ⋙ tensorLeft F) G
      (directionSpace p F G) where
  equiv Q K :=
    { toFun := fun ψ => ⟨directionFamily ψ, directionFamily_isCoherent ψ⟩
      invFun := fun φ => ofDirectionFamily φ.2
      left_inv := fun ψ => by
        refine NatTrans.ext (funext fun c => SSet.hom_ext fun Δ =>
          ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_)
        refine funext fun n => funext fun τ => SSet.hom_ext fun Δ' =>
          ConcreteCategory.hom_ext _ _ fun ⟨⟨a, h⟩, t, v⟩ => ?_
        let g : c ⟶ p.obj τ.left := ULift.down h
        let θ : Δ ⟶ Δ' := (SSet.stdSimplex.objEquiv v).op
        refine (congrArg (fun r => (r.1 n τ).app Δ' (⟨⟨a, ULift.up (𝟙 (p.obj τ.left))⟩, t,
          genericSimplex Δ'⟩ : ((F ⊗ (p ⋙ corepresented.{u} (p.obj τ.left) ⋙
            discrete)).obj τ.left ⊗ Δ[n] ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ'))
          ((congrArg (fun m => m.app Δ' ⟨(Q.obj c).map θ b, K.map θ κ⟩) (ψ.naturality g)).trans
            (congrArg (fun r => ((directionSpace p F G).map g).app Δ' r)
              (NatTrans.naturality_apply (ψ.app c) θ (⟨b, κ⟩ : (Q.obj c ⊗ K).obj Δ))))).trans ?_
        refine congrArg (fun y => (((ψ.app c).app Δ ⟨b, κ⟩).1 n τ).app Δ' y)
          (Prod.ext (Prod.ext rfl (ULift.ext _ _ (Category.comp_id g))) (Prod.ext rfl ?_))
        exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) θ.unop).symm.trans
          ((congrArg _ (Category.id_comp θ.unop)).trans (Equiv.symm_apply_apply _ v))
      right_inv := fun φ => by
        refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
          ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, t, κ⟩ => ?_)
        refine congrArg (fun y => (φ.1 n τ).app Δ y)
          (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
        · show (Q.map (𝟙 _)).app Δ ((Q.obj (p.obj τ.left)).map (𝟙 Δ) b) = b
          rw [Q.map_id, (Q.obj (p.obj τ.left)).map_id]
          rfl
        · show K.map (𝟙 Δ) κ = κ
          rw [K.map_id]
          rfl }
  equiv_comap _ _ _ _ _ := rfl
  equiv_precomp _ _ _ := rfl

end FurtherTheorems.TangleHypothesis
