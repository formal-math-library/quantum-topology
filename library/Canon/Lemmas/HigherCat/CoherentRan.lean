import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.Lemmas.HigherCat.CoherentReindex

/-!
# The homotopy coherent right Kan extension

For a functor `f : E ⥤ D` of small categories and a diagram `H` on `E` the coherent right Kan
extension sends `d` to the space of homotopy coherent transformations out of the restriction of
the diagram corepresented by `d`.  Natural transformations into it are the coherent families out
of the restriction.

## Main definitions

* `HigherCat.coherentRan f H`.
* `HigherCat.coherentRan.homEquiv`: natural transformations into it are coherent families.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D E : Type} [SmallCategory D] [SmallCategory E]

/-- The homotopy coherent right Kan extension of `H` along `f`. -/
def coherentRan (f : E ⥤ D) (H : E ⥤ SSet.{u}) : D ⥤ SSet.{u} where
  obj d := coherentNat (f ⋙ corepresented.{u} d ⋙ discrete) H
  map h := coherentNat.precomp
    (Functor.whiskerLeft f (Functor.whiskerRight (corepresented.map h) discrete)) H
  map_id d := by
    rw [corepresented.map_id, Functor.whiskerRight_id', Functor.whiskerLeft_id',
      coherentNat.precomp_id]
  map_comp h h' := by
    rw [corepresented.map_comp, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
      coherentNat.precomp_comp]

namespace coherentRan

variable {f : E ⥤ D} {P : D ⥤ SSet.{u}} {H : E ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- The family of a natural transformation into the right Kan extension. -/
def toFamily (ψ : P ⊗ (Functor.const D).obj K ⟶ coherentRan f H) :
    CoherentFamily (f ⋙ P) H K := fun n τ =>
  { app := fun Δ => ↾fun p => (((ψ.app (f.obj τ.left)).app Δ ⟨p.1, p.2.2⟩).1 n τ).app Δ
      ⟨ULift.up (𝟙 (f.obj τ.left)), p.2.1, genericSimplex Δ⟩
    naturality := fun Δ Δ' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨b, t, κ⟩ => ?_
      refine (congrArg (fun s => (s.1 n τ).app Δ' (⟨ULift.up (𝟙 (f.obj τ.left)),
        (Δ[n] : SSet.{u}).map θ t, genericSimplex Δ'⟩ :
          ((f ⋙ corepresented.{u} (f.obj τ.left) ⋙ discrete).obj τ.left ⊗ Δ[n] ⊗
            SSet.stdSimplex.obj Δ'.unop).obj Δ'))
        (NatTrans.naturality_apply (ψ.app (f.obj τ.left)) θ
          (⟨b, κ⟩ : (P.obj (f.obj τ.left) ⊗ K).obj Δ))).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply
        (((ψ.app (f.obj τ.left)).app Δ ⟨b, κ⟩).1 n τ) θ
        (⟨ULift.up (𝟙 (f.obj τ.left)), t, genericSimplex Δ⟩ :
          ((f ⋙ corepresented.{u} (f.obj τ.left) ⋙ discrete).obj τ.left ⊗ Δ[n] ⊗
            SSet.stdSimplex.obj Δ.unop).obj Δ))
      refine congrArg (fun v => (((ψ.app (f.obj τ.left)).app Δ ⟨b, κ⟩).1 n τ).app Δ'
        ⟨ULift.up (𝟙 (f.obj τ.left)), (Δ[n] : SSet.{u}).map θ t, v⟩) ?_
      exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) θ.unop).symm.trans
        ((congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
          (SSet.stdSimplex.map_objEquiv_symm (𝟙 Δ.unop) θ).symm) }

theorem toFamily_isCoherent (ψ : P ⊗ (Functor.const D).obj K ⟶ coherentRan f H) :
    (toFamily ψ).IsCoherent := fun k n θ τ => by
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨b, t, κ⟩ => ?_
  let g := f.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))
  have hψ := congrArg (fun m => m.app Δ ⟨b, κ⟩) (ψ.naturality g)
  let s := (ψ.app (f.obj τ.left)).app Δ ⟨b, κ⟩
  refine Eq.trans ?_ (s.2.app_apply θ τ (ULift.up (𝟙 (f.obj τ.left))) t (genericSimplex Δ))
  refine congrArg (fun y => (H.map (τ.map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ y) ?_
  refine (congrArg (fun r => (r.1 k ((nerve E).map θ.op τ)).app Δ
    ⟨ULift.up (𝟙 (f.obj (τ.obj (θ.toOrderHom 0)))), t, genericSimplex Δ⟩) hψ).trans ?_
  exact congrArg (fun e => (s.1 k ((nerve E).map θ.op τ)).app Δ
    ⟨ULift.up e, t, genericSimplex Δ⟩) ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- The value of the transformation of a family at an element. -/
def ofFamilyAt (φ : CoherentFamily (f ⋙ P) H K) {d : D} {Δ : SimplexCategoryᵒᵖ}
    (b : (P.obj d).obj Δ) (κ : K.obj Δ) :
    CoherentFamily (f ⋙ corepresented.{u} d ⋙ discrete) H (SSet.stdSimplex.obj Δ.unop) :=
  fun n τ =>
  { app := fun Δ' => ↾fun p => (φ n τ).app Δ'
      ⟨(P.map (ULift.down p.1 : d ⟶ f.obj τ.left)).app Δ'
          ((P.obj d).map (SSet.stdSimplex.objEquiv p.2.2).op b),
        p.2.1, K.map (SSet.stdSimplex.objEquiv p.2.2).op κ⟩
    naturality := fun Δ' Δ'' θ => by
      refine ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply (φ n τ) θ _)
      refine congrArg (fun y => (φ n τ).app Δ'' y) (Prod.ext ?_ (Prod.ext rfl ?_))
      · refine Eq.trans ?_ (NatTrans.naturality_apply
          (P.map (ULift.down h : d ⟶ f.obj τ.left)) θ _)
        exact congrArg _ (ConcreteCategory.congr_hom ((P.obj d).map_comp
          (SSet.stdSimplex.objEquiv v).op θ) b)
      · exact ConcreteCategory.congr_hom (K.map_comp (SSet.stdSimplex.objEquiv v).op θ) κ }

theorem ofFamilyAt_isCoherent {φ : CoherentFamily (f ⋙ P) H K} (hφ : φ.IsCoherent) {d : D}
    {Δ : SimplexCategoryᵒᵖ} (b : (P.obj d).obj Δ) (κ : K.obj Δ) :
    (ofFamilyAt φ b κ).IsCoherent := fun k n θ τ => by
  refine SSet.hom_ext fun Δ' => ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
  refine Eq.trans ?_ (hφ.app_apply θ τ
    ((P.map (ULift.down h : d ⟶ f.obj τ.left)).app Δ'
      ((P.obj d).map (SSet.stdSimplex.objEquiv v).op b)) t
    (K.map (SSet.stdSimplex.objEquiv v).op κ))
  refine congrArg (fun y => (H.map (τ.map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last k)))))).app Δ'
      ((φ k ((nerve E).map θ.op τ)).app Δ' ⟨y, t, K.map (SSet.stdSimplex.objEquiv v).op κ⟩)) ?_
  exact ConcreteCategory.congr_hom (congrArg (fun m => NatTrans.app m Δ')
    (P.map_comp (ULift.down h : d ⟶ f.obj τ.left)
      (f.map (τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))))) _

/-- The natural transformation of a family. -/
def ofFamily {φ : CoherentFamily (f ⋙ P) H K} (hφ : φ.IsCoherent) :
    P ⊗ (Functor.const D).obj K ⟶ coherentRan f H where
  app d :=
    { app := fun Δ => ↾fun p => ⟨ofFamilyAt φ p.1 p.2, ofFamilyAt_isCoherent hφ p.1 p.2⟩
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_
        refine funext fun n => funext fun τ => SSet.hom_ext fun Δ'' =>
          ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
        refine congrArg (fun y => (φ n τ).app Δ'' y) (Prod.ext ?_ (Prod.ext rfl ?_))
        · exact congrArg ((P.map (ULift.down h : d ⟶ f.obj τ.left)).app Δ'')
            (ConcreteCategory.congr_hom ((P.obj d).map_comp θ
              (SSet.stdSimplex.objEquiv v).op) b).symm
        · exact (ConcreteCategory.congr_hom (K.map_comp θ
            (SSet.stdSimplex.objEquiv v).op) κ).symm }
  naturality d d' g := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_
    refine funext fun n => funext fun τ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
    refine congrArg (fun y => (φ n τ).app Δ'
      ⟨y, t, K.map (SSet.stdSimplex.objEquiv v).op κ⟩) ?_
    refine (congrArg _ (NatTrans.naturality_apply (P.map g)
      (SSet.stdSimplex.objEquiv v).op b).symm).trans ?_
    exact coherentBar.map_app_map_app P _ _ _

/-- Natural transformations into the right Kan extension are coherent families out of the
restriction. -/
def homEquiv (f : E ⥤ D) (P : D ⥤ SSet.{u}) (H : E ⥤ SSet.{u}) (K : SSet.{u}) :
    (P ⊗ (Functor.const D).obj K ⟶ coherentRan f H) ≃
      {φ : CoherentFamily (f ⋙ P) H K // φ.IsCoherent} where
  toFun ψ := ⟨toFamily ψ, toFamily_isCoherent ψ⟩
  invFun φ := ofFamily φ.2
  left_inv ψ := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨b, κ⟩ => Subtype.ext ?_)
    refine funext fun n => funext fun τ => SSet.hom_ext fun Δ' =>
      ConcreteCategory.hom_ext _ _ fun ⟨h, t, v⟩ => ?_
    let g : d ⟶ f.obj τ.left := ULift.down h
    let θ : Δ ⟶ Δ' := (SSet.stdSimplex.objEquiv v).op
    refine (congrArg (fun r => (r.1 n τ).app Δ' (⟨ULift.up (𝟙 (f.obj τ.left)), t,
      genericSimplex Δ'⟩ : ((f ⋙ corepresented.{u} (f.obj τ.left) ⋙ discrete).obj τ.left ⊗
        Δ[n] ⊗ SSet.stdSimplex.obj Δ'.unop).obj Δ'))
      ((congrArg (fun m => m.app Δ' ⟨(P.obj d).map θ b, K.map θ κ⟩) (ψ.naturality g)).trans
        (congrArg (fun r => ((coherentRan f H).map g).app Δ' r)
          (NatTrans.naturality_apply (ψ.app d) θ (⟨b, κ⟩ : (P.obj d ⊗ K).obj Δ))))).trans ?_
    refine congrArg (fun y => (((ψ.app d).app Δ ⟨b, κ⟩).1 n τ).app Δ' y)
      (Prod.ext (ULift.ext _ _ (Category.comp_id g)) (Prod.ext rfl ?_))
    exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 Δ'.unop) θ.unop).symm.trans
      ((congrArg _ (Category.id_comp θ.unop)).trans (Equiv.symm_apply_apply _ v))
  right_inv φ := by
    refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
      ConcreteCategory.hom_ext _ _ fun ⟨b, t, κ⟩ => ?_)
    refine congrArg (fun y => (φ.1 n τ).app Δ y) (Prod.ext ?_ (Prod.ext rfl ?_))
    · show (P.map (𝟙 _)).app Δ ((P.obj (f.obj τ.left)).map (𝟙 Δ) b) = b
      rw [P.map_id, (P.obj (f.obj τ.left)).map_id]
      rfl
    · show K.map (𝟙 Δ) κ = κ
      rw [K.map_id]
      rfl

end coherentRan

end HigherCat
