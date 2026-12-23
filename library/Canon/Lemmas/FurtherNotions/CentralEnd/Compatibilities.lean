import Canon.Lemmas.FurtherNotions.CentralEnd.Lift

/-!
# Compatibilities along the identity

A compatibility of two central functors along the identity of a linear Gray category is a monoidal
isomorphism between the braided functors that they give to the central endomorphisms.

## Main definitions

* `FurtherNotions.CentralEnd.compatEquiv`
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion FurtherProofs.MultifusionClassification

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {J J' : D.CentralFunctor E}

/-- The components of a compatibility along the identity commute with the half-braidings. -/
theorem compat_comm (c : LinearGrayCat.CentralFunctor.Compat (𝟙 D) J J') (e : E) {i j : ι}
    (x : D.hom i j) :
    (D.actRight x).map ((c.iso i).hom.app e) ≫ (J'.halfBraiding e x).hom =
      (J.halfBraiding e x).hom ≫ (D.actLeft x).map ((c.iso j).hom.app e) := by
  refine ((Category.id_comp _).symm.trans (c.halfBraiding e x).symm).trans ?_
  exact congrArg ((J.halfBraiding e x).hom ≫ ·) (Category.id_comp _)

/-- The isomorphism between functors to central endomorphisms that a compatibility gives. -/
def compatIso (c : LinearGrayCat.CentralFunctor.Compat (𝟙 D) J J') : J.lift ≅ J'.lift :=
  NatIso.ofComponents (fun e => CentralEnd.isoMk (fun i => (c.iso i).app e) (compat_comm c e))
    fun a => CentralEnd.hom_ext fun i => (c.iso i).hom.naturality a

/-- The isomorphism of a compatibility is monoidal. -/
theorem isMonoidal_compatIso (c : LinearGrayCat.CentralFunctor.Compat (𝟙 D) J J') :
    NatTrans.IsMonoidal (compatIso c).hom where
  unit := CentralEnd.hom_ext fun i => by
    have := c.isMonoidal i
    refine Eq.trans ?_ (NatTrans.IsMonoidal.unit (τ := (c.iso i).hom))
    refine congrArg (· ≫ (c.iso i).hom.app _) ?_
    exact (Category.id_comp _).symm
  tensor e e' := CentralEnd.hom_ext fun i => by
    have := c.isMonoidal i
    refine Eq.trans ?_ (NatTrans.IsMonoidal.tensor (τ := (c.iso i).hom) e e')
    refine congrArg (· ≫ (c.iso i).hom.app _) ?_
    exact (Category.id_comp _).symm

/-- **Compatibilities along the identity** are monoidal isomorphisms between the functors to the
central endomorphisms. -/
def compatEquiv : LinearGrayCat.CentralFunctor.Compat (𝟙 D) J J' ≃
    {e : J.lift ≅ J'.lift // NatTrans.IsMonoidal e.hom} where
  toFun c := ⟨compatIso c, isMonoidal_compatIso c⟩
  invFun e :=
    { iso := fun i => Functor.isoWhiskerRight e.1 (LinearGrayCat.CentralEnd.eval i)
      isMonoidal := fun i =>
        { unit := by
            have := e.2
            refine Eq.trans ?_ (congrArg (LinearGrayCat.CentralEnd.Hom.app · i)
              (NatTrans.IsMonoidal.unit (τ := e.1.hom)))
            refine congrArg (· ≫ (e.1.hom.app _).app i) ?_
            exact Category.id_comp _
          tensor := fun a b => by
            have := e.2
            refine Eq.trans ?_ (congrArg (LinearGrayCat.CentralEnd.Hom.app · i)
              (NatTrans.IsMonoidal.tensor (τ := e.1.hom) a b))
            refine congrArg (· ≫ (e.1.hom.app _).app i) ?_
            exact Category.id_comp _ }
      halfBraiding := fun a i j x => by
        refine ((congrArg ((J.halfBraiding a x).hom ≫ ·) (Category.id_comp _)).trans ?_).trans
          (Category.id_comp _).symm
        exact ((e.1.hom.app a).comm x).symm }
  left_inv c := LinearGrayCat.CentralFunctor.Compat.ext (funext fun i => Iso.ext rfl)
  right_inv e := Subtype.ext (Iso.ext rfl)

end FurtherNotions.CentralEnd
