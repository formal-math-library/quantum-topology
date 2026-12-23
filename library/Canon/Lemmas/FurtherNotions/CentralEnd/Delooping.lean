import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingGrayCat
import Canon.Lemmas.FurtherNotions.CentralEnd.Lift

/-!
# Central functors to the delooping of a braided fusion category

The delooping of a braided fusion category `C` has one object past which the half-braidings of
central endomorphisms are identities.  So central functors from a braided category `E` to it are
the braided functors from `E` to the words of `C` with transparent values: the braided categories
over `E` of Drinfeld, Gelaki, Nikshych and Ostrik.

## Main definitions

* `FurtherNotions.CentralEnd.equivDelooping`: this bijection.

## Main results

* `FurtherNotions.CentralEnd.ext_delooping`: a central functor to a delooping is determined by its
  braided functor to the words.
-/

universe w u v₁ u₁

open CategoryTheory MonoidalCategory HigherFusion DouglasReutter

namespace FurtherNotions.CentralEnd

variable {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [TensorCat.IsFusion k C] [BraidedCategory C]
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E]

/-- The half-braidings of a central functor to a delooping are identities. -/
theorem halfBraiding_delooping (J : (Delooping.grayCat k C).CentralFunctor E) (e : E)
    (x : (Delooping.grayCat k C).hom 0 0) : (J.halfBraiding e x).hom = 𝟙 ((J.fn 0).obj e) :=
  eq_of_heq ((J.obj e).halfBraiding_unit 0)

/-- A central functor to a delooping is determined by its braided functor to the words. -/
theorem ext_delooping {J J' : (Delooping.grayCat k C).CentralFunctor E} (h : J.fn 0 = J'.fn 0)
    (hb : HEq (J.braided 0) (J'.braided 0)) : J = J' := by
  have hJ := halfBraiding_delooping J
  have hJ' := halfBraiding_delooping J'
  obtain ⟨fn, _⟩ := J
  obtain ⟨fn', _⟩ := J'
  obtain rfl : fn = fn' := funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact h
  refine ext_centralFunctor rfl (heq_of_eq (funext fun i => ?_)) (heq_of_eq ?_)
  · obtain rfl := Subsingleton.elim i 0
    exact eq_of_heq hb
  · funext e i j x
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact Iso.ext ((hJ e x).trans (hJ' e x).symm)

variable (k C) in
/-- The endomorphisms of the unit as words. -/
def ofEndUnit : (Delooping.grayCat k C).EndUnit 0 ⥤ SignedWord C := 𝟭 (SignedWord C)

noncomputable instance : (ofEndUnit k C).Monoidal :=
  inferInstanceAs (𝟭 ((Delooping.grayCat k C).EndUnit 0)).Monoidal

noncomputable instance : (ofEndUnit k C).Braided where
  braided u v := by
    have h := Functor.LaxBraided.braided (F := Delooping.toEndUnit k C 0) u v
    exact (Category.id_comp _).trans (((Category.comp_id _).symm.trans h.symm).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

variable (k C E) in
/-- Central functors to the delooping of a braided fusion category are the braided linear functors
to its words with transparent values. -/
noncomputable def equivDelooping : (Delooping.grayCat k C).CentralFunctor E ≃
    {F : (F : E ⥤ SignedWord C) × F.Braided //
      F.1.Additive ∧ F.1.Linear k ∧ ∀ e, TensorCat.mugerCenter (SignedWord C) (F.1.obj e)} where
  toFun J := ⟨⟨J.fn 0 ⋙ ofEndUnit k C, inferInstance⟩, ⟨(J.linear 0).1.map_add⟩,
    ⟨fun f r => (J.linear 0).2.map_smul f r⟩, fun e => Delooping.mugerCenter_app (J.obj e)⟩
  invFun F := have := F.1.2; have := F.2.1; have := F.2.2.1; Delooping.centralFunctor F.1.1 F.2.2.2
  left_inv _ := ext_delooping rfl (heq_of_eq (Functor.Braided.toMonoidal_injective _
    (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext
      ((Category.id_comp _).trans (Category.id_comp _))
      (funext₂ fun _ _ => (Category.id_comp _).trans (Category.id_comp _))))))
  right_inv _ := Subtype.ext (Sigma.ext rfl (heq_of_eq (Functor.Braided.toMonoidal_injective _
    (Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext
      ((Category.id_comp _).trans (Category.id_comp _))
      (funext₂ fun _ _ => (Category.id_comp _).trans (Category.id_comp _)))))))

end FurtherNotions.CentralEnd
