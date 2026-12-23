import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.FiniteStages.Basic

/-!
# The values of a finitary functor as nerves of finite stages

A map of formal coproducts maps finite stages, and the value of a stage is natural, so that the
nerves of the stages form a functor with a natural map to the values; it is a weak equivalence
for a finitary functor.

## Main definitions and results

* `InfinityCat.FiniteStages.stagesNerve`, `InfinityCat.FiniteStages.totals`
* `InfinityCat.FiniteStages.IsFinitary.isWeakEquivalence_totals`
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.FiniteStages

variable {C : Type v} [Category.{w} C] (G : FormalCoproduct.{u} C ⥤ Type u)
  {X Y Z : FormalCoproduct.{u} C}

/-- The image of a stage under a map of formal coproducts. -/
abbrev Stage.push (f : X ⟶ Y) (e : Stage G X) : Stage G Y :=
  ⟨e.arity, f.f ∘ e.label, G.map (restrictHom f e.label) e.value⟩

/-- A map of formal coproducts maps stages. -/
def pushFunctor (f : X ⟶ Y) : Stage G X ⥤ Stage G Y where
  obj e := e.push G f
  map {e e'} g := ⟨g.φ, congrArg (f.f ∘ ·) g.comm, by
    change _ = G.map (restrictHom f e'.label) e'.value
    change G.map _ (G.map (restrictHom f e.label) e.value) = _
    rw [← g.map_value, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      restrictMap_restrictHom f g.φ g.comm]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem Stage.push_id (e : Stage G X) : e.push G (𝟙 X) = e := by
  obtain ⟨m, s, u⟩ := e
  exact congrArg (Stage.mk m s) (Functor.map_id_apply G _ u)

theorem Stage.push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (e : Stage G X) :
    e.push G (f ≫ g) = (e.push G f).push G g := by
  obtain ⟨m, s, u⟩ := e
  refine congrArg (Stage.mk m (g.f ∘ f.f ∘ s)) ((congrArg (fun h => G.map h u) ?_).trans
    (Functor.map_comp_apply G (restrictHom f s) (restrictHom g (f.f ∘ s)) u))
  rfl

theorem φ_conj {a b c d : Stage G X} (h₁ : a = b) (g : b ⟶ c) (h₂ : c = d) (i : Label a.arity) :
    (eqToHom h₁ ≫ g ≫ eqToHom h₂).φ i = ⟨Fin.cast (congrArg Stage.arity h₂)
      (g.φ ⟨Fin.cast (congrArg Stage.arity h₁) i.down⟩).down⟩ := by
  subst h₁ h₂
  rfl

theorem pushFunctor_id (X : FormalCoproduct.{u} C) : pushFunctor G (𝟙 X) = 𝟭 (Stage G X) :=
  CategoryTheory.Functor.ext (fun e => Stage.push_id G e) fun e e' g => Stage.hom_ext <| by
    funext i
    exact (φ_conj G (Stage.push_id G e) g (Stage.push_id G e').symm i).symm

theorem pushFunctor_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushFunctor G (f ≫ g) = pushFunctor G f ⋙ pushFunctor G g :=
  CategoryTheory.Functor.ext (fun e => Stage.push_comp G f g e) fun e e' h => Stage.hom_ext <| by
    funext i
    exact (φ_conj G (Stage.push_comp G f g e) ((pushFunctor G g).map ((pushFunctor G f).map h))
      (Stage.push_comp G f g e').symm i).symm

/-- The categories of stages form a functor. -/
def stages : FormalCoproduct.{u} C ⥤ Cat.{u, u} where
  obj X := Cat.of (Stage G X)
  map f := (pushFunctor G f).toCatHom
  map_id X := congrArg Functor.toCatHom (pushFunctor_id G X)
  map_comp f g := congrArg Functor.toCatHom (pushFunctor_comp G f g)

/-- The nerves of the categories of stages. -/
abbrev stagesNerve : FormalCoproduct.{u} C ⥤ SSet.{u} :=
  stages G ⋙ nerveFunctor

theorem Stage.total_push (f : X ⟶ Y) (e : Stage G X) : (e.push G f).total = G.map f e.total := by
  rw [Stage.total, Stage.total, ← Functor.map_comp_apply, ← Functor.map_comp_apply, restrictHom_ι]

/-- The value of a chain of stages. -/
def totalsApp (X : FormalCoproduct.{u} C) :
    (stagesNerve G).obj X ⟶ HigherCat.discrete.obj (G.obj X) where
  app n := ↾fun c => (c.obj 0).total
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact (Stage.total_eq_of_hom (c.map (homOfLE (Fin.zero_le _)))).symm

/-- The values of the chains of stages form a natural map to the values of the functor. -/
def totals : stagesNerve G ⟶ G ⋙ HigherCat.discrete where
  app X := totalsApp G X
  naturality X Y f := by
    ext n c
    exact Stage.total_push G f _

/-- The chain constant at a stage. -/
def constChain (K : G.obj X → Stage G X) :
    HigherCat.discrete.obj (G.obj X) ⟶ (stagesNerve G).obj X where
  app _ := ↾fun x => (Functor.const _).obj (K x)
  naturality _ _ _ := rfl

/-- For a finitary functor the nerve of the stages is weakly equivalent to the values. -/
theorem IsFinitary.isWeakEquivalence_totals {G : FormalCoproduct.{u} C ⥤ Type u}
    (hG : IsFinitary G) (X : FormalCoproduct.{u} C) :
    HigherCat.IsWeakEquivalence ((totals G).app X) := by
  obtain ⟨K, hK, R, ⟨η⟩, hR⟩ := hG.exists_homotopyInverse (X := X)
  let L : Stage G X ⥤ Stage G X :=
    { obj := fun e => K e.total
      map := fun f => eqToHom (congrArg K (Stage.total_eq_of_hom f))
      map_id := fun _ => rfl
      map_comp := fun _ _ => (eqToHom_trans _ _).symm }
  obtain ⟨θ⟩ := hR L fun _ => rfl
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (constChain G K) ?_ ?_
  · have e : (totals G).app X ≫ constChain G K = nerveMap L := by
      ext n c
      refine CategoryTheory.Functor.ext (fun i => ?_) fun i j g => ?_
      · exact congrArg K (Stage.total_eq_of_hom (c.map (homOfLE (Fin.zero_le i))))
      · change eqToHom rfl = _ ≫ eqToHom (congrArg K (Stage.total_eq_of_hom (c.map g))) ≫ _
        exact ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm
    rw [e]
    exact (HigherCat.homotopyClass_nerveMap_eq θ).trans
      (HigherCat.homotopyClass_nerveMap_eq η).symm
  · refine congrArg HigherCat.HomotopyClass.mk ?_
    ext n x
    exact hK x

end InfinityCat.FiniteStages
