/-
The contexts are sharp over the finite sets of their objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Renumbering

/-!
# Renumbering of contexts

Strings of contexts are renumbered along isomorphisms of strings of finite sets. So the nerve of the
contexts is sharp over the nerve of the groupoid of finite sets.

## Main definitions

* `Context.renumber`: a family of contexts with other numbers of the objects.

## Main results

* `isSharp_numbersNerve`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

namespace Context

variable {k : Type u} [Field k] {X Y Z : Context k} {S T U : Numbers}

/-- A context with other numbers of its objects. -/
abbrev renumberObj (X : Context k) (r : S ⟶ X.objects) : Context k :=
  ⟨S, (WittContext.reindex (Equiv.toFun r)).obj X.toWittContext⟩

/-- A morphism of contexts with other numbers of the objects. -/
abbrev renumberHom (r : S ⟶ X.objects) (r' : T ⟶ Y.objects) (σ : S ⟶ T) (f : X ⟶ Y)
    (h : σ ≫ r' = r ≫ f.1) : renumberObj X r ⟶ renumberObj Y r' :=
  ⟨σ, restrictHom f (r' := Equiv.toFun (σ ≫ r')) (congrArg Equiv.toFun h.symm)⟩

theorem renumberHom_congr {r : S ⟶ X.objects} {r' : T ⟶ Y.objects} {σ σ' : S ⟶ T} {f f' : X ⟶ Y}
    (hσ : σ = σ') (hf : f = f') (h : σ ≫ r' = r ≫ f.1) (h' : σ' ≫ r' = r ≫ f'.1) :
    renumberHom r r' σ f h = renumberHom r r' σ' f' h' := by
  subst hσ hf
  rfl

theorem renumberHom_id (r : S ⟶ X.objects) (h : 𝟙 S ≫ r = r ≫ (𝟙 X : X ⟶ X).1) :
    renumberHom r r (𝟙 S) (𝟙 X) h = 𝟙 _ :=
  Sigma.ext rfl (heq_of_eq (restrictHom_id rfl))

theorem renumberHom_comp {r : S ⟶ X.objects} {r' : T ⟶ Y.objects} {r'' : U ⟶ Z.objects}
    {σ : S ⟶ T} {τ : T ⟶ U} {f : X ⟶ Y} {g : Y ⟶ Z} (h : σ ≫ r' = r ≫ f.1)
    (h' : τ ≫ r'' = r' ≫ g.1) (h'' : (σ ≫ τ) ≫ r'' = r ≫ (f ≫ g).1) :
    renumberHom r r'' (σ ≫ τ) (f ≫ g) h'' =
      renumberHom r r' σ f h ≫ renumberHom r' r'' τ g h' := by
  have h₁ : Equiv.toFun f.1 ∘ Equiv.toFun r = Equiv.toFun (σ ≫ r') := congrArg Equiv.toFun h.symm
  have h₂ : Equiv.toFun g.1 ∘ Equiv.toFun r' = Equiv.toFun (τ ≫ r'') := congrArg Equiv.toFun h'.symm
  have e : Equiv.toFun g.1 ∘ Equiv.toFun (σ ≫ r') = Equiv.toFun ((σ ≫ τ) ≫ r'') :=
    congrArg (fun a => Equiv.toFun (σ ≫ a)) h'.symm
  exact Sigma.ext rfl (heq_of_eq ((restrictHom_comp f g h₁ e (congrArg Equiv.toFun h''.symm)).trans
    (congrArg (restrictHom f h₁ ≫ ·) (reindex_map_restrictHom g (Equiv.toFun σ) h₂ e).symm)))

theorem restrictHom_renumberHom {r : S ⟶ X.objects} {r' : T ⟶ Y.objects} {σ : S ⟶ T} {f : X ⟶ Y}
    (h : σ ≫ r' = r ≫ f.1) {n : ℕ} {a : Fin (n + 1) → Fin (S.last + 1)}
    {a' : Fin (n + 1) → Fin (T.last + 1)} (ha : Equiv.toFun σ ∘ a = a')
    (h' : Equiv.toFun f.1 ∘ Equiv.toFun r ∘ a = Equiv.toFun r' ∘ a') :
    restrictHom (renumberHom r r' σ f h) ha = restrictHom f h' := by
  subst ha
  exact (Category.comp_id _).trans (reindex_map_restrictHom f a (congrArg Equiv.toFun h.symm) h')

variable {I : Type*} [Category* I]

/-- A family of contexts with other numbers of the objects. -/
def renumber (c : I ⥤ Context k) {s : I ⥤ Numbers} (r : s ⟶ c ⋙ numbers) : I ⥤ Context k where
  obj i := renumberObj (c.obj i) (r.app i)
  map f := renumberHom _ _ (s.map f) (c.map f) (r.naturality f)
  map_id i := (renumberHom_congr (X := c.obj i) (Y := c.obj i) (s.map_id i) (c.map_id i) _
    (Category.id_comp (r.app i))).trans (renumberHom_id (r.app i) (Category.id_comp (r.app i)))
  map_comp {i j l} f g := (renumberHom_congr (X := c.obj i) (Y := c.obj l) (s.map_comp f g)
    (c.map_comp f g) _ (by rw [← s.map_comp, ← c.map_comp]; exact r.naturality _)).trans
      (renumberHom_comp (r.naturality f) (r.naturality g) _)

theorem renumber_id (c : I ⥤ Context k) : renumber c (𝟙 (c ⋙ numbers)) = c :=
  CategoryTheory.Functor.ext (F := renumber c (𝟙 (c ⋙ numbers))) (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

theorem renumber_renumber (c : I ⥤ Context k) {s s' : I ⥤ Numbers} (r : s ⟶ c ⋙ numbers)
    (r' : s' ⟶ s) : renumber (s := s') (renumber c r) r' = renumber c (r' ≫ r) :=
  CategoryTheory.Functor.ext (F := renumber (s := s') (renumber c r) r') (fun _ => rfl)
    fun i j f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      have h : Equiv.toFun (s.map f) ∘ Equiv.toFun (r'.app i) = Equiv.toFun (s'.map f ≫ r'.app j) :=
        congrArg Equiv.toFun (r'.naturality f).symm
      exact Sigma.ext rfl (heq_of_eq (restrictHom_renumberHom (r.naturality f) h
        (congrArg Equiv.toFun ((r' ≫ r).naturality f).symm)))

variable (k) in
/-- Strings of contexts are renumbered. -/
def renumbering : Renumbering (numbersNerve k) where
  act x _ _ hx r := renumber x (r ≫ eqToHom (congrArg ULift.down hx).symm)
  app_act _ _ _ _ _ := rfl
  act_id x s hx := by
    have h : x ⋙ numbers = s := congrArg ULift.down hx
    subst h
    exact (congrArg (renumber x) (Category.comp_id _)).trans (renumber_id x)
  act_act x s _ _ hx r r' := by
    have h : x ⋙ numbers = s := congrArg ULift.down hx
    subst h
    exact (renumber_renumber x (r ≫ 𝟙 _) (r' ≫ 𝟙 _)).trans (congrArg (renumber x) (by simp))
  map_act θ x s _ hx r hx' := by
    have h : x ⋙ numbers = s := congrArg ULift.down hx
    subst h
    rfl

end Context

/-- The nerve of the contexts is sharp over the nerve of the finite sets. -/
theorem isSharp_numbersNerve (k : Type u) [Field k] :
    CobordismProgram.Descent.IsSharp (Context.numbersNerve k) :=
  (Context.renumbering k).isSharp

end FurtherProofs.MultifusionClassification
