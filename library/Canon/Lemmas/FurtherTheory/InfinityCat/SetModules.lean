import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleActions
import Canon.Lemmas.FurtherTheory.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant

/-!
# Modules over a set, for the disjoint union

In sets with the disjoint union as tensor product every set `X` is a commutative algebra in one
way, and a map of sets is a map of algebras.  In the module `X` over itself a scalar `x` carries
the element of the empty set to `x`.

## Main definitions and results

* `InfinityCat.FurtherTheory.SetModules.algebra`
* `InfinityCat.FurtherTheory.SetModules.exists_edge`
* `InfinityCat.FurtherTheory.SetModules.carries_regularModule_iff`
* `InfinityCat.FurtherTheory.SetModules.eq_transformation_of_carries`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.FurtherTheory.SetModules

variable {X Y : Type}

/-- The constant families at a set. -/
abbrev constants (X : Type) : FinPtd.{1} ⥤ TypeFam :=
  TypeFam.constFam (𝟭 _) X

/-- They are a map of operads. -/
theorem isOperadMap_constants (X : Type) :
    IsOperadMap (𝟙 NFin.{1}) TypeFam.proj (nerveMap (constants X)) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge TypeFam.proj) (nerveMap_app_mk₁ (constants X) α)).mpr
    (TypeFam.isCoCartesianEdge_of_bijective _ fun ⟨j, x⟩ => ?_)
  obtain ⟨i, hi, hi'⟩ := he.1 j
  refine ⟨⟨i, x⟩, congrArg (Option.map fun j => (⟨j, x⟩ : Σ _ : Fin n.card, X)) hi, ?_⟩
  rintro ⟨i', x'⟩ h
  obtain ⟨j', hj', h'⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
  obtain rfl : x' = x := eq_of_heq h'
  exact congrArg (fun k => (⟨k, x'⟩ : Σ _ : Fin m.card, X)) (hi' i' hj')

/-- A set as a commutative algebra for the disjoint union. -/
noncomputable def algebra (X : Type) :
    (operadAlgebras (𝟙 NFin.{1}) TypeFam.proj : SSet.{1}) _⦋0⦌ :=
  algebraOfOperadMap (isOperadMap_constants X)

/-- A map of sets, on constant families. -/
def transformation (φ : X → Y) : constants X ⟶ constants Y where
  app _ := ⟨(some, fun x => some ⟨x.1, φ x.2⟩), fun _ => rfl⟩
  naturality m n α := TypeFam.hom_ext (funext fun _ => Option.bind_fun_some _) (funext fun x => by
    change ((α x.1).map fun i => (⟨i, x.2⟩ : Σ _ : Fin n.card, X)).bind
      (fun y => some (⟨y.1, φ y.2⟩ : Σ _ : Fin n.card, Y)) =
        (α x.1).map fun i => (⟨i, φ x.2⟩ : Σ _ : Fin n.card, Y)
    cases α x.1 <;> rfl)

/-- It lies over the identities of pointed finite sets. -/
theorem nerveHomotopy_transformation_comp (φ : X → Y) :
    nerveHomotopy (transformation φ) ≫ TypeFam.proj = fst NFin.{1} Δ[1] ≫ 𝟙 _ := by
  have he : transformationFunctor (transformation φ) ⋙ TypeFam.index =
      CategoryTheory.Prod.snd (Fin 2) FinPtd.{1} := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, a⟩
      fin_cases i <;> rfl
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨g, f⟩
      fin_cases i <;> fin_cases j
      · exact heq_of_eq (funext fun _ => rfl)
      · exact heq_of_eq (Category.id_comp f)
      · exact absurd (leOfHom g) (not_le.2 Fin.zero_lt_one)
      · exact heq_of_eq (funext fun _ => rfl)
  ext Δ σ
  exact congrArg
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1 ⋙ ·) he

/-- **A map of sets is a map of algebras.** -/
theorem exists_edge (φ : X → Y) :
    ∃ f : Edge (algebra X) (algebra Y), ∀ n : FinPtd.{1},
      (algebraEval TypeFam.proj).app _ (f.edge, NFin.{1}.σ 0 (nerveEquiv.symm n)) =
        ComposableArrows.mk₁ ((transformation φ).app n) := by
  obtain ⟨f, hf⟩ := _root_.FurtherTheory.SectionEdges.exists_edge_of_cylinder TypeFam.proj (𝟙 _) _
    (nerveHomotopy (transformation φ)) (nerveHomotopy_transformation_comp φ) (algebra X)
    (algebra Y) (congrArg (homVertexEquiv _ _) (ι₀_nerveHomotopy _))
    (congrArg (homVertexEquiv _ _) (ι₁_nerveHomotopy _))
  refine ⟨f, fun n => (hf _).trans ?_⟩
  rw [← component_nerveHomotopy, SSet.yonedaEquiv_comp]
  exact congrArg ((nerveHomotopy (transformation φ)).app (op ⦋1⦌)) (Prod.ext
    (congrArg (fun g => NFin.{1}.map (Quiver.Hom.op g) (nerveEquiv.symm n))
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) rfl)

/-- The values of a set as a module over itself are constant families. -/
theorem valueEdge_regularModule {x y : MarkedPointed.{1}} (g : x ⟶ y) :
    valueEdge (regularModule TypeFam.proj (algebra X)) g =
      ComposableArrows.mk₁ ((constants X).map g.right) := by
  have h := congrArg (fun F : NFin.{1} ⟶ nerve TypeFam => F.app (op ⦋1⦌)
    (semiInertArrows.target.app _ ((nerveMap MarkedPointed.toArrows).app (op ⦋1⦌)
      (ComposableArrows.mk₁ g)))) (algebraSection_algebraOfOperadMap (isOperadMap_constants X))
  refine h.trans ?_
  have h₁ := nerveMap_app_mk₁ MarkedPointed.toArrows g
  have h₂ := nerveMap_app_mk₁ (ObjectProperty.ι _ ⋙ Arrow.rightFunc) (MarkedPointed.toArrows.map g)
  have h₃ := nerveMap_app_mk₁ (constants X) g.right
  exact (congrArg (fun z => (nerveMap (constants X)).app (op ⦋1⦌)
    (semiInertArrows.target.app (op ⦋1⦌) z)) h₁).trans
      ((congrArg ((nerveMap (constants X)).app (op ⦋1⦌)) h₂).trans h₃)

/-- **The action of a set on itself.**  A scalar and an element of the module `X` over itself, both
with parameters in a family `T`, have the product that adds them. -/
theorem carries_regularModule_iff {T : TypeFam} {a m m' : T ⟶ (constants X).obj (FinPtd.of 1)} :
    Carries (regularModule TypeFam.proj (algebra X)) (ComposableArrows.mk₁ a)
        (ComposableArrows.mk₁ m) (ComposableArrows.mk₁ m') ↔
      ∃ z : T ⟶ (constants X).obj (FinPtd.of 2), z ≫ (constants X).map (FinPtd.rho 2 0) = m ∧
        z ≫ (constants X).map (FinPtd.rho 2 1) = a ∧ z ≫ (constants X).map (FinPtd.fold 2) = m' := by
  unfold Carries
  rw [valueEdge_regularModule, valueEdge_regularModule, valueEdge_regularModule]
  constructor
  · rintro ⟨z, h₀, h₁, h₂⟩
    obtain ⟨f, rfl, k₀⟩ := isComposite_mk₁_iff.1 h₀
    obtain ⟨f₁, e₁, k₁⟩ := isComposite_mk₁_iff.1 h₁
    obtain ⟨f₂, e₂, k₂⟩ := isComposite_mk₁_iff.1 h₂
    obtain rfl := mk₁_injective e₁
    obtain rfl := mk₁_injective e₂
    exact ⟨f, k₀, k₁, k₂⟩
  · rintro ⟨f, h₀, h₁, h₂⟩
    exact ⟨_, isComposite_mk₁_iff.2 ⟨f, rfl, h₀⟩, isComposite_mk₁_iff.2 ⟨f, rfl, h₁⟩,
      isComposite_mk₁_iff.2 ⟨f, rfl, h₂⟩⟩

/-- The underlying object of a set as a module over itself is the set. -/
theorem forget_regularModule (X : Type) :
    (commutativeModules.forget TypeFam.proj).app _ (regularModule TypeFam.proj (algebra X)).1.1 =
      ComposableArrows.mk₀ ((constants X).obj (FinPtd.of 1)) := by
  refine (congrArg ((algebraSection TypeFam.proj (algebra X)).app _) (ComposableArrows.ext₀
    (congrArg (fun s : ComposableArrows FinPtd.{1} 0 => s.obj 0)
      (yonedaEquiv_const (NFin.pt.{1} 1))))).trans ?_
  refine (congrArg (fun F : NFin.{1} ⟶ nerve TypeFam => F.app (op ⦋0⦌) (NFin.pt 1))
    (algebraSection_algebraOfOperadMap (isOperadMap_constants X))).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- A map `u` is `φ` if it carries products in the module `X` over itself to the products in `Y`
with the images of the scalars under `φ`. -/
theorem eq_transformation_of_carries {φ : X → Y}
    {u : (constants X).obj (FinPtd.of 1) ⟶ (constants Y).obj (FinPtd.of 1)}
    (h : ∀ {T : TypeFam} (a m m' : T ⟶ (constants X).obj (FinPtd.of 1)),
      Carries (regularModule TypeFam.proj (algebra X)) (ComposableArrows.mk₁ a)
          (ComposableArrows.mk₁ m) (ComposableArrows.mk₁ m') →
        Carries (regularModule TypeFam.proj (algebra Y))
          (ComposableArrows.mk₁ (a ≫ (transformation φ).app _)) (ComposableArrows.mk₁ (m ≫ u))
          (ComposableArrows.mk₁ (m' ≫ u))) :
    u = (transformation φ).app _ := by
  -- the scalar given by the identity, with the element of the empty set
  let i : FinPtd.of.{1} 1 ⟶ FinPtd.of 2 := fun _ => some (1 : Fin 2)
  have h₁ : i ≫ FinPtd.rho 2 1 = 𝟙 _ := by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    rfl
  have h₂ : i ≫ FinPtd.fold 2 = 𝟙 _ := by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    rfl
  obtain ⟨z, -, hz, hz'⟩ := carries_regularModule_iff.1 (h (𝟙 _) _ (𝟙 _)
    (carries_regularModule_iff.2 ⟨(constants X).map i, rfl, by rw [← Functor.map_comp, h₁,
      CategoryTheory.Functor.map_id], by
      rw [← Functor.map_comp, h₂, CategoryTheory.Functor.map_id]⟩))
  rw [Category.id_comp] at hz hz'
  have key {α β : Type} {o : Option α} {f g : α → Option β} {c : β} (h : o.bind f = some c)
      (hfg : ∀ y, f y = some c → g y = some c) : o.bind g = some c := by
    obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨y, hy, hfg y hy'⟩
  rw [← hz']
  refine TypeFam.hom_ext (funext fun j => key (congrFun (congrArg (fun f => f.1.1) hz) j)
    fun _ _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    (funext fun x => key (congrFun (congrArg (fun f => f.1.2) hz) x) fun y hy => ?_)
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 hy
  exact congrArg some ((congrArg (fun i => (⟨i, y.2⟩ : Σ _ : Fin 1, Y))
    (Subsingleton.elim (α := Fin 1) 0 l)).trans hl)

end InfinityCat.FurtherTheory.SetModules
