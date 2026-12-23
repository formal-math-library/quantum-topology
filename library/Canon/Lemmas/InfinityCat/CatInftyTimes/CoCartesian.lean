import Canon.InfinityCat.CartesianOperad
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# The Cartesian operad is coCartesian over pointed finite sets

Over a map `α` of pointed finite sets a family `(X_i)` goes by the projections to the family of
the products of the `X_i` with `α i = j`, and composition with that morphism is a bijection of
mapping objects.  The mapping objects are Kan complexes, so the Cartesian operad is a coCartesian
fibration over `N(Fin_*)`: the tensor product of infinity-categories is their product.

See more: Lurie, *Higher algebra*, Notation 4.8.1.2.

## Main results

* `InfinityCat.CatFamily.kanComplex_sHom`: the mapping objects are Kan complexes.
* `InfinityCat.CatFamily.isStrictlyCoCartesian_collect`: the projections to the products are
  strictly coCartesian.
* `InfinityCat.CatInftyTimes.isCoCartesianFibration_proj`: the coCartesian fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- A product of Kan complexes is a Kan complex. -/
instance kanComplex_piObject {ι : Type} (X : ι → SSet.{u}) [∀ i, KanComplex (X i)] :
    KanComplex (piSSet X) :=
  kanComplex_piSSet X

namespace CatFamily

variable {X Y : CatFamily.{u}}

/-- The product of the spaces of operations over a map of pointed finite sets. -/
abbrev operationSpace (X Y : CatFamily.{u}) (α : Fin X.card → Option (Fin Y.card)) : SSet.{u} :=
  piSSet fun j => (core (sHom (X.inputs α j) (Y.member j)) : SSet.{u})

/-- The simplices of the mapping object over a map of pointed finite sets. -/
def operationSpaceIncl (α : Fin X.card → Option (Fin Y.card)) :
    operationSpace X Y α ⟶ sHom X Y where
  app _ := ↾fun s => ⟨α, s⟩
  naturality _ _ _ := rfl

/-- The inclusion of the spaces of operations is injective. -/
theorem operationSpaceIncl_app_injective (α : Fin X.card → Option (Fin Y.card))
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((operationSpaceIncl (Y := Y) α).app d) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- The mapping objects of families of infinity-categories are Kan complexes. -/
instance kanComplex_sHom (X Y : CatFamily.{u}) : KanComplex (sHom X Y) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  let α := (SSet.yonedaEquiv (f j₀ hj₀)).1
  have happ : ∀ j hj (d : SimplexCategoryᵒᵖ) (t : (Δ[n] : SSet.{u}).obj d),
      ((f j hj).app d t).1 = (SSet.yonedaEquiv (f j hj)).1 := fun j hj d t => by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (f j hj)]
    rfl
  have hα : ∀ j hj, (SSet.yonedaEquiv (f j hj)).1 = α := by
    intro j hj
    rcases n with - | n
    · have key : ∀ i j j₀ : Fin 2, j ≠ i → j₀ ≠ i → j = j₀ := by decide
      obtain rfl := key i j j₀ hj hj₀
      rfl
    · rcases lt_trichotomy j j₀ with h | rfl | h
      · have e := congrArg (fun φ : Δ[n] ⟶ sHom X Y => (SSet.yonedaEquiv φ).1)
          (hf j j₀ hj hj₀ h)
        exact ((happ j hj _ _).symm.trans e).trans (happ j₀ hj₀ _ _)
      · rfl
      · have e := congrArg (fun φ : Δ[n] ⟶ sHom X Y => (SSet.yonedaEquiv φ).1)
          (hf j₀ j hj₀ hj h)
        exact ((happ j hj _ _).symm.trans e.symm).trans (happ j₀ hj₀ _ _)
  have key : ∀ (d : SimplexCategoryᵒᵖ) (x : (mapObj X Y).obj d), x.1 = α →
      ∃ s, (operationSpaceIncl α).app d s = x := by
    rintro d ⟨β, s⟩ (rfl : β = α)
    exact ⟨s, rfl⟩
  choose lift hlift using key
  let f' : ∀ j, j ≠ i → ((Δ[n] : SSet.{u}) ⟶ operationSpace X Y α) := fun j hj =>
    { app := fun d => ↾fun t => lift d ((f j hj).app d t) ((happ j hj d t).trans (hα j hj))
      naturality := fun d d' g => by
        ext t
        refine operationSpaceIncl_app_injective α d' ?_
        refine (hlift d' _ _).trans (Eq.trans ?_
          (NatTrans.naturality_apply (operationSpaceIncl α) g _).symm)
        exact (NatTrans.naturality_apply (f j hj) g t).trans
          (congrArg ((sHom X Y).map g) (hlift d _ _).symm) }
  have hf' : ∀ j hj, f' j hj ≫ operationSpaceIncl α = f j hj := fun j hj => by
    ext d t
    exact hlift d _ _
  have : ∀ j, KanComplex (core (sHom (X.inputs α j) (Y.member j)) : SSet.{u}) :=
    fun j => kanComplex_core_of_innerHorns _
  have : ∀ d, Mono ((operationSpaceIncl (X := X) (Y := Y) α).app d) := fun d =>
    (mono_iff_injective _).2 (operationSpaceIncl_app_injective α d)
  have : Mono (operationSpaceIncl (X := X) (Y := Y) α) := NatTrans.mono_of_mono_app _
  have hf'' : horn.IsCompatible f' := by
    rcases n with - | n
    · trivial
    · intro j k hj hk hjk
      rw [← cancel_mono (operationSpaceIncl α), Category.assoc, Category.assoc, hf', hf']
      exact hf j k hj hk hjk
  obtain ⟨φ, hφ⟩ := KanComplex.iff.1 inferInstance f' hf''
  exact ⟨φ ≫ operationSpaceIncl α, fun j hj => by rw [← Category.assoc, hφ, hf']⟩

/-- A simplex lies over a map of pointed finite sets exactly when that is its map. -/
theorem over_indexFunctor_iff (γ : indexFunctor.obj X ⟶ indexFunctor.obj Y)
    {d : SimplexCategoryᵒᵖ} (x : (mapObj X Y).obj d) :
    CoherentNerve.Over indexFunctor γ x ↔ x.1 = γ :=
  ⟨fun h => h 0, fun h _ => h⟩

/-- Composition with a functor of sources, on simplices of functors. -/
def precompSimplices {A A' : SSet.{u}} (R : A' ⟶ A) (B : SSet.{u}) : sHom A B ⟶ sHom A' B where
  app d := ↾fun s =>
    { app := fun c f => ↾fun z => evalSimplex s c f (R.app c z)
      naturality := fun {c c'} g f => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        exact (congrArg (evalSimplex s c' (f ≫ g)) (NatTrans.naturality_apply R g z)).trans
          (ConcreteCategory.congr_hom (Functor.HomObj.naturality s g f) (R.app c z)) }
  naturality _ _ _ := rfl

section Collect

variable (X) {n : ℕ} (α : Fin X.card → Option (Fin n))

/-- The family of the products of the members that `α` sends to each `j`. -/
def collected : CatFamily.{u} :=
  ⟨n, fun j => (⟨X.inputs α j, inferInstance⟩ : SSet.QCat.{u})⟩

/-- The morphism of the identities from a family to the family of its products over `α`. -/
def collect : X ⟶ X.collected α :=
  homMk X (X.collected α) α fun _ => 𝟙 _

/-- The components of a family of components over the products, as components of the members. -/
def scatter {m : ℕ} (β : Fin n → Option (Fin m)) (k : Fin m) :
    (X.collected α).inputs β k ⟶ X.inputs (compIndex α β) k where
  app d := ↾fun y i =>
    have h : (α i.1).isSome := by
      have := i.2
      unfold compIndex at this
      cases e : α i.1 with
      | none => rw [e] at this; exact absurd this (Option.some_ne_none k).symm
      | some j => rfl
    y ⟨(α i.1).get h, by
        obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
        rw [show (α i.1).get h = j from Option.get_of_eq_some _ hj]
        exact hk⟩ ⟨i.1, (Option.some_get h).symm⟩
  naturality _ _ _ := rfl

/-- The identities to the products over `α` are strictly coCartesian. -/
theorem isStrictlyCoCartesian_collect :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor (X.collect α) := by
  intro Z β d x hx
  obtain ⟨γ, s⟩ := x
  obtain rfl : γ = compIndex α β := (over_indexFunctor_iff _ _).1 hx
  have hcore : ∀ k, (precompSimplices (X.scatter α β k) (Z.member k)).app d (s k).1 ∈
      (core (sHom ((X.collected α).inputs β k) (Z.member k))).obj d := fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom (X.inputs (compIndex α β) k) (Z.member k)).map e.op (s k).1)) rfl
        ((s k).2 e)).map (precompSimplices (X.scatter α β k) (Z.member k)))
    exact NatTrans.naturality_apply (precompSimplices (X.scatter α β k) (Z.member k)) e.op _
  refine ⟨⟨β, fun k => ⟨_, hcore k⟩⟩, ⟨(over_indexFunctor_iff _ _).2 rfl, ?_⟩, ?_⟩
  · refine mapObj_ext (X := X) (Y := Z) rfl fun k c f z => ?_
    refine congrArg (evalSimplex (s k).1 c f) (funext fun q => ?_)
    rfl
  · rintro ⟨β', t⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := (over_indexFunctor_iff _ _).1 hβ
    refine mapObj_ext (X := X.collected α) (Y := Z) rfl fun k c f y => ?_
    have h := congrFun (eq_of_heq (Sigma.mk.inj ht).2) k
    refine Eq.trans ?_ (congrArg (fun r => evalSimplex r.1 c f ((X.scatter α β' k).app c y)) h)
    refine congrArg (evalSimplex (t k).1 c f) (funext fun p => funext fun q => ?_)
    obtain ⟨j, hj⟩ := p
    obtain ⟨i, hi⟩ := q
    have key : ∀ (j' : Fin n) (hb : β' j' = some k) (hi' : α i = some j'),
        y ⟨j, hj⟩ ⟨i, hi⟩ = y ⟨j', hb⟩ ⟨i, hi'⟩ := by
      intro j' hb hi'
      obtain rfl : j' = j := Option.some.inj (hi'.symm.trans hi)
      rfl
    exact key _ _ _

end Collect

end CatFamily

namespace CatInftyTimes

/-- **The Cartesian operad is a coCartesian fibration over pointed finite sets.** -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration CatInftyTimes.proj.{u} := by
  have : Quasicategory CatInftyTimes.{u} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u}))
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : CatFamily.{u},
      (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋0⦌) (nerveEquiv.symm X) = x :=
    ⟨x.obj ⟨⟨0⟩⟩, CoherentNerve.vertex_ext rfl⟩
  have hf' : NFin.δ 1 f = NFin.pt X.card :=
    hf.trans ((CoherentNerve.toNerveApp_ofOrderFunctor
      CatFamily.isConstantOnEdges_indexFunctor 0 _).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  refine ⟨(CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (X.collect α)), ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve CatFamily.{u}) (n := 0) 1
      (ComposableArrows.mk₁ (X.collect α))).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
  · exact (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor 1
      _).trans (CoherentNerve.mk₁_comp (X.collect α) CatFamily.indexFunctor)
  · exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
      CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ => rfl) _
      (CatFamily.isStrictlyCoCartesian_collect X α)

end CatInftyTimes

end InfinityCat
