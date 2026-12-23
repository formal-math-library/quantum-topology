import Canon.Lemmas.InfinityCat.FiniteStages.Chains
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# The columns of finite stages of a simplicial formal coproduct

For a simplicial formal coproduct whose operators fixing the first vertex are isomorphisms on
members, the chains of finite stages with given lengths form a left fibration over the power of
the simplicial set of indices; the chains with constant indices are its base change along the
diagonal.

## Main definitions and results

* `InfinityCat.FiniteStages.indexSet`, `InfinityCat.FiniteStages.powers`
* `InfinityCat.FiniteStages.column`, `InfinityCat.FiniteStages.leftFibrations_columnProj`
* `InfinityCat.FiniteStages.isPullback_diagColumn`
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.FiniteStages

variable {C : Type v} [Category.{w} C] (G : FormalCoproduct.{u} C ⥤ Type u)
  (𝕏 : SimplexCategoryᵒᵖ ⥤ FormalCoproduct.{u} C)

/-- The indices of a simplicial formal coproduct. -/
def indexSet : SSet.{u} where
  obj n := (𝕏.obj n).I
  map θ := ↾(𝕏.map θ).f
  map_id n := by rw [𝕏.map_id]; rfl
  map_comp θ θ' := by rw [𝕏.map_comp]; rfl

/-- The operators that fix the first vertex are isomorphisms on the members. -/
def PreservesStart : Prop :=
  ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m), θ.unop.toOrderHom 0 = 0 →
    ∀ i, IsIso ((𝕏.map θ).φ i)

/-- The families of simplices indexed by lists of length `m`. -/
def powers (K : SSet.{u}) (m : ℕ) : SSet.{u} where
  obj n := Label.{u} m → K.obj n
  map θ := ↾fun s i => K.map θ (s i)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun s => funext fun i => ?_
    exact Functor.map_id_apply K _ (s i)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun s => funext fun i => ?_
    exact Functor.map_comp_apply K θ θ' (s i)

/-- The diagonal of a power. -/
def powersDiag (K : SSet.{u}) (m : ℕ) : K ⟶ powers K m where
  app _ := ↾fun x _ => x
  naturality _ _ _ := rfl

variable {r : ℕ}

/-- The restriction of a map of formal coproducts only depends on the map. -/
theorem map_restrictHom_comp {X Y Z : FormalCoproduct.{u} C} (f : X ⟶ Y) (g : Y ⟶ Z) {ι : Type u}
    (s : ι → X.I) (x : G.obj (restrict X s)) :
    G.map (restrictHom (f ≫ g) s) x =
      G.map (restrictHom g (f.f ∘ s)) (G.map (restrictHom f s) x) :=
  Functor.map_comp_apply G (restrictHom f s) (restrictHom g (f.f ∘ s)) x

theorem push_id_chainData {c : ComposableArrows Arity.{u} r} {X : FormalCoproduct.{u} C}
    (d : ChainData G c X) : d.push G (𝟙 X) = d :=
  congrArg (Sigma.mk d.1) (Functor.map_id_apply G _ d.2)

theorem push_comp_chainData {c : ComposableArrows Arity.{u} r} {X Y Z : FormalCoproduct.{u} C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (d : ChainData G c X) :
    d.push G (f ≫ g) = (d.push G f).push G g :=
  congrArg (Sigma.mk (g.f ∘ f.f ∘ d.1)) (map_restrictHom_comp G f g _ d.2)

/-- The chains of stages with given lengths. -/
def column (c : ComposableArrows Arity.{u} r) : SSet.{u} where
  obj n := ChainData G c (𝕏.obj n)
  map θ := ↾fun d => d.push G (𝕏.map θ)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    exact (congrArg (fun f => d.push G f) (𝕏.map_id n)).trans (push_id_chainData G d)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    exact (congrArg (fun f => d.push G f) (𝕏.map_comp θ θ')).trans (push_comp_chainData G _ _ d)

/-- The indices of the last list of a chain. -/
def columnProj (c : ComposableArrows Arity.{u} r) :
    column G 𝕏 c ⟶ powers (indexSet 𝕏) (c.obj (Fin.last r)).len where
  app _ := ↾fun d => d.1
  naturality _ _ _ := rfl

variable {G 𝕏}

theorem bijective_map_restrictHom (h𝕏 : PreservesStart 𝕏) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (hθ : θ.unop.toOrderHom 0 = 0) {ι : Type u} (s : ι → (𝕏.obj n).I) :
    Function.Bijective (G.map (restrictHom (𝕏.map θ) s)) := by
  let e : restrict (𝕏.obj n) s ≅ restrict (𝕏.obj m) ((𝕏.map θ).f ∘ s) :=
    FormalCoproduct.isoOfComponents (Equiv.refl ι) fun i =>
      @asIso _ _ _ _ ((𝕏.map θ).φ (s i)) (h𝕏 θ hθ (s i))
  have : IsIso (restrictHom (𝕏.map θ) s) := inferInstanceAs (IsIso e.hom)
  exact (CategoryTheory.isIso_iff_bijective _).1 inferInstance

/-- The chains of stages with given lengths lift uniquely from the first vertex. -/
theorem isDiscreteLeftFibration_columnProj (h𝕏 : PreservesStart 𝕏)
    (c : ComposableArrows Arity.{u} r) : IsDiscreteLeftFibration (columnProj G 𝕏 c) := by
  intro n τ x hx
  let θ : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
  have hb := bijective_map_restrictHom (G := G) h𝕏 θ rfl
    (ι := Label.{u} (c.obj 0).len) (τ ∘ firstToLast c)
  obtain ⟨s₀, u₀⟩ := x
  obtain rfl : s₀ = fun i => (𝕏.map θ).f (τ i) := hx
  obtain ⟨u, hu⟩ := hb.2 u₀
  refine ⟨⟨τ, u⟩, ⟨rfl, ?_⟩, fun d hd => ?_⟩
  · exact congrArg (Sigma.mk _) hu
  · obtain ⟨s', u'⟩ := d
    obtain rfl : s' = τ := hd.1
    have h := (Sigma.ext_iff.1 hd.2).2
    exact congrArg (Sigma.mk s') (hb.1 ((eq_of_heq h).trans hu.symm))

/-- The chains of stages with given lengths form a left fibration over the power of the
indices. -/
theorem leftFibrations_columnProj (h𝕏 : PreservesStart 𝕏) (c : ComposableArrows Arity.{u} r) :
    SSet.leftFibrations (columnProj G 𝕏 c) :=
  (isDiscreteLeftFibration_columnProj h𝕏 c).leftFibrations

variable (G 𝕏)

/-- The chains of stages with given lengths whose indices are all one index. -/
def diagColumn (c : ComposableArrows Arity.{u} r) : SSet.{u} where
  obj n := Σ σ : (𝕏.obj n).I, G.obj (restrict (𝕏.obj n) fun _ : Label (c.obj 0).len => σ)
  map θ := ↾fun d => ⟨(𝕏.map θ).f d.1, G.map (restrictHom (𝕏.map θ) _) d.2⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    rw [𝕏.map_id]
    exact congrArg (Sigma.mk d.1) (Functor.map_id_apply G _ d.2)
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun d => ?_
    rw [𝕏.map_comp]
    exact congrArg (Sigma.mk _) (map_restrictHom_comp G (𝕏.map θ) (𝕏.map θ') _ d.2)

/-- The one index of a chain with constant indices. -/
def diagColumnProj (c : ComposableArrows Arity.{u} r) : diagColumn G 𝕏 c ⟶ indexSet 𝕏 where
  app _ := ↾fun d => d.1
  naturality _ _ _ := rfl

/-- The inclusion of the chains with constant indices. -/
def diagColumnIncl (c : ComposableArrows Arity.{u} r) : diagColumn G 𝕏 c ⟶ column G 𝕏 c where
  app _ := ↾fun d => ⟨fun _ => d.1, d.2⟩
  naturality _ _ _ := rfl

/-- The chains with constant indices are the base change along the diagonal. -/
theorem isPullback_diagColumn (c : ComposableArrows Arity.{u} r) :
    IsPullback (diagColumnIncl G 𝕏 c) (diagColumnProj G 𝕏 c) (columnProj G 𝕏 c)
      (powersDiag (indexSet 𝕏) (c.obj (Fin.last r)).len) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun a b hab => ?_, fun x y hxy => ?_⟩
  · obtain ⟨σ, x⟩ := a
    obtain ⟨σ', y⟩ := b
    obtain rfl : σ = σ' := hab.2
    exact congrArg (Sigma.mk σ) (eq_of_heq (Sigma.mk.inj hab.1).2)
  · obtain ⟨s, z⟩ := x
    obtain rfl : s = fun _ => y := hxy
    exact ⟨⟨y, z⟩, rfl, rfl⟩

end InfinityCat.FiniteStages
