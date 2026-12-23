import Canon.Lemmas.InfinityCat.OrderedActionEdges

/-!
# The modules of an ordered monoid as a nerve

For an ordered monoid acting on a partial order the infinity-category of left modules over all
algebras is the nerve of the partial order of the pairs of an algebra `a` and a module `x` over
it.

## Main definitions

* `InfinityCat.OrderedAction.modulesMap`: the map from this nerve.

## Main results

* `InfinityCat.OrderedAction.isIso_modulesMap`: it is an isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A map from the nerve of a preorder is an isomorphism if it is one on vertices, the edges of
its target go upwards and maps to the target are determined by their values on vertices. -/
theorem isIso_of_nerve {P : Type u} [Preorder P] {Y : SSet.{u}} (φ : nerve P ⟶ Y)
    (hφ : Function.Bijective fun x : P => φ.app (op ⦋0⦌) (nerveEquiv.symm x))
    (he : ∀ (e : Y _⦋1⦌) (x y : P), Y.δ 1 e = φ.app (op ⦋0⦌) (nerveEquiv.symm x) →
      Y.δ 0 e = φ.app (op ⦋0⦌) (nerveEquiv.symm y) → x ≤ y)
    (hY : ∀ (d : ℕ) (s t : Y _⦋d⦌), (∀ i, Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s =
      Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op t) → s = t) : IsIso φ := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  induction Δ using Opposite.rec with | _ Δ => ?_
  induction Δ using SimplexCategory.rec with | _ d => ?_
  rw [isIso_iff_bijective]
  have hv : ∀ (σ : ComposableArrows P d) i,
      Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op (φ.app (op ⦋d⦌) σ) =
        φ.app (op ⦋0⦌) (nerveEquiv.symm (σ.obj i)) := fun σ i =>
    (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op σ).symm.trans
      (congrArg (φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  constructor
  · intro σ τ h
    have hobj : ∀ i, σ.obj i = τ.obj i := fun i => hφ.1 ((hv σ i).symm.trans
      ((congrArg (Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op) h).trans (hv τ i)))
    exact CategoryTheory.Functor.ext hobj fun i j f => Subsingleton.elim _ _
  · intro μ
    choose z hz using fun i => hφ.2 (Y.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op μ)
    have key : ∀ {m n : SimplexCategory} (f : ⦋0⦌ ⟶ m) (g : m ⟶ n) (h : ⦋0⦌ ⟶ n), f ≫ g = h →
        ∀ y, Y.map f.op (Y.map g.op y) = Y.map h.op y := fun f g h e y => by
      rw [← e, op_comp, Functor.map_comp]
      rfl
    have hm : Monotone z := fun i j hij => by
      refine he (Y.map (SimplexCategory.mkOfLe i j hij).op μ) _ _
        ((key (SimplexCategory.δ 1) _ (SimplexCategory.const ⦋0⦌ ⦋d⦌ i) ?_ μ).trans (hz i).symm)
        ((key (SimplexCategory.δ 0) _ (SimplexCategory.const ⦋0⦌ ⦋d⦌ j) ?_ μ).trans (hz j).symm)
      · ext k
        fin_cases k
        rfl
      · ext k
        fin_cases k
        rfl
    refine ⟨hm.functor, hY d _ _ fun i => (hv _ i).trans (hz i)⟩

namespace OrderedAction

open MonoidBar

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

/-- The pairs of an element `a` of an algebra and an element `x` of a module over it. -/
abbrev ModulePair : Type u :=
  {z : G × X // (1 ≤ z.1 ∧ z.1 * z.1 ≤ z.1) ∧ z.1 • z.2 ≤ z.2}

variable {G X}

/-- The module of a pair. -/
noncomputable abbrev ModulePair.vertex (z : ModulePair G X) :
    (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋0⦌ :=
  moduleVertex z.1.1 z.2.1.1 z.2.1.2 z.1.2 z.2.2

/-- Different pairs have different modules. -/
theorem ModulePair.vertex_injective : Function.Injective (ModulePair.vertex (G := G) (X := X)) := by
  rintro ⟨⟨a, x⟩, ⟨h₁, h₂⟩, hx⟩ ⟨⟨b, y⟩, ⟨h₁', h₂'⟩, hy⟩ h
  have ha : a = b := scalar_injective G (by
    rw [← algebraForget_algebraVertex a h₁ h₂, ← algebraForget_algebraVertex b h₁' h₂',
      ← leftModulesToAlgebras_moduleVertex a h₁ h₂ x hx,
      ← leftModulesToAlgebras_moduleVertex b h₁' h₂' y hy]
    exact congrArg (fun v => (algebraForget (orderedBarProj G)).app (op ⦋0⦌)
      ((leftModulesToAlgebras (orderedBarProj G) (proj G X)).app (op ⦋0⦌) v)) h)
  have hx' : x = y := elementPt_injective G X (by
    rw [← leftModulesUnderlyingMap_moduleVertex a h₁ h₂ x hx,
      ← leftModulesUnderlyingMap_moduleVertex b h₁' h₂' y hy]
    exact congrArg ((leftModulesUnderlyingMap (orderedBarProj G) (proj G X)).app (op ⦋0⦌)) h)
  subst ha hx'
  rfl

/-- The families of all pairs at once. -/
def pairFamilies : (DeltaN.{u} 1)ᵒᵖ × ModulePair G X ⥤ OrderedElements (actFunctor G X) where
  obj c := ⟨c.1, (fun _ => c.2.1.1, c.2.1.2)⟩
  map {c _} f := ⟨f.1, ((moduleFunctor c.2.1.1 c.2.2.1.1 c.2.2.1.2 c.2.1.2 c.2.2.2).map f.1).2.trans
    ⟨fun _ => (leOfHom f.2).1, (leOfHom f.2).2⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The families of all pairs as a map. -/
def pairFamiliesMap : NDelta.{u} 1 ⊗ nerve (ModulePair G X) ⟶
    nerve (OrderedElements (actFunctor G X)) where
  app n := ↾fun x => x.1.prod' x.2 ⋙ pairFamilies
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl

/-- The family of one pair is that of its module. -/
theorem lift_const_pairFamiliesMap (z : ModulePair G X) :
    lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ z)) ≫ pairFamiliesMap =
      moduleSection z.1.1 z.2.1.1 z.2.1.2 z.1.2 z.2.2 := by
  ext Δ σ
  rfl

/-- The map from the nerve of the pairs to the modules. -/
noncomputable def modulesMap : nerve (ModulePair G X) ⟶
    (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry pairFamiliesMap)
    (le_inf (range_le_fibre _ _ _ ((MonoidalClosed.curry_natural_right pairFamiliesMap
        (proj G X ≫ orderedBarProj G)).symm.trans curry_fst))
      (range_le_fullSubcomplex _ fun v => by
        obtain ⟨z, rfl⟩ := ComposableArrows.mk₀_surjective v
        refine (congrArg (IsLeftModule (orderedBarProj G) (proj G X))
          ((homVertexEquiv_symm_curry pairFamiliesMap _).trans
            (lift_const_pairFamiliesMap z))).mpr ?_
        exact isLeftModule_moduleFunctor _ _ _ _ z.2.2))

/-- The value at a pair is its module. -/
theorem modulesMap_app (z : ModulePair G X) :
    modulesMap.app (op ⦋0⦌) (nerveEquiv.symm z) = z.vertex :=
  Subtype.ext ((homVertexEquiv _ _).symm.injective
    ((homVertexEquiv_symm_curry pairFamiliesMap _).trans ((lift_const_pairFamiliesMap z).trans
      ((homVertexEquiv _ _).symm_apply_apply _).symm)))

/-- The ends of an edge that is carried to the nerve of a preorder. -/
theorem le_of_edge {P : Type u} [Preorder P] {Y : SSet.{u}} (φ : Y ⟶ nerve P) (e : Y _⦋1⦌)
    {x y : P} (hx : φ.app (op ⦋0⦌) (Y.δ 1 e) = nerveEquiv.symm x)
    (hy : φ.app (op ⦋0⦌) (Y.δ 0 e) = nerveEquiv.symm y) : x ≤ y := by
  obtain rfl : (φ.app (op ⦋1⦌) e).obj 0 = x :=
    congrArg (fun s : ComposableArrows P 0 => s.obj 0) ((δ_naturality_apply φ 1 e).symm.trans hx)
  obtain rfl : (φ.app (op ⦋1⦌) e).obj 1 = y :=
    congrArg (fun s : ComposableArrows P 0 => s.obj 0) ((δ_naturality_apply φ 0 e).symm.trans hy)
  exact leOfHom ((φ.app (op ⦋1⦌) e).map' 0 1)

/-- An edge of the modules goes upwards. -/
theorem ModulePair.le_of_edge (e : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋1⦌)
    {z w : ModulePair G X}
    (hz : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}).δ 1 e = z.vertex)
    (hw : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}).δ 0 e = w.vertex) : z ≤ w := by
  let φ := leftModulesToAlgebras (orderedBarProj G) (proj G X) ≫
    algebraForget (orderedBarProj G) ≫ (scalarIso G).inv
  let ψ := leftModulesUnderlyingMap (orderedBarProj G) (proj G X) ≫ (elementIso G X).inv
  have hφ : ∀ z : ModulePair G X, φ.app (op ⦋0⦌) z.vertex = nerveEquiv.symm z.1.1 := fun z =>
    (congrArg (fun v => (scalarIso G).inv.app (op ⦋0⦌)
      ((algebraForget (orderedBarProj G)).app (op ⦋0⦌) v))
        (leftModulesToAlgebras_moduleVertex _ _ _ _ z.2.2)).trans
      ((congrArg ((scalarIso G).inv.app (op ⦋0⦌)) (algebraForget_algebraVertex _ _ _)).trans
        (scalarIso_inv_app G _))
  have hψ : ∀ z : ModulePair G X, ψ.app (op ⦋0⦌) z.vertex = nerveEquiv.symm z.1.2 := fun z =>
    (congrArg ((elementIso G X).inv.app (op ⦋0⦌))
      (leftModulesUnderlyingMap_moduleVertex _ _ _ _ z.2.2)).trans (elementIso_inv_app G X _)
  exact ⟨OrderedAction.le_of_edge φ e (hz ▸ hφ z) (hw ▸ hφ w),
    OrderedAction.le_of_edge ψ e (hz ▸ hψ z) (hw ▸ hψ w)⟩

/-- The simplices of the modules are determined by their vertices. -/
theorem modules_ext {d : ℕ} (s t : (leftModules (orderedBarProj G) (proj G X) : SSet.{u}) _⦋d⦌)
    (h : ∀ i, (leftModules (orderedBarProj G) (proj G X) : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op s =
      (leftModules (orderedBarProj G) (proj G X) : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op t) : s = t := by
  have key : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    refine modules_hom_ext fun y => ?_
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    obtain ⟨i, rfl⟩ : ∃ i, f = SimplexCategory.const ⦋0⦌ ⦋d⦌ i := ⟨f.toOrderHom 0, by
      ext k
      fin_cases k
      rfl⟩
    exact (yonedaEquiv_symm_app_objEquiv_symm s _).trans
      ((h i).trans (yonedaEquiv_symm_app_objEquiv_symm t _).symm)
  exact yonedaEquiv.symm.injective key

/-- The modules over all algebras are the nerve of the partial order of the pairs. -/
theorem isIso_modulesMap : IsIso (modulesMap (G := G) (X := X)) := by
  refine isIso_of_nerve (P := ModulePair G X) modulesMap ⟨fun z w h => ?_, fun μ => ?_⟩
    (fun e z w hz hw => ?_) fun _ => modules_ext
  · exact ModulePair.vertex_injective
      ((modulesMap_app z).symm.trans (h.trans (modulesMap_app w)))
  · obtain ⟨a, h₁, h₂, x, hx, rfl⟩ := exists_eq_moduleVertex μ
    exact ⟨⟨(a, x), ⟨h₁, h₂⟩, hx⟩, modulesMap_app _⟩
  · exact ModulePair.le_of_edge e (hz.trans (modulesMap_app z)) (hw.trans (modulesMap_app w))

end OrderedAction

end InfinityCat
