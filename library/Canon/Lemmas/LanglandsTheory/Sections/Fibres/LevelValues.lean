import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.ConstantChains

/-!
# Diagrams on triples of levels, functorially in their values

The triples of levels of a chain form an ordered set.  For a simplicial set `V` the diagrams on
these triples that invert the steps keeping the middle level form a simplicial set, which models
the simplices of a fibre of a family on correspondences with values in `V`.  It is functorial in
`V` with transformations, so an adjunction between the values gives one between the diagrams,
whose counit at a diagram is the counit at its value, constant along the levels.

See more: Lurie, *Higher topos theory*, Section 4.3.2.

## Main definitions and results

* `LanglandsTheory.Sections.levelValues`: the diagrams.
* `LanglandsTheory.Sections.levelValues.adjunction`: the adjunction between the diagrams, with
  `levelValues.component_counit`.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {n m : ℕ}

/-- The chains of triples of levels of a chain. -/
def triples (n : ℕ) : SSet.{w} where
  obj d := ULift.{w} (Fin (d.unop.len + 1) →o LevelTriple n)
  map θ := ↾fun g => ⟨g.down.comp θ.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A monotone change of triples. -/
def triplesMap (g : LevelTriple m →o LevelTriple n) : triples.{w} m ⟶ triples n where
  app _ := ↾fun x => ⟨g.comp x.down⟩
  naturality _ _ _ := rfl

/-- The middle levels of a chain of triples. -/
def middleLevels (n : ℕ) : triples.{w} n ⟶ Δ[n] where
  app _ := ↾fun x => stdSimplex.objMk
    ⟨fun i => (x.down i).1.2.1, fun _ _ h => (x.down.monotone h).2.1⟩
  naturality _ _ _ := rfl

/-- The steps of triples that keep the middle level. -/
def IsLevelStep (τ : (triples.{w} n) _⦋1⦌) : Prop :=
  (τ.down 0).1.2.1 = (τ.down 1).1.2.1

/-- The middle levels commute with the change of triples along a map of levels. -/
theorem triplesMap_middleLevels (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    triplesMap.{w} (tripleMap θ.toOrderHom) ≫ middleLevels n =
      middleLevels m ≫ SSet.stdSimplex.map θ :=
  rfl

/-- A change of triples along a map of levels keeps steps of constant level. -/
theorem IsLevelStep.map {τ : (triples.{w} m) _⦋1⦌} (h : IsLevelStep τ) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsLevelStep ((triplesMap (tripleMap θ.toOrderHom)).app _ τ) :=
  congrArg θ.toOrderHom h

/-- The middle level of a step that keeps it is degenerate. -/
theorem middleLevels_eq_σ {τ : (triples.{w} n) _⦋1⦌} (h : IsLevelStep τ) :
    (middleLevels n).app _ τ =
      (Δ[n] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm (τ.down 0).1.2.1) := by
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  match i with
  | 0 => rfl
  | 1 => exact h.symm

variable {A B C : SSet.{w}} {K L : SSet.{w}}

variable (A) in
/-- The diagrams on triples that invert the steps keeping the middle level. -/
def levelValues : SSet.{w} where
  obj d := {y : triples d.unop.len ⟶ A //
    ∀ τ, IsLevelStep τ → A.IsInvertibleEdge (y.app _ τ)}
  map θ := ↾fun y => ⟨triplesMap (tripleMap θ.unop.toOrderHom) ≫ y.1,
    fun _ h => y.2 _ (h.map θ.unop)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace levelValues

/-- Simplices are determined by their diagrams. -/
theorem ext {d : SimplexCategoryᵒᵖ} {y y' : (levelValues A).obj d} (h : y.1 = y'.1) : y = y' :=
  Subtype.ext h

/-- The diagram of a simplex with a parameter and a transformation keeps the steps invertible. -/
theorem isInvertibleEdge_app_step (h : A ⊗ K ⟶ B) {y : triples n ⟶ A} (φ : Δ[n] ⟶ K)
    {τ : (triples.{w} n) _⦋1⦌} (hτ : IsLevelStep τ) (hy : A.IsInvertibleEdge (y.app _ τ)) :
    B.IsInvertibleEdge ((lift y (middleLevels n ≫ φ) ≫ h).app _ τ) := by
  let v : K _⦋0⦌ := φ.app _ (stdSimplex.obj₀Equiv.symm (τ.down 0).1.2.1)
  have e : (lift y (middleLevels n ≫ φ) ≫ h).app _ τ =
      (lift (𝟙 A) (SSet.const v) ≫ h).app _ (y.app _ τ) := by
    refine congrArg (h.app _) (Prod.ext rfl ?_)
    refine Eq.trans (congrArg (φ.app _) (middleLevels_eq_σ hτ)) ?_
    exact (σ_naturality_apply φ 0 _).trans (const_app_one v (y.app _ τ)).symm
  rw [e]
  exact LocalizationExistence.isInvertibleEdge_app _ hy

/-- **A transformation of values gives one of diagrams**: the parameter is read at the middle
levels. -/
def map (h : A ⊗ K ⟶ B) : levelValues A ⊗ K ⟶ levelValues B where
  app d := ↾fun x => ⟨lift x.1.1 (middleLevels d.unop.len ≫ SSet.yonedaEquiv.symm x.2) ≫ h,
    fun _ hτ => isInvertibleEdge_app_step h _ hτ (x.1.2 _ hτ)⟩
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ext ?_
    change lift (triplesMap (tripleMap θ.unop.toOrderHom) ≫ x.1.1)
        (middleLevels _ ≫ SSet.yonedaEquiv.symm (K.map θ x.2)) ≫ h =
      triplesMap (tripleMap θ.unop.toOrderHom) ≫ lift x.1.1 _ ≫ h
    rw [← Category.assoc, comp_lift, ← Category.assoc (triplesMap _), triplesMap_middleLevels,
      Category.assoc]
    refine congrArg (fun f => lift (_ ≫ x.1.1) (middleLevels _ ≫ f) ≫ h) ?_
    exact (SSet.yonedaEquiv_symm_naturality_left θ.unop x.2).symm

/-- A functor of values gives one of diagrams. -/
def mapFunctor (F : A ⟶ B) : levelValues A ⟶ levelValues B where
  app _ := ↾fun y => ⟨y.1 ≫ F,
    fun τ hτ => LocalizationExistence.isInvertibleEdge_app F (y.2 τ hτ)⟩
  naturality _ _ _ := rfl

/-- The identity gives the identity. -/
theorem mapFunctor_id : mapFunctor (𝟙 A) = 𝟙 (levelValues A) := rfl

/-- Composites give composites. -/
theorem mapFunctor_comp (F : A ⟶ B) (G : B ⟶ C) :
    mapFunctor (F ≫ G) = mapFunctor F ≫ mapFunctor G := rfl

/-- At a vertex of the parameters a transformation gives its functor. -/
theorem lift_const_map (v : K _⦋0⦌) (h : A ⊗ K ⟶ B) :
    lift (𝟙 _) (SSet.const v) ≫ map h = mapFunctor (lift (𝟙 A) (SSet.const v) ≫ h) := by
  ext d y
  refine ext ?_
  change lift y.1 (middleLevels _ ≫ SSet.yonedaEquiv.symm
    ((SSet.const v : levelValues A ⟶ K).app d y)) ≫ h = y.1 ≫ _ ≫ h
  rw [show SSet.yonedaEquiv.symm ((SSet.const v : levelValues A ⟶ K).app d y) = SSet.const v
    from SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl), SSet.comp_const,
    ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]

/-- Transformations restrict along maps of parameters. -/
theorem whiskerLeft_map (j : L ⟶ K) (h : A ⊗ K ⟶ B) :
    levelValues A ◁ j ≫ map h = map (A ◁ j ≫ h) := by
  ext d x
  refine ext ?_
  change lift x.1.1 (middleLevels _ ≫ SSet.yonedaEquiv.symm (j.app d x.2)) ≫ h =
    lift x.1.1 (middleLevels _ ≫ SSet.yonedaEquiv.symm x.2) ≫ A ◁ j ≫ h
  rw [← SSet.yonedaEquiv_symm_comp, lift_whiskerLeft_assoc, Category.assoc]

/-- A functor before a transformation. -/
theorem whiskerRight_map (F : A ⟶ B) (h : B ⊗ K ⟶ C) :
    mapFunctor F ▷ K ≫ map h = map (F ▷ K ≫ h) := by
  ext d x
  refine ext ?_
  change lift (x.1.1 ≫ F) _ ≫ h = lift x.1.1 _ ≫ F ▷ K ≫ h
  rw [lift_whiskerRight_assoc]
  rfl

/-- A functor after a transformation. -/
theorem map_mapFunctor (h : A ⊗ K ⟶ B) (F : B ⟶ C) :
    map h ≫ mapFunctor F = map (h ≫ F) := rfl

/-- The constant transformation. -/
theorem map_fst (F : A ⟶ B) : map (fst A K ≫ F) = fst _ _ ≫ mapFunctor F := by
  ext d x
  refine ext ?_
  change lift x.1.1 _ ≫ fst A K ≫ F = x.1.1 ≫ F
  rw [lift_fst_assoc]

section Adjunction

variable {P Q P' Q' : SSet.QCat.{w}} (eP : levelValues P.obj ≅ P'.obj)
  (eQ : levelValues Q.obj ≅ Q'.obj) {F : P ⟶ Q} {G : Q ⟶ P}

/-- A transformation of values, read on models of the diagrams. -/
abbrev transport (eA : levelValues A ≅ C) {D : SSet.{w}} (eB : levelValues B ≅ D)
    (h : A ⊗ K ⟶ B) : C ⊗ K ⟶ D :=
  eA.inv ▷ K ≫ map h ≫ eB.hom

/-- A functor of values, read on models of the diagrams. -/
abbrev modelFunctor {P Q P' Q' : SSet.QCat.{w}} (eP : levelValues P.obj ≅ P'.obj)
    (eQ : levelValues Q.obj ≅ Q'.obj) (F : P ⟶ Q) : P' ⟶ Q' :=
  ObjectProperty.homMk (eP.inv ≫ mapFunctor F.hom ≫ eQ.hom)

/-- An end of a transported transformation. -/
theorem lift_const_transport {D : SSet.{w}} (eA : levelValues A ≅ C) (eB : levelValues B ≅ D)
    (v : K _⦋0⦌) (h : A ⊗ K ⟶ B) :
    lift (𝟙 C) (SSet.const v) ≫ transport eA eB h =
      eA.inv ≫ mapFunctor (lift (𝟙 A) (SSet.const v) ≫ h) ≫ eB.hom := by
  rw [lift_whiskerRight_assoc, Category.id_comp, ← lift_const_map, Category.assoc,
    comp_lift_assoc, Category.comp_id, SSet.comp_const]

/-- **An adjunction between values gives one between diagrams.** -/
def adjunction (adj : InfinityCat.Adjunction F G) :
    InfinityCat.Adjunction (modelFunctor eP eQ F) (modelFunctor eQ eP G) where
  unit := transport eP eP adj.unit
  counit := transport eQ eQ adj.counit
  ι₀_unit := (lift_const_transport eP eP _ _).trans (by
    erw [adj.ι₀_unit, mapFunctor_id, Category.id_comp, Iso.inv_hom_id])
  ι₁_unit := (lift_const_transport eP eP _ _).trans (by
    erw [adj.ι₁_unit, mapFunctor_comp]; simp [modelFunctor])
  ι₀_counit := (lift_const_transport eQ eQ _ _).trans (by
    erw [adj.ι₀_counit, mapFunctor_comp]; simp [modelFunctor])
  ι₁_counit := (lift_const_transport eQ eQ _ _).trans (by
    erw [adj.ι₁_counit, mapFunctor_id, Category.id_comp, Iso.inv_hom_id])
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    refine ⟨transport eP eQ σ, ?_, ?_, ?_⟩
    all_goals rw [whisker_exchange_assoc, reassoc_of% (whiskerLeft_map _ σ)]
    · rw [h₂, ← map_mapFunctor]
      simp [modelFunctor, transport]
    · rw [h₀, ← whiskerRight_map]
      simp [modelFunctor, transport]
    · rw [h₁, map_fst]
      simp [modelFunctor]
  right_triangle := by
    obtain ⟨τ, h₂, h₀, h₁⟩ := adj.right_triangle
    refine ⟨transport eQ eP τ, ?_, ?_, ?_⟩
    all_goals rw [whisker_exchange_assoc, reassoc_of% (whiskerLeft_map _ τ)]
    · rw [h₂, ← whiskerRight_map]
      simp [modelFunctor, transport]
    · rw [h₀, ← map_mapFunctor]
      simp [modelFunctor, transport]
    · rw [h₁, map_fst]
      simp [modelFunctor]

/-- The edge of diagrams constant along the levels. -/
def constantEdge (e : A _⦋1⦌) : (levelValues A) _⦋1⦌ :=
  ⟨middleLevels 1 ≫ SSet.yonedaEquiv.symm e, fun τ hτ => by
    rw [NatTrans.comp_app_apply, middleLevels_eq_σ hτ, σ_naturality_apply]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩

/-- The only triple of a chain of length zero. -/
theorem subsingleton_triples_zero (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((triples.{w} 0).obj d) :=
  ⟨fun _ _ => ULift.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subtype.ext (Prod.ext
    (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _)))))⟩

/-- The value of an object. -/
def value (y : (levelValues A) _⦋0⦌) : A _⦋0⦌ :=
  y.1.app (op ⦋0⦌) ⟨OrderHom.const _ ⟨(0, 0, OrderDual.toDual 0), le_rfl, le_rfl⟩⟩

/-- An object is constant at its value. -/
theorem eq_const_value (y : (levelValues A) _⦋0⦌) : y.1 = SSet.const (value y) := by
  ext d t
  have := subsingleton_triples_zero.{w} d
  refine Eq.trans ?_ (NatTrans.naturality_apply y.1
    ((SimplexCategory.const d.unop ⦋0⦌ 0).op) _)
  exact congrArg (y.1.app d) (Subsingleton.elim _ _)

/-- **The counit of diagrams** at an object is constant at the counit at its value. -/
theorem component_counit (adj : InfinityCat.Adjunction F G) (y : Q'.obj _⦋0⦌) :
    (MapEdge.component (adjunction eP eQ adj).counit (adjunction eP eQ adj).ι₀_counit
        (adjunction eP eQ adj).ι₁_counit y).edge =
      eQ.hom.app _ (constantEdge (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit
        (value (eQ.inv.app _ y))).edge) := by
  change SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ transport eQ eQ adj.counit) = _
  rw [lift_whiskerRight_assoc, SSet.const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (eQ.hom.app _) (ext ?_)
  change lift (triplesMap _ ≫ (eQ.inv.app _ y).1) _ ≫ adj.counit =
    middleLevels 1 ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (lift (SSet.const (value (eQ.inv.app _ y))) (𝟙 Δ[1]) ≫ adj.counit))
  rw [Equiv.symm_apply_apply, eq_const_value (eQ.inv.app _ y), SSet.comp_const, comp_lift_assoc,
    SSet.comp_const, Category.comp_id]
  refine congrArg (fun f => lift _ f ≫ adj.counit) ?_
  exact (congrArg (middleLevels 1 ≫ ·) (Equiv.symm_apply_apply _ _)).trans (Category.comp_id _)

end Adjunction

end levelValues

end LanglandsTheory.Sections

end
