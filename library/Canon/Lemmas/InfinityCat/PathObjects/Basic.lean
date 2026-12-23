import Canon.Lemmas.InfinityCat.PathObjectLocalization.Powers

/-!
# Functorial path objects in simplicial categories

In a simplicial category that need not have powers, *functorial path objects* are objects `Y⟨m⟩`,
for every object `Y` and dimension `m`, with an `m`-simplex of maps from `Y⟨m⟩` to `Y`, that are
strictly functorial in the simplices of the mapping objects and in the operators.  A simplex `σ` of
the coherent nerve then gives a functor on frames, `(m, i) ↦ Y⟨m⟩` for `Y` the vertex `i` of `σ`.

## Main definitions

* `CoherentNerve.PathObjects C`, with `PathObjects.proj`: the projections at the vertices.
* `CoherentNerve.PathObjects.value`: the simplex given by a morphism of frames.
* `CoherentNerve.PathObjects.frameFunctor`: the functor on frames of a simplex of the nerve.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite InfinityCat

namespace CoherentNerve

/-- Functorial path objects in a simplicial category: for every object `Y` and dimension `m` an
object with an `m`-simplex of maps to `Y`, functorial in the pairs of an operator and a simplex of
maps. -/
structure PathObjects (C : Type u) [Category.{v} C] [SimplicialCategory C] where
  /-- The path object of an object and a dimension. -/
  obj : C → SimplexCategory → C
  /-- The simplex of maps from the path object. -/
  ev : ∀ (Y : C) (m : SimplexCategory), (sHom (obj Y m) Y).obj (op m)
  /-- The map of path objects that an operator and a simplex of maps give. -/
  map : ∀ {Y Z : C} {m m' : SimplexCategory}, (m' ⟶ m) → (sHom Y Z).obj (op m') →
    (obj Y m ⟶ obj Z m')
  map_id : ∀ (Y : C) (m : SimplexCategory), map (𝟙 m) (sId Y (op m)) = 𝟙 (obj Y m)
  map_comp : ∀ {X Y Z : C} {m m' m'' : SimplexCategory} (θ : m' ⟶ m) (x : (sHom X Y).obj (op m'))
    (θ' : m'' ⟶ m') (y : (sHom Y Z).obj (op m'')),
    map (θ' ≫ θ) (sComp ((sHom X Y).map θ'.op x) y) = map θ x ≫ map θ' y
  map_ev : ∀ {Y Z : C} {m m' : SimplexCategory} (θ : m' ⟶ m) (y : (sHom Y Z).obj (op m')),
    sComp (constSimplex (map θ y) (op m')) (ev Z m') = sComp ((sHom _ _).map θ.op (ev Y m)) y

namespace PathObjects

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : PathObjects C)

/-- The projection of a path object at a vertex. -/
noncomputable def proj (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)) : P.obj Y m ⟶ Y :=
  (homEquiv' _ _).symm ((sHom _ _).map (SimplexCategory.const ⦋0⦌ m t).op (P.ev Y m))

/-- A map of path objects followed by a projection. -/
theorem map_proj {Y Z : C} {m m' : SimplexCategory} (θ : m' ⟶ m) (y : (sHom Y Z).obj (op m'))
    (t : Fin (m'.len + 1)) :
    P.map θ y ≫ P.proj Z m' t = P.proj Y m (θ.toOrderHom t) ≫
      (homEquiv' _ _).symm ((sHom Y Z).map (SimplexCategory.const ⦋0⦌ m' t).op y) := by
  refine (homEquiv' _ _).injective ?_
  rw [homEquiv'_comp, homEquiv'_comp, proj, proj, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have h := congrArg ((sHom _ _).map (SimplexCategory.const ⦋0⦌ m' t).op) (P.map_ev θ y)
  rw [sComp_map, sComp_map, map_constSimplex, constSimplex_zero] at h
  refine h.trans (congrArg (fun z => sComp z _) ?_)
  exact (Functor.map_comp_apply _ _ _ _).symm

variable {n : ℕ}
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The functor on frames given by a simplex of the coherent nerve. -/
noncomputable def frameFunctor : Frame.{w} n ⥤ C where
  obj x := P.obj (σ.obj ⟨⟨x.index⟩⟩) x.len
  map {x y} f := P.map f.operator ((σ.map ⟨⟨x.index⟩⟩ ⟨⟨y.index⟩⟩).app _ (frameChain f))
  map_id x := by
    rw [frameChain_id, map_app_id]
    exact P.map_id _ _
  map_comp {x y z} f g := by
    rw [frameChain_comp, map_app_comp, NatTrans.naturality_apply]
    exact P.map_comp f.operator _ g.operator _

/-- The simplex given by a morphism of frames: the simplex of the path object restricted along the
operator, followed by the value of the coherent diagram on the paths. -/
noncomputable def value {x y : Frame.{w} n} (f : x ⟶ y) :
    (sHom (P.obj (σ.obj ⟨⟨x.index⟩⟩) x.len) (σ.obj ⟨⟨y.index⟩⟩)).obj (op y.len) :=
  sComp ((sHom _ _).map f.operator.op (P.ev _ _))
    ((σ.map ⟨⟨x.index⟩⟩ ⟨⟨y.index⟩⟩).app _ (frameChain f))

/-- The simplex of a composite: the restricted simplex followed by the paths. -/
theorem value_comp_eq {x y z : Frame.{w} n} (f : x ⟶ y) (g : y ⟶ z) :
    P.value σ (f ≫ g) = sComp ((sHom _ _).map g.operator.op (P.value σ f))
      ((σ.map ⟨⟨y.index⟩⟩ ⟨⟨z.index⟩⟩).app _ (frameChain g)) := by
  rw [value, value, frameChain_comp, map_app_comp, sComp_map, sComp_assoc,
    NatTrans.naturality_apply]
  congr 1
  exact Functor.map_comp_apply _ f.operator.op g.operator.op _

/-- The simplex of a composite: the map of path objects followed by the simplex. -/
theorem value_comp {x y z : Frame.{w} n} (f : x ⟶ y) (g : y ⟶ z) :
    P.value σ (f ≫ g) =
      sComp (constSimplex ((P.frameFunctor σ).map f) _) (P.value σ g) := by
  have h := congrArg ((sHom _ _).map g.operator.op)
    (P.map_ev f.operator ((σ.map ⟨⟨x.index⟩⟩ ⟨⟨y.index⟩⟩).app _ (frameChain f)))
  rw [sComp_map, map_constSimplex] at h
  rw [value_comp_eq]
  exact (congrArg (fun z => sComp z _) h.symm).trans (sComp_assoc _ _ _)

/-- The map of a morphism that fixes the vertex, followed by a projection, is a projection. -/
theorem frameFunctor_map_proj {m m' : SimplexCategory} {i : Fin (n + 1)}
    (f : (⟨m, i⟩ : Frame.{w} n) ⟶ ⟨m', i⟩) (t : Fin (m'.len + 1)) :
    (P.frameFunctor σ).map f ≫ P.proj (σ.obj ⟨⟨i⟩⟩) m' t =
      P.proj (σ.obj ⟨⟨i⟩⟩) m (f.operator.toOrderHom t) := by
  have hc : frameChain.{w, v} f = Chains.id (ULift.up i) (op m') := Chains.ext fun t =>
    Set.ext fun z => ⟨fun h => ULift.down_injective
      (le_antisymm (f.subset_Icc t h).2 (f.subset_Icc t h).1),
      fun (h : z = ULift.up i) => h.symm ▸ f.left_mem t⟩
  refine (P.map_proj _ _ t).trans ?_
  rw [hc, map_app_id, ← constSimplex_id, map_constSimplex, constSimplex_zero,
    Equiv.symm_apply_apply, Category.comp_id]

/-- The functors on frames are natural in the simplex. -/
theorem frameFunctor_comp {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    P.frameFunctor.{w} ((SimplicialThickening.functor α.uliftMap).comp SSet σ) =
      Frame.map α ⋙ P.frameFunctor σ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq
    (congrArg (P.map f.operator) (congrArg ((σ.map ⟨⟨α x.index⟩⟩ ⟨⟨α y.index⟩⟩).app _)
      (Chains.ext fun _ => Set.ext fun _ =>
        ⟨fun ⟨_, ha, e⟩ => e ▸ Set.mem_image_of_mem α ha, fun ⟨a, ha, e⟩ =>
          ⟨⟨a⟩, ha, ULift.down_injective e⟩⟩)))

/-- The simplex of a morphism of frames of a restricted coherent simplex. -/
theorem value_map {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) {x y : Frame.{w} k} (f : x ⟶ y) :
    P.value ((SimplicialThickening.functor α.uliftMap).comp SSet σ) f =
      P.value σ ((Frame.map α).map f) := by
  refine congrArg (sComp ((sHom _ _).map f.operator.op (P.ev _ _))) ?_
  refine congrArg ((σ.map ⟨⟨α x.index⟩⟩ ⟨⟨α y.index⟩⟩).app _) ?_
  exact Chains.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨_, ha, e⟩ => e ▸ Set.mem_image_of_mem α ha, fun ⟨a, ha, e⟩ =>
      ⟨⟨a⟩, ha, ULift.down_injective e⟩⟩

end PathObjects

end CoherentNerve
