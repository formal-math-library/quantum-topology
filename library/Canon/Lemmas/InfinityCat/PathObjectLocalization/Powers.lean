import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Frame

/-!
# Powers in simplicial categories

A simplicial category has powers by simplices when for every object `Y` and dimension `m` there is
an object whose maps are the `m`-simplices of the mapping objects into `Y`.  A simplex `σ` of the
coherent nerve then gives a functor on frames, `(m, i) ↦ Y ^ Δ[m]` for `Y` the vertex `i` of `σ`.

## Main definitions

* `CoherentNerve.Powers C`: a choice of powers, with `Powers.lift` and `Powers.proj`.
* `CoherentNerve.Powers.value`: the simplex given by a morphism of frames.
* `CoherentNerve.Powers.frameFunctor`: the functor on frames of a simplex of the coherent nerve.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite InfinityCat

namespace CoherentNerve

/-- Powers by simplices in a simplicial category. -/
structure Powers (C : Type u) [Category.{v} C] [SimplicialCategory C] where
  /-- The power of an object by a simplex. -/
  pow : C → SimplexCategory → C
  /-- The evaluation. -/
  ev : ∀ (Y : C) (m : SimplexCategory), (sHom (pow Y m) Y).obj (op m)
  bijective : ∀ (X Y : C) (m : SimplexCategory),
    Function.Bijective fun f : X ⟶ pow Y m => sComp (constSimplex f (op m)) (ev Y m)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace Powers

variable (P : Powers C)

/-- The map into a power given by a simplex. -/
noncomputable def lift {X Y : C} {m : SimplexCategory} (x : (sHom X Y).obj (op m)) :
    X ⟶ P.pow Y m :=
  (Equiv.ofBijective _ (P.bijective X Y m)).symm x

/-- The map given by a simplex gives back the simplex. -/
theorem lift_ev {X Y : C} {m : SimplexCategory} (x : (sHom X Y).obj (op m)) :
    sComp (constSimplex (P.lift x) (op m)) (P.ev Y m) = x :=
  (Equiv.ofBijective _ (P.bijective X Y m)).apply_symm_apply x

/-- Maps into a power are determined by their simplices. -/
theorem hom_ext {X Y : C} {m : SimplexCategory} {f g : X ⟶ P.pow Y m}
    (h : sComp (constSimplex f (op m)) (P.ev Y m) = sComp (constSimplex g (op m)) (P.ev Y m)) :
    f = g :=
  (P.bijective X Y m).1 h

/-- The projection of a power at a vertex. -/
noncomputable def proj (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)) : P.pow Y m ⟶ Y :=
  (homEquiv' _ _).symm ((sHom _ _).map (SimplexCategory.const ⦋0⦌ m t).op (P.ev Y m))

/-- The map given by a simplex, followed by a projection, is a vertex of the simplex. -/
theorem lift_proj {X Y : C} {m : SimplexCategory} (x : (sHom X Y).obj (op m))
    (t : Fin (m.len + 1)) :
    P.lift x ≫ P.proj Y m t =
      (homEquiv' _ _).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ m t).op x) := by
  refine (homEquiv' _ _).injective ?_
  rw [homEquiv'_comp, proj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  conv_rhs => rw [← P.lift_ev x, sComp_map, map_constSimplex, constSimplex_zero]
  rfl

/-- The diagonal of a power. -/
noncomputable def diag (Y : C) (m : SimplexCategory) : Y ⟶ P.pow Y m :=
  P.lift (constSimplex (𝟙 Y) (op m))

/-- The diagonal is a section of every projection. -/
theorem diag_proj (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    P.diag Y m ≫ P.proj Y m t = 𝟙 Y := by
  rw [diag, lift_proj, map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]

end Powers

variable {n k : ℕ}

/-- The paths of a morphism of frames, as a chain of paths of the thickening. -/
def frameChain {x y : Frame.{w} n} (f : x ⟶ y) :
    (Chains (ULift.up.{v} x.index) (ULift.up y.index)).obj (op y.len) where
  obj t :=
    { I := ULift.down ⁻¹' f.path t
      left := f.left_mem t
      right := f.right_mem t
      left_le := fun _ h => (f.subset_Icc t h).1
      le_right := fun _ h => (f.subset_Icc t h).2 }
  map h := ⟨⟨⟨Set.preimage_mono (f.monotone (leOfHom h))⟩⟩⟩

/-- The chain of an identity is the identity chain. -/
theorem frameChain_id (x : Frame.{w} n) :
    frameChain.{w, v} (𝟙 x) = Chains.id (ULift.up x.index) (op x.len) :=
  Chains.ext fun _ => Set.ext fun z =>
    ⟨fun (h : z.down = x.index) => ULift.down_injective h,
      fun (h : z = ULift.up x.index) => congrArg ULift.down h⟩

/-- The chain of a composite is the union of the restricted chain and the chain. -/
theorem frameChain_comp {x y z : Frame.{w} n} (f : x ⟶ y) (g : y ⟶ z) :
    frameChain.{w, v} (f ≫ g) =
      Chains.comp ((Chains _ _).map g.operator.op (frameChain f)) (frameChain g) :=
  Chains.ext fun _ => rfl

namespace Powers

variable (P : Powers C)
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The simplex given by a morphism of frames: the evaluation restricted along the operator,
followed by the value of the coherent diagram on the paths. -/
noncomputable def value {x y : Frame.{w} n} (f : x ⟶ y) :
    (sHom (P.pow (σ.obj ⟨⟨x.index⟩⟩) x.len) (σ.obj ⟨⟨y.index⟩⟩)).obj (op y.len) :=
  sComp ((sHom _ _).map f.operator.op (P.ev _ _))
    ((σ.map ⟨⟨x.index⟩⟩ ⟨⟨y.index⟩⟩).app _ (frameChain f))

/-- The simplex of an identity is the evaluation. -/
theorem value_id (x : Frame.{w} n) : P.value σ (𝟙 x) = P.ev _ _ := by
  rw [value, frameChain_id, map_app_id]
  refine (sComp_id _).trans ?_
  exact Functor.map_id_apply _ _ _

/-- The simplex of a composite: the restricted simplex followed by the paths. -/
theorem value_comp_eq {x y z : Frame.{w} n} (f : x ⟶ y) (g : y ⟶ z) :
    P.value σ (f ≫ g) = sComp ((sHom _ _).map g.operator.op (P.value σ f))
      ((σ.map ⟨⟨y.index⟩⟩ ⟨⟨z.index⟩⟩).app _ (frameChain g)) := by
  rw [value, value, frameChain_comp, map_app_comp, sComp_map, sComp_assoc,
    NatTrans.naturality_apply]
  congr 1
  exact Functor.map_comp_apply _ f.operator.op g.operator.op _

/-- The simplex of a composite: the map into the power followed by the simplex. -/
theorem value_comp {x y z : Frame.{w} n} (f : x ⟶ y) (g : y ⟶ z) :
    P.value σ (f ≫ g) = sComp (constSimplex (P.lift (P.value σ f)) _) (P.value σ g) := by
  have h := congrArg ((sHom _ _).map g.operator.op) (P.lift_ev (P.value σ f))
  rw [sComp_map, map_constSimplex] at h
  rw [value_comp_eq, ← h]
  exact sComp_assoc _ _ _

/-- The functor on frames given by a simplex of the coherent nerve. -/
noncomputable def frameFunctor : Frame.{w} n ⥤ C where
  obj x := P.pow (σ.obj ⟨⟨x.index⟩⟩) x.len
  map f := P.lift (P.value σ f)
  map_id x := P.hom_ext (by
    rw [lift_ev, value_id]
    exact (sId_comp _).symm.trans (congrArg (fun z => sComp z _) (constSimplex_id _ _).symm))
  map_comp f g := P.hom_ext (by
    rw [lift_ev, value_comp]
    refine Eq.trans ?_ (congrArg (fun z => sComp z _) (sHomComp_constSimplex _ _ _))
    exact (congrArg (sComp _) (P.lift_ev _).symm).trans (sComp_assoc _ _ _).symm)

/-- A morphism that fixes the vertex is followed by a projection to a projection. -/
theorem frameFunctor_map_proj {m m' : SimplexCategory} {i : Fin (n + 1)}
    (f : (⟨m, i⟩ : Frame.{w} n) ⟶ ⟨m', i⟩) (t : Fin (m'.len + 1)) :
    (P.frameFunctor σ).map f ≫ P.proj (σ.obj ⟨⟨i⟩⟩) m' t =
      P.proj (σ.obj ⟨⟨i⟩⟩) m (f.operator.toOrderHom t) := by
  have hc : frameChain.{w, v} f = Chains.id (ULift.up i) (op m') := Chains.ext fun t =>
    Set.ext fun z => ⟨fun h => ULift.down_injective
      (le_antisymm (f.subset_Icc t h).2 (f.subset_Icc t h).1), fun (h : z = ULift.up i) => h.symm ▸ f.left_mem t⟩
  refine (P.lift_proj _ t).trans (congrArg (homEquiv' _ _).symm ?_)
  have hv : P.value σ f = (sHom _ _).map f.operator.op (P.ev _ _) := by
    rw [value, hc, map_app_id]
    exact sComp_id _
  refine (congrArg ((sHom _ _).map (SimplexCategory.const ⦋0⦌ m' t).op) hv).trans ?_
  refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
  rfl

/-- The simplex of a morphism of frames of a restricted coherent simplex. -/
theorem value_map {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) {x y : Frame.{w} k} (f : x ⟶ y) :
    P.value ((SimplicialThickening.functor α.uliftMap).comp SSet σ) f =
      P.value σ ((Frame.map α).map f) := by
  refine congrArg (sComp ((sHom _ _).map f.operator.op (P.ev _ _))) ?_
  refine congrArg ((σ.map ⟨⟨α x.index⟩⟩ ⟨⟨α y.index⟩⟩).app _) ?_
  exact Chains.ext fun t => Set.ext fun z =>
    ⟨fun ⟨a, ha, e⟩ => e ▸ Set.mem_image_of_mem α ha, fun ⟨a, ha, e⟩ =>
      ⟨⟨a⟩, ha, ULift.down_injective e⟩⟩

/-- The functors on frames are natural in the simplex. -/
theorem frameFunctor_comp {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) :
    P.frameFunctor.{w} ((SimplicialThickening.functor α.uliftMap).comp SSet σ) =
      Frame.map α ⋙ P.frameFunctor σ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (congrArg P.lift (P.value_map σ α f))

variable {σ} in
/-- The diagonals are natural for a chain of maps. -/
theorem diag_naturality (x : ComposableArrows C n) {a b : Frame.{w} n} (f : a ⟶ b) :
    x.map (homOfLE (Frame.Hom.le f)) ≫ P.diag (x.obj b.index) b.len =
      P.diag (x.obj a.index) a.len ≫
        (P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x))).map f := by
  refine P.hom_ext ?_
  refine ((congrArg (fun z => sComp z _) (sHomComp_constSimplex _ _ _).symm).trans
    ((sComp_assoc _ _ _).trans (congrArg (sComp _) (P.lift_ev _)))).trans ?_
  refine Eq.symm (((congrArg (fun z => sComp z _) (sHomComp_constSimplex _ _ _).symm).trans
    ((sComp_assoc _ _ _).trans (congrArg (sComp _) (P.lift_ev _)))).trans ?_)
  have h := congrArg ((sHom _ _).map f.operator.op)
    (P.lift_ev (constSimplex (𝟙 (x.obj a.index)) (op a.len)))
  rw [sComp_map, map_constSimplex, map_constSimplex] at h
  refine ((sComp_assoc _ _ _).symm.trans (congrArg (fun z => sComp z _) h)).trans ?_
  refine (sHomComp_constSimplex _ _ _).trans (Eq.trans ?_ (sHomComp_constSimplex _ _ _).symm)
  exact congrArg (fun φ => constSimplex φ _) ((Category.id_comp _).trans (Category.comp_id _).symm)

end Powers

end CoherentNerve
