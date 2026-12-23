import Canon.Lemmas.InfinityCat.PathObjects.Mixed

/-!
# The path objects of dimension zero

Functorial path objects give a functor `Y ↦ Y⟨0⟩` of the underlying category, with a natural map to
the identity.  For a chain of maps the constants `Y⟨0⟩ ⟶ Y⟨m⟩` are natural in the frames, so they
give a homotopy from the values of the functor at the vertices to the functor on frames.

## Main definitions

* `CoherentNerve.PathObjects.replacement`, with `replacementProj` to the identity.
* `CoherentNerve.PathObjects.constHomotopy`: the homotopy, with its ends and its edges.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat SSet

namespace CoherentNerve

namespace PathObjects

variable {n : ℕ} {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : PathObjects C)

/-- A map of path objects given by constant simplices of a composite. -/
theorem map_constSimplex_comp {X Y Z : C} {m m' m'' : SimplexCategory} (θ : m' ⟶ m) (f : X ⟶ Y)
    (θ' : m'' ⟶ m') (g : Y ⟶ Z) :
    P.map θ (constSimplex f (op m')) ≫ P.map θ' (constSimplex g (op m'')) =
      P.map (θ' ≫ θ) (constSimplex (f ≫ g) (op m'')) := by
  rw [← P.map_comp, map_constSimplex]
  exact congrArg (P.map _) (sHomComp_constSimplex _ _ _)

/-- The path objects of dimension zero, as a functor. -/
noncomputable def replacement : C ⥤ C where
  obj Y := P.obj Y ⦋0⦌
  map f := P.map (𝟙 _) (constSimplex f _)
  map_id Y := by
    rw [constSimplex_id]
    exact P.map_id Y _
  map_comp f g := (P.map_constSimplex_comp (𝟙 _) f (𝟙 _) g).symm

/-- The path objects of dimension zero map to the objects. -/
noncomputable def replacementProj : P.replacement ⟶ 𝟭 C where
  app Y := P.proj Y ⦋0⦌ 0
  naturality Y Z f := by
    refine (P.map_proj _ _ 0).trans ?_
    rw [map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply]
    rfl

/-- The constants in the path objects of a dimension. -/
noncomputable def const (Y : C) (m : SimplexCategory) : P.obj Y ⦋0⦌ ⟶ P.obj Y m :=
  P.map (SimplexCategory.const m ⦋0⦌ 0) (constSimplex (𝟙 Y) (op m))

/-- The constants, followed by a projection, are the projection of the path object of dimension
zero. -/
theorem const_proj (Y : C) (m : SimplexCategory) (t : Fin (m.len + 1)) :
    P.const Y m ≫ P.proj Y m t = P.proj Y ⦋0⦌ 0 := by
  refine (P.map_proj _ _ t).trans ?_
  rw [map_constSimplex, constSimplex_zero, Equiv.symm_apply_apply, Category.comp_id]
  rfl

/-- The constants are natural in the frames of a chain of maps. -/
theorem const_naturality (x : ComposableArrows C n) {a b : Frame.{w} n} (f : a ⟶ b) :
    P.replacement.map (x.map (homOfLE (Frame.Hom.le f))) ≫ P.const (x.obj b.index) b.len =
      P.const (x.obj a.index) a.len ≫
        (P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x))).map f := by
  refine (P.map_constSimplex_comp _ _ _ _).trans
    (Eq.trans ?_ (P.map_constSimplex_comp (SimplexCategory.const a.len ⦋0⦌ 0)
      (𝟙 (x.obj a.index)) f.operator (x.map (homOfLE (Frame.Hom.le f)))).symm)
  rw [Category.comp_id, Category.comp_id, Category.id_comp]
  rfl

/-- The constants, as a natural transformation. -/
noncomputable def constTransformation (x : ComposableArrows C n) :
    Frame.indexFunctor.{w} n ⋙ x ⋙ P.replacement ⟶
      P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x)) where
  app a := P.const (x.obj a.index) a.len
  naturality _ _ f := P.const_naturality x f

/-- The functor from two copies of the frames. -/
noncomputable def constFunctor (x : ComposableArrows C n) : Fin 2 × Frame.{w} n ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (P.constTransformation x))

/-- The homotopy given by the constants. -/
noncomputable def constHomotopy (x : ComposableArrows C n) :
    nerve (Frame.{max u v} n) ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun q =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv q.2)).toFunctor.prod' q.1 ⋙ P.constFunctor x
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Over an end the homotopy is one of its two functors. -/
theorem prod'_constFunctor (x : ComposableArrows C n) {A : Type*} [Category* A] (s : Fin 2)
    (c : A ⥤ Frame.{w} n) :
    Functor.prod' ((Functor.const A).obj s) c ⋙ P.constFunctor x =
      c ⋙ (ComposableArrows.mk₁ (P.constTransformation x)).obj s :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq (by
    change ((ComposableArrows.mk₁ (P.constTransformation x)).map (𝟙 s)).app _ ≫ _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _)

/-- The homotopy starts at the replacements of the vertices. -/
theorem ι₀_constHomotopy (x : ComposableArrows C n) :
    ι₀ ≫ P.constHomotopy x = frameNerveMap (Frame.indexFunctor n ⋙ x ⋙ P.replacement) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
      fun (c : ComposableArrows _ d.unop.len) => by
    refine Eq.trans (congrArg (fun T => Functor.prod' T c ⋙ P.constFunctor x) ?_)
      (P.prod'_constFunctor x 0 c)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (α := (_ : Fin 2) ⟶ _) _ _

/-- The homotopy ends at the path objects. -/
theorem ι₁_constHomotopy (x : ComposableArrows C n) :
    ι₁ ≫ P.constHomotopy x =
      frameNerveMap (P.frameFunctor (ofOrderFunctor (down.{v} n ⋙ x))) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _
      fun (c : ComposableArrows _ d.unop.len) => by
    refine Eq.trans (congrArg (fun T => Functor.prod' T c ⋙ P.constFunctor x) ?_)
      (P.prod'_constFunctor x 1 c)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
      Subsingleton.elim (α := (_ : Fin 2) ⟶ _) _ _

/-- The edge of the homotopy at a frame consists of the constants. -/
theorem component_constHomotopy (x : ComposableArrows C n) (a : Frame.{max u v} n) :
    yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ P.constHomotopy x) =
      ComposableArrows.mk₁ (P.const (x.obj a.index) a.len) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (Functor.uncurry.obj (ComposableArrows.mk₁ (P.constTransformation x))).map
    (X := ((0 : Fin 2), a)) (Y := ((1 : Fin 2), a))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), 𝟙 a) = 𝟙 _ ≫ P.const _ _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact (congrArg (fun z => _ ≫ z) (CategoryTheory.Functor.map_id _ a)).trans (Category.comp_id _)

/-- The homotopies are natural in the chain. -/
theorem nerveMap_whiskerRight_constHomotopy {k : ℕ} (α : Fin (k + 1) →o Fin (n + 1))
    (x : ComposableArrows C n) :
    nerveMap (Frame.map.{max u v} α) ▷ Δ[1] ≫ P.constHomotopy x =
      P.constHomotopy (x.whiskerLeft α.monotone.functor) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_
  have e : Functor.prod (𝟭 (Fin 2)) (Frame.map.{max u v} α) ⋙ P.constFunctor x =
      P.constFunctor.{max u v} (x.whiskerLeft α.monotone.functor) := by
    have hF := (congrArg P.frameFunctor.{max u v}
      (ofOrderFunctor_comp α.uliftMap (down.{v} n ⋙ x))).trans
      (P.frameFunctor_comp (ofOrderFunctor (down.{v} n ⋙ x)) α)
    refine CategoryTheory.Functor.hext (fun ⟨s, a⟩ => ?_) fun ⟨s, a⟩ ⟨t, b⟩ ⟨f₁, f₂⟩ => ?_
    · fin_cases s <;> rfl
    · have h := eq_of_heq (Functor.hcongr_hom hF f₂).symm
      fin_cases s <;> fin_cases t <;>
        first
        | exact absurd (leOfHom f₁ : (1 : Fin 2) ≤ 0) (by decide)
        | skip
      · rfl
      · exact heq_of_eq (congrArg (fun z => P.const _ _ ≫ z) h)
      · obtain rfl := Subsingleton.elim (α := (1 : Fin 2) ⟶ 1) f₁ (𝟙 _)
        refine heq_of_eq ?_
        refine Eq.trans ?_ ((congrArg (fun z => _ ≫ z) h).trans rfl)
        rfl
  exact congrArg (fun F : Fin 2 × Frame.{max u v} k ⥤ C =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv q.2)).toFunctor.prod'
      (q.1 : ComposableArrows _ d.unop.len) ⋙ F) e

end PathObjects

end CoherentNerve
