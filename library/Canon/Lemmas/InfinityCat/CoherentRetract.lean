import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# Conjugating a simplex of a coherent nerve by retractions

A simplex of the coherent nerve of a simplicial category `C` is a simplicial functor `σ` from
the simplicial thickening of a linear order.  Given, for every vertex `a`, an object `T a` that
is a retract of `σ a`, by maps `s a : T a ⟶ σ a` and `q a : σ a ⟶ T a`, such that the idempotents
`q a ≫ s a` are absorbed by the values of `σ` followed by the maps `q b`, the conjugate
`v ↦ s a ≫ σ v ≫ q b` is again a simplicial functor, with the objects `T a`.

## Main definitions

* `CoherentNerve.RetractData σ`: the objects `T a` with the maps `s a` and `q a`.
* `CoherentNerve.RetractData.functor`: the conjugate simplicial functor.
* `CoherentNerve.RetractData.underlying_functor_map`: the ordinary functor underlying the
  conjugate.
* `CoherentNerve.RetractData.comap`, `CoherentNerve.RetractData.functor_comap`: compatibility
  with the simplicial operators.
* `CoherentNerve.RetractData.functor_eq_self`: the conjugate by identities is the simplicial
  functor itself.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite EnrichedCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- The composite of the constant simplices at two maps is the constant simplex at their
composite. -/
theorem sComp_constSimplex {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (d : SimplexCategoryᵒᵖ) :
    sComp (constSimplex f d) (constSimplex g d) = constSimplex (f ≫ g) d :=
  sHomComp_constSimplex f g d

/-- The constant simplex at an identity map is the identity simplex. -/
theorem constSimplex_id (X : C) (d : SimplexCategoryᵒᵖ) : constSimplex (𝟙 X) d = sId X d := by
  unfold constSimplex sId
  rw [homEquiv'_id]
  exact (NatTrans.naturality_apply (eId SSet X) (d.unop.const ⦋0⦌ 0).op PUnit.unit).symm

/-- A simplicial functor from a simplicial thickening sends the identity chains to identity
simplices. -/
theorem map_app_id (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (a : J)
    (d : SimplexCategoryᵒᵖ) : (σ.map ⟨a⟩ ⟨a⟩).app d (Chains.id a d) = sId (σ.obj ⟨a⟩) d :=
  congrArg (fun φ : 𝟙_ SSet.{v} ⟶ sHom (σ.obj ⟨a⟩) (σ.obj ⟨a⟩) => φ.app d PUnit.unit)
    (σ.map_id ⟨a⟩)

/-- A simplicial functor from a simplicial thickening sends the composite of two chains of
paths to the composite of their images. -/
theorem map_app_comp (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {a c b : J}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d) (t : (Chains c b).obj d) :
    (σ.map ⟨a⟩ ⟨b⟩).app d (Chains.comp s t) =
      sComp ((σ.map ⟨a⟩ ⟨c⟩).app d s) ((σ.map ⟨c⟩ ⟨b⟩).app d t) :=
  congrArg
    (fun φ : (MonoidalCategoryStruct.tensorObj (Chains a c) (Chains c b) : SSet.{v}) ⟶
        sHom (σ.obj ⟨a⟩) (σ.obj ⟨b⟩) =>
      φ.app d (show (MonoidalCategoryStruct.tensorObj (Chains a c) (Chains c b) :
        SSet.{v}).obj d from (s, t)))
    (σ.map_comp ⟨a⟩ ⟨c⟩ ⟨b⟩)

/-- Retract data on a simplicial functor `σ` from the simplicial thickening of `J`: for every
`a` an object `obj a` with maps `incl a : obj a ⟶ σ a` and `proj a : σ a ⟶ obj a` whose
composite is the identity of `obj a`, such that the idempotent `proj a ≫ incl a` of `σ a` is
absorbed by every value of `σ` on a chain of paths from `a` to `b` followed by `proj b`. -/
structure RetractData (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) where
  /-- The objects of the conjugate. -/
  obj : J → C
  /-- The inclusions of the retracts. -/
  incl : ∀ a, obj a ⟶ σ.obj ⟨a⟩
  /-- The retractions. -/
  proj : ∀ a, σ.obj ⟨a⟩ ⟶ obj a
  incl_proj : ∀ a, incl a ≫ proj a = 𝟙 (obj a)
  absorb : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
    sComp (constSimplex (proj a ≫ incl a) d)
        (sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (constSimplex (proj b) d)) =
      sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (constSimplex (proj b) d)

namespace RetractData

variable {σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

/-- The coherent diagram that conjugates `σ` by retract data: a chain of paths `v` from `a` to
`b` goes to the inclusion of `obj a`, then the value of `σ` at `v`, then the retraction to
`obj b`. -/
noncomputable def diagram (R : RetractData σ) : Diagram R.obj where
  app a b d v := sComp (constSimplex (R.incl a) d)
    (sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (constSimplex (R.proj b) d))
  app_map a b d d' θ v := by
    rw [sComp_map, sComp_map, map_constSimplex, map_constSimplex]
    exact congrArg (fun w => sComp (constSimplex (R.incl a) d')
      (sComp w (constSimplex (R.proj b) d'))) (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v)
  app_id a d := by
    rw [map_app_id, sId_comp, sComp_constSimplex, R.incl_proj, constSimplex_id]
  app_comp a c b d s t := by
    rw [map_app_comp, sComp_assoc ((σ.map ⟨a⟩ ⟨c⟩).app d s),
      sComp_assoc (constSimplex (R.incl a) d) (sComp _ (constSimplex (R.proj c) d)),
      sComp_assoc ((σ.map ⟨a⟩ ⟨c⟩).app d s) (constSimplex (R.proj c) d),
      ← sComp_assoc (constSimplex (R.proj c) d) (constSimplex (R.incl c) d),
      sComp_constSimplex, R.absorb c b d t]

/-- The conjugate of a simplicial functor by retract data. -/
noncomputable def functor (R : RetractData σ) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  R.diagram.toFunctor

/-- The ordinary functor underlying the conjugate of a simplicial functor by retract data sends
a path `p` from `a` to `b` to the inclusion of `obj a`, then the value of the underlying functor
at `p`, then the retraction to `obj b`. -/
theorem underlying_functor_map (R : RetractData σ) {a b : J}
    (p : (⟨a⟩ : SimplicialThickening J) ⟶ ⟨b⟩) :
    (underlying R.functor).map p = R.incl a ≫ (underlying σ).map p ≫ R.proj b := by
  have h2 : homEquiv' (σ.obj ⟨a⟩) (σ.obj ⟨b⟩) ((underlying σ).map p) =
      (σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p) :=
    (congrArg (homEquiv' _ _) (underlying_map σ p)).trans (Equiv.apply_symm_apply _ _)
  have h3 : homEquiv' (R.obj a) (R.obj b) (R.incl a ≫ (underlying σ).map p ≫ R.proj b) =
      (R.functor.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p) := by
    refine (homEquiv'_comp _ _).trans ?_
    refine (congrArg (fun w => (sHomComp _ _ _).app (op ⦋0⦌) (homEquiv' _ _ (R.incl a), w))
      (homEquiv'_comp _ _)).trans ?_
    change sComp (homEquiv' _ _ (R.incl a))
      (sComp (homEquiv' (σ.obj ⟨a⟩) (σ.obj ⟨b⟩) ((underlying σ).map p))
        (homEquiv' _ _ (R.proj b))) =
      sComp (constSimplex (R.incl a) (op ⦋0⦌))
        (sComp ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p))
          (constSimplex (R.proj b) (op ⦋0⦌)))
    rw [h2, constSimplex_zero, constSimplex_zero]
  exact (underlying_map R.functor p).trans ((Equiv.symm_apply_eq _).2 h3.symm)

/-- The restriction of retract data along a monotone map of linear orders. -/
def comap (R : RetractData σ) {K : Type v} [LinearOrder K] (f : K →o J) :
    RetractData ((SimplicialThickening.functor f).comp SSet σ) where
  obj k := R.obj (f k)
  incl k := R.incl (f k)
  proj k := R.proj (f k)
  incl_proj k := R.incl_proj (f k)
  absorb a b d v := R.absorb (f a) (f b) d (Chains.push f v)

/-- The conjugate by restricted retract data is the restriction of the conjugate: conjugation
commutes with the simplicial operators of the coherent nerve. -/
theorem functor_comap (R : RetractData σ) {K : Type v} [LinearOrder K] (f : K →o J) :
    (R.comap f).functor = (SimplicialThickening.functor f).comp SSet R.functor := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  rfl

/-- If the objects of retract data are the objects of the simplicial functor, and its
inclusions and retractions are identities, then the conjugate is the simplicial functor
itself. -/
theorem functor_eq_self (R : RetractData σ) (hobj : ∀ a, R.obj a = σ.obj ⟨a⟩)
    (hincl : ∀ a, R.incl a = eqToHom (hobj a)) (hproj : ∀ a, R.proj a = eqToHom (hobj a).symm) :
    R.functor = σ := by
  obtain ⟨obj, incl, proj, h1, h2⟩ := R
  obtain rfl : obj = fun a => σ.obj ⟨a⟩ := funext hobj
  obtain rfl : incl = fun a => 𝟙 _ := funext hincl
  obtain rfl : proj = fun a => 𝟙 _ := funext hproj
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun X Y => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  change sComp (constSimplex (𝟙 _) d) (sComp ((σ.map X Y).app d v) (constSimplex (𝟙 _) d)) = _
  rw [constSimplex_id, constSimplex_id, sId_comp, sComp_id]
  rfl

end RetractData

end CoherentNerve
