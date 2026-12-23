/-
The diagonal of the marked points of the realisation of a semisimplicial space.
-/
import Canon.Lemmas.HigherCat.PartContraction
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Equivalence
import Canon.Lemmas.FurtherNotions.SmallSingular
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar
import Canon.Lemmas.SingularHomology.MayerVietorisNaturality

/-!
# The realisation of a semisimplicial space and the diagonal

A singular simplex of the realisation of a semisimplicial space may have continuous marks, which
choose vertices of its points.  The small simplices have marks, and the marks of a simplex form an
order with meets, so forgetting them is a weak equivalence.  The marked points are homotopy
equivalent to the simplices with degeneracies, and the segments from the points to the simplices of
the chosen vertices join the two maps to the realisation.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.markedPoints A`: the simplicial space of the marked
  points.
* `FurtherTheorems.SemisimplicialRealisation.evaluation A`: the map from the diagonal of the singular
  simplices of `A`, with degeneracies, to the singular simplices of the realisation.

## Main results

* `FurtherTheorems.SemisimplicialRealisation.isWeakEquivalence_evaluation`.
-/

open CategoryTheory Limits Opposite SemiSimplexCategory HigherCat CobordismProgram.Bisimplicial
open SatakeTheory.AnimatedEquivalence MonoidalCategory SingularHomology Simplicial

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

/-- The nerve of a nonempty order with meets contracts to a point. -/
theorem contractsToPoint_nerve_of_inf {P : Type} [SemilatticeInf P] (x : P) :
    ContractsToPoint (nerve P) := by
  let F : P ⥤ P := Monotone.functor (f := fun y ↦ y ⊓ x) fun _ _ h ↦ inf_le_inf_right x h
  refine ⟨nervePointAt x, ?_⟩
  have e : CartesianMonoidalCategory.toUnit (nerve P) ≫ nervePointAt x =
      nerveMap ((Functor.const P).obj x) := by
    ext k c
    rfl
  rw [e, ← nerveMap_id]
  exact (homotopyClass_nerveMap_eq ({ app := fun y ↦ homOfLE inf_le_right } :
    F ⟶ (Functor.const P).obj x)).symm.trans (homotopyClass_nerveMap_eq
      ({ app := fun y ↦ homOfLE inf_le_left } : F ⟶ 𝟭 P))

variable (A : SemiSimplicialObject TopCat.{0})

/-- The simplicial space of the points with marks. -/
def markedPoints : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj n := TopCat.of (Marked A n.unop)
  map α := TopCat.ofHom (pullMarks α.unop)

/-- The simplices of the vertices chosen by marks. -/
def vertexHom : markedPoints A ⟶ withDegeneracies A where
  app n := TopCat.ofHom (vertexMap n.unop)
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p ↦ vertexMap_pullMarks α.unop p

/-- Points with marks and simplices with degeneracies have weakly equivalent diagonals. -/
theorem isWeakEquivalence_diag_vertexHom :
    IsWeakEquivalence (diag.map (Functor.whiskerRight (vertexHom A) TopCat.toSSet)) :=
  isWeakEquivalence_diag_map _ fun n ↦
    CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
      (isHomotopyEquiv_vertexMap n.unop)

variable {A} in
/-- The sets of the points with a given mark. -/
def markCover {T : Type} (f : T → realisation A) : Set (Set T) :=
  Set.range fun c ↦ {p | IsMark (f p) c}

/-- The points with given marks form an open cover. -/
theorem iUnion_markCover {T : Type} [TopologicalSpace T] {f : T → realisation A}
    (hf : Continuous f) : ⋃ O ∈ markCover f, interior O = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  obtain ⟨c, h⟩ := exists_isMark (f p)
  refine Set.mem_biUnion (Set.mem_range_self c) ?_
  exact ((isOpen_isMark c).preimage hf).interior_eq.symm ▸ h

/-- The point below a point with marks. -/
def forget (n : SimplexCategory) : C(Marked A n, realisation A) :=
  ⟨fun p ↦ p.1.1, continuous_subtype_val.fst⟩

/-- The singular simplices of marked points with a common further mark. -/
def smallMarked : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj n := (smallSubcomplex ((markedPoints A).obj n) (markCover (forget A n.unop))).toSSet
  map {n m} α := smallSubcomplexMap (X := Marked A n.unop) (X' := Marked A m.unop)
    ((markedPoints A).map α).hom fun O hO ↦ by
      obtain ⟨c, rfl⟩ := hO
      exact ⟨_, ⟨c, rfl⟩, fun p hp ↦ hp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the singular simplices with a common further mark. -/
def smallMarkedι : smallMarked A ⟶ markedPoints A ⋙ TopCat.toSSet where
  app n := (smallSubcomplex ((markedPoints A).obj n) _).ι
  naturality _ _ _ := rfl

/-- The singular simplices of marked points with a common further mark model all. -/
theorem isWeakEquivalence_smallMarkedι : IsWeakEquivalence (diag.map (smallMarkedι A)) :=
  isWeakEquivalence_diag_map _ fun n ↦
    FurtherNotions.SmallSingular.isWeakEquivalence_smallSubcomplex_ι _ _
      (iUnion_markCover A (forget A n.unop).continuous)

/-- Forgetting the marks of singular simplices with a common further mark. -/
def smallForget : smallMarked A ⟶
    (Functor.const _).obj (smallSubcomplex (realisation A) (markCover id)).toSSet where
  app n := smallSubcomplexMap (X := Marked A n.unop) (X' := realisation A)
    (forget A n.unop) fun O hO ↦ by
      obtain ⟨c, rfl⟩ := hO
      exact ⟨_, ⟨c, rfl⟩, fun p hp ↦ hp⟩
  naturality _ _ _ := rfl

/-- The continuous marks on a singular simplex. -/
abbrev Marks {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), realisation A)) : Type :=
  {f : C(stdSimplex ℝ (Fin (m + 1)), ℝ) // ∀ t, IsMark (σ t) (f t)}

/-- The smaller of two marks is a mark. -/
instance {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), realisation A)) : SemilatticeInf (Marks A σ) :=
  Subtype.semilatticeInf fun {f g} hf hg t ↦ by
    rcases min_choice (f t) (g t) with h | h
    · exact (congrArg (IsMark (σ t)) h).mpr (hf t)
    · exact (congrArg (IsMark (σ t)) h).mpr (hg t)

/-- The marks of a singular simplex of marked points. -/
def marksOf {n : SimplexCategory} {m : ℕ} (τ : C(stdSimplex ℝ (Fin (m + 1)), Marked A n))
    {σ : C(stdSimplex ℝ (Fin (m + 1)), realisation A)} (h : ∀ t, (τ t).1.1 = σ t) :
    ComposableArrows (Marks A σ) n.len :=
  Monotone.functor (f := fun i ↦ (⟨⟨fun t ↦ (τ t).1.2 i, by fun_prop⟩,
    fun t ↦ h t ▸ (τ t).2.2 i⟩ : Marks A σ)) fun _ _ hij t ↦ (τ t).2.1 hij

/-- A singular simplex with marks. -/
def withMarks {n : SimplexCategory} {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), realisation A))
    (f : ComposableArrows (Marks A σ) n.len) : C(stdSimplex ℝ (Fin (m + 1)), Marked A n) :=
  ⟨fun t ↦ ⟨(σ t, fun i ↦ (f.obj i).1 t), fun _ _ h ↦ leOfHom (f.map (homOfLE h)) t,
    fun i ↦ (f.obj i).2 t⟩, by fun_prop⟩

/-- **Forgetting the marks** of singular simplices is a weak equivalence. -/
theorem isWeakEquivalence_smallForget : IsWeakEquivalence (diag.map (smallForget A)) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun L ↦ ?_
  refine isWeakEquivalence_of_contractsToPoint_fibres
    (I := (smallSubcomplex (realisation A) (markCover id)).toSSet.obj L) _ fun σ ↦ ?_
  let s := TopCat.toSSetObjEquiv (realisation A) L σ.1
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := σ.2
  refine (contractsToPoint_nerve_of_inf (P := Marks A s)
    ⟨.const _ c, fun t ↦ hc ⟨t, rfl⟩⟩).of_retract
      { app n := ↾fun x ↦ marksOf A (TopCat.toSSetObjEquiv ((markedPoints A).obj n) L x.1.1)
          fun t ↦ ?_
        naturality n m α := ?_ }
      { app n := ↾fun f ↦ ⟨⟨(TopCat.toSSetObjEquiv ((markedPoints A).obj n) L).symm
          (withMarks A s f), _, ⟨c, rfl⟩, ?_⟩, ?_⟩
        naturality n m α := ?_ } ?_
  · exact congrArg (fun y ↦ TopCat.toSSetObjEquiv (realisation A) L y.1 t) x.2
  · rfl
  · rintro _ ⟨t, rfl⟩
    exact hc ⟨t, rfl⟩
  · rfl
  · rfl
  · ext n x
    refine Subtype.ext (Subtype.ext ?_)
    refine (Equiv.symm_apply_eq _).2 (ContinuousMap.ext fun t ↦ ?_)
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact congrArg (fun y ↦ TopCat.toSSetObjEquiv (realisation A) L y.1 t) x.2.symm

/-- The singular simplices of the realisation that the simplices with degeneracies give. -/
def evaluation :
    diag.obj (withDegeneracies A ⋙ TopCat.toSSet) ⟶ TopCat.toSSet.obj (realisation A) where
  app L := ↾fun τ ↦ (TopCat.toSSetObjEquiv (realisation A) L).symm ⟨fun t ↦ evaluate L.unop
    (TopCat.toSSetObjEquiv ((withDegeneracies A).obj L) L τ t, t), by fun_prop⟩
  naturality L M α := by
    ext τ
    refine (TopCat.toSSetObjEquiv (realisation A) M).injective (ContinuousMap.ext fun t ↦ ?_)
    exact evaluate_along_comp α.unop (TopCat.toSSetObjEquiv ((withDegeneracies A).obj L) L τ
      (stdSimplex.map α.unop.toOrderHom t)) t

/-- The singular simplices below those of the marked points. -/
def forgetAll :
    diag.obj (markedPoints A ⋙ TopCat.toSSet) ⟶ TopCat.toSSet.obj (realisation A) where
  app L := (TopCat.toSSet.map (TopCat.ofHom (forget A L.unop))).app L
  naturality _ _ _ := rfl

/-- The second coordinate of the image of a point in the interval. -/
def time {n : SimplexCategory} (θ : n ⟶ ⦋1⦌) (t : stdSimplex ℝ (Fin (n.len + 1))) : unitInterval :=
  ⟨stdSimplex.map θ.toOrderHom t 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩

/-- The second coordinate is continuous. -/
theorem continuous_time {n : SimplexCategory} (θ : n ⟶ ⦋1⦌) : Continuous (time θ) :=
  Continuous.subtype_mk ((continuous_apply 1).comp
    (continuous_subtype_val.comp (stdSimplex.continuous_map _))) _

/-- The second coordinate of the image of a point along two maps. -/
theorem time_comp {m n : SimplexCategory} (α : m ⟶ n) (θ : n ⟶ ⦋1⦌)
    (t : stdSimplex ℝ (Fin (m.len + 1))) :
    time (α ≫ θ) t = time θ (stdSimplex.map α.toOrderHom t) :=
  Subtype.ext (congrArg (fun v : stdSimplex ℝ (Fin 2) ↦ v 1)
    (stdSimplex.map_comp_apply α.toOrderHom θ.toOrderHom t).symm)

/-- The second coordinate at the first end of the interval. -/
theorem time_const_zero {n : SimplexCategory} (t : stdSimplex ℝ (Fin (n.len + 1))) :
    time (SimplexCategory.const n ⦋1⦌ 0) t = 0 := by
  refine Subtype.ext ((FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans ?_)
  exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.1 hi).2 zero_ne_one

/-- The second coordinate at the last end of the interval. -/
theorem time_const_one {n : SimplexCategory} (t : stdSimplex ℝ (Fin (n.len + 1))) :
    time (SimplexCategory.const n ⦋1⦌ 1) t = 1 := by
  refine Subtype.ext ((FunOnFinite.linearMap_apply_apply ℝ ℝ _ _ _).trans ?_)
  exact (Finset.sum_congr (Finset.filter_true_of_mem fun _ _ ↦ rfl) fun _ _ ↦ rfl).trans t.2.2

/-- The singular simplices of marked points slide to the simplices of the chosen vertices. -/
def slideAll : diag.obj (markedPoints A ⋙ TopCat.toSSet) ⊗ Δ[1] ⟶
    TopCat.toSSet.obj (realisation A) where
  app L := ↾fun τ ↦ (TopCat.toSSetObjEquiv (realisation A) L).symm ⟨fun t ↦ slide L.unop
    (TopCat.toSSetObjEquiv ((markedPoints A).obj L) L τ.1 t,
      time (SSet.stdSimplex.objEquiv τ.2) t, t), by
        have := continuous_time (SSet.stdSimplex.objEquiv τ.2)
        fun_prop⟩
  naturality L M α := by
    ext τ
    refine (TopCat.toSSetObjEquiv (realisation A) M).injective (ContinuousMap.ext fun t ↦ ?_)
    refine (slide_pullMarks α.unop (TopCat.toSSetObjEquiv ((markedPoints A).obj L) L τ.1
      (stdSimplex.map α.unop.toOrderHom t)) _ t).trans ?_
    exact congrArg (fun c ↦ slide L.unop (_, c, stdSimplex.map α.unop.toOrderHom t))
      (time_comp α.unop (SSet.stdSimplex.objEquiv τ.2) t)

/-- Forgetting marks is homotopic to taking the simplices of the chosen vertices. -/
theorem mk_forgetAll_eq : HomotopyClass.mk (forgetAll A) = HomotopyClass.mk
    (diag.map (Functor.whiskerRight (vertexHom A) TopCat.toSSet) ≫ evaluation A) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h := slideAll A
      h₀ := ?_
      h₁ := ?_
      rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }
  · ext L τ
    refine (TopCat.toSSetObjEquiv (realisation A) L).injective (ContinuousMap.ext fun t ↦ ?_)
    let p := TopCat.toSSetObjEquiv ((markedPoints A).obj L) L τ t
    obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
    change slide L.unop (p, time (SimplexCategory.const _ ⦋1⦌ 0) t, t) = p.1.1
    rw [time_const_zero, slide_eq h hφ, mix_zero, h]
  · ext L τ
    refine (TopCat.toSSetObjEquiv (realisation A) L).injective (ContinuousMap.ext fun t ↦ ?_)
    let p := TopCat.toSSetObjEquiv ((markedPoints A).obj L) L τ t
    obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p
    change slide L.unop (p, time (SimplexCategory.const _ ⦋1⦌ 1) t, t) =
      evaluate L.unop (vertexMap L.unop p, t)
    rw [time_const_one, slide_eq h hφ, mix_one, vertexMap_eq h hφ, evaluate_along]

/-- **The diagonal of the singular simplices of a semisimplicial space, with degeneracies, is weakly
equivalent to the singular simplices of the realisation.** -/
theorem isWeakEquivalence_evaluation : IsWeakEquivalence (evaluation A) := by
  have h₁ := isWeakEquivalence_smallMarkedι A
  have h₂ : IsWeakEquivalence (diag.map (smallMarkedι A) ≫ forgetAll A) := by
    let U := smallSubcomplex (realisation A) (markCover id)
    let e : diag.obj ((Functor.const _).obj U.toSSet) ≅ U.toSSet :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
    exact (isWeakEquivalence_smallForget A).comp ((isWeakEquivalence_of_isIso e.hom).comp
      (FurtherNotions.SmallSingular.isWeakEquivalence_smallSubcomplex_ι _ _
        (iUnion_markCover A continuous_id)))
  have h₃ := (h₁.of_comp_left h₂).of_homotopyClass_eq (mk_forgetAll_eq A)
  exact (isWeakEquivalence_diag_vertexHom A).of_comp_left h₃

end FurtherTheorems.SemisimplicialRealisation
