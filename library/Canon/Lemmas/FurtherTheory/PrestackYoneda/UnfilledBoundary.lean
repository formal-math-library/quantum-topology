import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsAtObject
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ChainFiller
import Canon.Lemmas.FurtherTheory.PrestackYoneda.LoopTetrahedra

/-!
# A boundary of animated algebras without filler

A cycle of degree one in a semifree algebra `S` gives a loop of maps from the polynomial algebra
in one variable to `S`, hence a tetrahedron boundary of animated algebras with three strict
faces.  The boundary has a filler only if the cycle is exact.  So animated algebras are not the
nerve of a category.

* `DerivedGeometry.lineLoop`: the loop.
* `DerivedGeometry.exists_primitive_of_extension`: a filler makes the cycle exact.
* `DerivedGeometry.exists_boundary_not_extends`: a boundary without filler.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace DerivedGeometry

open CoherentNerve CommDGAlgCat

section Loop

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k) {c : S.obj.carrier}
  (hc : c ∈ S.obj.deg 1) (hdc : S.obj.d c = 0)

/-- The loop at zero of a cycle of degree one. -/
def loopCycle : (cycleSpace S).obj (op ⦋1⦌) :=
  mkCycle S (formTerm S 1 c (PolynomialForm.relativeClass k 1))
    (by
      have h := formTerm_mem S hc (PolynomialForm.relativeClass_mem k 1)
      rwa [Nat.cast_one, add_neg_cancel] at h) (by
      rw [d_formTerm, hdc, PolynomialForm.d_relativeClass, formTerm_zero, add_zero, formTerm,
        TensorProduct.zero_tmul, map_zero])

/-- Its ends are zero. -/
theorem δ_loopCycle (i : Fin 2) :
    cycleVal S ((cycleSpace S).map (SimplexCategory.δ i).op (loopCycle S hc hdc)) = 0 := by
  refine (cycleVal_map S _ _).trans ((formsAlgMap_δ_formTerm S i _ _).trans ?_)
  rw [PolynomialForm.pullback_relativeClass, formTerm_zero]

end Loop

variable {k : Type u} [CommRing k] {S : SemifreeObj k}

/-- The point of the cycles with a given value at the variable. -/
abbrev linePoint {d : SimplexCategoryᵒᵖ} (x : (cycleSpace S.1).obj d) :
    (pointsSpace S.1 ⟨1⟩).obj d :=
  MvPolynomial.aeval fun _ => (show (cycleAlgebra S.1).obj d from x)

theorem map_linePoint {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (cycleSpace S.1).obj d) :
    (pointsSpace S.1 ⟨1⟩).map θ (linePoint x) = linePoint ((cycleSpace S.1).map θ x) := by
  refine MvPolynomial.algHom_ext fun j => ?_
  show ((cycleAlgebra S.1).map θ).hom (MvPolynomial.aeval _ (MvPolynomial.X j)) = _
  rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

variable (S) in
/-- The map from the polynomial algebra that takes the variable to zero. -/
def lineZero : (polynomialInclusion k).obj ⟨1⟩ ⟶ S :=
  (homEquiv' _ _).symm (simplexOfPoint (d := op ⦋0⦌)
    (linePoint (0 : (cycleAlgebra S.1).obj (op ⦋0⦌))))

variable {c : S.1.obj.carrier} (hc : c ∈ S.1.obj.deg 1) (hdc : S.1.obj.d c = 0)

theorem δ_simplexOfPoint_loopCycle (i : Fin 2) :
    (sHom ((polynomialInclusion k).obj ⟨1⟩) S).δ i
      (simplexOfPoint (linePoint (loopCycle S.1 hc hdc))) = homEquiv' _ _ (lineZero S) := by
  refine (map_simplexOfPoint _ _).trans (Eq.trans (congrArg simplexOfPoint ?_)
    (Equiv.apply_symm_apply _ _).symm)
  exact (map_linePoint _ _).trans (congrArg linePoint (cycle_ext _ (δ_loopCycle S.1 hc hdc i)))

/-- The loop of maps from the polynomial algebra given by a cycle of degree one. -/
def lineLoop : SSet.Edge (X := sHom ((polynomialInclusion k).obj ⟨1⟩) S)
    (homEquiv' _ _ (lineZero S)) (homEquiv' _ _ (lineZero S)) :=
  SSet.Edge.mk (simplexOfPoint (linePoint (loopCycle S.1 hc hdc)))
    (δ_simplexOfPoint_loopCycle hc hdc 1) (δ_simplexOfPoint_loopCycle hc hdc 0)

theorem lineLoop_target :
    (sHom ((polynomialInclusion k).obj ⟨1⟩) S).δ 0 (lineLoop hc hdc).edge =
      homEquiv' _ _ (lineZero S ≫ 𝟙 S) :=
  (lineLoop hc hdc).tgt_eq.trans (congrArg (homEquiv' _ _) (Category.comp_id _).symm)

/-- The triangle of a chain of two maps. -/
abbrev strictTriangle {A B D : SemifreeObj k} (f : A ⟶ B) (g : B ⟶ D) : (DGAlgebra k) _⦋2⦌ :=
  (ofNerve (SemifreeObj k)).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)

/-- The faces of a tetrahedron on the loop. -/
def loopFaces : Fin 4 → (DGAlgebra k) _⦋2⦌ :=
  ![strictTriangle (𝟙 S) (𝟙 S), strictTriangle (lineZero S) (𝟙 S),
    strictTriangle (lineZero S) (𝟙 S),
    triangle (lineZero S) (𝟙 S) (lineLoop hc hdc).edge (lineLoop_target hc hdc)]

/-- They fit together. -/
theorem exists_loopBoundary : ∃ β : (∂Δ[3] : SSet.{u + 1}) ⟶ DGAlgebra k,
    ∀ j, SSet.boundary.ι j ≫ β = SSet.yonedaEquiv.symm (loopFaces hc hdc j) := by
  let E {A B : SemifreeObj k} (f : A ⟶ B) : (DGAlgebra k) _⦋1⦌ :=
    (ofNerve (SemifreeObj k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  have s₀ {A B D : SemifreeObj k} (f : A ⟶ B) (g : B ⟶ D) :
      (DGAlgebra k).δ 0 (strictTriangle f g) = E g :=
    (SSet.δ_naturality_apply (ofNerve (SemifreeObj k)) 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq f g))
  have s₁ {A B D : SemifreeObj k} (f : A ⟶ B) (g : B ⟶ D) :
      (DGAlgebra k).δ 1 (strictTriangle f g) = E (f ≫ g) :=
    (SSet.δ_naturality_apply (ofNerve (SemifreeObj k)) 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq f g))
  have s₂ {A B D : SemifreeObj k} (f : A ⟶ B) (g : B ⟶ D) :
      (DGAlgebra k).δ 2 (strictTriangle f g) = E f :=
    (SSet.δ_naturality_apply (ofNerve (SemifreeObj k)) 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq f g))
  have e₀ : (DGAlgebra k).δ 0 (loopFaces hc hdc 3) = E (𝟙 S) :=
    δ_zero_triangle _ _ _ (lineLoop_target hc hdc)
  have e₁ : (DGAlgebra k).δ 1 (loopFaces hc hdc 3) = E (lineZero S) :=
    (δ_one_triangle _ _ _ (lineLoop_target hc hdc)).trans (congrArg E ((congrArg
      (homEquiv' _ _).symm (lineLoop hc hdc).src_eq).trans (Equiv.symm_apply_apply _ _)))
  have e₂ : (DGAlgebra k).δ 2 (loopFaces hc hdc 3) = E (lineZero S) :=
    δ_two_triangle _ _ _ (lineLoop_target hc hdc)
  refine SSet.boundary.exists_desc _ fun j l h => ?_
  rw [SSet.δ_comp_yonedaEquiv_symm, SSet.δ_comp_yonedaEquiv_symm]
  refine congrArg SSet.yonedaEquiv.symm ?_
  fin_cases j <;> fin_cases l <;> try exact absurd h (by decide)
  · exact (s₀ _ _).trans (s₀ _ _).symm
  · exact (s₁ _ _).trans ((congrArg E (Category.comp_id _)).trans (s₀ _ _).symm)
  · exact (s₂ _ _).trans e₀.symm
  · rfl
  · exact (s₂ _ _).trans e₁.symm
  · exact (s₂ _ _).trans e₂.symm

/-- The simplicial functor of points at one variable. -/
abbrev lineValues : EnrichedFunctor SSet.{u} (SemifreeObj k)
    (ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y) :=
  enrichedPointsAt ⟨1⟩

/-- The value at the variable of a family of maps between the points of the polynomial algebra
and those of `S`. -/
def valueAtVariable (S : SemifreeObj k) :
    sHom (lineValues.obj ((polynomialInclusion k).obj ⟨1⟩)) (lineValues.obj S) ⟶
      pointsSpace S.1 ⟨1⟩ where
  app d := ↾fun φ => (show Functor.HomObj (pointsSpace ((polynomialInclusion k).obj ⟨1⟩).1 ⟨1⟩)
    (pointsSpace S.1 ⟨1⟩) (coyoneda.obj (op d)) from φ).app d (𝟙 d) (tautologicalPoint ⟨1⟩ d)
  naturality d d' θ := by
    ext φ
    let ψ : Functor.HomObj (pointsSpace ((polynomialInclusion k).obj ⟨1⟩).1 ⟨1⟩)
      (pointsSpace S.1 ⟨1⟩) (coyoneda.obj (op d)) := φ
    have h := ConcreteCategory.congr_hom (ψ.naturality θ (𝟙 d)) (tautologicalPoint ⟨1⟩ d)
    refine Eq.trans ?_ h
    show ψ.app d' (θ ≫ 𝟙 d') (tautologicalPoint ⟨1⟩ d') =
      ψ.app d' (𝟙 d ≫ θ) ((pointsSpace ((polynomialInclusion k).obj ⟨1⟩).1 ⟨1⟩).map θ
        (tautologicalPoint ⟨1⟩ d))
    rw [Category.comp_id, Category.id_comp]
    exact congrArg (ψ.app d' θ) (map_tautologicalPoint ⟨1⟩ θ).symm

theorem valueAtVariable_simplexOfPoint {d : SimplexCategoryᵒᵖ}
    (g : (pointsSpace S.1 ⟨1⟩).obj d) :
    (valueAtVariable S).app d ((lineValues.map ((polynomialInclusion k).obj ⟨1⟩) S).app d
      (simplexOfPoint g)) = g :=
  (bijective_simplexOfPoint ⟨1⟩ d).injective (simplexOfPoint_postcomp (simplexOfPoint g))

variable [Algebra ℚ k]

/-- A cycle of degree one is exact when the boundary of its loop bounds a tetrahedron of
spaces. -/
theorem exists_primitive_of_tetrahedron (T : SSet.infinityCategoryOfSpaces.{u} _⦋3⦌)
    (hT : ∀ j, SSet.infinityCategoryOfSpaces.{u}.δ j T =
      (mapOfEnriched lineValues).app (op ⦋2⦌) (loopFaces hc hdc j)) :
    ∃ b : S.1.obj.carrier, S.1.obj.d b = c := by
  let F := lineValues (k := k)
  let R : SemifreeObj k := (polynomialInclusion k).obj ⟨1⟩
  let z₀ := homEquiv' _ _ ((underlying F).map (lineZero S))
  have hz₀ : (F.map R S).app _ (homEquiv' _ _ (lineZero S)) = z₀ :=
    (homEquiv'_underlying F (lineZero S)).symm
  let E : SSet.Edge (X := sHom (F.obj R) (F.obj S)) z₀ z₀ :=
    SSet.Edge.mk ((F.map R S).app (op ⦋1⦌) (lineLoop hc hdc).edge)
      ((SSet.δ_naturality_apply (F.map R S) 1 _).symm.trans
        ((congrArg _ (lineLoop hc hdc).src_eq).trans hz₀))
      ((SSet.δ_naturality_apply (F.map R S) 0 _).symm.trans
        ((congrArg _ (lineLoop hc hdc).tgt_eq).trans hz₀))
  have hE := homMk_loop_eq_id ((underlying F).map (lineZero S)) ((underlying F).map_id S) E T
    ((hT 3).trans (mapOfEnriched_triangle F _ _ _ (lineLoop_target hc hdc)))
    ((hT 2).trans (mapOfEnriched_ofNerve_mk₂ F _ _))
    ((hT 1).trans (mapOfEnriched_ofNerve_mk₂ F _ _))
    ((hT 0).trans (mapOfEnriched_ofNerve_mk₂ F _ _))
  have : SSet.KanComplex (F.obj S).obj := (F.obj S).property
  have : SSet.KanComplex (sHom (F.obj R) (F.obj S)) :=
    inferInstanceAs (SSet.KanComplex ((ihom (F.obj R).obj).obj (F.obj S).obj))
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (SSet.Edge.id _) E
    (SSet.Edge.id _)).2 ((congrArg (_ ≫ ·) hE).trans (Category.comp_id _))
  let z : (pointsSpace S.1 ⟨1⟩) _⦋2⦌ := (valueAtVariable S).app (op ⦋2⦌) s.simplex
  have hz {x} {j : Fin 3} (h : (sHom (F.obj R) (F.obj S)).δ j s.simplex = x) :
      (pointsSpace S.1 ⟨1⟩).δ j z = (valueAtVariable S).app (op ⦋1⦌) x :=
    (SSet.δ_naturality_apply (valueAtVariable S) j s.simplex).symm.trans (congrArg _ h)
  have hid : (valueAtVariable S).app (op ⦋1⦌) (SSet.Edge.id z₀).edge =
      linePoint (0 : (cycleAlgebra S.1).obj (op ⦋1⦌)) := by
    refine (SSet.σ_naturality_apply (valueAtVariable S) 0 _).trans ?_
    rw [← hz₀]
    refine (congrArg (fun x => (pointsSpace S.1 ⟨1⟩).σ 0 ((valueAtVariable S).app (op ⦋0⦌)
      ((F.map R S).app (op ⦋0⦌) x))) (Equiv.apply_symm_apply _ _)).trans ?_
    rw [valueAtVariable_simplexOfPoint]
    exact (map_linePoint _ _).trans (congrArg linePoint
      (map_zero ((cycleAlgebra S.1).map (SimplexCategory.σ 0).op).hom))
  let G : (cycleSpace S.1).obj (op ⦋2⦌) :=
    (show MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra S.1).obj (op ⦋2⦌) from z) (MvPolynomial.X 0)
  have hG (j : Fin 3) (x : (cycleSpace S.1).obj (op ⦋1⦌))
      (h : (pointsSpace S.1 ⟨1⟩).δ j z = linePoint x) :
      (formsAlgMap S.1 (SimplexCategory.δ j).op).toAlgHom (cycleVal S.1 G) = cycleVal S.1 x :=
    (cycleVal_map S.1 _ G).symm.trans (congrArg (cycleVal S.1) ((congrArg
      (fun g : MvPolynomial (Fin 1) k →ₐ[k] (cycleAlgebra S.1).obj (op ⦋1⦌) =>
        g (MvPolynomial.X 0)) h).trans (MvPolynomial.aeval_X _ _)))
  refine exists_primitive_of_filler (n := 1) hdc (d_cycleVal S.1 G) fun j => ?_
  by_cases hj : j = 0
  · subst hj
    rw [if_pos rfl]
    exact hG 0 _ ((hz s.d₀).trans (valueAtVariable_simplexOfPoint _))
  · rw [if_neg hj]
    obtain rfl | rfl := (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) j hj
    · exact hG 1 _ ((hz s.d₁).trans hid)
    · exact hG 2 _ ((hz s.d₂).trans hid)

/-- A cycle of degree one is exact when the boundary of its loop bounds a tetrahedron of animated
algebras. -/
theorem exists_primitive_of_extension {β : (∂Δ[3] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hβ : ∀ j, SSet.boundary.ι j ≫ β = SSet.yonedaEquiv.symm (loopFaces hc hdc j))
    {τ : Δ[3] ⟶ animatedAlgebras k} (hτ : ∂Δ[3].ι ≫ τ = β ≫ toAnimated k) :
    ∃ b : S.1.obj.carrier, S.1.obj.d b = c := by
  let U := animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex ⟨1⟩)
  refine exists_primitive_of_tetrahedron hc hdc (SSet.yonedaEquiv (τ ≫ U)) fun j => ?_
  rw [← InfinityCat.yonedaEquiv_δ_comp, ← SSet.boundary.ι_ι_assoc, reassoc_of% hτ,
    reassoc_of% (hβ j), SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  exact toPresheaves_evalAt ⟨1⟩ (op ⦋2⦌) _

/-- **Some tetrahedron boundary of animated algebras has no filler.** -/
theorem exists_boundary_not_extends : ∃ σ : (∂Δ[3] : SSet.{1}) ⟶ animatedAlgebras ℚ,
    ¬ ∃ τ : Δ[3] ⟶ animatedAlgebras ℚ, ∂Δ[3].ι ≫ τ = σ := by
  let S : SemifreeObj ℚ := ⟨DGExamples.closedOddDual, DGExamples.isSemifree_closedOddDual⟩
  have hc : (DualNumber.eps : DualNumber ℚ) ∈ S.1.obj.deg 1 := DGExamples.oddEps_mem
  obtain ⟨β, hβ⟩ := exists_loopBoundary hc rfl
  refine ⟨β ≫ toAnimated ℚ, fun ⟨τ, hτ⟩ => ?_⟩
  obtain ⟨b, hb⟩ := exists_primitive_of_extension hc rfl hβ hτ
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hb).symm

end DerivedGeometry

end
