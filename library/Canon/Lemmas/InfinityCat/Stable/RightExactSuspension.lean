import Canon.AlgebraicTopology.Quasicategory.Stable.SuspensionSquare
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder

/-!
# Suspension of right exact functors

Let `D` be a pointed quasicategory with a functorial choice of suspension squares whose suspension
is an equivalence.  Composing right exact maps out of `D` with these squares gives a functorial
choice of suspension squares of right exact maps, and their suspension is precomposition with the
suspension of `D`, so an equivalence (Lurie, *Higher algebra*, Proposition 1.1.3.6).

## Main results

* `InfinityCat.isZeroVertex_of_isStronglyInitial`: initial objects of pointed quasicategories are
  zero objects.
* `InfinityCat.isPushoutSquare_rightExactFunctors`: pushouts are tested vertex by vertex.
* `InfinityCat.exists_suspensionSquares_rightExactFunctors`: the squares and their suspension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D E X : SSet.{u}}

/-- An initial object of a pointed quasicategory is a zero object. -/
theorem isZeroVertex_of_isStronglyInitial [Quasicategory X] (hz : ∃ z, IsZeroVertex X z)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) : IsZeroVertex X x := by
  obtain ⟨z, hzi, hzt⟩ := hz
  refine ⟨hx.isHomInitial, ?_⟩
  obtain ⟨θ, hθ₀, hθ₁⟩ := exists_homotopy_const_of_isStronglyFinal
    ((isStronglyFinal_iff_isHomTerminal z).2 hzt)
  obtain ⟨b, hb₀, hb₁⟩ := exists_homotopy_of_isStronglyInitial_values (SSet.const z : X ⟶ X)
    (SSet.const x) fun k => by
      rw [SSet.const_app_vertex]
      exact isStronglyInitial_of_isHomInitial hzi
  obtain ⟨H, H₀, H₁, -⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls θ hθ₀ hθ₁ ≫ MapEdge.cls b hb₀ hb₁)
  exact isHomTerminal_of_isHomInitial_of_transformation hx.isHomInitial H H₀ H₁

variable [Quasicategory D] [Quasicategory E]

omit [Quasicategory D] in
/-- A square of right exact maps that is a pushout square at every object is a pushout square. -/
theorem isPushoutSquare_rightExactFunctors
    (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (rightExactFunctors D E : SSet.{u}))
    (h : ∀ d : D _⦋0⦌, IsPushoutSquare
      ((unitSquareTriangle 0 1).map (z ≫ (rightExactFunctors D E).ι ≫ SSet.evalAt E d))
      ((unitSquareTriangle 1 0).map (z ≫ (rightExactFunctors D E).ι ≫ SSet.evalAt E d))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  refine (isPushoutSquare_iff_isColimitCocone z).2
    (isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_)
  refine isColimitCocone_of_evalAt
    (ι₁_comp_comp_eq_const _ (ι₁_spanCollapse_comp z)) fun d => ?_
  have e := (isPushoutSquare_iff_isColimitCocone _).1 (h d)
  rw [Category.assoc, Category.assoc]
  exact e

/-- **A functorial choice of suspension squares of right exact maps, whose suspension is an
equivalence when that of the source is one.** -/
theorem exists_suspensionSquares_rightExactFunctors (hE : SSet.HasFiniteColimits E)
    (hD : ∃ z, IsZeroVertex D z) (σ : D ⟶ (suspensionDiagrams D : SSet.{u}))
    (h₀ : σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D (unitSquareVertex 0 0) = 𝟙 D)
    (hS : IsEquivalence
      (σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D (unitSquareVertex 1 1))) :
    ∃ s : (rightExactFunctors D E : SSet.{u}) ⟶
        (suspensionDiagrams (rightExactFunctors D E : SSet.{u}) : SSet.{u}),
      s ≫ (suspensionDiagrams _).ι ≫ SSet.evalAt _ (unitSquareVertex 0 0) = 𝟙 _ ∧
        IsEquivalence (s ≫ (suspensionDiagrams _).ι ≫ SSet.evalAt _ (unitSquareVertex 1 1)) := by
  let X : SSet.{u} := (rightExactFunctors D E : SSet.{u})
  let σ' : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⊗ D ⟶ D :=
    MonoidalClosed.uncurry (σ ≫ (suspensionDiagrams D).ι)
  have hev : ∀ q, σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D q =
      lift (SSet.const q) (𝟙 D) ≫ σ' := fun q => by rw [← Category.assoc, comp_evalAt]
  let ev : D ⊗ X ⟶ E := D ◁ (rightExactFunctors D E).ι ≫ (ihom.ev D).app E
  have hG : ∀ G : X _⦋0⦌, homOfVertex G.1 = lift (𝟙 D) (SSet.const G) ≫ ev := fun G =>
    (homOfVertex_app_eq (rightExactFunctors D E).ι G).trans
      (congrArg (lift (𝟙 D) (SSet.const G) ≫ ·) (MonoidalClosed.uncurry_eq _))
  let A : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⊗ X ⟶ (ihom D).obj E := MonoidalClosed.curry
    (lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ σ') (snd _ _ ≫ snd _ _) ≫ ev)
  -- the values of the family
  have hA : ∀ q (G : X _⦋0⦌), homOfVertex (A.app _ (q, G)) =
      (σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D q) ≫ homOfVertex G.1 := fun q G => by
    refine (homOfVertex_app_eq A (q, G)).trans ?_
    rw [MonoidalClosed.uncurry_curry, hev, hG]
    simp only [← Category.assoc]
    congr 1
  have hmem : ∀ d : D _⦋0⦌, IsCoexactTriangle D (σ.app _ d).1 ∧
      IsZeroVertex D (squareCorner D (σ.app _ d).1 1 0) := fun d => by
    have h := (σ.app _ d).2 (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h
  have hcorner : ∀ q (d : D _⦋0⦌), (σ ≫ (suspensionDiagrams D).ι ≫ SSet.evalAt D q).app _ d =
      (homOfVertex (σ.app _ d).1).app _ q := fun q d => by
    rw [← Category.assoc]
    exact (homOfVertex_app_app (σ ≫ (suspensionDiagrams D).ι) d q).symm
  -- corners with zero values give initial objects
  have hzero : ∀ (q : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (G : X _⦋0⦌),
      (∀ d, IsZeroVertex D ((homOfVertex (σ.app _ d).1).app _ q)) →
        SSet.IsRightExact (homOfVertex (A.app _ (q, G))) ∧ IsStronglyInitial (A.app _ (q, G)) :=
    fun q G hq => isRightExact_and_isStronglyInitial_of_values hE fun d => by
      have e := congrArg (fun φ : D ⟶ E => φ.app _ d) (hA q G)
      have e' := homOfVertex_app_app A (q, G) d
      refine (congrArg IsStronglyInitial (e'.symm.trans e)).mpr ?_
      rw [NatTrans.comp_app_apply, hcorner]
      exact isStronglyInitial_app_of_isRightExact ((vertex_mem_fullSubcomplex_iff G.1).1 G.2)
        (isStronglyInitial_of_isHomInitial (hq d).1)
  have hrex : ∀ q (G : X _⦋0⦌), SSet.IsRightExact (homOfVertex (A.app _ (q, G))) := by
    rintro ⟨a, b⟩ G
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · change SSet.IsRightExact (homOfVertex (A.app _ (unitSquareVertex 0 0, G)))
      rw [hA, h₀, Category.id_comp]
      exact (vertex_mem_fullSubcomplex_iff G.1).1 G.2
    · exact (hzero (unitSquareVertex 0 1) G fun d => (hmem d).1.1).1
    · exact (hzero (unitSquareVertex 1 0) G fun d => (hmem d).2).1
    · change SSet.IsRightExact (homOfVertex (A.app _ (unitSquareVertex 1 1, G)))
      rw [hA]
      exact isRightExact_comp hS.isRightExact ((vertex_mem_fullSubcomplex_iff G.1).1 G.2)
  have hArange : Subcomplex.range A ≤ rightExactFunctors D E :=
    range_le_fullSubcomplex A fun y => hrex y.1 y.2
  let A' : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⊗ X ⟶ X := Subcomplex.lift A hArange
  let s₀ : X ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj X := MonoidalClosed.curry A'
  have hsq : ∀ G : X _⦋0⦌, homOfVertex (s₀.app _ G) = lift (𝟙 _) (SSet.const G) ≫ A' := fun G => by
    rw [homOfVertex_app_eq, MonoidalClosed.uncurry_curry]
  have hsq' : ∀ q (G : X _⦋0⦌), ((homOfVertex (s₀.app _ G)).app _ q).1 = A.app _ (q, G) :=
    fun q G => by
      rw [hsq]
      exact congrArg (A.app _) (Prod.ext rfl (SSet.const_app_vertex G q))
  have hzX : ∀ (q : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (G : X _⦋0⦌),
      (∀ d, IsZeroVertex D ((homOfVertex (σ.app _ d).1).app _ q)) →
        IsZeroVertex X ((homOfVertex (s₀.app _ G)).app _ q) := fun q G hq =>
    isZeroVertex_of_isStronglyInitial (exists_isZeroVertex_rightExactFunctors hE hD)
      (isStronglyInitial_of_val ((congrArg IsStronglyInitial (hsq' q G)).mpr (hzero q G hq).2))
  have hpo : ∀ G : X _⦋0⦌, IsPushoutSquare
      ((unitSquareTriangle 0 1).map (homOfVertex (s₀.app _ G)))
      ((unitSquareTriangle 1 0).map (homOfVertex (s₀.app _ G))) := fun G => by
    refine isPushoutSquare_rightExactFunctors _ fun d => ?_
    have e : homOfVertex (s₀.app _ G) ≫ (rightExactFunctors D E).ι ≫ SSet.evalAt E d =
        homOfVertex (σ.app _ d).1 ≫ homOfVertex G.1 := by
      rw [hsq, Category.assoc, Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
      have eσ : homOfVertex (σ.app _ d).1 = lift (𝟙 _) (SSet.const d) ≫ σ' :=
        homOfVertex_app_eq (σ ≫ (suspensionDiagrams D).ι) d
      rw [eσ, hG]
      simp only [← Category.assoc]
      congr 1
    rw [e, isPushoutSquare_iff_isColimitCocone, ← Category.assoc, NatTrans.comp_app_apply]
    exact (isRightExact_iff_isColimitCocone _).1 ((vertex_mem_fullSubcomplex_iff G.1).1 G.2) _ _ _
      ((isPushoutSquare_iff_isColimitCocone _).1 (hmem d).1.2)
  have hrange : Subcomplex.range s₀ ≤ suspensionDiagrams X := by
    rintro n _ ⟨G, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact ⟨⟨hzX _ _ fun d => (hmem d).1.1, hpo _⟩, hzX _ _ fun d => (hmem d).2⟩
  refine ⟨Subcomplex.lift s₀ hrange, ?_, ?_⟩
  · rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
    rw [← cancel_mono (rightExactFunctors D E).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq]
    have e : (lift (SSet.const (unitSquareVertex 0 0)) (𝟙 D) ≫ σ') = 𝟙 D := (hev _).symm.trans h₀
    ext m ⟨d, G⟩
    exact congrArg (fun d' => ev.app m (d', G)) (congrArg (fun φ : D ⟶ D => φ.app m d) e)
  · refine (congrArg IsEquivalence ?_).mpr (isEquivalence_rightExactPrecomp (E := E) hS)
    rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
    rw [← cancel_mono (rightExactFunctors D E).ι, Category.assoc, Subcomplex.lift_ι,
      rightExactPrecomp_ι]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre, hev]
    ext m ⟨d, G⟩
    rfl

end InfinityCat
