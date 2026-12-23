import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Free
import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Linear functors over the operad of left modules

A coCartesian fibration of infinity-operads `q : M^⊗ ⟶ LM^⊗` exhibits the infinity-category of its
objects over `m` as left tensored over the monoidal infinity-category `C^⊗`, its part over
`Assoc^⊗`.  A linear functor is a map over `LM^⊗` that preserves coCartesian edges and is given on
`C^⊗` (Lurie, *Higher algebra*, Definition 4.6.2.7).

The same data over `N(Δᵒᵖ)` are the monoidal infinity-category `C^⊛`, the infinity-category `M^⊛` of
the inert edges of `M^⊗` over the morphisms that forget the module, and the map `M^⊛ ⟶ C^⊛` that
takes the targets of these edges (Notation 4.2.2.17).

## Main definitions

* `InfinityCat.IsOperadicLinearFunctor q q' φ F`: `F` is linear over `LM^⊗`.
* `InfinityCat.operadicLinearFunctors q q' φ`: the infinity-category of these functors.
* `InfinityCat.operadicMonoidal q`: the monoidal infinity-category `C^⊛ ⟶ N(Δᵒᵖ)`.
* `InfinityCat.operadicTensored q`: the map `M^⊛ ⟶ C^⊛`.
* `InfinityCat.operadicMonoidalMap`: the map `C^⊛ ⟶ D^⊛` of a monoidal functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits FurtherTheory

noncomputable section

namespace InfinityCat

variable {M N : SSet.{u}} (q : M ⟶ lmNerve.{u}) (q' : N ⟶ lmNerve.{u})

section Functors

variable (φ : lmAlgebraPart q ⟶ lmAlgebraPart q')

/-- A map `F : M^⊗ ⟶ N^⊗` is a *linear functor over `LM^⊗`* if it is a map over `LM^⊗`, carries
coCartesian edges to coCartesian edges and restricts to the given functor `φ` on the parts over
`Assoc^⊗`.

See more: lurie-ha p.623
Convention: in the source `q` and `q'` are coCartesian fibrations of infinity-operads and `φ` identifies their parts over `Assoc^⊗` with one monoidal infinity-category; here they may be any maps. -/
def IsOperadicLinearFunctor (F : M ⟶ N) : Prop :=
  F ≫ q' = q ∧ (∀ e : M _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e)) ∧
    pullback.fst q assToLM ≫ F = φ ≫ pullback.fst q' assToLM

/-- The infinity-category of linear functors over `LM^⊗`: in the simplicial set of maps from `M^⊗`
to `N^⊗`, the simplices that lie over `LM^⊗`, restrict to `φ` and have linear functors as
vertices.

See more: lurie-ha p.623
Convention: `q`, `q'` and `φ` may be any maps, as for `IsOperadicLinearFunctor`. -/
def operadicLinearFunctors : ((ihom M).obj N).Subcomplex :=
  fibre ((ihom M).map q') (homVertexEquiv M lmNerve.{u} q) ⊓
    fibre ((MonoidalClosed.pre (pullback.fst q assToLM)).app N)
      (homVertexEquiv (lmAlgebraPart q) N (φ ≫ pullback.fst q' assToLM)) ⊓
    fullSubcomplex ((ihom M).obj N)
      {x | IsOperadicLinearFunctor q q' φ ((homVertexEquiv M N).symm x)}

end Functors

/-- The monoidal infinity-category `C^⊛ ⟶ N(Δᵒᵖ)`: the part of `C^⊗` over the cuts.

See more: lurie-ha p.518 -/
def operadicMonoidal : pullback (lmAlgebraProj q) cutNerve.{u} ⟶ NDelta.{u} 1 :=
  planarOperadOfFibration (lmAlgebraProj q) ≫ AssociativeCut.simplexIso.inv

variable {q q'} in
/-- The map `C^⊛ ⟶ D^⊛` of a monoidal functor `C^⊗ ⟶ D^⊗`. -/
def operadicMonoidalMap (φ : lmAlgebraPart q ⟶ lmAlgebraPart q')
    (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q) :
    pullback (lmAlgebraProj q) cutNerve.{u} ⟶ pullback (lmAlgebraProj q') cutNerve.{u} :=
  pullback.map _ _ _ _ φ (𝟙 _) (𝟙 _) (by rw [hφ, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id])

/-- The two forms of `N(Δᵒᵖ)` in a larger universe. -/
def asSmallDown : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ AsSmall.down)

/-- The inert edges of `M^⊗` that are the objects of `M^⊛`. -/
def inertArrow : (lmNaturalInert q : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj M :=
  (lmNaturalInert q).ι ≫ pullback.fst _ _

/-- The projection of `M^⊛` to `N(Δᵒᵖ)`. -/
def operadicTensoredBase : (lmNaturalInert q : SSet.{u}) ⟶ deltaOpNerve.{u} :=
  (lmNaturalInert q).ι ≫ lmNaturalProj q ≫ asSmallDown

/-- The morphisms of `LM^⊗` that forget the module end in the cuts. -/
theorem curry_lcutGammaNerve_arrowEnd :
    MonoidalClosed.curry (intervalTimesDeltaOp ≫ lcutGammaNerve.{u}) ≫ arrowEnd _ 1 =
      asSmallDown ≫ cutNerve ≫ assToLM := by
  rw [curry_arrowEnd]
  ext n x
  exact ULift.ext _ _ (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _))

/-- The targets of the inert edges lie over the cuts. -/
theorem inertArrow_arrowEnd : (inertArrow q ≫ arrowEnd M 1) ≫ q =
    (operadicTensoredBase q ≫ cutNerve) ≫ assToLM := by
  rw [inertArrow, operadicTensoredBase, Category.assoc, Category.assoc, ← map_arrowEnd,
    pullback.condition_assoc, curry_lcutGammaNerve_arrowEnd]
  rfl

/-- The map `M^⊛ ⟶ C^⊛` that takes the target of an inert edge.

See more: lurie-ha p.518 ; lurie-ha p.519 -/
def operadicTensored : (lmNaturalInert q : SSet.{u}) ⟶ pullback (lmAlgebraProj q) cutNerve.{u} :=
  pullback.lift (pullback.lift (inertArrow q ≫ arrowEnd M 1) (operadicTensoredBase q ≫ cutNerve)
    (inertArrow_arrowEnd q)) (operadicTensoredBase q) (pullback.lift_snd _ _ _)

end InfinityCat
