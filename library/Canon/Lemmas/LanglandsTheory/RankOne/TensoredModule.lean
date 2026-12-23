import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.Operators.MonoidalModuleAction
import Canon.Lemmas.LanglandsTheory.RankOne.ImageValue

/-!
# Sheaves on a prestack as a module over sheaves on the point

`tensoredQCohAlgebra Y` is an isofibration whose composite to `N(Δᵒᵖ)` is a coCartesian fibration
and which keeps coCartesian edges; its fibre over the empty family has, up to isomorphism, the
objects of `QCoh(Y)`; and the action it defines is `(a, M) ↦ p^* a ⊗ M` for `p : Y ⟶ pt`.

## Main results

* `LanglandsTheory.RankOne.isIsofibration_tensoredQCohAlgebra` and
  `LanglandsTheory.RankOne.isCoCartesianFibration_tensoredQCoh`;
* `LanglandsTheory.RankOne.isTensorOf_action`: the action.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

section General

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {C : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal C.proj}

/-- **The action on the modules of a monoidal functor**: over `[1]` the face that keeps both
entries has as marked object the tensor product of the image of the entry and the marked object
of the face that keeps the last entry only. -/
theorem isTensorOf_facePair (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration (associativeMonoidal C.proj))
    (hf : IsMonoidalFunctor p (associativeMonoidal C.proj) f)
    {z : (fibre (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) f ≫ p)
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    {v₀ v₁ : (fibre (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) f ≫ p)
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    (E : FacePair (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) f ≫ p) z v₀ v₁) :
    InfinityCat.IsTensorOf C.proj
      ![(Limits.pullback.fst C.proj (NDelta.cut 1)).app _
          (f.app _ ((leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) f).app _ z.1)),
        (Limits.pullback.fst C.proj (NDelta.cut 1)).app _
          ((leftModuleOfFunctor.source (associativeMonoidal C.proj) f).app _ v₀.1)]
      ((Limits.pullback.fst C.proj (NDelta.cut 1)).app _
        ((leftModuleOfFunctor.source (associativeMonoidal C.proj) f).app _ v₁.1)) := by
  let q := associativeMonoidal C.proj
  let src := leftModuleOfFunctor.source q f
  let r := leftModuleOfFunctor.toAlgebra q f
  let x := (Limits.pullback.snd f (selfTensored.toOperad q)).app (op ⦋0⦌) z.1
  have hsrc : ∀ {e : (leftModuleOfFunctor q f) _⦋1⦌} {φ : NDelta.{u} 1 _⦋1⦌},
      (r ≫ p).app _ e = φ → q.app _ (src.app _ e) = NDelta.addMarked.{u}.app _ φ := by
    intro e φ h
    have hbase : src ≫ q = (r ≫ p) ≫ NDelta.addMarked := by
      rw [show src = Limits.pullback.snd f (selfTensored.toOperad q) ≫ selfTensored.source q from
        rfl, Category.assoc, selfTensored.source_comp, selfTensored.toBase, Category.assoc,
        ← reassoc_of% Limits.pullback.condition, reassoc_of% hf.1]
      rfl
    exact (congrArg (fun ψ => ψ.app (op ⦋1⦌) e) hbase).trans
      (congrArg (fun a => NDelta.addMarked.{u}.app _ a) h)
  -- the edge that forgets the marked vertex
  have hx : (selfTensored.toOperad q).app _ x = f.app _ (r.app _ z.1) :=
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun φ : leftModuleOfFunctor q f ⟶ _ => φ.app _ z.1)
        Limits.pullback.condition.symm)).trans (NatTrans.comp_app_apply _ _ _ _)
  let l : Edge (src.app _ z.1) (f.app _ (r.app _ z.1)) := Edge.mk (ihomEdge x.1)
    (ihomEdge_δ_one_eq x.1) ((ihomEdge_δ_zero_eq x.1).trans hx)
  have hz : q.app _ ((arrowEnd _ 1).app _ x.1) = NDelta.pt fun _ => ⦋1⦌ := by
    refine (congrArg (q.app _) hx).trans ?_
    exact (congrArg (fun ψ : A ⟶ NDelta.{u} 1 => ψ.app _ (r.app _ z.1)) hf.1).trans
      ((vertex_mem_fibre_iff _ _ _).1 z.2)
  have hl : q.app _ l.edge = (NDelta.edgeOf (SimplexCategory.δ (2 : Fin 3))).edge := by
    refine (ihomEdge_map_app q x.1).symm.trans ((congrArg ihomEdge x.2.2).trans ?_)
    change ihomEdge (NDelta.markedArrow.{u}.app _ (q.app _ ((arrowEnd _ 1).app _ x.1))) = _
    rw [hz]
    exact (ihomEdge_markedArrow _).trans rfl
  have cl : IsCoCartesianEdge q l.edge := selfTensored.isCoCartesianEdge_vertex x
  have hr : q.app _ (E.face₀.map src).edge =
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 3))).edge := by
    refine (hsrc E.app_face₀).trans ((InfinityCat.nerveMap_app_mk₁ _ _).trans ?_)
    refine congrArg ComposableArrows.mk₁ (congrArg Quiver.Hom.op (funext fun i => ?_))
    ext j : 3
    fin_cases i
    fin_cases j <;> rfl
  have hm : q.app _ (E.face₁.map src).edge =
      (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge := by
    refine (hsrc E.app_face₁).trans ((InfinityCat.nerveMap_app_mk₁ _ _).trans ?_)
    refine congrArg ComposableArrows.mk₁ (congrArg Quiver.Hom.op (funext fun i => ?_))
    ext j : 3
    fin_cases i
    fin_cases j <;> rfl
  refine ⟨(Limits.pullback.fst C.proj (NDelta.cut 1)).app _ (src.app _ z.1),
    Fin.forall_fin_two.2 ⟨⟨l.map _, Operators.isCoCartesianEdge_fst cl, ?_⟩,
      ⟨(E.face₀.map src).map _, Operators.isCoCartesianEdge_fst
        ((hf.isCoCartesianEdge_module_iff hp hq _).1 E.isCoCartesian_face₀).2, ?_⟩⟩,
    (E.face₁.map src).map _, Operators.isCoCartesianEdge_fst
      ((hf.isCoCartesianEdge_module_iff hp hq _).1 E.isCoCartesian_face₁).2, ?_⟩
  · refine (Operators.proj_app_fst hl).trans (congrArg ComposableArrows.mk₁ ?_)
    funext (j : Fin 2)
    fin_cases j <;> rfl
  · refine (Operators.proj_app_fst hr).trans (congrArg ComposableArrows.mk₁ ?_)
    funext (j : Fin 2)
    fin_cases j <;> rfl
  · refine (Operators.proj_app_fst hm).trans (congrArg ComposableArrows.mk₁ ?_)
    funext (j : Fin 2)
    fin_cases j <;> rfl

end General

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The monoidal structure of sheaves, over `N(Δᵒᵖ)`. -/
theorem isDeltaMonoidal_qcohDelta (Y : Prestack k) :
    IsDeltaMonoidal 1 (associativeMonoidal (qcohProj Y)) := by
  have := quasicategory_dgAlgebra k
  have := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y
  exact InfinityCat.isDeltaMonoidal_associativeMonoidal _

/-- Pullback to a prestack from the point is monoidal. -/
theorem isMonoidalFunctor_toPoint (Y : Prestack k) :
    IsMonoidalFunctor (associativeMonoidal (pointMonoidal k)) (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) :=
  have := quasicategory_dgAlgebra k
  isMonoidalFunctor_monoidalPullback (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y)

/-- **The map to `QCoh(pt)` is an isofibration.** -/
theorem isIsofibration_tensoredQCohAlgebra (Y : Prestack k) :
    InfinityCat.IsIsofibration (tensoredQCohAlgebra Y) :=
  leftModuleOfFunctor.isIsofibration_toAlgebra (isDeltaMonoidal_qcohDelta (point k)).1
    (isDeltaMonoidal_qcohDelta Y).1

/-- **The sheaves tensored over the point form a coCartesian fibration over `N(Δᵒᵖ)`**, and the
map to `QCoh(pt)` keeps its coCartesian edges. -/
theorem isCoCartesianFibration_tensoredQCoh (Y : Prestack k) :
    IsCoCartesianFibration (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) ∧
      ∀ e, IsCoCartesianEdge (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) e →
        IsCoCartesianEdge (associativeMonoidal (pointMonoidal k)) ((tensoredQCohAlgebra Y).app _ e)
            :=
  ⟨(isMonoidalFunctor_toPoint Y).isCoCartesianFibration_module
    (isDeltaMonoidal_qcohDelta (point k)).1 (isDeltaMonoidal_qcohDelta Y).1,
    fun e he => (((isMonoidalFunctor_toPoint Y).isCoCartesianEdge_module_iff
      (isDeltaMonoidal_qcohDelta (point k)).1 (isDeltaMonoidal_qcohDelta Y).1 e).1 he).1⟩

/-- **The action is `(a, M) ↦ p^* a ⊗ M`**: for an object over `[1]` with entry `a`, the sheaf of
the face that keeps both entries is the tensor product of the pullback of `a` along `Y ⟶ pt` and
the sheaf of the face that keeps the last entry only. -/
theorem isTensorOf_action {Y : Prestack k}
    {z : (fibre (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k))
        (NDelta.pt fun _ => ⦋1⦌) :
      SSet.{u + 1}) _⦋0⦌}
    {v₀ v₁ : (tensoredUnderlying (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y) :
        SSet.{u + 1}) _⦋0⦌}
    (E : FacePair (tensoredQCohAlgebra Y ≫ associativeMonoidal (pointMonoidal k)) z v₀ v₁) :
    InfinityCat.IsTensorOf (qcohProj Y)
      ![(Limits.pullback.fst (qcohProj Y) (NDelta.cut 1)).app _
          ((monoidalPullback (toPoint Y)).app _ ((tensoredQCohAlgebra Y).app _ z.1)),
        (tensoredQCoh.sheaf Y).app _ v₀.1]
      ((tensoredQCoh.sheaf Y).app _ v₁.1) :=
  have := quasicategory_dgAlgebra k
  isTensorOf_facePair
    (C := ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y,
      isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩)
    (isDeltaMonoidal_qcohDelta (point k)).1 (isDeltaMonoidal_qcohDelta Y).1
    (isMonoidalFunctor_toPoint Y) E

end LanglandsTheory.RankOne

end
