import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.RightExactStable
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams

/-!
# The last corner of a suspension square

A family of loop squares, read backwards, is a family of suspension squares of the opposite
category, so evaluation of loop squares at `(1, 1)` is a trivial fibration as soon as every vertex
is such a corner.  In a stable ∞-category the loop squares are the suspension squares, so
evaluation of suspension squares at either of the corners `(0, 0)` and `(1, 1)` is a trivial
fibration, so an equivalence (Lurie, *Higher algebra*, Section 1.1.2).

## Main results

* `InfinityCat.hasLiftingProperty_loopLastCorner`
* `InfinityCat.hasLiftingProperty_suspensionLastCorner`
* `InfinityCat.isEquivalence_suspensionFirstCorner_of_stable`,
  `InfinityCat.isEquivalence_suspensionLastCorner`: suspension is an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- The vertices of the suspension squares, read on their maps. -/
theorem mem_suspensionDiagrams_iff (F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    F ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ↔
      (IsZeroVertex C ((homOfVertex F).app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map (homOfVertex F))
          ((unitSquareTriangle 1 0).map (homOfVertex F))) ∧
        IsZeroVertex C ((homOfVertex F).app _ (unitSquareVertex 1 0)) :=
  vertex_mem_fullSubcomplex_iff_pred _ F

/-- The vertices of the loop squares, read on their maps. -/
theorem mem_loopDiagrams_iff (F : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) _⦋0⦌) :
    F ∈ (loopDiagrams C).obj (op ⦋0⦌) ↔
      (IsZeroVertex C ((homOfVertex F).app _ (unitSquareVertex 0 1)) ∧
        IsPullbackSquare ((unitSquareTriangle 0 1).map (homOfVertex F))
          ((unitSquareTriangle 1 0).map (homOfVertex F))) ∧
        IsZeroVertex C ((homOfVertex F).app _ (unitSquareVertex 1 0)) :=
  vertex_mem_fullSubcomplex_iff_pred _ F

/-- A square is a loop square exactly when the reversed square is a suspension square in the
opposite. -/
theorem mem_suspensionDiagrams_opSquare_iff [Quasicategory C]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    diagramVertex (opSquare z) ∈ (suspensionDiagrams C.op).obj (op ⦋0⦌) ↔
      diagramVertex z ∈ (loopDiagrams C).obj (op ⦋0⦌) := by
  rw [mem_suspensionDiagrams_iff, mem_loopDiagrams_iff, homOfVertex_diagramVertex_eq,
    homOfVertex_diagramVertex_eq, isZeroVertex_opSquare]
  have h₁₀ : IsZeroVertex C.op ((opSquare z).app _ (unitSquareVertex 1 0)) ↔
      IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := by
    rw [opSquare_app_vertex]
    exact isZeroVertex_op_iff _
  rw [h₁₀, ← isPullbackSquare_iff_opSquare]

/-- **Evaluation of loop squares at the last corner is a trivial fibration**, if every vertex is
the last corner of a loop square. -/
theorem hasLiftingProperty_loopLastCorner [Quasicategory C]
    (hC : ∀ c : C _⦋0⦌, ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex z ∈ (loopDiagrams C).obj (op ⦋0⦌) ∧ z.app _ (unitSquareVertex 1 1) = c)
    (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((loopDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine ⟨fun {σ τ} sq => ?_⟩
  let D : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let sw : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]).op :=
    lift (snd _ _ ≫ intervalReverse) (fst _ _ ≫ intervalReverse) ≫ opPair _ _
  let e : Δ[n] ⟶ (Δ[n] : SSet.{u}).op := (stdSimplexOpIso n).inv
  let r : (D : SSet.{u}) ⟶ (D : SSet.{u}).op :=
    { app := fun d => ↾fun x => opObjEquiv.symm ⟨opObjEquiv (e.app d x.1), fun h => x.2 (by
          intro i
          obtain ⟨l, hl⟩ := h i.rev
          exact ⟨l.rev, Fin.rev_injective hl⟩)⟩
      naturality := fun _ _ φ => ConcreteCategory.hom_ext _ _ fun x => congrArg opObjEquiv.symm
        (Subtype.ext (congrArg opObjEquiv (NatTrans.naturality_apply e φ x.1))) }
  let g := MonoidalClosed.uncurry (σ ≫ (loopDiagrams C).ι)
  let g' := lift (fst _ _ ≫ sw) (snd _ _ ≫ r) ≫ opPair _ _ ≫ opFunctor.map g
  have hg : ∀ p : (D : SSet.{u}) _⦋0⦌, lift (𝟙 _) (SSet.const p) ≫ g' =
      opSquare (lift (𝟙 _) (SSet.const (opObjEquiv (r.app _ p))) ≫ g) := fun p => by
    ext d x
    exact congrArg (fun t => opObjEquiv.symm (g.app _ (opObjEquiv (sw.app d x), t)))
      (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hval : ∀ {Q T : SSet.{u}} (f : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Q ⟶ T) (q : Q _⦋0⦌),
      homOfVertex ((MonoidalClosed.curry f).app _ q) = lift (𝟙 _) (SSet.const q) ≫ f :=
    fun f q => by
      rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  have hmem : Subcomplex.range (MonoidalClosed.curry g') ≤ suspensionDiagrams C.op := by
    rintro d _ ⟨x, rfl⟩
    refine (mem_fullSubcomplex_iff_vertices _ _).2 fun φ => ?_
    rw [← NatTrans.naturality_apply]
    refine (mem_suspensionDiagrams_iff _).1 ?_
    rw [← diagramVertex_homOfVertex_eq ((MonoidalClosed.curry g').app _ _), hval, hg,
      mem_suspensionDiagrams_opSquare_iff, ← hval, diagramVertex_homOfVertex_eq]
    simp only [g, MonoidalClosed.curry_uncurry]
    exact (σ.app _ _).2
  have sq' : CommSq (Subcomplex.lift _ hmem) D.ι
      ((suspensionDiagrams C.op).ι ≫ evalAt C.op (unitSquareVertex 0 0))
      (e ≫ opFunctor.map τ) := ⟨by
    rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
    have hw := sq.w
    rw [← Category.assoc σ, comp_evalAt] at hw
    ext d x
    refine congrArg opObjEquiv.symm (Eq.trans ?_
      (congrArg (fun φ => φ.app _ (opObjEquiv (r.app d x))) hw))
    refine congrArg (fun v => g.app _ (v, opObjEquiv (r.app d x))) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun _ => rfl⟩
  have : HasLiftingProperty D.ι
      ((suspensionDiagrams C.op).ι ≫ evalAt C.op (unitSquareVertex 0 0)) :=
    hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
      (fun c => by
        obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective c
        obtain ⟨z, hz, rfl⟩ := hC c
        exact ⟨⟨_, (mem_suspensionDiagrams_opSquare_iff z).2 hz⟩,
          (evalAt_app_diagramVertex _ _).trans (opSquare_app_vertex z 0 0)⟩) n
  let f := MonoidalClosed.uncurry (sq'.lift ≫ (suspensionDiagrams C.op).ι)
  let F := lift (fst _ _ ≫ sw) (snd _ _ ≫ e) ≫ opPair _ _ ≫ opFunctor.map f ≫
    opFunctorCompOpFunctorIso.hom.app C
  have hF : ∀ p : (Δ[n] : SSet.{u}) _⦋0⦌, lift (𝟙 _) (SSet.const p) ≫ F =
      opSquare (lift (𝟙 _) (SSet.const (opObjEquiv (e.app _ p))) ≫ f) ≫
        opFunctorCompOpFunctorIso.hom.app C := fun p => by
    ext d x
    exact congrArg (fun t => opObjEquiv (opObjEquiv (opObjEquiv.symm (opObjEquiv.symm
      (opObjEquiv (f.app _ (opObjEquiv (sw.app d x), t)))))))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hFD : (_ ◁ D.ι) ≫ F = g := by
    have hl : (_ ◁ D.ι) ≫ f = g' := by
      rw [← MonoidalClosed.uncurry_natural_left, sq'.fac_left_assoc, Subcomplex.lift_ι,
        MonoidalClosed.uncurry_curry]
    ext d ⟨x, y⟩
    refine Eq.trans (congrArg (fun φ => opObjEquiv (φ.app _ (opObjEquiv (sw.app d x),
      opObjEquiv (r.app d y)))) hl) ?_
    refine congrArg (g.app d) (Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)) <;>
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
  have hFmem : Subcomplex.range (MonoidalClosed.curry F) ≤ loopDiagrams C := by
    rintro d _ ⟨x, rfl⟩
    refine (mem_fullSubcomplex_iff_vertices _ _).2 fun φ => ?_
    rw [← NatTrans.naturality_apply]
    refine (mem_loopDiagrams_iff _).1 ?_
    rw [← diagramVertex_homOfVertex_eq ((MonoidalClosed.curry F).app _ _), hval, hF,
      ← mem_suspensionDiagrams_opSquare_iff]
    have hinv : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op,
        opSquare (opSquare z ≫ opFunctorCompOpFunctorIso.hom.app C) = z := fun z => by
      ext d ⟨s, t⟩
      refine congrArg (z.app d) (Prod.ext ?_ ?_) <;>
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
    rw [hinv, ← hval, diagramVertex_homOfVertex_eq]
    simp only [f, MonoidalClosed.curry_uncurry]
    exact (sq'.lift.app _ _).2
  refine ⟨⟨⟨Subcomplex.lift _ hFmem, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (loopDiagrams C).ι, Category.assoc, Subcomplex.lift_ι,
      ← MonoidalClosed.curry_natural_left, hFD]
    exact MonoidalClosed.curry_uncurry _
  · rw [Subcomplex.lift_ι_assoc, comp_evalAt, MonoidalClosed.uncurry_curry]
    have hr := sq'.fac_right
    rw [← Category.assoc sq'.lift, comp_evalAt] at hr
    ext d x
    refine Eq.trans (congrArg (fun v => opObjEquiv (f.app _ (v, opObjEquiv (e.app d x))))
      (Prod.ext ?_ ?_ : _ = (SSet.const (unitSquareVertex 0 0) : Δ[n] ⟶ _).app _
        (opObjEquiv (e.app d x)))) ?_
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    refine (congrArg (fun φ => opObjEquiv (φ.app _ (opObjEquiv (e.app d x)))) hr).trans ?_
    refine congrArg (τ.app d) (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

/-- **Evaluation of suspension squares of a stable ∞-category at the last corner is a trivial
fibration.** -/
theorem hasLiftingProperty_suspensionLastCorner (hC : IsStableCategory C) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)) := by
  have := hC.quasicategory
  have e : loopDiagrams C = suspensionDiagrams C := by
    refine Subfunctor.ext (funext fun d => Set.ext fun σ => ?_)
    exact ⟨fun h f => ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).1 (h f).1.2⟩, (h f).2⟩,
      fun h f => ⟨⟨(h f).1.1, (hC.pullback_iff_pushout _ _ (h f).1.1).2 (h f).1.2⟩, (h f).2⟩⟩
  rw [← e]
  refine hasLiftingProperty_loopLastCorner (fun c => ?_) n
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨s, hs⟩ := exists_suspensionSection (isStableCategory_op hC)
  let w := homOfVertex (s.app _ (opObjEquiv.symm c)).1
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := opSquare w ≫ opFunctorCompOpFunctorIso.hom.app C
  have hz : opSquare z = w := by
    ext d ⟨a, b⟩
    refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))
  refine ⟨z, (mem_suspensionDiagrams_opSquare_iff z).1 ?_, opObjEquiv.symm.injective ?_⟩
  · rw [hz, diagramVertex_homOfVertex_eq]
    exact (s.app _ _).2
  · exact (opSquare_app_vertex z 0 0).symm.trans ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op =>
      φ.app _ (unitSquareVertex 0 0)) hz).trans
      ((evalAt_app_eq_homOfVertex_app _ _).symm.trans
        (congrArg (fun φ => φ.app _ (opObjEquiv.symm c)) hs)))

/-- Suspension squares of a stable ∞-category are determined by their first corner. -/
theorem isEquivalence_suspensionFirstCorner_of_stable (hC : IsStableCategory C) :
    IsEquivalence ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0)) := by
  have := hC.quasicategory
  have : Quasicategory (suspensionDiagrams C : SSet.{u}) := quasicategory_fullSubcomplex
    {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  obtain ⟨s, hs⟩ := exists_suspensionSection hC
  exact isEquivalence_of_trivialFibration _ fun n =>
    hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
      (fun c => ⟨s.app _ c, by rw [← NatTrans.comp_app_apply, hs]; rfl⟩) n

/-- **Suspension squares of a stable ∞-category are determined by their last corner.** -/
theorem isEquivalence_suspensionLastCorner (hC : IsStableCategory C) :
    IsEquivalence ((suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 1 1)) := by
  have := hC.quasicategory
  have : Quasicategory (suspensionDiagrams C : SSet.{u}) := quasicategory_fullSubcomplex
    {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  exact isEquivalence_of_trivialFibration _ (hasLiftingProperty_suspensionLastCorner hC)

end InfinityCat
