import Canon.Lemmas.InfinityCat.LinearFunctors.Cylinder
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Arrows that lead to the end of a cylinder

Let `g : W ⟶ S^Δ[1]` be a family of arrows of the base of a coCartesian fibration `p : X ⟶ S`, and
let `P` be the part of `X` over its cylinder `Δ[1] × W`.  A path in the cylinder joins every point
`(t, w)` to the end `(1, w)`.  The coCartesian arrows of `P` over these paths are determined by
their starts, up to a trivial fibration, and those that start over `0` are the coCartesian arrows of
`X` over `g`.

## Main definitions and results

* `InfinityCat.coCartesianArrowsOver.toEnd`: the coCartesian arrows that lead to the end.
* `InfinityCat.coCartesianArrowsOver.trivialFibrations_toEnd_start`: such an arrow is determined by
  its start.
* `InfinityCat.coCartesianArrowsOver.exists_shift`: the rest of a coCartesian arrow from each of its
  points.
* `InfinityCat.coCartesianArrowsOver.exists_of_toEnd`: the arrows that start over `0`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat

/-- The supremum of two coordinates of the interval. -/
def supMap (K : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ Δ[1] ⊗ K :=
  (α_ _ _ _).inv ≫ supSquare ▷ K

variable {K K' : SSet.{u}}

/-- The first coordinate of the supremum. -/
@[reassoc]
theorem supMap_fst : supMap K ≫ fst _ _ = Δ[1] ◁ fst _ _ ≫ supSquare :=
  rfl

/-- The supremum is natural. -/
theorem whiskerLeft_supMap (f : K ⟶ K') :
    Δ[1] ◁ Δ[1] ◁ f ≫ supMap K' = supMap K ≫ Δ[1] ◁ f :=
  rfl

/-- The supremum with the end `0` is the identity. -/
theorem lift_zero_supMap :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ K)) ≫ supMap K = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  rw [Category.assoc, supMap_fst, lift_whiskerLeft_assoc, Category.id_comp,
    lift_zero_const_supSquare]

/-- The supremum with a parameter at the end `0` is the identity of the interval. -/
theorem whiskerLeft_lift_zero_supMap (f : K' ⟶ K) :
    Δ[1] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f ≫ supMap K = Δ[1] ◁ f := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  rw [Category.assoc, supMap_fst, ← MonoidalCategory.whiskerLeft_comp_assoc, lift_fst]
  exact lift_const_zero_supSquare (fst Δ[1] K')

/-- Along the interval from the end `0` the supremum is the interval. -/
theorem lift_const_zero_supMap (k : K _⦋0⦌) :
    lift (𝟙 Δ[1]) (SSet.const (show (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌ from
      (stdSimplex.obj₀Equiv.symm 0, k))) ≫ supMap K = lift (𝟙 Δ[1]) (SSet.const k) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  rw [Category.assoc, supMap_fst, lift_whiskerLeft_assoc, lift_fst]
  exact lift_const_zero_supSquare _

/-- Along the interval from the end `1` the supremum is constant. -/
theorem lift_const_one_supMap (k : K _⦋0⦌) :
    lift (𝟙 Δ[1]) (SSet.const (show (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌ from
      (stdSimplex.obj₀Equiv.symm 1, k))) ≫ supMap K =
        SSet.const (show (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌ from (stdSimplex.obj₀Equiv.symm 1, k)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  rw [Category.assoc, supMap_fst, lift_whiskerLeft_assoc]
  exact lift_const_one_supSquare _

namespace coCartesianArrowsOver

variable {X S W : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

variable (p g) in
/-- The coCartesian arrows of the cylinder that lead to its end. -/
abbrev toEnd : SSet.{u} :=
  coCartesianArrowsOver (pullback.snd p (uncurry g)) (curry (supMap W))

variable (p g) in
/-- The points of the arrows that lead to the end. -/
abbrev toEndPoint : Δ[1] ⊗ toEnd p g ⟶ cylinder p g :=
  uncurry (arrow (pullback.snd p (uncurry g)) (curry (supMap W)))

/-- The points of the arrows that lead to the end approach the end. -/
theorem toEndPoint_snd : toEndPoint p g ≫ pullback.snd _ _ = Δ[1] ◁ proj _ _ ≫ supMap W := by
  rw [← MonoidalClosed.uncurry_natural_right, arrow_map, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]

/-- The arrows that lead to the end lie over their starts. -/
theorem toEnd_start_snd : start (pullback.snd p (uncurry g)) (curry (supMap W)) ≫
    pullback.snd p (uncurry g) = proj _ _ := by
  rw [start_comp, curry_arrowEnd, lift_zero_supMap, Category.comp_id]

/-- An arrow that leads to the end is determined by its start. -/
theorem trivialFibrations_toEnd_start (hp : IsCoCartesianFibration p) :
    trivialFibrations (start (pullback.snd p (uncurry g)) (curry (supMap W))) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨σ, h₁, -, h₂⟩ := exists_extension
    (hp.of_isPullback (IsPullback.of_hasPullback p (uncurry g))) i t (b ≫ pullback.snd _ _) b
    (by rw [← toEnd_start_snd, ← Category.assoc, sq.w, Category.assoc])
    (by rw [curry_arrowEnd, lift_zero_supMap, Category.comp_id]) sq.w.symm
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

/-- The points of the coCartesian arrows over the parameters. -/
@[reassoc]
theorem evaluation_snd : evaluation p g ≫ pullback.snd _ _ = Δ[1] ◁ proj p g :=
  pullback.lift_snd _ _ _

/-- Families of coCartesian arrows are determined by their points in the cylinder. -/
theorem hom_ext_evaluation {σ τ : K ⟶ coCartesianArrowsOver p g}
    (h : Δ[1] ◁ σ ≫ evaluation p g = Δ[1] ◁ τ ≫ evaluation p g) : σ = τ := by
  refine hom_ext ?_ ?_
  · have h' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ · ≫
      pullback.snd _ _ ≫ snd _ _) h
    simpa only [Category.assoc, evaluation_snd, evaluation_snd_assoc, whiskerLeft_snd,
      whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp] using h'
  · have h' := congrArg (· ≫ pullback.fst _ _) h
    simpa only [Category.assoc, evaluation, pullback.lift_fst,
      ← MonoidalClosed.uncurry_natural_left] using h'

/-- The coCartesian arrows are coCartesian edges of the cylinder. -/
theorem isCoCartesianEdge_evaluation (t : (coCartesianArrowsOver p g : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (pullback.snd p (uncurry g))
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const t) ≫ evaluation p g)) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback p (uncurry g)) ?_
  have h := isCoCartesianEdge_arrow t
  rw [ihomEdge_app] at h
  rw [← SSet.yonedaEquiv_comp, Category.assoc, evaluation_fst]
  exact h

/-- From each of its points a coCartesian arrow leads to the end. -/
theorem exists_shift (hp : IsCoCartesianFibration p) :
    ∃ h : Δ[1] ⊗ coCartesianArrowsOver p g ⟶ toEnd p g,
      Δ[1] ◁ h ≫ toEndPoint p g = supMap _ ≫ evaluation p g := by
  obtain ⟨h, -, hh⟩ := exists_lift (p := pullback.snd p (uncurry g)) (g := curry (supMap W))
    (Δ[1] ◁ proj p g) (supMap _ ≫ evaluation p g) (by
      rw [Category.assoc, evaluation_snd, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, whiskerLeft_supMap]) (fun ⟨v, t⟩ => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j
      · exact (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv (φ ≫ evaluation p g)))
          (lift_const_zero_supMap t)).mpr (isCoCartesianEdge_evaluation t)
      · refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv (φ ≫ evaluation p g)))
          (lift_const_one_supMap t)).mpr ?_
        rw [const_comp, yonedaEquiv_const_edge]
        exact Straightening.isCoCartesianEdge_degenerateEdge
          (hp.of_isPullback (IsPullback.of_hasPullback p (uncurry g))) _)
  exact ⟨h, by rw [← MonoidalClosed.uncurry_natural_left, hh, MonoidalClosed.uncurry_curry]⟩

/-- The arrows that lead from the start of the cylinder to its end are the coCartesian arrows. -/
theorem exists_of_toEnd (hp : IsCoCartesianFibration p) (k : K ⟶ toEnd p g)
    (hk : k ≫ proj _ _ ≫ fst _ _ = SSet.const (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ t : K ⟶ coCartesianArrowsOver p g,
      Δ[1] ◁ t ≫ evaluation p g = Δ[1] ◁ k ≫ toEndPoint p g := by
  have hk' : k ≫ proj _ _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (k ≫ proj _ _ ≫ snd _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, hk, lift_fst])
      (by rw [Category.assoc, lift_snd])
  have hsnd : (Δ[1] ◁ k ≫ toEndPoint p g) ≫ pullback.snd _ _ =
      Δ[1] ◁ (k ≫ proj _ _ ≫ snd _ _) := by
    rw [Category.assoc, toEndPoint_snd, ← MonoidalCategory.whiskerLeft_comp_assoc, hk',
      whiskerLeft_lift_zero_supMap]
  obtain ⟨t, ht₁, ht₂⟩ := exists_lift (p := p) (g := g) (k ≫ proj _ _ ≫ snd _ _)
    ((Δ[1] ◁ k ≫ toEndPoint p g) ≫ pullback.fst _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd,
        MonoidalClosed.uncurry_natural_left]) (fun x => by
      have h := isCoCartesianEdge_arrow (k.app _ x)
      rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
        (IsPullback.of_hasPullback p (uncurry g)), ← NatTrans.comp_app_apply, ihomEdge_app,
        MonoidalClosed.uncurry_natural_left] at h
      exact h)
  refine ⟨t, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, evaluation, pullback.lift_fst, ← MonoidalClosed.uncurry_natural_left, ht₂,
      MonoidalClosed.uncurry_curry]
  · rw [Category.assoc, evaluation_snd, ← MonoidalCategory.whiskerLeft_comp, ht₁, hsnd]

end coCartesianArrowsOver

end InfinityCat
