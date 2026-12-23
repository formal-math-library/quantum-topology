import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# The fat slice over an object contracts onto its identity

The objects over `x` contract, along their arrows to `x`, onto the degenerate arrow at `x`.  After
reversing the simplices this vertex is left anodyne and the projection is a left fibration.

## Main results

* `InfinityCat.altSliceOver.exists_contraction`
* `InfinityCat.altSliceOver.exists_leftAnodyne_op`
* `InfinityCat.LiftsHomotopiesFromOne.leftFibrations_op`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {R C : SSet.{u}}

/-- The opposite of a map that lifts homotopies from the end `1` is a left fibration. -/
theorem LiftsHomotopiesFromOne.leftFibrations_op {π : R ⟶ C} (hπ : LiftsHomotopiesFromOne π) :
    leftFibrations (opFunctor.map π) := by
  rintro _ _ _ ⟨i, hi⟩
  have : opFunctor.{u}.IsEquivalence := opEquivalence.{u}.isEquivalence_functor
  refine (HasLiftingProperty.iff_of_arrow_iso_left
    (JoyalHorn.opHornArrowIso i.rev ≪≫ eqToIso (by rw [Fin.rev_rev])) _).1
    ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq (opFunctor.preimage a)
      (Λ[_, i.rev] : (Δ[_] : SSet.{u}).Subcomplex).ι π (opFunctor.preimage b) :=
    ⟨opFunctor.map_injective (by simpa using sq.w)⟩
  obtain ⟨l, hl, hl'⟩ := hπ.isRightFibration _ i.rev
    (by simpa [← Fin.rev_last] using Fin.rev_lt_rev.2 hi) _ _ sq'.w
  refine ⟨⟨⟨opFunctor.map l, ?_, ?_⟩⟩⟩
  · rw [← Functor.map_comp, hl, Functor.map_preimage]
  · rw [← Functor.map_comp, hl', Functor.map_preimage]

namespace altSliceOver

/-- The maximum of two points of the interval. -/
def intervalJoin : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] := mapOfPair
  ⟨fun p : Fin 2 × Fin 2 => max p.1 p.2, fun _ _ h => max_le_max h.1 h.2⟩

/-- The objects over `x` contract onto a vertex over `x`, rel that vertex. -/
theorem exists_contraction (x : C _⦋0⦌) :
    ∃ (v : (altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)) _⦋0⦌)
      (φ : altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C) ⊗ Δ[1] ⟶ altSliceOver _),
      (altSliceOver.forget (SSet.yonedaEquiv.symm x)).app _ v = x ∧ ι₀ ≫ φ = 𝟙 _ ∧
        ι₁ ≫ φ = SSet.const v ∧ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ φ = SSet.const v := by
  let K := altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)
  obtain ⟨f, hf, hff⟩ := exists_lift_of_cocone (Z := Δ[0]) (z := x) (SSet.const x) (SSet.const x)
    (comp_const _ _) (comp_const _ _)
  let v : K _⦋0⦌ := SSet.yonedaEquiv f
  have hfv : (SSet.const v : Δ[0] ⟶ K) = f := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let m : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] := CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalJoin)
  let ω : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := m ≫ altSliceOver.cocone x
  have hω₁ : ι₁ ≫ ω = SSet.const x := by
    have : ι₁ ≫ m = fst K Δ[1] ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
      ext d ⟨r, t⟩
      exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
    rw [← Category.assoc, this, Category.assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain ⟨φ, hφ, -⟩ := exists_lift_of_cocone (ι₀ ≫ ω) ω rfl hω₁
  have hv : ∀ Z : SSet.{u}, (SSet.const v : Z ⟶ K) ▷ Δ[1] ≫ altSliceOver.cocone x =
      SSet.const x := fun Z => by
    rw [← comp_const (stdSimplex.isTerminalObj₀.from Z) v, comp_whiskerRight_assoc, hfv, hf,
      comp_const]
  refine ⟨v, φ, ?_, hom_ext_cocone ?_, hom_ext_cocone ?_, hom_ext_cocone ?_⟩
  · have := (congrArg SSet.yonedaEquiv hff).trans (SSet.yonedaEquiv_const x)
    rwa [SSet.yonedaEquiv_comp] at this
  · rw [comp_whiskerRight_assoc, hφ, id_whiskerRight, Category.id_comp]
    have : (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
      ext d ⟨r, t⟩
      exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) this).trans (Category.id_comp _))
  · rw [comp_whiskerRight_assoc, hφ, hv]
    have : (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ m = fst K Δ[1] ≫ ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by ext d x; rfl) ?_
      ext d ⟨r, t⟩
      exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.le_last _)
    rw [← Category.assoc, this, Category.assoc, altSliceOver.ι₁_cocone, comp_const]
  · rw [comp_whiskerRight_assoc, hφ, hv]
    have : CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ▷ Δ[1] ≫ m =
        CartesianMonoidalCategory.lift (SSet.const v : _ ⟶ K) intervalJoin := by
      ext d x <;> rfl
    rw [← Category.assoc, this, show CartesianMonoidalCategory.lift (SSet.const v : _ ⟶ K) intervalJoin =
      intervalJoin ≫ CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) from by
        rw [comp_lift, comp_const, Category.comp_id], Category.assoc]
    refine (congrArg (intervalJoin ≫ ·) ?_).trans (comp_const _ _)
    rw [show CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) = CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
      (SSet.const v : Δ[0] ⟶ K) ▷ Δ[1] from by rw [lift_whiskerRight, comp_const],
      Category.assoc, hv, comp_const]

/-- After reversing the simplices, the slice over `x` has a left anodyne vertex over `x`. -/
theorem exists_leftAnodyne_op (x : C _⦋0⦌) :
    ∃ v : (Δ[0] : SSet.{u}) ⟶ (altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)).op,
      leftAnodyne v ∧ v ≫ opFunctor.map (altSliceOver.forget (SSet.yonedaEquiv.symm x)) =
        SSet.yonedaEquiv.symm (opObjEquiv.symm x) := by
  obtain ⟨v, φ, hv, h₀, h₁, hr⟩ := exists_contraction x
  let K := altSliceOver (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C)
  let v' : K.op _⦋0⦌ := opObjEquiv.symm v
  let i : (Δ[0] : SSet.{u}) ⟶ K.op := SSet.yonedaEquiv.symm v'
  let H : K.op ⊗ Δ[1] ⟶ K.op :=
    K.op ◁ (stdSimplexOpIso 1).inv ≫ opPair K Δ[1] ≫ opFunctor.map φ
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have hp : ∀ d (o : (Δ[0] : SSet.{u}).obj d),
      i.app d o = opObjEquiv.symm ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K).app _
        (SSet.stdSimplex.const 0 0 _)) := fun d o => by
    rw [show i = SSet.const v' from SSet.yonedaEquiv_symm_zero v']
    exact congrArg (fun g => K.map g v) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine ⟨i, leftAnodyne_of_deformation i (stdSimplex.isTerminalObj₀.from _) H
    (stdSimplex.isTerminalObj₀.from _) ?_ ?_ ?_, ?_⟩
  · ext d y
    refine Eq.trans ?_ (hp d _).symm
    refine (congrArg (fun t => opObjEquiv.symm (φ.app _ (opObjEquiv y, t)))
      (SSet.stdSimplex.ext _ (endSimplex _ 1) fun _ => rfl)).trans ?_
    exact congrArg opObjEquiv.symm (congrArg (fun g : K ⟶ K => g.app _ (opObjEquiv y)) h₁)
  · ext d y
    refine (congrArg (fun t => opObjEquiv.symm (φ.app _ (opObjEquiv y, t)))
      (SSet.stdSimplex.ext _ (endSimplex _ 0) fun _ => rfl)).trans ?_
    exact congrArg opObjEquiv.symm (congrArg (fun g : K ⟶ K => g.app _ (opObjEquiv y)) h₀)
  · ext d ⟨o, t⟩
    refine (hp d _).trans ?_
    symm
    refine (congrArg (fun y => opObjEquiv.symm (φ.app _ (opObjEquiv y,
      ((stdSimplexOpIso 1).inv.app d t)))) (hp d o)).trans ?_
    exact congrArg opObjEquiv.symm (congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ K => g.app _
      ((stdSimplexOpIso 1).inv.app d t)) hr)
  · rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (congrArg opObjEquiv.symm hv)

end altSliceOver

end InfinityCat
