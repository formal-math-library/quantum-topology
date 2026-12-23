import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction

/-!
# Modules whose restriction is left tensored

A coCartesian fibration over the finite sets with a marked point, with a map to a symmetric monoidal
infinity-category, is a module over it as soon as its restriction along the cut functor is left
tensored: the Segal condition is one over the intervals.

## Main results

* `InfinityCat.isCommutativeModule_of_isLeftTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

variable (q) in
/-- The monoidal infinity-category underlying `q` comes from `q` over the marked sets. -/
theorem isPullback_restrictionBase :
    IsPullback (restrictionBase q) (associativeMonoidal q)
      (pullback.snd q (NMarked.collapse (ι := Unit))) NMarked.cut := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback q NMarked.collapse)
  rw [pullback.lift_fst, NMarked.cut_collapse]
  exact IsPullback.of_hasPullback q (NDelta.cut.{u} 1)

/-- **A module is what is left tensored when restricted along the cut functor.** -/
theorem isCommutativeModule_of_isLeftTensored (hq : IsSymmetricMonoidal q)
    (h : r ≫ q = s ≫ NMarked.collapse)
    (hi : IsIsofibration (pullback.lift r s h : M ⟶ pullback q NMarked.collapse))
    (hs : IsCoCartesianFibration s)
    (hc : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e))
    (hL : IsLeftTensored (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h)) : IsCommutativeModule q s r := by
  refine ⟨hq, h, hi, hs, hc, fun n => ?_⟩
  rw [← show DeltaN.numCells (fun _ : Fin 1 => ⦋n⦌) = n by simp [DeltaN.numCells]]
  obtain ⟨F, hF, hE⟩ := hL.segal n
  have sq : IsPullback (pullback.fst s NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q s r h ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (s := NDelta.pt fun _ : Fin 1 => ⦋n⦌)
    (v := NMarked.pt (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)) (ComposableArrows.ext₀ rfl)
  obtain ⟨e', he'⟩ := exists_fibre_iso_of_isPullback sq (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback q (NDelta.cut 1))
    (s := NDelta.pt fun _ : Fin 1 => ⦋n⦌)
    (v := NMarked.collapse.app _ (NMarked.pt (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)))
    (ComposableArrows.ext₀ rfl)
  refine ⟨e.inv ≫ F ≫ e'.hom, exists_isAssociatedFunctor_app_of_isPullback sq hs
    (NDelta.lastVertexEdge n) (NMarked.forgetEdge Unit _) (map_cut_lastVertexEdge n) e he e' he'
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) hF, ?_⟩
  have key : fibreMapOver NMarked.collapse r h _ =
      e.inv ≫ fibreMap (commutativeModuleRestrictionToMonoidal q s r h) rfl
        (NDelta.pt fun _ : Fin 1 => ⦋n⦌) ≫ e₁.hom := by
    refine (Iso.eq_inv_comp e).2 ((cancel_mono (fibre q _).ι).1 ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) he).trans ?_)
    refine Eq.trans ?_ ((congrArg (fibreMap _ rfl _ ≫ ·) he₁).symm.trans
      (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1))
      (Subcomplex.lift_ι _ _)).symm.trans (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _).symm
  have := hE.iso_comp_iso e.symm (tensorIso e₁ e')
  refine Eq.mpr (congrArg IsEquivalence ((congrArg (fun φ => lift φ (e.inv ≫ F ≫ e'.hom))
    key).trans ?_)) this
  exact ((congrArg (e.inv ≫ ·) (lift_map _ _ _ _)).trans (comp_lift _ _ _)).symm

end InfinityCat
