import Canon.Lemmas.FurtherTheory.RelativeTensor.RightTensored
import Canon.Lemmas.InfinityCat.BilinearDomain.Basic
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction

/-!
# The bar construction of two modules inside their bilinear domain

Let `(sN, rN)` and `(sM, rM)` be modules over a symmetric monoidal infinity-category `q`.  The
monoidal infinity-category underlying `q` acts from the right on the first and from the left on the
second.  The two-sided bar construction of these actions is the restriction of the bilinear domain
along the functor that sends `[n]` to the set of its `n` steps with two marked points: a map of
intervals sends the steps before its image to the first of these and those after it to the second.

## Main results

* `FurtherNotions.isLeftTensored_right`: the action from the right.
* `FurtherNotions.bilinearDomain.isPullback_ofBar`: the bar construction as a base change.
* `FurtherNotions.bilinearDomain.exists_ends_ofBar`: its two ends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-! ### Steps before and after the image -/

namespace MarkedPos

open InfinityCat.MarkedPos

variable {m n : ℕ}

/-- Forgetting the former base point gives the point back. -/
theorem markBase_keepSnd (x : MarkedPos Unit n) :
    (markBase x).relabel NMarked.keepSnd = x := by
  rcases x with _ | _ | i <;> rfl

end MarkedPos

namespace MarkedFin

open InfinityCat.MarkedFin

/-- Making the base point a marked point and forgetting it again changes nothing. -/
theorem markBase_comp_relabel_keepSnd :
    markBase.{u} ⋙ relabel NMarked.keepSnd = 𝟭 (MarkedFin.{u} Unit) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
    heq_of_eq (funext fun i => MarkedPos.markBase_keepSnd (f i))

end MarkedFin

namespace NMarked

open InfinityCat.NMarked

/-- If the steps before the image are forgotten, those after it go to the marked point. -/
theorem cutBetween_comp_relabel_keepSnd : cutBetween.{u} ≫ relabel keepSnd = cut := by
  change nerveMap (MarkedFin.cut ⋙ MarkedFin.markBase ⋙ MarkedFin.relabel.{u} keepSnd) = _
  rw [MarkedFin.markBase_comp_relabel_keepSnd]
  rfl

end NMarked

/-! ### The action from the right -/

section Right

variable {V N : SSet.{u}} (q : V ⟶ NFin.{u}) (s : N ⟶ NMarked.{u} Unit) (r : N ⟶ V)

/-- The comparison of the two bases of the restriction. -/
noncomputable abbrev rightRestrictionBase :
    associativeMonoidalTotal q ⟶ pullback q (NMarked.collapse.{u} (ι := Unit)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ NMarked.cutFirst) (by
    rw [Category.assoc, NMarked.cutFirst_comp_collapse, pullback.condition])

variable (h : r ≫ q = s ≫ NMarked.collapse)

/-- The acting entries of a restricted object. -/
theorem rightRestrictionToMonoidal_fst :
    rightRestrictionToMonoidal q s r h ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r :=
  pullback.lift_fst _ _ _

/-- The interval of a restricted object. -/
theorem rightRestrictionToMonoidal_comp :
    rightRestrictionToMonoidal q s r h ≫ associativeMonoidal q = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- The restriction is the base change of the map to the fibre product of the bases. -/
theorem isPullback_rightRestriction :
    IsPullback (pullback.fst s NMarked.cutFirst.{u}) (rightRestrictionToMonoidal q s r h)
      (pullback.lift r s h) (rightRestrictionBase q) := by
  refine IsPullback.of_bot (v₂₁ := associativeMonoidal q)
    (v₂₂ := pullback.snd q NMarked.collapse) (h₃₁ := NMarked.cutFirst) ?_ ?_ ?_
  · rw [rightRestrictionToMonoidal_comp, pullback.lift_snd]
    exact IsPullback.of_hasPullback s NMarked.cutFirst.{u}
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        rightRestrictionToMonoidal_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        pullback.condition]
      exact (congrArg (· ≫ NMarked.cutFirst) (rightRestrictionToMonoidal_comp q s r h)).symm.trans
        (Category.assoc _ _ _)
  · refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q NMarked.collapse)
    rw [pullback.lift_fst, NMarked.cutFirst_comp_collapse]
    exact IsPullback.of_hasPullback q (NDelta.cut.{u} 1)

/-- The first vertex of an interval goes to forgetting all points. -/
theorem map_cutFirst_firstVertexEdge (n : ℕ) :
    NMarked.cutFirst.{u}.app _ (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)).edge =
      (NMarked.forgetEdge Unit (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)).edge := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋n⦌ :=
    fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  refine (nerveMap_app_mk₁ (MarkedFin.cut ⋙ MarkedFin.markBase ⋙
    MarkedFin.relabel NMarked.keepFst) f.op).trans (congrArg ComposableArrows.mk₁ ?_)
  funext i
  change (MarkedPos.markBase (MarkedFin.cutPos f _)).relabel NMarked.keepFst = MarkedPos.base
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · rw [if_pos]
    · rfl
    · exact Fin.zero_le _

variable {q s r}

/-- The restriction to the right action is a base change of the module. -/
theorem isPullback_rightAction :
    IsPullback (pullback.fst s NMarked.cutFirst.{u})
      (rightRestrictionToMonoidal q s r h ≫ associativeMonoidal q) s NMarked.cutFirst := by
  rw [rightRestrictionToMonoidal_comp]
  exact IsPullback.of_hasPullback _ _

/-- The right action of a module is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_rightRestriction (h : IsCommutativeModule q s r) :
    IsCoCartesianFibration (rightRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q) :=
  h.isCoCartesianFibration.of_isPullback (isPullback_rightAction h.comp_eq)

/-- The coCartesian edges of the right action have coCartesian images in the monoidal
infinity-category. -/
theorem isCoCartesianEdge_rightRestriction (h : IsCommutativeModule q s r)
    (e : (pullback s NMarked.cutFirst.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (rightRestrictionToMonoidal q s r h.comp_eq ≫ associativeMonoidal q)
      e) :
    IsCoCartesianEdge (associativeMonoidal q)
      ((rightRestrictionToMonoidal q s r h.comp_eq).app _ e) := by
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback q (NDelta.cut.{u} 1)) ?_
  exact (congrArg (fun φ : pullback s NMarked.cutFirst.{u} ⟶ V => IsCoCartesianEdge q (φ.app _ e))
    (rightRestrictionToMonoidal_fst q s r h.comp_eq)).mpr (h.isCoCartesianEdge_map _
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback h.isCoCartesianFibration
        (isPullback_rightAction h.comp_eq) e).2 he))

/-- **A module over `q` is tensored over the monoidal infinity-category underlying `q` from the
right.** -/
theorem isLeftTensored_right (h : IsCommutativeModule q s r) :
    IsLeftTensored (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q s r h.comp_eq) := by
  have := h.isSymmetricMonoidal
  have sq := isPullback_rightAction h.comp_eq
  refine FurtherTheory.RightTensored.isLeftTensored_reversedMonoidal
    (isDeltaMonoidal_associativeMonoidal q) ?_ (isCoCartesianFibration_rightRestriction h)
    (isCoCartesianEdge_rightRestriction h) fun n => ?_
  · have : InnerFibration (pullback.snd q (NDelta.cut.{u} 1)) :=
      Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        h.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (NDelta.{u} 1) :=
      inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
    have : Quasicategory (associativeMonoidalTotal q) :=
      SSet.quasicategory_of_innerFibration (pullback.snd q (NDelta.cut.{u} 1))
    exact h.isIsofibration.of_isPullback (isPullback_rightRestriction q s r h.comp_eq)
  · obtain ⟨F, hF, hE⟩ := h.segal (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)
    have hn : ∀ m, NMarked.cutFirst.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋m⦌) =
        NMarked.pt (DeltaN.numCells fun _ : Fin 1 => ⦋m⦌) := fun m => ComposableArrows.ext₀ rfl
    obtain ⟨e, e', he, -, hF'⟩ := exists_isAssociatedFunctor_of_isPullback_named sq
      (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) (NMarked.forgetEdge Unit _)
      (hn n) (hn 0) (map_cutFirst_firstVertexEdge n) hF
    refine ⟨_, hF', ?_⟩
    have sqq : IsPullback (pullback.fst q _) (associativeMonoidal q) q (NDelta.cut.{u} 1) :=
      IsPullback.of_hasPullback _ _
    obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sqq (s := NDelta.pt fun _ : Fin 1 => ⦋n⦌)
      (v := NMarked.collapse.app _ (NMarked.pt (ι := Unit) (DeltaN.numCells fun _ : Fin 1 => ⦋n⦌)))
      (ComposableArrows.ext₀ rfl)
    have hx : fibreMap (rightRestrictionToMonoidal q s r h.comp_eq) rfl
        (NDelta.pt fun _ : Fin 1 => ⦋n⦌) =
          e.hom ≫ fibreMapOver NMarked.collapse r h.comp_eq _ ≫ e₁.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre q _).ι, Category.assoc, he₁,
        Category.assoc, fibreMapOver, Subcomplex.lift_ι, reassoc_of% he, fibreMap,
        Subcomplex.lift_ι_assoc, Category.assoc, rightRestrictionToMonoidal_fst]
    convert hE.iso_comp_iso e (e₁.symm ⊗ᵢ e'.symm) using 1
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [hx]) (by simp)

end Right

/-! ### The bar construction -/

namespace bilinearDomain

open InfinityCat.bilinearDomain

variable {V N M : SSet.{u}} (q : V ⟶ NFin.{u}) (sN : N ⟶ NMarked.{u} Unit) (rN : N ⟶ V)
  (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V) (hN : rN ≫ q = sN ≫ NMarked.collapse)
  (hM : rM ≫ q = sM ≫ NMarked.collapse)

/-- The two-sided bar construction of the action from the right on `N` and from the left on `M`. -/
noncomputable abbrev bar : SSet.{u} :=
  pullback (rightRestrictionToMonoidal q sN rN hN)
    (commutativeModuleRestrictionToMonoidal q sM rM hM)

namespace bar

/-- The map of the bar construction to `N(Δᵒᵖ)`. -/
noncomputable abbrev toDelta : bar q sN rN sM rM hN hM ⟶ NDelta.{u} 1 :=
  barToBase (associativeMonoidal q) (rightRestrictionToMonoidal q sN rN hN)
    (commutativeModuleRestrictionToMonoidal q sM rM hM)

/-- The interval of an object of the bar construction is that of its first entry. -/
theorem fst_snd : pullback.fst _ _ ≫ pullback.snd _ _ = toDelta q sN rN sM rM hN hM := by
  rw [toDelta, barToBase, rightRestrictionToMonoidal_comp]

/-- The interval of an object of the bar construction is that of its last entry. -/
theorem snd_snd : pullback.snd _ _ ≫ pullback.snd _ _ = toDelta q sN rN sM rM hN hM := by
  rw [toDelta, barToBase, pullback.condition_assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_snd _ _ _).symm

/-- The first and the last entry have the same acting objects. -/
theorem fst_fst_comp :
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ rN : bar q sN rN sM rM hN hM ⟶ V) =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ rM := by
  rw [← rightRestrictionToMonoidal_fst q sN rN hN, pullback.condition_assoc]
  exact congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_fst _ _ _)

end bar

/-- An object of the bar construction as an object of the bilinear domain. -/
noncomputable def ofBar : bar q sN rN sM rM hN hM ⟶ modulePairs sN rN sM rM :=
  pair (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (bar.toDelta q sN rN sM rM hN hM ≫ NMarked.cutBetween)
    (by rw [Category.assoc, pullback.condition, ← bar.fst_snd, Category.assoc, Category.assoc]; rfl)
    (by rw [Category.assoc, pullback.condition, ← bar.snd_snd, Category.assoc, Category.assoc,
      NMarked.cutBetween_comp_relabel_keepSnd])
    (by rw [Category.assoc, Category.assoc, bar.fst_fst_comp])

/-- **The bar construction is a base change of the bilinear domain**, along the map that sends an
interval to its steps with two marked points. -/
theorem isPullback_ofBar :
    IsPullback (ofBar q sN rN sM rM hN hM) (bar.toDelta q sN rN sM rM hN hM)
      (toBase sN rN sM rM) NMarked.cutBetween := by
  refine IsPullback.mk' pair_toBase (fun T φ ψ h₁ h₂ => ?_) fun T a b hab => ?_
  · have e₁ := h₁ =≫ fstVar sN rN sM rM
    have e₂ := h₁ =≫ sndVar sN rN sM rM
    rw [Category.assoc, Category.assoc, ofBar, pair_fstVar] at e₁
    rw [Category.assoc, Category.assoc, ofBar, pair_sndVar] at e₂
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, e₁]
    · rw [Category.assoc, Category.assoc, bar.fst_snd, h₂]
    · rw [Category.assoc, Category.assoc, e₂]
    · rw [Category.assoc, Category.assoc, bar.snd_snd, h₂]
  · have hc : (a ≫ fstVar sN rN sM rM) ≫ sN = b ≫ NMarked.cutFirst := by
      rw [Category.assoc, fstVar_comp, reassoc_of% hab, NMarked.cutFirst]
    have hd : (a ≫ sndVar sN rN sM rM) ≫ sM = b ≫ NMarked.cut := by
      rw [Category.assoc, sndVar_comp, reassoc_of% hab, NMarked.cutBetween_comp_relabel_keepSnd]
    have hl : pullback.lift _ b hc ≫ rightRestrictionToMonoidal q sN rN hN =
        pullback.lift _ b hd ≫ commutativeModuleRestrictionToMonoidal q sM rM hM := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, rightRestrictionToMonoidal_fst,
          commutativeModuleRestrictionToMonoidal, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.lift_fst_assoc, Category.assoc, Category.assoc, sndVar_comp_algebra, toAlgebra]
      · rw [Category.assoc, Category.assoc, rightRestrictionToMonoidal,
          commutativeModuleRestrictionToMonoidal, pullback.lift_snd, pullback.lift_snd,
          pullback.lift_snd, pullback.lift_snd]
    refine ⟨pullback.lift _ _ hl, hom_ext ?_ ?_ ?_, ?_⟩
    · rw [Category.assoc, ofBar, pair_fstVar, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, ofBar, pair_sndVar, pullback.lift_snd_assoc, pullback.lift_fst]
    · rw [Category.assoc, ofBar, pair_toBase, ← bar.fst_snd, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, hab]
    · rw [← bar.fst_snd, pullback.lift_fst_assoc, pullback.lift_snd]

/-- **The ends of the bar construction.**  Over `[0]` the bar construction is the bilinear domain
over the empty set, with the same two variables. -/
theorem exists_ends_ofBar :
    ∃ (e : (fibre (bar.toDelta q sN rN sM rM hN hM) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ≅
          fibre (toBase sN rN sM rM) (NMarked.pt 0))
      (a : (tensoredUnderlying (associativeMonoidal q) (rightRestrictionToMonoidal q sN rN hN) :
          SSet.{u}) ≅ fibre sN (NMarked.pt 0))
      (b : (tensoredUnderlying (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sM rM hM) : SSet.{u}) ≅
            fibre sM (NMarked.pt 0)),
      e.hom ≫ (fibre (toBase sN rN sM rM) (NMarked.pt 0)).ι =
          (fibre (bar.toDelta q sN rN sM rM hN hM) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
            ofBar q sN rN sM rM hN hM ∧
        a.hom ≫ (fibre sN (NMarked.pt 0)).ι =
          (tensoredUnderlying (associativeMonoidal q) _).ι ≫ pullback.fst _ _ ∧
        b.hom ≫ (fibre sM (NMarked.pt 0)).ι =
          (tensoredUnderlying (associativeMonoidal q) _).ι ≫ pullback.fst _ _ ∧
        barEnds (associativeMonoidal q) _ _ ≫ (a.hom ⊗ₘ b.hom) = e.hom ≫ ends sN rN sM rM := by
  have hr : IsPullback (pullback.fst sN NMarked.cutFirst.{u})
      (rightRestrictionToMonoidal q sN rN hN ≫ associativeMonoidal q) sN NMarked.cutFirst := by
    rw [rightRestrictionToMonoidal_comp]
    exact IsPullback.of_hasPullback _ _
  have hl : IsPullback (pullback.fst sM NMarked.cut.{u})
      (commutativeModuleRestrictionToMonoidal q sM rM hM ≫ associativeMonoidal q) sM
        NMarked.cut := by
    rw [commutativeModuleRestrictionToMonoidal, associativeMonoidal, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_ofBar q sN rN sM rM hN hM)
    (s := NDelta.pt fun _ => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback hr
    (s := NDelta.pt fun _ => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨b, hb⟩ := exists_fibre_iso_of_isPullback hl
    (s := NDelta.pt fun _ => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  refine ⟨e, a, b, he, ha, hb, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · have h := ends_fst_ι sN rN sM rM
    rw [Category.assoc] at h
    rw [← cancel_mono (fibre sN (NMarked.pt 0)).ι]
    simp only [Category.assoc, tensorHom_fst_assoc, ha, h, reassoc_of% he, ofBar, pair_fstVar]
    rfl
  · have h := ends_snd_ι sN rN sM rM
    rw [Category.assoc] at h
    rw [← cancel_mono (fibre sM (NMarked.pt 0)).ι]
    simp only [Category.assoc, tensorHom_snd_assoc, hb, h, reassoc_of% he, ofBar, pair_sndVar]
    rfl

end bilinearDomain

end FurtherNotions
