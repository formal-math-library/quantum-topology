import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.ProductWithOrder
import Canon.Lemmas.SSet.CompactIso

/-!
# Actions from the right

An action of a monoidal infinity-category from the right is a left action of its reverse.  Read
over the monoidal infinity-category itself, the Segal condition keeps the marked first entry in
place of the last, and an action functor multiplies from the right.

## Main results

* `FurtherTheory.RightTensored.isLeftTensored_reversedMonoidal`
* `FurtherTheory.RightTensored.exists_of_isActionFunctor_reversedMonoidal`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.RightTensored

open InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The reverse of a composite to the base, as a pullback square. -/
theorem isPullback_comp_reversedMonoidal (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) :
    IsPullback (𝟙 M) (r ≫ reversedMonoidal p) (r ≫ p) (NDelta.reverse 1) := by
  have := isPullback_reversedMonoidal (r ≫ p)
  rwa [reversedMonoidal, Category.assoc] at this

/-- The reversal carries the edge of a map from a point to that of the opposite vertex. -/
theorem reverse_app_edgeOf_const (n : ℕ) (i : Fin (n + 1)) :
    (NDelta.reverse.{u} 1).app _ (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).edge =
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev)).edge := by
  refine (nerveMap_app_mk₁ (DeltaN.reverse.{u} 1).op _).trans ?_
  refine DeltaN.mk₁_op_eq_of_val rfl _ _ fun j x x' hx => ?_
  rfl

/-- **Right actions.**  The conditions on a left action of the reverse, over the monoidal
infinity-category itself: the Segal condition keeps the first entry. -/
theorem isLeftTensored_reversedMonoidal (hp : IsDeltaMonoidal 1 p)
    (hr : InfinityCat.IsIsofibration r) (hrp : IsCoCartesianFibration (r ≫ p))
    (hc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hs : ∀ n : ℕ, ∃ F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r,
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) F ∧
        InfinityCat.IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)) :
    IsLeftTensored (reversedMonoidal p) r := by
  have hrev : r ≫ reversedMonoidal p = reversedMonoidal (r ≫ p) := (Category.assoc _ _ _).symm
  have hrev' : IsCoCartesianFibration (r ≫ reversedMonoidal p) :=
    hrev ▸ ModuleReversal.isCoCartesianFibration_reversedMonoidal hrp
  refine ⟨hp.reversedMonoidal, hr, hrev', fun e he => ?_, fun n => ?_⟩
  · rw [hrev, ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff] at he
    exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p _).2 (hc e he)
  · obtain ⟨F, hF, hFe⟩ := hs n
    have sq := isPullback_comp_reversedMonoidal p r
    obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (NDelta.reverse_app_pt fun _ => ⦋n⦌)
    obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq (NDelta.reverse_app_pt fun _ => ⦋0⦌)
    obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋n⦌)
    refine ⟨e.hom ≫ F ≫ e₀.inv, IsAssociatedFunctor.of_isPullback_named sq _ _
      ((reverse_app_edgeOf_const n (Fin.last n)).trans (by rw [Fin.rev_last]))
      (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) he he₀ hF, ?_⟩
    have key : lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) (e.hom ≫ F ≫ e₀.inv) =
        e.hom ≫ lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F ≫
          (a.inv ⊗ₘ e₀.inv) := by
      ext1
      · rw [lift_fst, Category.assoc, Category.assoc, tensorHom_fst, lift_fst_assoc,
          ← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (fibre p _).ι, Category.assoc, ha,
          Category.comp_id]
        simp only [fibreMap, Category.assoc, Subcomplex.lift_ι]
        exact (reassoc_of% he) r |>.symm
      · simp
    rw [key]
    obtain ⟨_, _, -⟩ := id hFe
    have : Quasicategory (fibre (r ≫ reversedMonoidal p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) :=
      @quasicategory_fibre _ _ _ hrev'.1 _
    exact (isEquivalence_of_isIso e.hom).comp (hFe.comp (isEquivalence_of_isIso _))

/-- The action functors of a right action, read over the monoidal infinity-category itself:
they send the scalar `H` and the first entry `F` of a pair to its product `D`. -/
theorem exists_of_isActionFunctor_reversedMonoidal
    {T : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⊗
      (tensoredUnderlying (reversedMonoidal p) r : SSet.{u}) ⟶
        tensoredUnderlying (reversedMonoidal p) r}
    (hT : IsActionFunctor (reversedMonoidal p) r T) :
    ∃ (a : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ≅ (deltaUnderlying 1 p : SSet.{u}))
      (e : (tensoredUnderlying (reversedMonoidal p) r : SSet.{u}) ≅
        (tensoredUnderlying p r : SSet.{u}))
      (H : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u}))
      (F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
        (tensoredUnderlying p r : SSet.{u})),
      a.hom ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ∧
      e.hom ≫ (tensoredUnderlying p r).ι = (tensoredUnderlying (reversedMonoidal p) r).ι ∧
      H ≫ (deltaUnderlying 1 p).ι = (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌)).ι ≫ r ∧
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) F ∧
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) D ∧
      AreNaturallyEquivalent D (lift H F ≫ (a.inv ⊗ₘ e.inv) ≫ T ≫ e.hom) := by
  obtain ⟨F, D, hF, hD, h⟩ := hT
  have sq := isPullback_comp_reversedMonoidal p r
  have sq' : IsPullback (𝟙 M) (r ≫ p) (r ≫ reversedMonoidal p) (NDelta.reverse 1) :=
    IsPullback.of_horiz_isIso ⟨by rw [reversedMonoidal, Category.id_comp, Category.assoc]⟩
  obtain ⟨a, ha⟩ : ∃ a : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ≅
      (deltaUnderlying 1 p : SSet.{u}), a.hom ≫ (deltaUnderlying 1 p).ι =
        (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ 𝟙 A :=
    exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (NDelta.reverse_app_pt fun _ => ⦋0⦌)
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  have inv : ∀ {S S' : M.Subcomplex} (t : (S : SSet.{u}) ≅ (S' : SSet.{u})),
      t.hom ≫ S'.ι = S.ι ≫ 𝟙 M → t.symm.hom ≫ S.ι = S'.ι ≫ 𝟙 M := fun t ht => by
    rw [Iso.symm_hom, Iso.inv_comp_eq, Category.comp_id, ht, Category.comp_id]
  have edge : ∀ i : Fin 2, (NDelta.reverse.{u} 1).app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).edge =
        (NDelta.edgeOf.{u} (SimplexCategory.δ i.rev : ⦋0⦌ ⟶ ⦋1⦌)).edge := fun i => by
    have hi : ∀ i : Fin 2, (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev := fun i => by
      ext x
      fin_cases x
      fin_cases i <;> rfl
    rw [hi, hi]
    exact reverse_app_edgeOf_const 1 i.rev
  let H' : (fibre (r ≫ reversedMonoidal p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
    (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) := fibreMap r rfl _
  have hH' : H' ≫ (deltaUnderlying 1 (reversedMonoidal p)).ι = (fibre _ _).ι ≫ r :=
    Subcomplex.lift_ι _ _
  refine ⟨a, e, e₁.inv ≫ H' ≫ a.hom, e₁.inv ≫ F ≫ e.hom, e₁.inv ≫ D ≫ e.hom,
    ha.trans (Category.comp_id _), he.trans (Category.comp_id _), ?_,
    IsAssociatedFunctor.of_isPullback_named sq' _ _ (edge 1) (NDelta.reverse_app_pt _)
      (NDelta.reverse_app_pt _) (inv _ he₁) (inv _ he) hF,
    IsAssociatedFunctor.of_isPullback_named sq' _ _ (edge 0) (NDelta.reverse_app_pt _)
      (NDelta.reverse_app_pt _) (inv _ he₁) (inv _ he) hD, ?_⟩
  · rw [Category.assoc, Category.assoc, ha, Category.comp_id, hH', Iso.inv_comp_eq]
    exact (reassoc_of% he₁) r |>.symm
  · have key : lift (e₁.inv ≫ H' ≫ a.hom) (e₁.inv ≫ F ≫ e.hom) ≫ (a.inv ⊗ₘ e.inv) =
        e₁.inv ≫ lift H' F := by
      ext1 <;> simp
    have h' := (AreNaturallyEquivalent.comp_left (show AreNaturallyEquivalent D (lift H' F ≫ T)
      from h) e₁.inv).comp_right e.hom
    rw [reassoc_of% key]
    simpa only [Category.assoc] using h'

/-! ### Colimits and the reverse -/

/-- Exchanging the variables keeps the preservation of colimits in each of them. -/
theorem preservesColimitsInEachVariable_braiding {X Y Z : SSet.{u}} {G : Y ⊗ X ⟶ Z}
    (h : PreservesColimitsInEachVariable.{w} G) :
    PreservesColimitsInEachVariable.{w} ((β_ X Y).hom ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have := h.2 y
    rwa [show lift (SSet.const y) (𝟙 X) = lift (𝟙 X) (SSet.const y) ≫ (β_ X Y).hom by ext1 <;> simp,
      Category.assoc] at this
  · have := h.1 x
    rwa [show lift (𝟙 Y) (SSet.const x) = lift (SSet.const x) (𝟙 Y) ≫ (β_ X Y).hom by ext1 <;> simp,
      Category.assoc] at this

/-- Reversing twice gives the monoidal infinity-category back. -/
theorem reversedMonoidal_reversedMonoidal (p : A ⟶ NDelta.{u} 1) :
    reversedMonoidal (reversedMonoidal p) = p := by
  rw [reversedMonoidal, reversedMonoidal, Category.assoc, NDelta.reverse_reverse, Category.comp_id]

/-- A monoidal infinity-category with small colimits that the tensor product preserves in each
variable keeps these properties when it is reversed. -/
theorem hasSmallColimits_reversedMonoidal (hp : IsDeltaMonoidal 1 p)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hpc : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T) :
    HasSmallColimits.{w} (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ∧
      ∀ T, IsMonoidalProduct (reversedMonoidal p) T → PreservesColimitsInEachVariable.{w} T := by
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have := hp.reversedMonoidal.isCoCartesianFibration.1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre (reversedMonoidal p) t
  constructor
  · obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
    exact exists_isColimitCocone_of_iso e.symm hA
  · intro T hT
    obtain ⟨e, -, h⟩ := hT.exists_reversedMonoidal
    have k : ∀ p' : A ⟶ NDelta.{u} 1, p' = p →
        ∀ T', IsMonoidalProduct p' T' → PreservesColimitsInEachVariable.{w} T' := by
      rintro _ rfl
      exact hpc
    have h' := k _ (reversedMonoidal_reversedMonoidal p) _ h
    convert preservesColimitsInEachVariable_braiding (h'.conj e.symm e.symm e) using 1
    simp

end FurtherTheory.RightTensored
