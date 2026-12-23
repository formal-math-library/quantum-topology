import Canon.FurtherTheory.RelativeTensor
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.TensoredTransports

/-!
# Filtered colimits in the two-sided bar construction

Let `M` be tensored from the right and `N` from the left over a monoidal infinity-category `A`, all
with small colimits, preserved in each variable.  Over `[n]` the bar construction `M ×_A N` is the
product of the families of `n` objects of `A`, of `M` and of `N`.  So the functors between its
fibres preserve small filtered colimits.

## Main results

* `FurtherTheorems.SmallTensor.isEquivalence_barParts`: the fibres.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_bar`: the functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy PreservesFilteredColimits fibreMap

namespace FurtherTheorems.SmallTensor

open InfinityCat FoundationalLemmas.MonoidalTensor FurtherTheory.StableRelativeTensor

attribute [local instance] InfinityCat.quasicategory_tensorObj

section Parts

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The scalars, the entry of `M` and the entry of `N` of a family over `[n]`. -/
noncomputable abbrev barParts (n : ℕ)
    (R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
    (L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l) :
    (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      ((fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⊗
        (tensoredUnderlying p r : SSet.{u})) ⊗ (tensoredUnderlying p l : SSet.{u}) :=
  lift (lift (middlePart p r l n) (rightPart p r l n ≫ R)) (leftPart p r l n ≫ L)

/-- **The fibres.**  Over `[n]` the bar construction is the product of the families of `n` scalars
and of the two underlying infinity-categories. -/
theorem isEquivalence_barParts (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) (n : ℕ)
    {R : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hR : IsAssociatedFunctor (r ≫ p) (vertexEdge n 0) R)
    {L : (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p l}
    (hL : IsAssociatedFunctor (l ≫ p) (vertexEdge n (Fin.last n)) L) :
    IsEquivalence (barParts n R L) := by
  obtain ⟨F, hF, hFE⟩ := FurtherTheory.RightTensored.segal hr n
  obtain ⟨G, hG, hGE⟩ := hl.segal n
  have hqr := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hql := hl.isCoCartesianFibration
  have := hl.isDeltaMonoidal.isCoCartesianFibration.1
  have := hqr.1
  have := hql.1
  have : Quasicategory (tensoredUnderlying p l : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have hRE : IsEquivalence (lift (scalarsMap p r n) R) := hFE.of_areNaturallyEquivalent
    ((IsAssociatedFunctor.areNaturallyEquivalent hqr rfl hF hR).lift _)
  have hLE : IsEquivalence (lift (scalarsMap p l n) L) := hGE.of_areNaturallyEquivalent
    ((IsAssociatedFunctor.areNaturallyEquivalent hql rfl hG hL).lift _)
  have h := IsEquivalence.of_isPullback_lift
    (isIsofibration_fibreMap p l hl.isIsofibration (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) hLE
    (FurtherTheory.isPullback_fibre_bar (p := p) (r := r) (l := l)
      (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
  have key := h.comp (hRE.whiskerRight (tensoredUnderlying p l : SSet.{u}))
  rwa [lift_whiskerRight, comp_lift] at key

end Parts

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The tensor product and the action of a cocontinuously tensored infinity-category preserve small
filtered colimits. -/
theorem preservesFilteredColimits_of_isCocontinuouslyTensored
    (h : FurtherTheory.IsCocontinuouslyTensored.{w} p l) :
    (∀ T, IsMonoidalProduct p T → PreservesFilteredColimits.{w} T) ∧
      ∀ T, IsActionFunctor p l T → PreservesFilteredColimits.{w} T := by
  have := h.tensored.isDeltaMonoidal.isCoCartesianFibration.1
  have := h.tensored.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}) := InfinityCat.quasicategory_fibre p _
  have hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}) :=
    fun K hK _ => h.hasSmallColimits_acting K hK
  have hN : HasFilteredColimits.{w} (tensoredUnderlying p l : SSet.{w + 1}) :=
    fun K hK _ => h.hasSmallColimits K hK
  exact ⟨fun T hT => preservesFilteredColimits_tensor hA hA hA (h.product T hT),
    fun T hT => preservesFilteredColimits_tensor hA hN hN (h.action T hT)⟩

/-- The scalars, the entry of `M` and the entry of `N` of a family over `[n]` preserve small
filtered colimits. -/
theorem preservesFilteredColimits_parts
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l) (n : ℕ) :
    PreservesFilteredColimits.{w} (middlePart p r l n) ∧
      PreservesFilteredColimits.{w} (rightPart p r l n) ∧
        PreservesFilteredColimits.{w} (leftPart p r l n) := by
  have hN : HasFilteredColimits.{w} (tensoredUnderlying p l : SSet.{w + 1}) :=
    fun K hK _ => hl.hasSmallColimits K hK
  have hA := (hasFilteredColimits_fibre hl.tensored.isDeltaMonoidal
    (fun K hK _ => hl.hasSmallColimits_acting K hK) n).1
  have hM : HasFilteredColimits.{w} (tensoredUnderlying p r : SSet.{w + 1}) :=
    (hasFilteredColimits_fibre_right hr.tensored (fun K hK _ => hr.hasSmallColimits_acting K hK)
      (fun K hK _ => hr.hasSmallColimits K hK) 0).1
  replace hr := hr.tensored
  replace hl := hl.tensored
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have hqr := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hql := hl.isCoCartesianFibration
  have := hp.1
  have := hqr.1
  have := hql.1
  obtain ⟨R, hR, hRE⟩ := FurtherTheory.RightTensored.segal hr n
  obtain ⟨L, hL, hLE⟩ := hl.segal n
  have hE := (isEquivalence_barParts hr hl n hR hL).preservesFilteredColimits.{w}
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre p _
  have : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have : Quasicategory (tensoredUnderlying p l : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have : Quasicategory (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{w + 1}) :=
    (isEquivalence_barParts hr hl n hR hL).1
  have h₁ := hE.comp_preserves (preservesFilteredColimits_fst (hasFilteredColimits_tensor hA hM) hN)
  have h₂ := hE.comp_preserves (preservesFilteredColimits_snd (hasFilteredColimits_tensor hA hM) hN)
  rw [lift_fst] at h₁
  rw [lift_snd] at h₂
  have h₃ := h₁.comp_preserves (preservesFilteredColimits_fst hA hM)
  have h₄ := h₁.comp_preserves (preservesFilteredColimits_snd hA hM)
  rw [lift_fst] at h₃
  rw [lift_snd] at h₄
  refine ⟨h₃, preservesFilteredColimits_of_comp_isEquivalence hRE ?_,
    preservesFilteredColimits_of_comp_isEquivalence hLE ?_⟩
  · rw [comp_lift]
    exact preservesFilteredColimits_lift h₃ h₄
  · rw [comp_lift]
    exact preservesFilteredColimits_lift (leftPart_scalarsMap (p := p) (r := r) (l := l) n ▸ h₃) h₂

/-- **The functors between the fibres** of the two-sided bar construction preserve small filtered
colimits. -/
theorem preservesFilteredColimits_bar
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p l) {m n : ℕ}
    (φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    {F : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋n⦌) : SSet.{w + 1}) ⟶
      fibre (barToBase p r l) (NDelta.pt fun _ => ⦋m⦌)}
    (hF : IsAssociatedFunctor (barToBase p r l) (NDelta.edgeOf φ) F) :
    PreservesFilteredColimits.{w} F := by
  have hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}) :=
    fun K hK _ => hl.hasSmallColimits_acting K hK
  obtain ⟨hpT, hlT⟩ := preservesFilteredColimits_of_isCocontinuouslyTensored hl
  obtain ⟨hpT', hrT⟩ := preservesFilteredColimits_of_isCocontinuouslyTensored hr
  obtain ⟨h₁, h₂, h₃⟩ := preservesFilteredColimits_parts hr hl n
  have hp := hl.tensored.isDeltaMonoidal.isCoCartesianFibration
  have hqr := FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored
  have hrc := FurtherTheory.RightTensored.isCoCartesianEdge_map hr.tensored
  have hql := hl.tensored.isCoCartesianFibration
  obtain ⟨hbar, hcomp⟩ := isCoCartesianFibration_and_components hp hqr hql hrc
    hl.tensored.isCoCartesianEdge_map hl.tensored.isIsofibration
  have := hp.1
  have := hqr.1
  have := hql.1
  have := hbar.1
  have (k : ℕ) : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre p _
  have (k : ℕ) : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have (k : ℕ) : Quasicategory (fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (l ≫ p) _
  have (k : ℕ) : Quasicategory
      (fibre (barToBase p r l) (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fibre (barToBase p r l) _
  obtain ⟨S, hS⟩ := hl.tensored.isDeltaMonoidal.exists_isMonoidalProduct
  -- the parts of the target
  obtain ⟨R, hR⟩ := hqr.exists_isAssociatedFunctor (vertexEdge.{w + 1} m 0)
  obtain ⟨L, hL⟩ := hql.exists_isAssociatedFunctor (vertexEdge.{w + 1} m (Fin.last m))
  refine preservesFilteredColimits_of_comp_isEquivalence
    (isEquivalence_barParts hr.tensored hl.tensored m hR hL) ?_
  rw [comp_lift, comp_lift]
  obtain ⟨GA, hGA⟩ := hp.exists_isAssociatedFunctor (NDelta.edgeOf.{w + 1} φ)
  obtain ⟨GM, hGM⟩ := hqr.exists_isAssociatedFunctor (NDelta.edgeOf.{w + 1} φ)
  obtain ⟨GN, hGN⟩ := hql.exists_isAssociatedFunctor (NDelta.edgeOf.{w + 1} φ)
  obtain ⟨VM, hVM⟩ := hqr.exists_isAssociatedFunctor (vertexEdge.{w + 1} n (φ.toOrderHom 0))
  obtain ⟨VN, hVN⟩ := hql.exists_isAssociatedFunctor
    (vertexEdge.{w + 1} n (φ.toOrderHom (Fin.last m)))
  refine preservesFilteredColimits_lift (preservesFilteredColimits_lift ?_ ?_) ?_
  · exact (h₁.comp_preserves (preservesFilteredColimits_edgeOf hS hA (hpT S hS) φ hGA)
      ).of_areNaturallyEquivalent (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hp
        (pullback.fst r l ≫ r) (Category.assoc _ _ _) (fun e he => hrc _ (hcomp e he).1) hF hGA)
  · have e₁ := (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hqr (pullback.fst r l) rfl
      (fun e he => (hcomp e he).1) hF hGM).comp_right R
    have e₂ : AreNaturallyEquivalent (GM ≫ R) VM :=
      areNaturallyEquivalent_edgeOf_comp hqr hGM hR (by ext x : 3; rfl) hVM
    have h := h₂.comp_preserves (preservesFilteredColimits_vertex_right hr.tensored
      (fun K hK _ => hr.hasSmallColimits_acting K hK) (fun K hK _ => hr.hasSmallColimits K hK)
      hpT' hrT _ hVM)
    exact h.of_areNaturallyEquivalent ((e₂.symm.comp_left _).trans e₁)
  · have e₁ := (IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hql (pullback.snd r l)
      (snd_comp_eq_barToBase p r l) (fun e he => (hcomp e he).2) hF hGN).comp_right L
    have e₂ : AreNaturallyEquivalent (GN ≫ L) VN :=
      areNaturallyEquivalent_edgeOf_comp hql hGN hL (by ext x : 3; rfl) hVN
    have h := h₃.comp_preserves (preservesFilteredColimits_vertex hl.tensored hA
      (fun K hK _ => hl.hasSmallColimits K hK) hpT hlT _ hVN)
    exact h.of_areNaturallyEquivalent ((e₂.symm.comp_left _).trans e₁)

end FurtherTheorems.SmallTensor
