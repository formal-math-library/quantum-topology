import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ActionColimits
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelComponents
import Canon.Lemmas.InfinityCat.IndCompletionIso
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.MonoidalTransports

/-!
# Filtered colimits and the functors of a tensored infinity-category

Let a monoidal infinity-category act on an infinity-category, both with small filtered colimits,
which the tensor product and the action preserve.  Then the fibres of the action have small filtered
colimits, and the functors to the underlying infinity-category that are associated to the vertices
of `[n]` preserve them: at each vertex the scalars between it and the marked one act.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.5.

## Main results

* `FurtherTheorems.SmallTensor.hasFilteredColimits_fibre_tensored`: the fibres.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_vertex`: the functors, for a left action.
* `FurtherTheorems.SmallTensor.preservesFilteredColimits_vertex_right`: for a right action.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy PreservesFilteredColimits

namespace FurtherTheorems.SmallTensor

open InfinityCat FoundationalLemmas.MonoidalTensor
open FurtherTheory.StableRelativeTensor (scalarsMap vertexEdge)

attribute [local instance] InfinityCat.quasicategory_tensorObj

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The fibres over `[n]` of a left action on an infinity-category with small filtered colimits have
them, and the scalars and the marked entry of a family preserve them. -/
theorem hasFilteredColimits_fibre_tensored (h : IsLeftTensored p r)
    (hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hM : HasFilteredColimits.{w} (tensoredUnderlying p r : SSet.{u})) (n : ℕ) :
    HasFilteredColimits.{w} (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ∧
      PreservesFilteredColimits.{w} (scalarsMap p r n) ∧
        ∀ F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
          IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F →
            PreservesFilteredColimits.{w} F := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have := h.isDeltaMonoidal.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  obtain ⟨F, hF, hE⟩ := h.segal n
  have hAn := (hasFilteredColimits_fibre h.isDeltaMonoidal hA n).1
  refine ⟨hasFilteredColimits_of_isEquivalence hE (hasFilteredColimits_tensor hAn hM), ?_,
    fun G hG => ?_⟩
  · have := hE.preservesFilteredColimits.comp_preserves (preservesFilteredColimits_fst.{w} hAn hM)
    rwa [lift_fst] at this
  · have := hE.preservesFilteredColimits.comp_preserves (preservesFilteredColimits_snd.{w} hAn hM)
    rw [lift_snd] at this
    exact this.of_areNaturallyEquivalent (IsAssociatedFunctor.areNaturallyEquivalent hq rfl hF hG)

/-- **The functors of the vertices.**  A functor associated to a map `[0] → [n]` preserves small
filtered colimits if the tensor product and the action do. -/
theorem preservesFilteredColimits_vertex (h : IsLeftTensored p r)
    (hA : HasFilteredColimits.{w} (deltaUnderlying 1 p : SSet.{u}))
    (hM : HasFilteredColimits.{w} (tensoredUnderlying p r : SSet.{u}))
    (hp : ∀ T, IsMonoidalProduct p T → PreservesFilteredColimits.{w} T)
    (hr : ∀ T, IsActionFunctor p r T → PreservesFilteredColimits.{w} T) {n : ℕ} (j : Fin (n + 1))
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (vertexEdge n j) F) : PreservesFilteredColimits.{w} F := by
  have hq := h.isCoCartesianFibration
  have hc := h.isDeltaMonoidal.isCoCartesianFibration
  have := hq.1
  have := hc.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have (k : ℕ) : Quasicategory (fibre p (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre p _
  have (k : ℕ) : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋k⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  obtain ⟨S, hS⟩ := h.isDeltaMonoidal.exists_isMonoidalProduct
  obtain ⟨T, hT⟩ := h.exists_isActionFunctor
  obtain ⟨L, D, hL, hD, hDT⟩ := hT.exists_entry
  let ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.mkOfLe j (Fin.last n) (Fin.le_last j)
  obtain ⟨P, hP⟩ := hq.exists_isAssociatedFunctor (NDelta.edgeOf.{u} ψ)
  obtain ⟨Q, hQ⟩ := hc.exists_isAssociatedFunctor (NDelta.edgeOf.{u} ψ)
  obtain ⟨E, hE⟩ := hq.exists_isAssociatedFunctor (NDelta.lastVertexEdge.{u} n)
  have e₁ : AreNaturallyEquivalent (P ≫ D) F :=
    areNaturallyEquivalent_edgeOf_comp hq hP hD (by ext x : 3; fin_cases x; rfl) hF
  have e₂ : AreNaturallyEquivalent (P ≫ L) E :=
    areNaturallyEquivalent_edgeOf_comp hq hP hL (by ext x : 3; fin_cases x; rfl) hE
  have e₃ : AreNaturallyEquivalent (scalarsMap p r n ≫ Q) (P ≫ scalarsMap p r 1) :=
    IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hc r rfl h.isCoCartesianEdge_map hP hQ
  obtain ⟨-, hs, he⟩ := hasFilteredColimits_fibre_tensored h hA hM n
  have key := (preservesFilteredColimits_lift (hs.comp_preserves
    (preservesFilteredColimits_interval hS hA (hp S hS) ψ hQ)) (he E hE)).comp_preserves (hr T hT)
  refine key.of_areNaturallyEquivalent (((e₃.prod_lift e₂.symm).comp_right T).trans ?_)
  exact (congrArg (fun φ => AreNaturallyEquivalent φ F) ((Category.assoc _ _ _).symm.trans
    (congrArg (fun φ => φ ≫ T) (comp_lift _ _ _)))).mp ((hDT.comp_left P).symm.trans e₁)

section Right

variable (h : IsLeftTensored (reversedMonoidal p) r)
  (hA : HasFilteredColimits.{w} (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}))
  (hM : HasFilteredColimits.{w} (tensoredUnderlying (reversedMonoidal p) r : SSet.{u}))

include h hA hM

/-- The fibres of a right action have small filtered colimits, and the scalars of a family preserve
them. -/
theorem hasFilteredColimits_fibre_right (n : ℕ) :
    HasFilteredColimits.{w} (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ∧
      PreservesFilteredColimits.{w} (scalarsMap p r n) := by
  obtain ⟨e, a, -, -, hea⟩ := FurtherTheory.RightTensored.exists_fibre_iso p r n
  obtain ⟨hc, hs, -⟩ := hasFilteredColimits_fibre_tensored h hA hM n
  have := (FurtherTheory.RightTensored.isCoCartesianFibration h).1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  refine ⟨hasFilteredColimits_of_isEquivalence (isEquivalence_of_isIso e.hom) hc, ?_⟩
  have key := hs.iso_comp_iso e a.symm
  rwa [Iso.symm_hom, ← Category.assoc, scalarsMap, hea, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at key

/-- A functor associated to a map `[0] → [n]` for a right action preserves small filtered colimits
if the tensor product and the action do. -/
theorem preservesFilteredColimits_vertex_right
    (hp : ∀ T, IsMonoidalProduct (reversedMonoidal p) T → PreservesFilteredColimits.{w} T)
    (hr : ∀ T, IsActionFunctor (reversedMonoidal p) r T → PreservesFilteredColimits.{w} T) {n : ℕ}
    (j : Fin (n + 1))
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (vertexEdge n j) F) : PreservesFilteredColimits.{w} F := by
  have hq := FurtherTheory.RightTensored.isCoCartesianFibration h
  obtain ⟨e, -, he, -, -⟩ := FurtherTheory.RightTensored.exists_fibre_iso p r n
  obtain ⟨e₀, -, he₀, -, -⟩ := FurtherTheory.RightTensored.exists_fibre_iso p r 0
  obtain ⟨G, hG⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor (vertexEdge.{u} n j.rev)
  have hG' := hG.of_isPullback_named (FurtherTheory.RightTensored.isPullback_reverse_comp p r)
    (vertexEdge n j) _ (FurtherTheory.RightTensored.reverse_app_edgeOf_const n j)
    (NDelta.reverse_app_pt _) (NDelta.reverse_app_pt _) (by rw [he, Category.comp_id])
    (by rw [he₀, Category.comp_id])
  have := hq.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) :=
    InfinityCat.quasicategory_fibre (r ≫ p) _
  exact ((preservesFilteredColimits_vertex h hA hM hp hr j.rev hG).iso_comp_iso e e₀.symm
    ).of_areNaturallyEquivalent (IsAssociatedFunctor.areNaturallyEquivalent hq rfl hG' hF)

end Right

end FurtherTheorems.SmallTensor
