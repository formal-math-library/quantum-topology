/-
Signs of glued operators with conditions in other coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns

/-!
# Signs of glued operators with conditions

Let operators split in the limit, and let the operators on the pieces be invertible with further
conditions.  The signs of the whole with these conditions, in any coordinates, are the products of
the signs of the pieces, up to a sign which depends only on the coordinates.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.eventually_signOf_conditions_eq`: the signs.
-/

open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] [∀ i, TopologicalSpace (Z i)]
  {E₁ F₁ Z₁ V₁ E₂ F₂ Z₂ V₂ V : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : ∀ i, Z i → E i →L[ℝ] F i} {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → Z₁ → Z₂ → ℤ}
  {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- **The signs of glued operators with conditions.** -/
theorem Orientation.IsGlued.eventually_signOf_conditions_eq (h : IsGlued l P χ o o₁ o₂)
    (hP : IsExhausting l P) {z₁ : Z₁} {z₂ : Z₂} {L₁ : Unit × E₁ →L[ℝ] F₁ × V₁}
    {L₂ : Unit × E₂ →L[ℝ] F₂ × V₂} (h₁ : ∀ v, (L₁ v).1 = D₁ z₁ v.2) (h₂ : ∀ v, (L₂ v).1 = D₂ z₂ v.2)
    (hL₁ : L₁.IsInvertible) (hL₂ : L₂.IsInvertible) {T : ∀ i, E i →L[ℝ] F i}
    (hT : IsSplitting l P T ((D₁ z₁).prodMap (D₂ z₂))) (f : (V₁ × V₂) ≃L[ℝ] V) :
    ∀ᶠ i in l, ∀ (z : Z i) (L : Unit × E i →L[ℝ] F i × V), D i z = T i → L.IsInvertible →
      (∀ v, L ((), v) = (T i v, f ((L₁ ((), ((P i).cut v).1)).2, (L₂ ((), ((P i).cut v).2)).2))) →
        (o i).signOf z L = basisSign f * gluedSign Unit Unit V₁ V₂ * χ i z₁ z₂ *
          (o₁.signOf z₁ L₁ * o₂.signOf z₂ L₂) := by
  let S : (E₁ × E₂) × (Unit × Unit) →L[ℝ] (F₁ × F₂) × (V₁ × V₂) :=
    beside (L₁ ∘L (ContinuousLinearEquiv.prodComm ℝ E₁ Unit : _ →L[ℝ] _))
      (L₂ ∘L (ContinuousLinearEquiv.prodComm ℝ E₂ Unit : _ →L[ℝ] _))
  have hS : corner S = (D₁ z₁).prodMap (D₂ z₂) :=
    ContinuousLinearMap.ext fun v => Prod.ext (h₁ ((), v.1)) (h₂ ((), v.2))
  have h3 := hP.isSplitting_glued (T := T) (S := S) (hS ▸ hT)
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  let L' (i : ι) : (Unit × Unit) × E i →L[ℝ] F i × (V₁ × V₂) :=
    (P i).glued (T i) S ∘L (ContinuousLinearEquiv.prodComm ℝ (Unit × Unit) (E i) : _ →L[ℝ] _)
  have h4 := h.eventually_signOf_eq hP (L' := L₁) (L'' := L₂) (L := L')
    (ContinuousLinearMap.ext fun v => h₁ ((), v)) (ContinuousLinearMap.ext fun v => h₂ ((), v))
    hL₁ hL₂ h3
  filter_upwards [h4] with i h4 z L hz hL hLv
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  have h5 (v : E i) : L' i (0, v) =
      (T i v, ((L₁ ((), ((P i).cut v).1)).2, (L₂ ((), ((P i).cut v).2)).2)) := by
    refine (Pieces.glued_apply _ _ _ _).trans (Prod.ext ?_ rfl)
    have h6 : S (0, 0) = 0 := map_zero S
    show T i v + (P i).glueF (S (0, 0)).1 = T i v
    rw [h6, Prod.fst_zero, map_zero, add_zero]
  have h6 : L = (ContinuousLinearMap.id ℝ (F i)).prodMap (f : V₁ × V₂ →L[ℝ] V) ∘L L' i ∘L
      (e : Unit →L[ℝ] Unit × Unit).prodMap (.id ℝ (E i)) := ContinuousLinearMap.ext fun v =>
    (hLv v.2).trans (congrArg (Prod.map id f) (h5 v.2)).symm
  have h7 : (L' i).IsInvertible := by
    obtain ⟨g, hg⟩ := hL
    refine ⟨(e.symm.prodCongr (.refl ℝ (E i))).trans
      (g.trans ((ContinuousLinearEquiv.refl ℝ (F i)).prodCongr f.symm)),
        ContinuousLinearMap.ext fun v => ?_⟩
    have h8 : g ((), v.2) = L ((), v.2) := DFunLike.congr_fun hg _
    refine ((congrArg (Prod.map id f.symm) (h8.trans (hLv v.2))).trans ?_).trans (h5 v.2).symm
    exact congrArg (Prod.mk _) (f.symm_apply_apply _)
  have h8 : .fst ℝ (F i) (V₁ × V₂) ∘L L' i ∘L .inr ℝ (Unit × Unit) (E i) = D i z :=
    ContinuousLinearMap.ext fun v => (congrArg Prod.fst (h5 v)).trans (DFunLike.congr_fun hz v).symm
  rw [h6, (o i).signOf_comp_equiv h8 h7 e f, basisSign_of_subsingleton, h4 z h8]
  ring

end FurtherProofs.InstantonKnot
