import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.StackedDiagram

/-!
# Diagrams of products of framed q-tangles

A diagram of a framed tangle on top of a diagram of another one, with the same word between them, is
a diagram of the framed tangle that consists of the first above the second. A diagram beside another
is a diagram of the framed tangle with the first on the left of the second.

## Main results

* `Supplements.exists_presents_isLinkedStack`: one framed tangle above another.
* `Supplements.presents_of_isTensor`: one framed tangle beside another.
* `Supplements.presents_of_isReparam`: other parametrisations of the components.
-/

open Set TangleB FiniteTypeFoundations
open FiniteTypeFoundations.QTangleDecomposition

noncomputable section

namespace Supplements

variable {X Y Z : Type} {a c a₁ c₁ a₂ c₂ : ℕ}

/-! ### Other parametrisations -/

/-- Changes of parametrisation that keep the numbers compose. -/
theorem isNumberedReparam_trans {T T' T'' : FramedTangleB a c} (h : IsNumberedReparam T T')
    (h' : IsNumberedReparam T' T'') : IsNumberedReparam T T'' := by
  obtain ⟨φ, ψ, ⟨hw, hh, hφ, hψ⟩, hA, hC⟩ := h
  obtain ⟨φ', ψ', ⟨hw', hh', hφ', hψ'⟩, hA', hC'⟩ := h'
  have hI : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, φ' i t ∈ Icc (0 : ℝ) 1 := fun i t ht =>
    (hφ' i).1.mem_Icc (hφ' i).2.1 (hφ' i).2.2.1 ht
  exact ⟨fun i t => φ i (φ' i t), fun j t => ψ j (ψ' j t), ⟨hw.trans hw', hh.trans hh',
    fun i => ⟨(hφ i).1.comp (hφ' i).1, by simp [hφ i, hφ' i], by simp [hφ i, hφ' i],
      fun t ht => ((hφ' i).2.2.2 t ht).trans ((hφ i).2.2.2 _ (hI i t ht))⟩,
    fun j => ⟨(hψ j).1.comp (hψ' j).1, fun t => by simp [(hψ j).2.1, (hψ' j).2.1],
      fun t => ((hψ' j).2.2 t).trans ((hψ j).2.2 _)⟩⟩,
    fun i t ht => (hA' i t ht).trans (hA i _ (hI i t ht)), fun j t => (hC' j t).trans (hC j _)⟩

/-- A change of parametrisation keeps the images of the components. -/
theorem component_of_isReparamVia {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) (m : Fin a ⊕ Fin c) :
    T'.component (Equiv.sumCongr σ τ m) = T.component m := by
  obtain ⟨-, -, hφ, hψ⟩ := h
  rcases m with i | j <;> refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨φ i t, (hφ i).1.mem_Icc (hφ i).2.1 (hφ i).2.2.1 ht, ((hφ i).2.2.2 t ht).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one
      (hφ i).1.contDiff.continuous.continuousOn
      (show t ∈ Icc (φ i 0) (φ i 1) by rwa [(hφ i).2.1, (hφ i).2.2.1])
    exact ⟨s, hs, (hφ i).2.2.2 s hs⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨ψ j t, ((hψ j).2.2 t).symm⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := (hψ j).1.surjective t
    exact ⟨s, (hψ j).2.2 s⟩

/-- A diagram presents the same framed tangle with other parametrisations of its components, named
by their images. -/
theorem presents_of_isReparam {D : QTangleDecomposition X} {e e' : X ≃ Fin a ⊕ Fin c}
    {S S' : FramedTangleB a c} (hD : D.Presents e S) (h : S.IsReparam S')
    (he : ∀ x, S'.toTangleB.component (e' x) = S.toTangleB.component (e x)) :
    D.Presents e' S' := by
  obtain ⟨σ, τ, φ, ψ, hv, hA, hC⟩ := h
  obtain rfl : e' = e.trans (Equiv.sumCongr σ τ) := Equiv.ext fun x => by
    obtain ⟨p, hp⟩ := S.toTangleB.component_nonempty (e x)
    exact S'.toTangleB.eq_of_component_inter_nonempty
      ⟨p, (he x).symm ▸ hp, (component_of_isReparamVia hv (e x)).symm ▸ hp⟩
  obtain ⟨hw, hh, hφ, hψ⟩ := hv
  obtain ⟨T, T₁, hb, hT, hr, F, hF, h0, h1⟩ := hD.renumbered σ.symm τ.symm
  refine ⟨T, T₁, hb, hT, hr, F, hF, h0, isNumberedReparam_trans h1
    ⟨fun i => φ (σ.symm i), fun j => ψ (τ.symm j), ⟨hw, hh, fun i => ?_, fun j => ?_⟩,
      fun i t ht => ?_, fun j t => ?_⟩⟩
  · have := hφ (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact this
  · have := hψ (τ.symm j)
    rw [τ.apply_symm_apply] at this
    exact this
  · have := hA (σ.symm i) t ht
    rwa [σ.apply_symm_apply] at this
  · have := hC (τ.symm j) t
    rwa [τ.apply_symm_apply] at this

variable {L : FramedTangleB a c} {L₁ : FramedTangleB a₁ c₁} {L₂ : FramedTangleB a₂ c₂}
  {e₁ : Y ≃ Fin a₁ ⊕ Fin c₁} {e₂ : Z ≃ Fin a₂ ⊕ Fin c₂}

/-! ### One framed tangle above another -/

/-- **A diagram above another presents one framed tangle above another**, whatever the names of the
components are: `D₁` on top of `D₂` is a diagram of `L₁` on top of `L₂`. -/
theorem exists_presents_isLinkedStack {D₁ : QTangleDecomposition Y} {D₂ : QTangleDecomposition Z}
    (hP : L₁.IsProduct L₂ L) (hD₁ : D₁.Presents e₁ L₁) (hD₂ : D₂.Presents e₂ L₂)
    (hm : D₁.bottom = D₂.top) (e : X ≃ Fin a ⊕ Fin c) :
    ∃ (D : QTangleDecomposition X) (p : X → List (Y ⊕ Z)),
      D.Presents e L ∧ D.IsLinkedStack D₁ D₂ p := by
  obtain ⟨n, E, cE, hE, hEw, hEt, hEb⟩ := exists_stack D₁ D₂ hm
  obtain ⟨hp, h₁⟩ : ∃ hp : Autonomous.WordCat.IsPath (boundarySigns D₂.top) D₁.slabWord
      (boundarySigns D₁.top), (FramedHom.stacking.wordClass D₁.slabWord hp).IsClassOf L₁ :=
    hm ▸ ⟨D₁.isPath_slabWord, hD₁.isClassOf_slabWord⟩
  obtain ⟨D, hl, ht, hb, hD⟩ := exists_presents_of_isClassOf E e hEw (congrArg boundarySigns hEb)
    (congrArg boundarySigns hEt)
    (FramedHom.stacking.isClassOf_wordClass_append hD₂.isClassOf_slabWord h₁ hP)
  obtain ⟨p, hp⟩ := exists_isLinkedStack (D := D) (A := D₁) (B := D₂) (hl.trans hE.levels)
    (ht.trans hEt) hm (hb.trans hEb)
  exact ⟨D, p, hD, hp⟩

/-! ### One framed tangle beside another -/

/-- A translation to the right embeds a framed tangle in a wider box of the same height. -/
theorem isLayerEmbedding_add (T : FramedTangleB a c) {d w h : ℝ} (hh : T.height = h) (hd : 0 ≤ d)
    (hw : d + T.width ≤ w) :
    IsLayerEmbedding T.toTangleB (fun p => p.1 + d) (fun z => h / T.height * z) w h := by
  have hT := T.height_pos
  have hW := T.width_pos
  subst hh
  refine ⟨by linarith, contDiff_fst.add contDiff_const, fun x z _ => by simp,
    isIncrDiffeo_mul_left (div_pos hT hT), mul_zero _, div_mul_cancel₀ _ hT.ne', fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := T.toTangleB.fst_mem_Ioo_of_mem_carrier hp
  exact ⟨by linarith, by linarith⟩

/-- This embedding moves the points and keeps the vectors. -/
theorem layerMap_add (T : FramedTangleB a c) {d h : ℝ} (hh : T.height = h) (p v : ℝ × ℝ × ℝ) :
    layerMap (fun p => p.1 + d) (fun z => h / T.height * z) p = p + (d, 0, 0) ∧
      layerVec (fun p => p.1 + d) (fun z => h / T.height * z) p v = v := by
  have hT := T.height_pos.ne'
  subst hh
  refine ⟨Prod.ext rfl (Prod.ext (add_zero _).symm ?_), Prod.ext ?_ (Prod.ext rfl ?_)⟩
  · simp [layerMap, div_self hT]
  · show fderiv ℝ (fun p : ℝ × ℝ => p.1 + d) (p.1, p.2.2) (v.1, v.2.2) = v.1
    rw [fderiv_add_const, fderiv_fst]
    rfl
  · simp [layerVec, div_self hT]

/-- The components of two framed tangles side by side. -/
theorem component_tensor (h : L₁.height = L₂.height) (m : (Fin a₁ ⊕ Fin c₁) ⊕ (Fin a₂ ⊕ Fin c₂)) :
    (FramedTangleB.tensor L₁ L₂ h).toTangleB.component
        (unionComponents finSumFinEquiv finSumFinEquiv m) =
      Sum.elim L₁.toTangleB.component
        (fun k => (· + (L₁.width, 0, 0)) '' L₂.toTangleB.component k) m := by
  rcases m with (i | j) | (i | j) <;>
    simp [unionComponents, component, FramedTangleB.tensor, tensor, Equiv.sumSumSumComm,
      -image_add_right, image_image, ← range_comp, Function.comp_def]

/-- **A diagram beside another presents one framed tangle beside another**, the components being
named accordingly. -/
theorem presents_of_isTensor {D : QTangleDecomposition (Y ⊕ Z)} {D₁ : QTangleDecomposition Y}
    {D₂ : QTangleDecomposition Z} (hT : L₁.IsTensor L₂ L) (hD₁ : D₁.Presents e₁ L₁)
    (hD₂ : D₂.Presents e₂ L₂) (hD : D.IsBeside D₁ D₂) {e : Y ⊕ Z ≃ Fin a ⊕ Fin c}
    (h₁ : ∀ y, L.toTangleB.component (e (.inl y)) = L₁.toTangleB.component (e₁ y))
    (h₂ : ∀ z, L.toTangleB.component (e (.inr z)) =
      (· + (L₁.width, 0, 0)) '' L₂.toTangleB.component (e₂ z)) :
    D.Presents e L := by
  have hh := hT.1.height_eq
  have hL := hT.1.height_left
  have hw := hT.1.width_eq
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq (T := (FramedTangleB.tensor L₁ L₂ hh).toTangleB)
    (T' := L.toTangleB) hw.symm hL.symm
    ((FramedTangleB.isTensor_tensor L₁ L₂ hh).1.carrier_eq.trans hT.1.carrier_eq.symm)
  obtain ⟨d, hd0⟩ : ∃ d : ℝ, d = 0 := ⟨0, rfl⟩
  have H₁ := isLayerEmbedding_add L₁ hL.symm hd0.ge (w := L.width) (by linarith [L₂.width_pos])
  have H₂ := isLayerEmbedding_add L₂ (hh.symm.trans hL.symm) L₁.width_pos.le (w := L.width) hw.ge
  have m₁ : ∀ p ∈ L₁.carrier, p.1 + d < L₁.width := fun p hp => by
    linarith [(L₁.toTangleB.fst_mem_Ioo_of_mem_carrier hp).2]
  have m₂ : ∀ p ∈ L₂.carrier, L₁.width < p.1 + L₁.width := fun p hp => by
    linarith [(L₂.toTangleB.fst_mem_Ioo_of_mem_carrier hp).1]
  have hd := disjoint_image_of_seam (m := fun _ => L₁.width) H₁ H₂ m₁ m₂
  have key := hD.presents hD₁ hD₂ finSumFinEquiv finSumFinEquiv H₁ H₂ (m := fun _ => L₁.width)
    m₁ m₂ hd
  have h0 : ∀ p : ℝ × ℝ × ℝ, p + (d, 0, 0) = p := fun p => by
    rw [hd0]
    exact add_zero p
  have f₁ : (∀ i t, H₁.image.arc i t = L₁.arc i t ∧ H₁.image.arcFrame i t = L₁.arcFrame i t) ∧
      ∀ j t, H₁.image.circle j t = L₁.circle j t ∧ H₁.image.circleFrame j t = L₁.circleFrame j t :=
    ⟨fun i t => (layerMap_add L₁ hL.symm _ _).imp (·.trans (h0 _)) id,
      fun j t => (layerMap_add L₁ hL.symm _ _).imp (·.trans (h0 _)) id⟩
  have f₂ : (∀ i t, H₂.image.arc i t = L₂.arc i t + (L₁.width, 0, 0) ∧
      H₂.image.arcFrame i t = L₂.arcFrame i t) ∧
      ∀ j t, H₂.image.circle j t = L₂.circle j t + (L₁.width, 0, 0) ∧
        H₂.image.circleFrame j t = L₂.circleFrame j t :=
    ⟨fun i t => layerMap_add L₂ (hh.symm.trans hL.symm) _ _,
      fun j t => layerMap_add L₂ (hh.symm.trans hL.symm) _ _⟩
  have hU : disjointUnion H₁.image H₂.image finSumFinEquiv finSumFinEquiv rfl rfl hd =
      FramedTangleB.tensor L₁ L₂ hh := by
    refine FramedTangleB.ext_of (ext_of hw hL (fun i t => ?_) fun j t => ?_) (fun i t => ?_)
      fun j t => ?_
    all_goals first
      | induction i using Fin.addCases <;>
          simp [disjointUnion, FramedTangleB.tensor, tensor, f₁, f₂]
      | induction j using Fin.addCases <;>
          simp [disjointUnion, FramedTangleB.tensor, tensor, f₁, f₂]
  rw [hU] at key
  refine presents_of_isReparam key ((FramedTangleB.isTensor_tensor L₁ L₂ hh).isReparam hT
    (FramedTangleB.IsReparam.refl _) (FramedTangleB.IsReparam.refl _)) ?_
  rintro (y | z)
  exacts [(h₁ y).trans (component_tensor hh (.inl (e₁ y))).symm,
    (h₂ z).trans (component_tensor hh (.inr (e₂ z))).symm]

end Supplements

end
