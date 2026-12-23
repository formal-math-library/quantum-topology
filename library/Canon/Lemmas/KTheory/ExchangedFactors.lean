/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CoordinateSigns
import Canon.Lemmas.KTheory.PushForward.ProductsAlong
import Canon.Lemmas.KTheory.PushForward.ClassPullback
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal
import Canon.KTheory.TwistedPairing.DegreeProduct

/-!
# The exchange of the last two factors of a triple product

The exchange of two blocks of `a` coordinates has the sign `(-1)^a`.  So the isomorphism of the
products `(τ₀ ⊠ τ₁) ⊠ τ₂` and `(τ₀ ⊠ τ₂) ⊠ τ₁` of twistings takes the exterior product of classes
`u`, `y` and `x` to that of `u`, `x` and `y` up to this sign, if `x` and `y` are in degree `-a`.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_isIntertwiner`: two products of the same twistings
  with the same Hilbert space are isomorphic.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.pullClass_of_act`: the isomorphism takes products
  of classes to products of classes.
* `KTheory.CompactOperatorBundle.Pairing.exists_exchangeMap`: the exchange.
-/

open Set Topology

noncomputable section

namespace KTheory

section blocks

/-- The exchange of the last two blocks of `n + a + a` coordinates. -/
def exchangeBlocks (n a : ℕ) : Equiv.Perm (Fin (n + a + a)) :=
  (((Equiv.sumAssoc (Fin n) (Fin a) (Fin a)).symm.trans
    (finSumFinEquiv.sumCongr (Equiv.refl _))).trans finSumFinEquiv).permCongr
      (Equiv.Perm.sumCongr 1 (Equiv.sumComm (Fin a) (Fin a)))

/-- The sign of the exchange of two blocks of `a` coordinates. -/
theorem sign_exchangeBlocks (n a : ℕ) : Equiv.Perm.sign (exchangeBlocks n a) = (-1) ^ a := by
  have h : (Equiv.boolProdEquivSum (Fin a)).permCongr
      (Equiv.prodCongrLeft fun _ => Equiv.swap false true) =
        (Equiv.sumComm (Fin a) (Fin a) : Equiv.Perm (Fin a ⊕ Fin a)) := by
    ext (i | i) <;> simp [Equiv.permCongr_apply]
  rw [exchangeBlocks, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul, ← h,
    Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrLeft]
  simp

/-- The exchange of the blocks takes `u ⊕ v ⊕ w` to `u ⊕ w ⊕ v`. -/
theorem piLpCongrLeft_exchangeBlocks {n a : ℕ} (u : EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin a)) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (exchangeBlocks n a)
      (EuclideanSpace.finAddEquivProd.symm (EuclideanSpace.finAddEquivProd.symm (u, v), w)) =
        EuclideanSpace.finAddEquivProd.symm (EuclideanSpace.finAddEquivProd.symm (u, w), v) := by
  have h : ∀ {b c : ℕ} (s : EuclideanSpace ℝ (Fin b)) (t : EuclideanSpace ℝ (Fin c)) i,
      (EuclideanSpace.finAddEquivProd.symm (s, t) : EuclideanSpace ℝ (Fin (b + c))) i =
        Fin.append s.ofLp t.ofLp i := fun s t i => by
    induction i using Fin.addCases <;>
      simp [EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd]
  have h' : ∀ i, (exchangeBlocks n a).symm i = (exchangeBlocks n a) i := fun i => by
    rw [Equiv.symm_apply_eq]
    simp [exchangeBlocks, Equiv.permCongr_apply]
  ext i
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  change (EuclideanSpace.finAddEquivProd.symm (EuclideanSpace.finAddEquivProd.symm (u, v), w) :
    EuclideanSpace ℝ (Fin (n + a + a))) ((exchangeBlocks n a).symm i) = _
  rw [h, h, h', exchangeBlocks, Equiv.permCongr_apply]
  induction i using Fin.addCases with
  | left i => induction i using Fin.addCases <;> simp
  | right i => simp

/-- The map with added coordinates is a homeomorphism if the given one is. -/
theorem EquivariantMap.isHomeomorph_suspended {G X₁ X₂ X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X₁] [MulAction G X₁] [TopologicalSpace X₂] [MulAction G X₂]
    [TopologicalSpace X] [MulAction G X] {f : EquivariantMap G (X₁ × X₂) X} (hf : IsHomeomorph f.1)
    (a b : ℕ) : IsHomeomorph (f.suspended a b).1 :=
  (hf.prodMap EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
    (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph

end blocks

namespace CompactOperatorBundle.Pairing

section universal

variable {G X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁ × X₂) X'}

/-- A unitary operator that takes the tensors of one pairing to those of another. -/
def IsIntertwiner (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing τ₁ τ₂ τ' f') (W : unitary (H →L[ℂ] H)) :
    Prop :=
  ∀ v w, (W : H →L[ℂ] H) (μ.tensor v w) = μ'.tensor v w

variable {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁ τ₂ τ' f'} {W : unitary (H →L[ℂ] H)}

/-- It takes operators of the first factor to those of the first factor. -/
theorem IsIntertwiner.left (h : IsIntertwiner μ μ' W) (T : H₁ →L[ℂ] H₁) :
    μ'.left T * (W : H →L[ℂ] H) = W * μ.left T :=
  μ.ext_of_tensor fun v w => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, μ.left_tensor, μ'.left_tensor, h]

/-- It takes operators of the second factor to those of the second factor. -/
theorem IsIntertwiner.right (h : IsIntertwiner μ μ' W) (T : H₂ →L[ℂ] H₂) :
    μ'.right T * (W : H →L[ℂ] H) = W * μ.right T :=
  μ.ext_of_tensor fun v w => by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h, μ.right_tensor, μ'.right_tensor, h]

variable (μ μ') in
/-- **Two products of the same twistings** with the same Hilbert space are isomorphic. -/
theorem exists_isIntertwiner (hf : IsHomeomorph f.1) {h : X → X'}
    (hh : ∀ q, f'.1 q = h (f.1 q)) : ∃ (F : P → P') (W : unitary (H →L[ℂ] H)),
      IsBundleMap τ τ' h F ∧ IsIntertwiner μ μ' W ∧
        ∀ p q, F (μ.frame p q) = τ'.act (μ'.frame p q) W := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (fun q : H₁ × H₂ => μ.tensor q.1 q.2)
    (fun q => μ'.tensor q.1 q.2) μ.dense_tensor fun q r => by rw [μ.inner_tensor, μ'.inner_tensor]
  let W : unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.ofSurjective J (LinearIsometry.surjective_of_dense J _ μ'.dense_tensor
      fun q => ⟨_, hJ q⟩))
  have hW : IsIntertwiner μ μ' W := fun v w => hJ (v, w)
  let κ : Pairing τ₁ τ₂ τ' f' :=
    { tensor := μ.tensor
      inner_tensor := μ.inner_tensor
      dense_tensor := μ.dense_tensor
      left := μ.left
      left_tensor := μ.left_tensor
      right := μ.right
      right_tensor := μ.right_tensor
      frame := fun p q => τ'.act (μ'.frame p q) W
      continuous_frame := τ'.continuous_act.comp (μ'.continuous_frame.prodMk continuous_const)
      proj_frame := fun p q => (τ'.proj_act _ _).trans (μ'.proj_frame p q)
      frame_smul := fun g p q => by rw [μ'.frame_smul, τ'.smul_act]
      frame_act_left := fun p q u => by
        obtain ⟨w, hw, h⟩ := μ'.frame_act_left p q u
        refine ⟨star W * w * W, ?_, ?_⟩
        · rw [Submonoid.coe_mul, Submonoid.coe_mul, hw, mul_assoc, hW.left, ← mul_assoc,
            ← Submonoid.coe_mul, Unitary.star_mul_self, Submonoid.coe_one, one_mul]
        · rw [h, τ'.act_mul, τ'.act_mul, mul_assoc, ← mul_assoc W, Unitary.mul_star_self, one_mul]
      frame_act_right := fun p q u => by
        obtain ⟨w, hw, h⟩ := μ'.frame_act_right p q u
        refine ⟨star W * w * W, ?_, ?_⟩
        · rw [Submonoid.coe_mul, Submonoid.coe_mul, hw, mul_assoc, hW.right, ← mul_assoc,
            ← Submonoid.coe_mul, Unitary.star_mul_self, Submonoid.coe_one, one_mul]
        · rw [h, τ'.act_mul, τ'.act_mul, mul_assoc, ← mul_assoc W, Unitary.mul_star_self,
            one_mul] }
  obtain ⟨F, hF, hF'⟩ := μ.exists_isBundleMap κ hf rfl hh
  exact ⟨F, W, hF, hW, hF'⟩

end universal

section conjugate

variable {G X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁ × X₂) X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁ τ₂ τ' f'} {W : unitary (H →L[ℂ] H)}
  {g : X → X'} {F : P → P'}

/-- **The isomorphism of two products** takes products of classes to products of classes. -/
theorem IsProduct.pullClass_of_act (hl : ∀ T, μ'.left T * (W : H →L[ℂ] H) = W * μ.left T)
    (hr : ∀ T, μ'.right T * (W : H →L[ℂ] H) = W * μ.right T)
    (hb : IsBundleMapAlong (MonoidHom.id G) τ τ' g F) (hg : IsProperMap g)
    (hF : ∀ p q, F (μ.frame p q) = τ'.act (μ'.frame p q) W) (hf : IsHomeomorph f.1) {x y z}
    (h : μ'.IsProduct x y z) : μ.IsProduct x y (hb.pullClass hg continuous_id z) := by
  have h₁ : IsBundleMapAlong (MonoidHom.id G) τ₁ τ₁ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMapAlong (MonoidHom.id G) τ₂ τ₂ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hW : star (W : H →L[ℂ] H) * W = 1 := Unitary.star_mul_self_of_mem W.2
  have hW' : (W : H →L[ℂ] H) * star (W : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem W.2
  have hs : ∀ {A B : H →L[ℂ] H}, A * (W : H →L[ℂ] H) = W * B →
      star (W : H →L[ℂ] H) * A = B * star (W : H →L[ℂ] H) := fun {A B} h => by
    rw [← mul_one (star (W : H →L[ℂ] H) * A), ← hW', ← mul_assoc, mul_assoc (star _), h,
      ← mul_assoc (star _), hW, one_mul]
  have hc : ∀ (c : τ'.sectionAlgebra) p q, (hb.pullSections hg c).1 (μ.frame p q) =
      star (W : H →L[ℂ] H) * c.1 (μ'.frame p q) * W := fun c p q =>
    (congrArg c.1 (hF p q)).trans (c.2.2.2.1 _ _)
  have hm : IsPairingMap μ' μ (h₁.pullSections isProperMap_id) (h₂.pullSections isProperMap_id)
      (hb.pullSections hg) := by
    refine ⟨fun a b c h p q => ?_, fun a c c' h p q => ?_, fun a c c' h p q => ?_,
      fun a c c' h p q => ?_, fun a c c' h p q => ?_⟩
    · rw [hc, h, mul_assoc, mul_assoc, hr, ← mul_assoc (μ'.left _), hl, mul_assoc, ← mul_assoc, hW,
        one_mul]
      rfl
    · rw [hc, hc, h, ← mul_assoc, hs (hl _), mul_assoc, mul_assoc, mul_assoc]
      rfl
    · rw [hc, hc, h, mul_assoc, mul_assoc, hl, mul_assoc, mul_assoc]
      rfl
    · rw [hc, hc, h, ← mul_assoc, hs (hr _), mul_assoc, mul_assoc, mul_assoc]
      rfl
    · rw [hc, hc, h, mul_assoc, mul_assoc, hr, mul_assoc, mul_assoc]
      rfl
  have e := h.restrict continuous_id hm hf (h₁.pullSections_translate isProperMap_id)
    (h₂.pullSections_translate isProperMap_id) (hb.pullSections_translate hg)
  have e₁ := pullClass_self h₁ x
  have e₂ := pullClass_self h₂ y
  rw [IsBundleMapAlong.pullClass] at e₁ e₂
  rwa [e₁, e₂] at e

end conjugate

section pulled

variable {G X₁ X₂ X Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- The product of the pull-backs of two twistings. -/
def pulled (μ : Pairing τ₁ τ₂ τ f) {a₁ : EquivariantMap G Y₁ X₁} {a₂ : EquivariantMap G Y₂ X₂}
    {a : EquivariantMap G Y X} {g : EquivariantMap G (Y₁ × Y₂) Y}
    (h : ∀ q, a.1 (g.1 q) = f.1 (a₁.1 q.1, a₂.1 q.2)) :
    Pairing (τ₁.pullback a₁) (τ₂.pullback a₂) (τ.pullback a) g where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨(g.1 (p.1.1, q.1.1), μ.frame p.1.2 q.1.2), (h _).trans
    ((congrArg₂ (fun x y => f.1 (x, y)) (p.2 : a₁.1 p.1.1 = τ₁.proj p.1.2)
      (q.2 : a₂.1 q.1.1 = τ₂.proj q.1.2)).trans (μ.proj_frame _ _).symm)⟩
  continuous_frame := ((g.1.continuous.comp
    (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))).prodMk
    (μ.continuous_frame.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)))).subtype_mk _
  proj_frame _ _ := rfl
  frame_smul k p q := Subtype.ext (Prod.ext (g.2 k (p.1.1, q.1.1)) (μ.frame_smul k p.1.2 q.1.2))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p.1.2 q.1.2 u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right p.1.2 q.1.2 v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl h)⟩

end pulled

section exchange

variable {G X₀ X₁ X₂ X₀₁ X₀₂ X X' H₀ H₁ H₂ H₀₁ H₀₂ H P₀ P₁ P₂ P₀₁ P₀₂ P P' : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₀₁] [MulAction G X₀₁] [ContinuousSMul G X₀₁]
  [TopologicalSpace X₀₂] [MulAction G X₀₂] [ContinuousSMul G X₀₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₀₁] [InnerProductSpace ℂ H₀₁] [CompleteSpace H₀₁] [Nontrivial H₀₁]
  [NormedAddCommGroup H₀₂] [InnerProductSpace ℂ H₀₂] [CompleteSpace H₀₂] [Nontrivial H₀₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₀] [MulAction G P₀] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P₀₁] [MulAction G P₀₁]
  [TopologicalSpace P₀₂] [MulAction G P₀₂] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P'] [MulAction G P']
  {τ₀ : CompactOperatorBundle G X₀ H₀ P₀} {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ₀₁ : CompactOperatorBundle G X₀₁ H₀₁ P₀₁}
  {τ₀₂ : CompactOperatorBundle G X₀₂ H₀₂ P₀₂} {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle G X' H P'}
  {f₁ : EquivariantMap G (X₀ × X₁) X₀₁} {g₁ : EquivariantMap G (X₀₁ × X₂) X}
  {f₂ : EquivariantMap G (X₀ × X₂) X₀₂} {g₂ : EquivariantMap G (X₀₂ × X₁) X'}

/-- **The exchange of the last two factors of a triple product.** -/
theorem exists_exchangeMap (μ₁ : Pairing τ₀ τ₁ τ₀₁ f₁) (ν₁ : Pairing τ₀₁ τ₂ τ g₁)
    (μ₂ : Pairing τ₀ τ₂ τ₀₂ f₂) (ν₂ : Pairing τ₀₂ τ₁ τ' g₂) (hf₁ : IsHomeomorph f₁.1)
    (hg₁ : IsHomeomorph g₁.1) (hf₂ : IsHomeomorph f₂.1) (hg₂ : IsHomeomorph g₂.1) {h : X → X'}
    (hp : IsProperMap h)
    (hh : ∀ x₀ x₁ x₂, g₂.1 (f₂.1 (x₀, x₂), x₁) = h (g₁.1 (f₁.1 (x₀, x₁), x₂))) :
    ∃ F : P → P', IsBundleMap τ τ' h F ∧ ∀ (n a : ℕ) (F' : _ → _)
      (hb : IsBundleMapAlong (MonoidHom.id G) (τ.suspension (n + a + a))
        (τ'.suspension (n + a + a)) (Prod.map h id) F') (_ : ∀ p, (F' p).1.2 = F p.1.2)
      {u x y p q z w}, (μ₁.suspended n a).IsProduct u x p →
        (ν₁.suspended (n + a) a).IsProduct p y z → (μ₂.suspended n a).IsProduct u y q →
        (ν₂.suspended (n + a) a).IsProduct q x w →
          hb.pullClass (hp.prodMap isProperMap_id) continuous_id w = (-1) ^ a • z := by
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace H₁ H₂
  let e : EquivariantMap G (X₁ × X₂) (X₁ × X₂) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := IsHomeomorph.id
  obtain ⟨R, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor τ₁ τ₂ hT hd e he
  let k₁ : EquivariantMap G (X₀ × (X₁ × X₂)) X :=
    ⟨⟨fun q => g₁.1 (f₁.1 (q.1, q.2.1), q.2.2), by fun_prop⟩, fun k q =>
      (congrArg (fun t => g₁.1 (t, k • q.2.2)) (f₁.2 k (q.1, q.2.1))).trans
        (g₁.2 k (f₁.1 (q.1, q.2.1), q.2.2))⟩
  let k₂ : EquivariantMap G (X₀ × (X₁ × X₂)) X' :=
    ⟨⟨fun q => g₂.1 (f₂.1 (q.1, q.2.2), q.2.1), by fun_prop⟩, fun k q =>
      (congrArg (fun t => g₂.1 (t, k • q.2.1)) (f₂.2 k (q.1, q.2.2))).trans
        (g₂.2 k (f₂.1 (q.1, q.2.2), q.2.1))⟩
  have hk₁ : IsHomeomorph k₁.1 := (hg₁.comp (hf₁.prodMap IsHomeomorph.id)).comp
    (Homeomorph.prodAssoc X₀ X₁ X₂).symm.isHomeomorph
  obtain ⟨ν₁', h₁⟩ := exists_isAssociated μ₁ ν₁ κ (g' := k₁) he fun _ _ _ => rfl
  obtain ⟨ν₂', h₂⟩ := exists_isAssociated μ₂ ν₂ (κ.exchange (f' := EquivariantMap.flip e)
    fun _ _ => rfl) (g' := k₂) (EquivariantMap.isHomeomorph_flip he) fun _ _ _ => rfl
  obtain ⟨F, W, hF, hW, hFW⟩ := exists_isIntertwiner ν₁' ν₂' hk₁ (h := h) fun q => hh _ _ _
  refine ⟨F, hF, fun n a F' hb hF' u x y p q z w hp₁ hz hq hw => ?_⟩
  -- the suspended pairings
  let b : EquivariantMap G (Suspended G X₁ a × Suspended G X₂ a) (X₁ × X₂) :=
    ⟨⟨fun q => (q.1.1, q.2.1), by fun_prop⟩, fun _ _ => rfl⟩
  let es : EquivariantMap G (Suspended G X₁ a × Suspended G X₂ a)
    (Suspended G X₁ a × Suspended G X₂ a) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have hes : IsHomeomorph es.1 := IsHomeomorph.id
  let κs := κ.pulled (a₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X₁ a) X₁))
    (a₂ := (EquivariantMap.fst : EquivariantMap G (Suspended G X₂ a) X₂)) (a := b) (g := es)
    fun _ => rfl
  let k₁s : EquivariantMap G (Suspended G X₀ n × (Suspended G X₁ a × Suspended G X₂ a))
      (Suspended G X (n + a + a)) :=
    ⟨⟨fun q => (g₁.suspended (n + a) a).1 ((f₁.suspended n a).1 (q.1, q.2.1), q.2.2), by fun_prop⟩,
      fun k q => (congrArg (fun t => (g₁.suspended (n + a) a).1 (t, k • q.2.2))
        ((f₁.suspended n a).2 k (q.1, q.2.1))).trans ((g₁.suspended (n + a) a).2 k
          ((f₁.suspended n a).1 (q.1, q.2.1), q.2.2))⟩
  let k₂s : EquivariantMap G (Suspended G X₀ n × (Suspended G X₁ a × Suspended G X₂ a))
      (Suspended G X' (n + a + a)) :=
    ⟨⟨fun q => (g₂.suspended (n + a) a).1 ((f₂.suspended n a).1 (q.1, q.2.2), q.2.1), by fun_prop⟩,
      fun k q => (congrArg (fun t => (g₂.suspended (n + a) a).1 (t, k • q.2.1))
        ((f₂.suspended n a).2 k (q.1, q.2.2))).trans ((g₂.suspended (n + a) a).2 k
          ((f₂.suspended n a).1 (q.1, q.2.2), q.2.1))⟩
  let ν₁s := ν₁'.pulled (a₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X₀ n) X₀))
    (a₂ := b) (a := (EquivariantMap.fst : EquivariantMap G (Suspended G X (n + a + a)) X))
    (g := k₁s) fun _ => rfl
  let ν₂s := ν₂'.pulled (a₁ := (EquivariantMap.fst : EquivariantMap G (Suspended G X₀ n) X₀))
    (a₂ := b) (a := (EquivariantMap.fst : EquivariantMap G (Suspended G X' (n + a + a)) X'))
    (g := k₂s) fun _ => rfl
  have hA₁ : IsAssociated (μ₁.suspended n a) (ν₁.suspended (n + a) a) κs ν₁s :=
    ⟨fun p q r => Subtype.ext (Prod.ext rfl (h₁.frame_eq _ _ _)), h₁.left_eq, h₁.middle_eq,
      h₁.right_eq⟩
  have hA₂ : IsAssociated (μ₂.suspended n a) (ν₂.suspended (n + a) a)
      (κs.exchange (f' := EquivariantMap.flip es) fun _ _ => rfl) ν₂s :=
    ⟨fun p q r => Subtype.ext (Prod.ext rfl (h₂.frame_eq _ _ _)), h₂.left_eq, h₂.middle_eq,
      h₂.right_eq⟩
  have hk₁s : IsHomeomorph k₁s.1 := ((EquivariantMap.isHomeomorph_suspended hg₁ (n + a) a).comp
    ((EquivariantMap.isHomeomorph_suspended hf₁ n a).prodMap IsHomeomorph.id)).comp
      (Homeomorph.prodAssoc _ _ _).symm.isHomeomorph
  have hk₂s : IsHomeomorph k₂s.1 := (((EquivariantMap.isHomeomorph_suspended hg₂ (n + a) a).comp
    ((EquivariantMap.isHomeomorph_suspended hf₂ n a).prodMap IsHomeomorph.id)).comp
      (Homeomorph.prodAssoc _ _ _).symm.isHomeomorph).comp
        ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)).isHomeomorph
  -- the classes
  obtain ⟨c, hc⟩ :=
    (κs.existsUnique_isProduct hes hp₁.augmentation_right hz.augmentation_right).exists
  have hz' : ν₁s.IsProduct u c z := IsProduct.assoc hA₁ hk₁s hp₁ hc hz
  have hw' : ν₂s.IsProduct u c w :=
    IsProduct.assoc hA₂ hk₂s hq (hc.comm (fun _ _ => rfl) rfl rfl) hw
  -- the permutation of the coordinates
  let m := permuteCoordinates G X (exchangeBlocks n a)
  have hab : ∀ y, (EquivariantMap.fst : EquivariantMap G (Suspended G X (n + a + a)) X).1 (m.1 y) =
    (EquivariantMap.fst : EquivariantMap G (Suspended G X (n + a + a)) X).1 y := fun _ => rfl
  let M := τ.frameMap EquivariantMap.fst EquivariantMap.fst m hab
  have hm : IsBundleMapAlong (MonoidHom.id G) (τ.suspension (n + a + a))
      (τ.suspension (n + a + a)) m.1 M :=
    have h := τ.isBundleMap_frameMap EquivariantMap.fst EquivariantMap.fst m hab
    ⟨h.continuous_map, h.proj_map, h.map_act, h.map_smul⟩
  have hΦ : IsBundleMapAlong (MonoidHom.id G) (τ.suspension (n + a + a))
      (τ'.suspension (n + a + a)) (Prod.map h id ∘ m.1) (F' ∘ M) :=
    ⟨hb.continuous_map.comp hm.continuous_map, fun p => hb.proj_map (M p), fun p u =>
      hb.map_act (M p) u, fun g p => (congrArg F' (hm.map_smul g p)).trans (hb.map_smul g (M p))⟩
  have hg := (hp.prodMap (isProperMap_id (X := WithTrivialAction G _))).comp
    (isHomeomorph_permuteCoordinates (G := G) (X := X) (exchangeBlocks n a)).isProperMap
  have e := hw'.pullClass_of_act (μ := ν₁s) (W := W) hW.left hW.right hΦ hg (fun p q => ?_) hk₁s
  · have e' := hb.pullClass_pullClass (hp.prodMap isProperMap_id) continuous_id hm
      (isHomeomorph_permuteCoordinates _).isProperMap continuous_id hΦ hg continuous_id
      (fun _ => rfl) (fun _ => rfl) w
    rw [τ.pullClass_permuteCoordinates _ hab hm (hb.augmentation_pullClass _ _
      hw'.augmentation_product), sign_exchangeBlocks, ← hz'.unique e] at e'
    rw [← e', smul_smul]
    rcases neg_one_pow_eq_or ℤ a with h | h <;> simp [h]
  · refine Subtype.ext (Prod.ext ((hb.proj_map (M (ν₁s.frame p q))).trans (Prod.ext ?_ ?_)) ?_)
    · exact (hh _ _ _).symm
    · exact piLpCongrLeft_exchangeBlocks _ _ _
    · exact (hF' _).trans (hFW _ _)

end exchange

end CompactOperatorBundle.Pairing

end KTheory
