import Canon.DouglasReutter.PentagonComposition
import Canon.Lemmas.DouglasReutter.Pentagon.LongSideFactorisation

/-!
# The two partially dualized 10j symbols along the long side of the pentagon

The maps `Z+` and `Z-` of a labelled 4-simplex are read off from traces of pentagonator
endomorphisms.  Summed over all labels inside the long side with the weights of the state sum, `Z-`
followed by `Z+` is the identity of the short side.

## Main results

* `Published2.DouglasReutter.TenJ.component_toModule_comp`: the components of a composite of two
  linear maps between finite direct sums.
* `Published2.DouglasReutter.TenJ.shortPairing_zPos_zNeg`: the coefficients of `Z-` followed by
  `Z+` along one label of the long side.
* `Published2.DouglasReutter.TenJ.shortPairing_finsum_zPos_zNeg`: their weighted sum as the long
  sum of the proof of the Pachner moves.
* `Published2.DouglasReutter.TenJ.finsum_zPos_zNeg`: that sum is the identity.
-/

namespace Published2.DouglasReutter.TenJ

open CategoryTheory Bicategory SemistrictMonoidal
open _root_.DouglasReutter _root_.DouglasReutter.SimplexLabel
open scoped DirectSum TensorProduct

universe w' w v u

section LinearAlgebra

/-- The components of a linear map of finite direct sums that is given by its components. -/
theorem component_toModule_lof {k : Type*} [Field k] {ι κ : Type*} [Finite κ] [DecidableEq ι]
    [DecidableEq κ] {A : ι → Type*} {C : κ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module k (A i)] [∀ j, AddCommGroup (C j)] [∀ j, Module k (C j)] (c : ι → κ → k)
    (f : ∀ i j, A i →ₗ[k] C j) (i : ι) (j : κ) (x : A i) :
    DirectSum.component k κ C j (DirectSum.toModule k ι (⨁ j, C j)
      (fun i => ∑ᶠ j, c i j • DirectSum.lof k κ C j ∘ₗ f i j) (DirectSum.lof k ι A i x)) =
      c i j • f i j x := by
  have := Fintype.ofFinite κ
  rw [DirectSum.toModule_lof, finsum_eq_sum_of_fintype]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  rw [Finset.sum_eq_single j]
  · rw [DirectSum.component.lof_self]
  · intro j' _ hj
    rw [DirectSum.component.of]
    simp [hj]
  · simp

/-- Vectors of a triple tensor product in coordinates: when the elements of three spaces are sums of
their coordinates, so are those of the product. -/
theorem sum_dualDistrib_smul_tmul {k : Type*} [Field k] {V₁ V₂ V₃ W₁ W₂ W₃ : Type*}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂] [AddCommGroup W₃] [Module k W₃]
    (D₁ : V₁ →ₗ[k] Module.Dual k W₁) (D₂ : V₂ →ₗ[k] Module.Dual k W₂)
    (D₃ : V₃ →ₗ[k] Module.Dual k W₃) {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {e₁ : ι₁ → V₁} {e₂ : ι₂ → V₂} {e₃ : ι₃ → V₃} {d₁ : ι₁ → W₁} {d₂ : ι₂ → W₂} {d₃ : ι₃ → W₃}
    (h₁ : ∀ a, ∑ i, D₁ a (d₁ i) • e₁ i = a) (h₂ : ∀ a, ∑ i, D₂ a (d₂ i) • e₂ i = a)
    (h₃ : ∀ a, ∑ i, D₃ a (d₃ i) • e₃ i = a) (t : V₁ ⊗[k] (V₂ ⊗[k] V₃)) :
    ∑ i, ∑ j, ∑ m, (TensorProduct.dualDistrib k _ _ (TensorProduct.map D₁
        (TensorProduct.dualDistrib k _ _ ∘ₗ TensorProduct.map D₂ D₃) t))
          (d₁ i ⊗ₜ[k] (d₂ j ⊗ₜ[k] d₃ m)) • (e₁ i ⊗ₜ[k] (e₂ j ⊗ₜ[k] e₃ m)) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
  | tmul a u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]
    | tmul b c =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.dualDistrib_apply]
      simp only [← TensorProduct.smul_tmul_smul, ← TensorProduct.tmul_sum,
        ← TensorProduct.sum_tmul, h₁, h₂, h₃]

/-- The components of a composite of two linear maps of finite direct sums that are given by their
components. -/
theorem component_toModule_comp {k : Type*} [Field k] {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq ι] [DecidableEq κ] {A : ι → Type*} {C : κ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module k (A i)] [∀ j, AddCommGroup (C j)] [∀ j, Module k (C j)] (c : ι → κ → k)
    (f : ∀ i j, A i →ₗ[k] C j) (d : κ → ι → k) (g : ∀ j i, C j →ₗ[k] A i) (j j' : κ) (x : C j) :
    DirectSum.component k κ C j' (DirectSum.toModule k ι (⨁ j, C j)
      (fun i => ∑ᶠ j, c i j • DirectSum.lof k κ C j ∘ₗ f i j) (DirectSum.toModule k κ (⨁ i, A i)
        (fun j => ∑ᶠ i, d j i • DirectSum.lof k ι A i ∘ₗ g j i) (DirectSum.lof k κ C j x))) =
      ∑ᶠ i, (c i j' * d j i) • f i j' (g j i x) := by
  have := Fintype.ofFinite ι
  rw [DirectSum.toModule_lof k j, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [component_toModule_lof, smul_smul, mul_comm]

end LinearAlgebra

section Halves

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : SemistrictMonoidal B)
  {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The positive long side followed by the negative short side is the pentagonator endomorphism
of a positive 4-simplex. -/
theorem composeLongPos_comp_composeShortNeg
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀ ≫
        composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃ =
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).hom a₄ a₂ a₀ b₃ b₁ := by
  simp only [composeLongPos, composeShortNeg, pentagonPos, Category.assoc]

/-- The positive short side followed by the negative long side is the pentagonator endomorphism
of a negative 4-simplex. -/
theorem composeShortPos_comp_composeLongNeg
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄) :
    composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃ ≫
        composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ b₀ =
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄
        (M.interchange t₀₁₂ t₂₃₄).inv a₁ a₃ b₀ b₂ b₄ := by
  simp only [composeShortPos, composeLongNeg, pentagonNeg, Category.assoc]

end Halves

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} (σ : SimplexLabel M 4)
  (ω : Skeleton M) {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k) [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P) (hσ : σ.IsIn ω)

open scoped Classical in
/-- The factorwise pairing of a summand of the short side. -/
noncomputable def shortPairing (s : Bool) (g : σ.ShortLabel ω) :
    σ.ShortSpace ω k (!s) g →ₗ[k] Module.Dual k (σ.ShortSpace ω k s g) :=
  TensorProduct.dualDistrib k _ _ ∘ₗ
    TensorProduct.map (signDual h S _ _ s).toLinearMap (signDual h S _ _ s).toLinearMap

open scoped Classical in
/-- The factorwise pairing of a summand of the long side. -/
noncomputable def longPairing (s : Bool) (l : σ.LongLabel ω) :
    σ.LongSpace ω k (!s) l →ₗ[k] Module.Dual k (σ.LongSpace ω k s l) :=
  TensorProduct.dualDistrib k _ _ ∘ₗ
    TensorProduct.map (signDual h S _ _ s).toLinearMap (TensorProduct.dualDistrib k _ _ ∘ₗ
      TensorProduct.map (signDual h S _ _ s).toLinearMap (signDual h S _ _ s).toLinearMap)

open scoped Classical in
/-- Pairing `SC∨ x` with `a ⊗ b` is pairing `x` with `SC (a ⊗ b)`. -/
theorem shortSideDual_pairing (s : Bool) (g : σ.ShortLabel ω) (x : σ.PentagonSpace (!s))
    (t : σ.ShortSpace ω k s g) :
    shortPairing σ ω h S s g (DirectSum.component k _ _ g (σ.shortSideDual ω h S hσ s x)) t =
      signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x
        (σ.shortSide ω h hσ s (DirectSum.lof k _ _ g t)) := by
  have : Finite (σ.ShortLabel ω) := (ω.finite_hom h _ _ _).to_subtype
  have := Fintype.ofFinite (σ.ShortLabel ω)
  have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
  let e := (TensorProduct.congr
    (signDual h S (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1) s)
    (signDual h S (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)) s)
      ).trans (TensorProduct.dualDistribEquiv k _ _)
  let r := (σ.shortSide ω h hσ s ∘ₗ DirectSum.lof k _ _ g).dualMap
    (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x)
  have hc : DirectSum.component k _ _ g (σ.shortSideDual ω h S hσ s x) = e.symm r := by
    unfold shortSideDual
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrFun (LinearEquiv.apply_symm_apply
      (DirectSum.linearEquivFunOnFintype k (σ.ShortLabel ω) (σ.ShortSpace ω k (!s))) _) g
  rw [hc]
  exact LinearMap.congr_fun (e.apply_symm_apply r) t

set_option maxHeartbeats 800000 in
-- the unifier compares nested dual and tensor spaces of the three factors
open scoped Classical in
/-- Pairing `LC∨ x` with `a ⊗ b ⊗ c` is pairing `x` with `LC (a ⊗ b ⊗ c)`. -/
theorem longSideDual_pairing (s : Bool) (l : σ.LongLabel ω) (x : σ.PentagonSpace (!s))
    (t : σ.LongSpace ω k s l) :
    longPairing σ ω h S s l (DirectSum.component k _ _ l (σ.longSideDual ω h S hσ s x)) t =
      signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x
        (σ.longSide ω h hσ s (DirectSum.lof k _ _ l t)) := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  have := Fintype.ofFinite (σ.LongLabel ω)
  have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h s L R
  let e := (TensorProduct.congr
    (signDual h S (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3)) (assocRight M l.2.2.1.1 l.2.1.1) s)
    ((TensorProduct.congr
      (signDual h S (assocLeft M l.2.1.1 (σ.tri 0 3 4)) (assocRight M l.2.2.2.1 (σ.tri 0 1 4)) s)
      (signDual h S (assocLeft M l.2.2.1.1 l.2.2.2.1)
        (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)) s)).trans
          (TensorProduct.dualDistribEquiv k _ _))).trans (TensorProduct.dualDistribEquiv k _ _)
  let r := (σ.longSide ω h hσ s ∘ₗ DirectSum.lof k _ _ l).dualMap
    (signDual h S (σ.pentagonLabels 0) (σ.pentagonLabels 3) s x)
  have hc : DirectSum.component k _ _ l (σ.longSideDual ω h S hσ s x) = e.symm r := by
    unfold longSideDual
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrFun (LinearEquiv.apply_symm_apply
      (DirectSum.linearEquivFunOnFintype k (σ.LongLabel ω) (σ.LongSpace ω k (!s))) _) l
  rw [hc]
  exact LinearMap.congr_fun (e.apply_symm_apply r) t

omit [IsAlgClosed k] in
open scoped Classical in
/-- The short side map of the sign `true` on a pure tensor. -/
theorem shortSide_true_lof (g : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    :
    σ.shortSide ω h hσ true (DirectSum.lof k _ _ g (a₁ ⊗ₜ[k] a₃)) =
      composeShortPos M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) a₁ a₃ := by
  unfold shortSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The short side map of the sign `false` on a pure tensor. -/
theorem shortSide_false_lof (g : σ.ShortLabel ω)
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    :
    σ.shortSide ω h hσ false (DirectSum.lof k _ _ g (b₁ ⊗ₜ[k] b₃)) =
      composeShortNeg M (σ.tri 0 1 2) (σ.tri 2 3 4) (σ.tri 0 2 3) (σ.tri 1 2 4)
        (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) b₁ b₃ := by
  unfold shortSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The long side map of the sign `true` on a pure tensor. -/
theorem longSide_true_lof (l : σ.LongLabel ω)
    (a₄ : SignHom true (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (a₂ : SignHom true (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (a₀ : SignHom true (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    :
    σ.longSide ω h hσ true (DirectSum.lof k _ _ l (a₄ ⊗ₜ[k] (a₂ ⊗ₜ[k] a₀))) =
      composeLongPos M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
        (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4) a₄ a₂ a₀ := by
  unfold longSide
  erw [DirectSum.toModule_lof]
  rfl

omit [IsAlgClosed k] in
open scoped Classical in
/-- The long side map of the sign `false` on a pure tensor. -/
theorem longSide_false_lof (l : σ.LongLabel ω)
    (b₄ : SignHom false (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (b₂ : SignHom false (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (b₀ : SignHom false (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    :
    σ.longSide ω h hσ false (DirectSum.lof k _ _ l (b₄ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₀))) =
      composeLongNeg M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
        (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) (σ.tri 0 3 4) b₄ b₂ b₀ := by
  unfold longSide
  erw [DirectSum.toModule_lof]
  rfl

/-- `Z+` extracts the matrix coefficients of the pentagonator endomorphism: paired with
`b₁ ⊗ b₃` it is the trace of the endomorphism of the five 2-morphisms, as in the 10j symbol. -/
theorem zPos_pairing (l : σ.LongLabel ω) (g : σ.ShortLabel ω)
    (a₄ : SignHom true (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (a₂ : SignHom true (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (a₀ : SignHom true (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    shortPairing σ ω h S false g (σ.zPos ω h S hσ l g (a₄ ⊗ₜ[k] (a₂ ⊗ₜ[k] a₀))) (b₁ ⊗ₜ[k] b₃) =
      h.endUnitEquiv (S.backTrace (pentagonPos M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1
        (σ.tri 0 2 3) (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g.1 (σ.tri 0 3 4)
        (M.interchange (σ.tri 0 1 2) (σ.tri 2 3 4)).hom a₄ a₂ a₀ b₃ b₁)) := by
  classical
  refine (shortSideDual_pairing σ ω h S hσ false g _ _).trans ?_
  simp only [LinearMap.comp_apply]
  rw [longSide_true_lof, shortSide_false_lof]
  refine congrArg h.endUnitEquiv ((S.backTrace_comp_comm _ _).trans (congrArg S.backTrace ?_))
  exact composeLongPos_comp_composeShortNeg M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `Z-` extracts the matrix coefficients of the negative pentagonator endomorphism. -/
theorem zNeg_pairing (g : σ.ShortLabel ω) (l : σ.LongLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₄ : SignHom false (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
      (assocRight M l.2.2.1.1 l.2.1.1))
    (b₂ : SignHom false (assocLeft M l.2.1.1 (σ.tri 0 3 4))
      (assocRight M l.2.2.2.1 (σ.tri 0 1 4)))
    (b₀ : SignHom false (assocLeft M l.2.2.1.1 l.2.2.2.1)
      (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4))) :
    longPairing σ ω h S false l (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃))
        (b₄ ⊗ₜ[k] (b₂ ⊗ₜ[k] b₀)) =
      h.endUnitEquiv (S.backTrace (pentagonNeg M (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1
        (σ.tri 0 2 3) (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g.1 (σ.tri 0 3 4)
        (M.interchange (σ.tri 0 1 2) (σ.tri 2 3 4)).inv a₁ a₃ b₀ b₂ b₄)) := by
  classical
  refine (longSideDual_pairing σ ω h S hσ false l _ _).trans ?_
  simp only [LinearMap.comp_apply]
  rw [shortSide_true_lof, longSide_false_lof]
  refine congrArg h.endUnitEquiv ((S.backTrace_comp_comm _ _).trans (congrArg S.backTrace ?_))
  exact composeShortPos_comp_composeLongNeg M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable {σ ω}

/-- A 2-morphism is the sum of its coordinates along the dual family. -/
theorem sum_signDual_smul_homBasis {A X : B} (L R : A ⟶ X) (a : SignHom true L R) :
    ∑ i, signDual h S L R false a (Moves.homDual h S L R i) • Moves.homBasis h L R i = a := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((Moves.homBasis h L R).sum_repr a)
  exact congrArg (· • Moves.homBasis h L R i)
    ((h.tracePairing_comm S L R a _).trans (Moves.tracePairing_homDual h S L R i a))

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- The same for the products of 2-morphisms on the three tetrahedra of the long side. -/
theorem sum_longPairing_smul (l : σ.LongLabel ω) (t : σ.LongSpace ω k true l) :
    ∑ i, ∑ j, ∑ m, longPairing σ ω h S false l t
        (Moves.homDual h S _ _ i ⊗ₜ[k] (Moves.homDual h S _ _ j ⊗ₜ[k] Moves.homDual h S _ _ m)) •
      (Moves.homBasis h (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
          (assocRight M l.2.2.1.1 l.2.1.1) i ⊗ₜ[k]
        (Moves.homBasis h (assocLeft M l.2.1.1 (σ.tri 0 3 4))
            (assocRight M l.2.2.2.1 (σ.tri 0 1 4)) j ⊗ₜ[k]
          Moves.homBasis h (assocLeft M l.2.2.1.1 l.2.2.2.1)
            (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)) m) : σ.LongSpace ω k true l) = t :=
  sum_dualDistrib_smul_tmul _ _ _ (sum_signDual_smul_homBasis h S _ _)
    (sum_signDual_smul_homBasis h S _ _) (sum_signDual_smul_homBasis h S _ _) t


set_option maxHeartbeats 1600000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- The coefficients of `Z-` followed by `Z+` along one label of the long side. -/
theorem shortPairing_zPos_zNeg (l : σ.LongLabel ω) (g g' : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g'.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g'.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    shortPairing σ ω h S false g' (σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃)))
        (b₁ ⊗ₜ[k] b₃) =
      Moves.contraction h S (assocLeft M (σ.tri 0 1 2) (σ.tri 0 2 3))
        (assocRight M l.2.2.1.1 l.2.1.1) fun e4 d4 =>
      Moves.contraction h S (assocLeft M l.2.1.1 (σ.tri 0 3 4))
        (assocRight M l.2.2.2.1 (σ.tri 0 1 4)) fun e2 d2 =>
      Moves.contraction h S (assocLeft M l.2.2.1.1 l.2.2.2.1)
        (assocRight M (σ.tri 2 3 4) (σ.tri 1 2 4)) fun e0 d0 =>
        Moves.posValue h S (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
            (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g'.1 (σ.tri 0 3 4) e4 e2 e0 b₃ b₁ *
          Moves.negValue h S (σ.tri 0 1 2) l.2.2.1.1 (σ.tri 2 3 4) l.2.1.1 (σ.tri 0 2 3)
            (σ.tri 1 2 4) l.2.2.2.1 (σ.tri 0 1 4) g.1 (σ.tri 0 3 4) a₁ a₃ d0 d2 d4 := by
  let Φ : σ.LongSpace ω k true l →ₗ[k] k :=
    (LinearMap.applyₗ (b₁ ⊗ₜ[k] b₃)) ∘ₗ shortPairing σ ω h S false g' ∘ₗ σ.zPos ω h S hσ l g'
  have key := congrArg Φ (sum_longPairing_smul h S l (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃)))
  refine key.symm.trans ?_
  simp only [map_sum, map_smul, smul_eq_mul, Moves.contraction]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm]
  exact congrArg₂ (· * ·) (zPos_pairing σ ω h S hσ l g' _ _ _ _ _)
    (zNeg_pairing σ ω h S hσ g l _ _ _ _ _)

section Families

omit [IsAlgClosed k] in
variable (ω) in
/-- The chosen simple objects of a skeleton as a complete family. -/
noncomputable def objFamily : Moves.ObjectFamily B :=
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  { card := Nat.card ω.obj
    obj := fun i => ((Finite.equivFin ω.obj).symm i).1
    isSimple := fun i => ω.isSimple_of_mem ((Finite.equivFin ω.obj).symm i).2
    eq_of_equivalence := fun i j hij => (Finite.equivFin ω.obj).symm.injective <| Subtype.ext <|
      (ω.existsUnique_obj _ (ω.isSimple_of_mem ((Finite.equivFin ω.obj).symm i).2)).unique
        ⟨((Finite.equivFin ω.obj).symm i).2, ⟨Bicategory.Equivalence.id _⟩⟩
        ⟨((Finite.equivFin ω.obj).symm j).2, hij⟩
    exists_equivalence := fun A hA => by
      obtain ⟨X, ⟨hX, hAX⟩, -⟩ := ω.existsUnique_obj A hA
      exact ⟨Finite.equivFin ω.obj ⟨X, hX⟩, by rwa [Equiv.symm_apply_apply]⟩ }

omit [IsAlgClosed k] in
/-- The chosen simple 1-morphisms of a skeleton between chosen objects as a complete family. -/
noncomputable def homFamily {A X Y : B} (hA : A ∈ ω.obj) (hX : X ∈ ω.obj) (hY : Y ∈ ω.obj) :
    Moves.HomFamily (M.tensorObj A X) Y :=
  have : Finite (ω.hom A X Y) := (ω.finite_hom h A X Y).to_subtype
  { card := Nat.card (ω.hom A X Y)
    hom := fun i => ((Finite.equivFin (ω.hom A X Y)).symm i).1
    simple := fun i => ω.simple_of_mem ((Finite.equivFin (ω.hom A X Y)).symm i).2
    eq_of_iso := fun i j hij => (Finite.equivFin (ω.hom A X Y)).symm.injective <| Subtype.ext <|
      (ω.existsUnique_hom _ hA hX hY
        (ω.simple_of_mem ((Finite.equivFin (ω.hom A X Y)).symm i).2)).unique
        ⟨((Finite.equivFin (ω.hom A X Y)).symm i).2, ⟨Iso.refl _⟩⟩
        ⟨((Finite.equivFin (ω.hom A X Y)).symm j).2, hij⟩
    exists_iso := fun f hf => by
      obtain ⟨g, ⟨hg, hfg⟩, -⟩ := ω.existsUnique_hom f hA hX hY hf
      exact ⟨Finite.equivFin (ω.hom A X Y) ⟨g, hg⟩, by rwa [Equiv.symm_apply_apply]⟩ }

omit [IsAlgClosed k] in
/-- The chosen objects of the family belong to the skeleton. -/
theorem objFamily_mem (i : Fin (objFamily ω h).card) : (objFamily ω h).obj i ∈ ω.obj :=
  ((@Finite.equivFin ω.obj (ω.finite_obj h).to_subtype).symm i).2

/-- The labels of the triangle `013`. -/
noncomputable abbrev family₀₁₃ (i : Fin (objFamily ω h).card) :
    Moves.HomFamily (M.tensorObj (σ.edge 0 1) ((objFamily ω h).obj i)) (σ.edge 0 3) :=
  homFamily h (hσ.1 0 1 _) (objFamily_mem h i) (hσ.1 0 3 _)

/-- The labels of the triangle `123`. -/
noncomputable abbrev family₁₂₃ (i : Fin (objFamily ω h).card) :
    Moves.HomFamily (M.tensorObj (σ.edge 1 2) (σ.edge 2 3)) ((objFamily ω h).obj i) :=
  homFamily h (hσ.1 1 2 _) (hσ.1 2 3 _) (objFamily_mem h i)

/-- The labels of the triangle `134`. -/
noncomputable abbrev family₁₃₄ (i : Fin (objFamily ω h).card) :
    Moves.HomFamily (M.tensorObj ((objFamily ω h).obj i) (σ.edge 3 4)) (σ.edge 1 4) :=
  homFamily h (objFamily_mem h i) (hσ.1 3 4 _) (hσ.1 1 4 _)

end Families

omit [IsAlgClosed k] in
/-- A sum over the labels of the long side as an iterated sum over complete families. -/
theorem finsum_longLabel (F : σ.LongLabel ω → k) :
    ∑ᶠ l, F l = ∑ i, ∑ j₁, ∑ j₂, ∑ j₃,
      F ⟨⟨(objFamily ω h).obj i, ((@Finite.equivFin ω.obj (ω.finite_obj h).to_subtype).symm i).2⟩,
        ⟨_, ((@Finite.equivFin _ (ω.finite_hom h (σ.edge 0 1) ((objFamily ω h).obj i)
          (σ.edge 0 3)).to_subtype).symm j₁).2⟩,
        ⟨_, ((@Finite.equivFin _ (ω.finite_hom h (σ.edge 1 2) (σ.edge 2 3)
          ((objFamily ω h).obj i)).to_subtype).symm j₂).2⟩,
        ⟨_, ((@Finite.equivFin _ (ω.finite_hom h ((objFamily ω h).obj i) (σ.edge 3 4)
          (σ.edge 1 4)).to_subtype).symm j₃).2⟩⟩ := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  let e : (Σ i : Fin (Nat.card ω.obj),
      Fin (Nat.card (ω.hom (σ.edge 0 1) ((objFamily ω h).obj i) (σ.edge 0 3))) ×
      Fin (Nat.card (ω.hom (σ.edge 1 2) (σ.edge 2 3) ((objFamily ω h).obj i))) ×
      Fin (Nat.card (ω.hom ((objFamily ω h).obj i) (σ.edge 3 4) (σ.edge 1 4)))) ≃ σ.LongLabel ω :=
    Equiv.sigmaCongr (Finite.equivFin ω.obj).symm fun i =>
      (Finite.equivFin _).symm.prodCongr ((Finite.equivFin _).symm.prodCongr
        (Finite.equivFin _).symm)
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1600000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- The coefficients of the weighted sum over the labels of the long side of `Z-` followed by `Z+`
are a dimension times the long sum of the proof of the Pachner moves. -/
theorem shortPairing_finsum_zPos_zNeg (g g' : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g'.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g'.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    shortPairing σ ω h S false g' (∑ᶠ l : σ.LongLabel ω, (h.dim S g'.1 *
        (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
          h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩)) •
        σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃))) (b₁ ⊗ₜ[k] b₃) =
      h.dim S g'.1 * Moves.longSum h S (σ.tri 0 1 2) (σ.tri 0 2 3) (σ.tri 0 3 4) (σ.tri 0 1 4)
        (σ.tri 1 2 4) (σ.tri 2 3 4) g'.1 g.1 (objFamily ω h)
        (family₀₁₃ h hσ) (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁ a₃ a₁ := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  let Φ : σ.ShortSpace ω k true g' →ₗ[k] k :=
    (LinearMap.applyₗ (b₁ ⊗ₜ[k] b₃)) ∘ₗ shortPairing σ ω h S false g'
  have hΦ (l : σ.LongLabel ω) : Φ (σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃))) = _ :=
    shortPairing_zPos_zNeg h S hσ l g g' a₁ a₃ b₁ b₃
  refine (map_finsum Φ (Set.toFinite _)).trans ?_
  simp only [map_smul, hΦ, smul_eq_mul]
  rw [finsum_longLabel h]
  simp only [Moves.longSum, Finset.mul_sum (s := Finset.univ (α := Fin _))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ?_
  have hring (r a b c d x : k) : r * (a * b * c / d) * x = r * (d⁻¹ * (a * (b * (c * x)))) := by
    rw [div_eq_mul_inv]
    ring
  exact hring _ _ _ _ _ _

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the two factors
open scoped Classical in
/-- The pairing of two pure tensors of the short side. -/
theorem shortPairing_tmul (g : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    shortPairing σ ω h S false g (a₁ ⊗ₜ[k] a₃) (b₁ ⊗ₜ[k] b₃) =
      h.tracePairing S (assocRight M (σ.tri 2 3 4) g.1) (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
          b₁ a₁ *
        h.tracePairing S (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)) (assocLeft M (σ.tri 0 1 2) g.1)
          b₃ a₃ :=
  Eq.trans (b := signDual h S _ _ false a₁ b₁ * signDual h S _ _ false a₃ b₃)
    (TensorProduct.dualDistrib_apply _ _ _ _)
    (congrArg₂ (· * ·)
      (h.tracePairing_comm S (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
        (assocRight M (σ.tri 2 3 4) g.1) a₁ b₁)
      (h.tracePairing_comm S (assocLeft M (σ.tri 0 1 2) g.1)
        (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)) a₃ b₃))

set_option maxHeartbeats 1600000 in
-- the unifier compares nested tensor spaces of the two factors
open scoped Classical in
/-- A vector of a summand of the short side is determined by its pairings with pure tensors. -/
theorem ext_shortPairing (g : σ.ShortLabel ω) {x y : σ.ShortSpace ω k true g}
    (hxy : ∀ (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
        (assocRight M (σ.tri 2 3 4) g.1))
      (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g.1)
        (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))),
      shortPairing σ ω h S false g x (b₁ ⊗ₜ[k] b₃) =
        shortPairing σ ω h S false g y (b₁ ⊗ₜ[k] b₃)) : x = y := by
  have := fun (A X : B) (L R : A ⟶ X) => finite_signHom h false L R
  let e := (TensorProduct.congr
    (signDual h S (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1) false)
    (signDual h S (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)) false)
      ).trans (TensorProduct.dualDistribEquiv k _ _)
  exact e.injective (TensorProduct.ext' hxy)

open scoped Classical in
/-- The weighted sum over the labels of the long side of `Z-` followed by `Z+` on a pure tensor. -/
theorem finsum_zPos_zNeg_tmul [CharZero k] (g g' : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    ∑ᶠ l : σ.LongLabel ω, (h.dim S g'.1 *
        (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
          h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩)) •
        σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l (a₁ ⊗ₜ[k] a₃)) =
      DirectSum.component k _ _ g' (DirectSum.lof k _ (σ.ShortSpace ω k true) g (a₁ ⊗ₜ[k] a₃)) := by
  refine ext_shortPairing h S g' fun b₁ b₃ => ?_
  have hc := Moves.isCancelling h S (σ.obj 0 1 _).2 (σ.obj 1 2 _).2 (σ.obj 2 3 _).2 (σ.obj 3 4 _).2
    (σ.obj 0 2 _).2 (σ.obj 2 4 _).2 (σ.obj 0 3 _).2 (σ.obj 1 4 _).2 (σ.obj 0 4 _).2
    (σ.tri 0 1 2) (σ.hom 0 1 2 _ _).2 (σ.tri 0 2 3) (σ.hom 0 2 3 _ _).2 (σ.tri 0 3 4)
    (σ.hom 0 3 4 _ _).2 (σ.tri 0 1 4) (σ.hom 0 1 4 _ _).2 (σ.tri 1 2 4) (σ.hom 1 2 4 _ _).2
    (σ.tri 2 3 4) (σ.hom 2 3 4 _ _).2 g'.1 (ω.simple_of_mem g'.2) (objFamily ω h)
    (family₀₁₃ h hσ) (family₁₂₃ h hσ) (family₁₃₄ h hσ) b₃ b₁
  refine (shortPairing_finsum_zPos_zNeg h S hσ g g' a₁ a₃ b₁ b₃).trans ?_
  by_cases hg : g = g'
  · subst hg
    have hd : h.dim S g.1 ≠ 0 :=
      have := ω.simple_of_mem g.2
      h.dim_ne_zero S g.1
    refine (congrArg (h.dim S g.1 * ·) (hc.1 a₃ a₁)).trans ?_
    rw [mul_inv_cancel_left₀ hd, mul_comm]
    exact (shortPairing_tmul h S g a₁ a₃ b₁ b₃).symm.trans (congrArg
      (fun x => shortPairing σ ω h S false g x (b₁ ⊗ₜ[k] b₃))
      (DirectSum.component.lof_self (M := σ.ShortSpace ω k true) k g (a₁ ⊗ₜ[k] a₃)).symm)
  · refine (congrArg (h.dim S g'.1 * ·)
      (hc.2 g.1 (ω.simple_of_mem g.2) ⟨fun e => hg ?_⟩ a₃ a₁)).trans ?_
    · exact Subtype.ext ((ω.existsUnique_hom g.1 (hσ.1 0 2 _) (hσ.1 2 4 _) (hσ.1 0 4 _)
        (ω.simple_of_mem g.2)).unique ⟨g.2, ⟨Iso.refl _⟩⟩ ⟨g'.2, ⟨e.symm⟩⟩)
    · have h0 : DirectSum.component k _ _ g'
          (DirectSum.lof k _ (σ.ShortSpace ω k true) g (a₁ ⊗ₜ[k] a₃)) = 0 :=
        (DirectSum.component.of (M := σ.ShortSpace ω k true) k g' g _).trans (dif_neg hg)
      rw [mul_zero]
      exact ((congrArg (fun x => shortPairing σ ω h S false g' x (b₁ ⊗ₜ[k] b₃)) h0).trans
        (LinearMap.congr_fun (map_zero (shortPairing σ ω h S false g')) _)).symm

open scoped Classical in
/-- **Cancellation along the long side** (Corollary 4.3.10 of the source): the weighted sum over the
labels of the long side of `Z-` followed by `Z+` is the identity of the short side. -/
theorem finsum_zPos_zNeg [CharZero k] (g g' : σ.ShortLabel ω) (x : σ.ShortSpace ω k true g) :
    ∑ᶠ l : σ.LongLabel ω, (h.dim S g'.1 *
        (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
          h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩)) •
        σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l x) =
      DirectSum.component k _ _ g' (DirectSum.lof k _ (σ.ShortSpace ω k true) g x) := by
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  have := Fintype.ofFinite (σ.LongLabel ω)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ a₃ => exact finsum_zPos_zNeg_tmul h S hσ g g' a₁ a₃
  | add x y hx hy =>
    rw [finsum_eq_sum_of_fintype] at hx hy ⊢
    simp only [map_add, smul_add, Finset.sum_add_distrib, hx, hy]

end General

end Published2.DouglasReutter.TenJ
