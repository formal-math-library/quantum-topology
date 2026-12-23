import Canon.Lemmas.Analysis.ProjectiveTensor.Bilinear
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.FockQuotient

/-!
# The Fock module as a quotient of the Clifford algebra of the boundary

The Clifford algebra of the boundary of a bordism over the point is the graded tensor product of the
Clifford algebra of the outgoing collar and the opposite of that of the incoming one.  The boundary
values of harmonic spinors generate a left ideal in it.  The completion of the quotient is the Fock
module of the bordism if there are no closed components.

## Main results

* `FurtherTheory.Bordism.isFockModule_iff_isDenseInducing`: the Fock module is the completion of the
  quotient.
* `FurtherTheory.ModuleSheaf.exists_gradedTensorMul`: the product of the graded tensor product.
* `FurtherTheory.Bordism.boundarySpinor_mul_add_mul`: the spinors on the boundary satisfy the
  relations of the Clifford algebra for the boundary term of Green's formula.
-/

open TopologicalSpace Set Topology Module

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf ProjectiveTensorProduct

variable {S : CSManifold.{0}} {A₀ A₁ V : ModuleSheaf S}

namespace ModuleSheaf

/-- The tensor product of the sections of two families, with the projective topology. -/
abbrev Tensor (A₁ A₀ : ModuleSheaf S) : Type :=
  ProjectiveTensorProduct ℂ (A₁.sections ⊤) (A₀.sections ⊤)

theorem Tensor.ext {W : Type*} [AddCommGroup W] [Module ℂ W] {f g : Tensor A₁ A₀ →ₗ[ℂ] W}
    (h : ∀ a b, f (tmul a b) = g (tmul a b)) : f = g :=
  TensorProduct.ext' h

theorem Tensor.neg_tmul (a : A₁.sections ⊤) (b : A₀.sections ⊤) :
    (tmul (-a) b : Tensor A₁ A₀) = -tmul a b :=
  TensorProduct.neg_tmul a b

theorem Tensor.tmul_neg (a : A₁.sections ⊤) (b : A₀.sections ⊤) :
    (tmul a (-b) : Tensor A₁ A₀) = -tmul a b :=
  TensorProduct.tmul_neg a b

/-- The grading of the tensor product. -/
def tensorParity : Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀ :=
  TensorProduct.map (A₁.parity ⊤) (A₀.parity ⊤)

theorem tensorParity_tmul (a : A₁.sections ⊤) (b : A₀.sections ⊤) :
    tensorParity (tmul a b) = tmul (A₁.parity ⊤ a) (A₀.parity ⊤ b) :=
  rfl

theorem tensorParity_tensorParity (x : Tensor A₁ A₀) : tensorParity (tensorParity x) = x :=
  LinearMap.congr_fun (f := tensorParity ∘ₗ tensorParity) (g := .id) (Tensor.ext fun a b =>
    congrArg₂ tmul (A₁.parity_parity ⊤ a) (A₀.parity_parity ⊤ b)) x

theorem continuous_tensorParity : Continuous (tensorParity : Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀) :=
  (ProjectiveTensorProduct.map (𝕜 := ℂ) ⟨A₁.parity ⊤, A₁.continuous_parity ⊤⟩
    ⟨A₀.parity ⊤, A₀.continuous_parity ⊤⟩).continuous

variable (m₁ : Bilinear A₁ A₁ A₁) (m₀ : Bilinear A₀ A₀ A₀)

/-- Two algebras act on their tensor product, `A₁` from the left and `A₀` from the right. -/
def tensorAct : Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀ :=
  map₂ (m₁.app ⊤) (m₀.app ⊤).flip

theorem tensorAct_tmul (a a' : A₁.sections ⊤) (b b' : A₀.sections ⊤) :
    tensorAct m₁ m₀ (tmul a b) (tmul a' b') = tmul (m₁.app ⊤ a a') (m₀.app ⊤ b' b) :=
  rfl

theorem tensorParity_tensorAct (s x : Tensor A₁ A₀) :
    tensorParity (tensorAct m₁ m₀ s x) = tensorAct m₁ m₀ (tensorParity s) (tensorParity x) := by
  refine LinearMap.congr_fun (f := tensorParity ∘ₗ (tensorAct m₁ m₀).flip x)
    (g := (tensorAct m₁ m₀).flip (tensorParity x) ∘ₗ tensorParity) (Tensor.ext fun a b => ?_) s
  refine LinearMap.congr_fun (f := tensorParity ∘ₗ tensorAct m₁ m₀ (tmul a b))
    (g := tensorAct m₁ m₀ (tensorParity (tmul a b)) ∘ₗ tensorParity) (Tensor.ext fun a' b' => ?_) x
  exact congrArg₂ tmul (m₁.app_parity ⊤ a a') (m₀.app_parity ⊤ b' b)

theorem continuous_tensorAct :
    Continuous fun p : Tensor A₁ A₀ × Tensor A₁ A₀ => tensorAct m₁ m₀ p.1 p.2 := by
  have := LocallyConvexSpace.polynormableSpace (A₁.sections ⊤)
  have := LocallyConvexSpace.polynormableSpace (A₀.sections ⊤)
  exact continuous_map₂ (m₁.continuous ⊤) ((m₀.continuous ⊤).comp continuous_swap)

/-- The graded tensor product of an algebra `A₁` and the opposite of an algebra `A₀` has the product
`a a' ⊗ b' b` of `a ⊗ b` and `a' ⊗ b'`, with the sign of moving `b` past `a'` and `b'`. -/
theorem exists_gradedTensorMul : ∃ μ : Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀,
    ∀ a b a' b' p q q', A₀.HasDegree b p → A₁.HasDegree a' q → A₀.HasDegree b' q' →
      μ (tmul a b) (tmul a' b') =
        (-1 : ℤ) ^ (p * (q + q')) • tmul (m₁.app ⊤ a a') (m₀.app ⊤ b' b) := by
  have h0 (x : A₁.sections ⊤) : (tmul x 0 : Tensor A₁ A₀) = 0 := TensorProduct.tmul_zero _ x
  refine ⟨map₂ (m₁.app ⊤) ((m₀.app ⊤).flip ∘ₗ A₀.evenPart ⊤) +
    (map₂ (m₁.app ⊤) ((m₀.app ⊤).flip ∘ₗ A₀.oddPart ⊤)).compl₂ tensorParity,
      fun a b a' b' p q q' hb ha' hb' => ?_⟩
  change tensorAct m₁ m₀ (tmul a (A₀.evenPart ⊤ b)) (tmul a' b') +
    tensorAct m₁ m₀ (tmul a (A₀.oddPart ⊤ b)) (tensorParity (tmul a' b')) = _
  rw [pow_mul]
  rcases neg_one_pow_eq_or ℤ p with h | h
  · have hb : A₀.parity ⊤ b = b := hb.trans (by rw [h, one_smul])
    rw [evenPart_of_even hb, oddPart_of_even hb, h0, map_zero, LinearMap.zero_apply, add_zero, h,
      one_pow, one_smul, tensorAct_tmul]
  · have hb : A₀.parity ⊤ b = -b := hb.trans (by rw [h, neg_one_smul])
    rw [evenPart_of_odd hb, oddPart_of_odd hb, h0, map_zero, LinearMap.zero_apply, zero_add, h,
      tensorParity_tmul, ha', hb', pow_add, mul_smul]
    rw [tensorAct_tmul, map_zsmul, map_zsmul, LinearMap.smul_apply]
    exact (TensorProduct.smul_tmul' _ _ _).symm.trans (congrArg _ (TensorProduct.tmul_smul _ _ _))

variable {m₁ m₀}

/-- Two algebras over the point act on the completion of a graded quotient of their tensor
product. -/
theorem exists_quotientBimodule (hS : S.IsPoint) {e₁ : A₁.sections ⊤} {e₀ : A₀.sections ⊤}
    (assoc₁ : ∀ x y z, m₁.app ⊤ (m₁.app ⊤ x y) z = m₁.app ⊤ x (m₁.app ⊤ y z))
    (one₁ : ∀ x, m₁.app ⊤ e₁ x = x ∧ m₁.app ⊤ x e₁ = x)
    (assoc₀ : ∀ x y z, m₀.app ⊤ (m₀.app ⊤ x y) z = m₀.app ⊤ x (m₀.app ⊤ y z))
    (one₀ : ∀ x, m₀.app ⊤ e₀ x = x ∧ m₀.app ⊤ x e₀ = x) {J : Submodule ℂ (Tensor A₁ A₀)}
    (hJ : ∀ s, ∀ x ∈ J, tensorAct m₁ m₀ s x ∈ J) (hp : ∀ x ∈ J, tensorParity x ∈ J) :
    ∃ (W : ModuleSheaf S) (l : Bilinear A₁ W W) (r : Bilinear W A₀ W)
      (q : Tensor A₁ A₀ ⧸ J →ₗ[ℂ] W.sections ⊤), IsDenseInducing q ∧
        IsBimodule m₀ e₀ m₁ e₁ l r ∧
        (∀ a a' b, l.app ⊤ a (q (J.mkQ (tmul a' b))) = q (J.mkQ (tmul (m₁.app ⊤ a a') b))) ∧
        (∀ a b b', r.app ⊤ (q (J.mkQ (tmul a b))) b' = q (J.mkQ (tmul a (m₀.app ⊤ b b')))) ∧
          ∀ x, W.parity ⊤ (q (J.mkQ x)) = q (J.mkQ (tensorParity x)) := by
  have := (withSeminorms ℂ (A₁.sections ⊤) (A₀.sections ⊤)).toLocallyConvexSpace
  obtain ⟨W, L, q, hq, hLc, hL, hP⟩ := exists_quotientAction hS (continuous_tensorAct m₁ m₀)
    continuous_tensorParity tensorParity_tensorParity hJ hp
  have hLs (s) : Continuous (L s) := hLc.comp (.prodMk_right s)
  have hext {f g : W.sections ⊤ →ₗ[ℂ] W.sections ⊤} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ a b, f (q (J.mkQ (tmul a b))) = g (q (J.mkQ (tmul a b)))) (x) : f x = g x :=
    (hq.dense.comp J.mkQ_surjective.denseRange hq.continuous).induction_on x (isClosed_eq hf hg)
      fun x => LinearMap.congr_fun
        (Tensor.ext (f := f ∘ₗ q ∘ₗ J.mkQ) (g := g ∘ₗ q ∘ₗ J.mkQ) h) x
  have hLP (s x) : W.parity ⊤ (L s x) = L (tensorParity s) (W.parity ⊤ x) :=
    hext (f := W.parity ⊤ ∘ₗ L s) (g := L (tensorParity s) ∘ₗ W.parity ⊤)
      ((W.continuous_parity ⊤).comp (hLs _)) ((hLs _).comp (W.continuous_parity ⊤)) (fun a b => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hP, hP, hL, tensorParity_tensorAct]) x
  obtain ⟨l, hl⟩ := exists_bilinear_point hS (V := A₁) (V' := W) (W := W)
    (F := L ∘ₗ (TensorProduct.mk ℂ _ _).flip e₀)
    (hLc.comp ((continuous_tmul.comp (.prodMk_left e₀)).prodMap continuous_id)) fun a x =>
      (hLP _ x).trans (congrArg (L · _) (congrArg (tmul _) (Bilinear.parity_one one₀)))
  obtain ⟨r, hr⟩ := exists_bilinear_point hS (V := W) (V' := A₀) (W := W)
    (F := (L ∘ₗ TensorProduct.mk ℂ _ _ e₁).flip)
    ((hLc.comp ((continuous_tmul.comp (.prodMk_right e₁)).prodMap continuous_id)).comp
      continuous_swap) fun x b =>
        (hLP _ x).trans (congrArg (L · _) (congrArg (tmul · _) (Bilinear.parity_one one₁)))
  have hl' (a a' b) : l.app ⊤ a (q (J.mkQ (tmul a' b))) = q (J.mkQ (tmul (m₁.app ⊤ a a') b)) := by
    rw [hl]
    exact (hL _ _).trans (congrArg (fun b => q (J.mkQ (tmul _ b))) (one₀ b).2)
  have hr' (a b b') : r.app ⊤ (q (J.mkQ (tmul a b))) b' = q (J.mkQ (tmul a (m₀.app ⊤ b b'))) := by
    rw [hr]
    exact (hL _ _).trans (congrArg (fun a => q (J.mkQ (tmul a _))) (one₁ a).1)
  have lc (a) : Continuous (l.app ⊤ a) := (l.continuous ⊤).comp (.prodMk_right a)
  have rc (b) : Continuous ((r.app ⊤).flip b) := (r.continuous ⊤).comp (.prodMk_left b)
  refine ⟨W, l, r, q, hq, ⟨fun x => ⟨?_, ?_⟩, fun a a' x => ?_, fun x b b' => ?_, fun a x b => ?_⟩,
    hl', hr', hP⟩
  · exact hext (g := .id) (lc e₁) continuous_id (fun a b => by
      rw [hl', (one₁ _).1, LinearMap.id_apply]) x
  · exact hext (g := .id) (rc e₀) continuous_id (fun a b => by
      rw [LinearMap.flip_apply, hr', (one₀ _).2, LinearMap.id_apply]) x
  · exact hext (g := l.app ⊤ a ∘ₗ l.app ⊤ a') (lc _) ((lc _).comp (lc _)) (fun a'' b => by
      rw [LinearMap.comp_apply, hl', hl', hl', assoc₁]) x
  · exact hext (g := (r.app ⊤).flip b' ∘ₗ (r.app ⊤).flip b) (rc _) ((rc _).comp (rc _))
      (fun a b'' => by
        rw [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply,
          hr', hr', hr', assoc₀]) x
  · exact hext (f := l.app ⊤ a ∘ₗ (r.app ⊤).flip b) (g := (r.app ⊤).flip b ∘ₗ l.app ⊤ a)
      ((lc _).comp (rc _)) ((rc _).comp (lc _)) (fun a' b' => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
          hr', hl', hl', hr']) x

end ModuleSheaf

namespace Bordism

variable {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) (m₀ : Bilinear A₀ A₀ A₀) {e₀ : A₀.sections ⊤}
  (j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤) (m₁ : Bilinear A₁ A₁ A₁) {e₁ : A₁.sections ⊤}
  (j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤)

/-- The left ideal that the boundary values of the harmonic spinors on the bordism `B` generate in
the Clifford algebra of the boundary. -/
def fockIdeal : Submodule ℂ (Tensor A₁ A₀) :=
  .span ℂ {x | ∃ a b a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧
    tmul (m₁.app ⊤ a (j₁ a₁)) b - tmul a (m₀.app ⊤ (j₀ a₀) b) = x}

variable {B m₀ j₀ m₁ j₁} {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}
  (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)

section Ideal

include h₀ h₁

section Product

variable {μ : Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀ →ₗ[ℂ] Tensor A₁ A₀}
  (hμ : ∀ a b a' b' p q q', A₀.HasDegree b p → A₁.HasDegree a' q → A₀.HasDegree b' q' →
    μ (tmul a b) (tmul a' b') =
      (-1 : ℤ) ^ (p * (q + q')) • tmul (m₁.app ⊤ a a') (m₀.app ⊤ b' b))

include hμ

theorem mul_boundarySpinor (a : A₁.sections ⊤) {b : A₀.sections ⊤} {p : ℕ} (hb : A₀.HasDegree b p)
    (a₁ a₀) : μ (tmul a b) (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀)) =
      (-1 : ℤ) ^ p • (tmul (m₁.app ⊤ a (j₁ a₁)) b - tmul a (m₀.app ⊤ (j₀ a₀) b)) := by
  have d₁ : A₁.HasDegree (j₁ a₁) 1 := by rw [HasDegree, h₁.2.1.2.2.2.1, pow_one, neg_one_smul]
  have d₀ : A₀.HasDegree (j₀ a₀) 1 := by rw [HasDegree, h₀.2.1.2.2.2.1, pow_one, neg_one_smul]
  have e₁' : A₁.HasDegree e₁ 0 := by
    rw [HasDegree, Bilinear.parity_one h₁.2.1.2.1, pow_zero, one_smul]
  have e₀' : A₀.HasDegree e₀ 0 := by
    rw [HasDegree, Bilinear.parity_one h₀.2.1.2.1, pow_zero, one_smul]
  rw [map_sub, hμ _ _ _ _ _ _ _ hb d₁ e₀', hμ _ _ _ _ _ _ _ hb e₁' d₀, (h₀.2.1.2.1 _).1,
    (h₁.2.1.2.1 _).2, add_zero, zero_add, mul_one, smul_sub]

/-- The spinors on the boundary satisfy the relations of the Clifford algebra for the boundary term
of Green's formula, the difference of the forms of the two collars. -/
theorem boundarySpinor_mul_add_mul {a₁ b₁ a₀ b₀ w₁ w₀} (hw₁ : Y₁.IsPairing a₁ b₁ w₁)
    (hw₀ : Y₀.IsPairing a₀ b₀ w₀) :
    μ (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀)) (tmul (j₁ b₁) e₀ - tmul e₁ (j₀ b₀)) +
      μ (tmul (j₁ b₁) e₀ - tmul e₁ (j₀ b₀)) (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀)) =
        (w₁ - w₀) • tmul e₁ e₀ := by
  have e₀' : A₀.HasDegree e₀ 0 := by
    rw [HasDegree, Bilinear.parity_one h₀.2.1.2.1, pow_zero, one_smul]
  have key (a₁ b₁ a₀ b₀) : μ (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀))
      (tmul (j₁ b₁) e₀ - tmul e₁ (j₀ b₀)) = tmul (m₁.app ⊤ (j₁ a₁) (j₁ b₁)) e₀ -
        tmul (j₁ a₁) (j₀ b₀) + tmul (j₁ b₁) (j₀ a₀) - tmul e₁ (m₀.app ⊤ (j₀ b₀) (j₀ a₀)) := by
    rw [map_sub μ, LinearMap.sub_apply, mul_boundarySpinor h₀ h₁ hμ _ e₀', mul_boundarySpinor h₀ h₁
      hμ _ (p := 1) (by rw [HasDegree, h₀.2.1.2.2.2.1, pow_one, neg_one_smul]), (h₀.2.1.2.1 _).2,
      (h₁.2.1.2.1 _).1]
    module
  have hw₁' : (w₁ • tmul e₁ e₀ : Tensor A₁ A₀) =
      tmul (m₁.app ⊤ (j₁ a₁) (j₁ b₁)) e₀ + tmul (m₁.app ⊤ (j₁ b₁) (j₁ a₁)) e₀ :=
    (congrArg (tmul · e₀) (h₁.2.1.2.2.2.2 _ _ _ hw₁).symm).trans (TensorProduct.add_tmul _ _ _)
  have hw₀' : (w₀ • tmul e₁ e₀ : Tensor A₁ A₀) =
      tmul e₁ (m₀.app ⊤ (j₀ a₀) (j₀ b₀)) + tmul e₁ (m₀.app ⊤ (j₀ b₀) (j₀ a₀)) :=
    (TensorProduct.tmul_smul w₀ e₁ e₀).symm.trans
      ((congrArg (tmul e₁) (h₀.2.1.2.2.2.2 _ _ _ hw₀).symm).trans (TensorProduct.tmul_add _ _ _))
  rw [key, key, sub_smul, hw₁', hw₀']
  abel

theorem span_eq_fockIdeal : .span ℂ {x | ∃ s a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧
    μ s (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀)) = x} = B.fockIdeal m₀ j₀ m₁ j₁ := by
  have hb (b : A₀.sections ⊤) : A₀.HasDegree (A₀.evenPart ⊤ b) 0 ∧
      A₀.HasDegree (A₀.oddPart ⊤ b) 1 :=
    ⟨(parity_evenPart b).trans (by rw [pow_zero, one_smul]),
      (parity_oddPart b).trans (by rw [pow_one, neg_one_smul])⟩
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨s, a₁, a₀, ha, rfl⟩
    induction s using ProjectiveTensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | tmul a b =>
      have h : (tmul a b : Tensor A₁ A₀) = tmul a (A₀.evenPart ⊤ b) + tmul a (A₀.oddPart ⊤ b) :=
        (congrArg (tmul a) (evenPart_add_oddPart b).symm).trans (TensorProduct.tmul_add a _ _)
      have hJ (b) : tmul (m₁.app ⊤ a (j₁ a₁)) b - tmul a (m₀.app ⊤ (j₀ a₀) b) ∈
          B.fockIdeal m₀ j₀ m₁ j₁ := Submodule.subset_span ⟨a, b, a₁, a₀, ha, rfl⟩
      rw [h, map_add, LinearMap.add_apply, mul_boundarySpinor h₀ h₁ hμ a (hb b).1,
        mul_boundarySpinor h₀ h₁ hμ a (hb b).2]
      exact add_mem (zsmul_mem (hJ _) _) (zsmul_mem (hJ _) _)
    | add s s' hs hs' => rw [map_add, LinearMap.add_apply]; exact add_mem hs hs'
  · rintro _ ⟨a, b, a₁, a₀, ha, rfl⟩
    refine Submodule.subset_span
      ⟨tmul a (A₀.evenPart ⊤ b) - tmul a (A₀.oddPart ⊤ b), a₁, a₀, ha, ?_⟩
    rw [map_sub μ, LinearMap.sub_apply, mul_boundarySpinor h₀ h₁ hμ a (hb b).1,
      mul_boundarySpinor h₀ h₁ hμ a (hb b).2, pow_zero, one_smul, pow_one, neg_one_smul,
      sub_neg_eq_add, sub_add_sub_comm]
    refine congrArg₂ (· - ·) ((TensorProduct.tmul_add _ _ _).symm.trans
      (congrArg (tmul _) (evenPart_add_oddPart b))) ((TensorProduct.tmul_add _ _ _).symm.trans
        (congrArg (tmul a) ?_))
    rw [← map_add, evenPart_add_oddPart]

end Product

theorem tensorAct_mem_fockIdeal {x : Tensor A₁ A₀} (hx : x ∈ B.fockIdeal m₀ j₀ m₁ j₁) :
    (∀ s, tensorAct m₁ m₀ s x ∈ B.fockIdeal m₀ j₀ m₁ j₁) ∧
      tensorParity x ∈ B.fockIdeal m₀ j₀ m₁ j₁ := by
  refine ⟨fun s => ?_, (Submodule.map_span_le tensorParity _ _).2 ?_ ⟨x, hx, rfl⟩⟩
  · induction s using ProjectiveTensorProduct.induction_on with
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | tmul a b =>
      refine (Submodule.map_span_le (tensorAct m₁ m₀ (tmul a b)) _ _).2 ?_ ⟨x, hx, rfl⟩
      rintro _ ⟨a', b', a₁, a₀, ha, rfl⟩
      refine Submodule.subset_span ⟨m₁.app ⊤ a a', m₀.app ⊤ b' b, a₁, a₀, ha, ?_⟩
      rw [map_sub, tensorAct_tmul, tensorAct_tmul, h₀.2.1.1, h₁.2.1.1]
    | add s s' hs hs' => rw [map_add, LinearMap.add_apply]; exact add_mem hs hs'
  · rintro _ ⟨a, b, a₁, a₀, ha, rfl⟩
    rw [map_sub, tensorParity_tmul, tensorParity_tmul, m₀.app_parity, m₁.app_parity,
      h₀.2.1.2.2.2.1, h₁.2.1.2.2.2.1, map_neg, map_neg, LinearMap.neg_apply, Tensor.neg_tmul,
      Tensor.tmul_neg, ← neg_sub']
    exact neg_mem (Submodule.subset_span ⟨_, _, a₁, a₀, ha, rfl⟩)

theorem mkQ_tmul_eq {a₁ a₀} (h : B.IsBoundaryValue a₁ a₀) :
    (B.fockIdeal m₀ j₀ m₁ j₁).mkQ (tmul (j₁ a₁) e₀) =
      (B.fockIdeal m₀ j₀ m₁ j₁).mkQ (tmul e₁ (j₀ a₀)) := by
  refine (Submodule.Quotient.eq _).2 ?_
  exact Submodule.subset_span ⟨e₁, e₀, a₁, a₀, h, by rw [(h₁.2.1.2.1 _).1, (h₀.2.1.2.1 _).2]⟩

end Ideal

/-- The map from the Clifford algebra of the boundary to a bimodule with `a ⊗ b ↦ a x b`. -/
def vacuumMap (l : Bilinear A₁ V V) (r : Bilinear V A₀ V) (x : V.sections ⊤) :
    Tensor A₁ A₀ →ₗ[ℂ] V.sections ⊤ :=
  TensorProduct.lift ((l.app ⊤).compl₂ (r.app ⊤ x))

theorem vacuumMap_tmul (x : V.sections ⊤) (a : A₁.sections ⊤) (b : A₀.sections ⊤) :
    vacuumMap l r x (tmul a b) = l.app ⊤ a (r.app ⊤ x b) :=
  rfl

theorem continuous_vacuumMap (x : V.sections ⊤) : Continuous (vacuumMap l r x) := by
  have := LocallyConvexSpace.polynormableSpace (A₁.sections ⊤)
  have := LocallyConvexSpace.polynormableSpace (A₀.sections ⊤)
  have := LocallyConvexSpace.polynormableSpace (V.sections ⊤)
  exact (continuous_lift_iff ((l.app ⊤).compl₂ (r.app ⊤ x))).2 ((l.continuous ⊤).comp
    (continuous_fst.prodMk ((r.continuous ⊤).comp (continuous_const.prodMk continuous_snd))))

theorem fockIdeal_le_ker (hV : IsBimodule m₀ e₀ m₁ e₁ l r) {x : V.sections ⊤}
    (hx : B.IsVacuum j₀ j₁ l r 0 x) :
    B.fockIdeal m₀ j₀ m₁ j₁ ≤ LinearMap.ker (vacuumMap l r x) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, a₁, a₀, ha, rfl⟩
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
  rw [vacuumMap_tmul, vacuumMap_tmul, hV.2.1, hV.2.2.1, hV.2.2.2, hx.2 a₁ a₀ ha, pow_zero, one_smul]

theorem eq_smul_constOfIsEmpty (v : (B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤) (d) :
    v d = d ![] • v (.constOfIsEmpty ℂ _ _ 1) := by
  refine Eq.trans (congrArg v ?_) (map_smul v _ _)
  refine AlternatingMap.ext fun x => ?_
  rw [Subsingleton.elim x ![]]
  exact (mul_one _).symm

variable {v : (B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}

/-- The Fock module is a completion of the quotient of the Clifford algebra of the boundary by the
left ideal of the boundary values if there are no harmonic spinors on closed components. -/
theorem IsFockModule.exists_isDenseInducing_fockIdeal
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) :
    ∃ q : Tensor A₁ A₀ ⧸ B.fockIdeal m₀ j₀ m₁ j₁ →ₗ[ℂ] V.sections ⊤, IsDenseInducing q ∧
      ∀ a b, q (Submodule.mkQ _ (tmul a b)) =
        l.app ⊤ a (r.app ⊤ (v (.constOfIsEmpty ℂ _ _ 1)) b) := by
  obtain ⟨h₀, h₁, -, hV, hv, huniv⟩ := id h
  let J := B.fockIdeal m₀ j₀ m₁ j₁
  obtain ⟨W, l', r', q, hq, hW, hl, hr, hP⟩ := exists_quotientBimodule h₁.1 (J := J) h₁.2.1.1
    h₁.2.1.2.1 h₀.2.1.1 h₀.2.1.2.1 (fun s x hx => (tensorAct_mem_fockIdeal h₀ h₁ hx).1 s)
    fun x hx => (tensorAct_mem_fockIdeal h₀ h₁ hx).2
  obtain ⟨L, ⟨hLl, hLr, hLv⟩, -⟩ := huniv l' r' hW (vacua ![] (q (J.mkQ (tmul e₁ e₀)))) fun d => by
    refine ⟨?_, fun a₁ a₀ ha => ?_⟩
    · change W.parity ⊤ (d ![] • q (J.mkQ (tmul e₁ e₀))) =
        (-1 : ℤ) ^ 0 • d ![] • q (J.mkQ (tmul e₁ e₀))
      rw [map_smul, hP, tensorParity_tmul, Bilinear.parity_one h₀.2.1.2.1,
        Bilinear.parity_one h₁.2.1.2.1, pow_zero, one_smul]
    · change l'.app ⊤ (j₁ a₁) (d ![] • q (J.mkQ (tmul e₁ e₀))) =
        (-1 : ℤ) ^ 0 • r'.app ⊤ (d ![] • q (J.mkQ (tmul e₁ e₀))) (j₀ a₀)
      rw [map_smul, map_smul, LinearMap.smul_apply, hl, hr, (h₁.2.1.2.1 _).2, (h₀.2.1.2.1 _).1,
        pow_zero, one_smul, mkQ_tmul_eq h₀ h₁ ha]
  let f := J.liftQ _ (fockIdeal_le_ker hV (hv (.constOfIsEmpty ℂ _ _ 1)))
  have hL (y) : L.app ⊤ (f y) = q y := by
    obtain ⟨x, rfl⟩ := J.mkQ_surjective y
    refine LinearMap.congr_fun (Tensor.ext (f := (L.linearMap ⊤).restrictScalars ℂ ∘ₗ f ∘ₗ J.mkQ)
      (g := q ∘ₗ J.mkQ) fun a b => ?_) x
    refine (hLl a _).trans ((congrArg (l'.app ⊤ a) ((hLr _ b).trans
      (congrArg (r'.app ⊤ · b) ((hLv _).trans (one_smul ℂ _))))).trans ?_)
    rw [hr, hl, (h₁.2.1.2.1 _).2, (h₀.2.1.2.1 _).1]
    rfl
  refine ⟨f, ⟨.of_comp (J.isQuotientMap_mkQ.continuous_iff.2 (continuous_vacuumMap _))
    (L.continuous ⊤) ((congrArg IsInducing (funext hL)).mpr hq.isInducing), ?_⟩, fun a b => rfl⟩
  refine Dense.mono (Submodule.span_le (p := LinearMap.range f).2 ?_) h.dense
  rintro _ ⟨a, d, b, rfl⟩
  refine ⟨d ![] • J.mkQ (tmul a b), (map_smul f _ _).trans ?_⟩
  rw [eq_smul_constOfIsEmpty v d, map_smul, LinearMap.smul_apply, map_smul]
  rfl

/-- A completion of the quotient of the Clifford algebra of the boundary by the left ideal of the
boundary values is a Fock module if there are no harmonic spinors on closed components. -/
theorem isFockModule_of_isDenseInducing (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (hk : finrank ℂ B.closedSpinors = 0)
    (hV : IsBimodule m₀ e₀ m₁ e₁ l r) {x : V.sections ⊤} (hx : V.HasDegree x 0)
    (hvx : v (.constOfIsEmpty ℂ _ _ 1) = x)
    {q : Tensor A₁ A₀ ⧸ B.fockIdeal m₀ j₀ m₁ j₁ →ₗ[ℂ] V.sections ⊤} (hq : IsDenseInducing q)
    (hqx : ∀ a b, q (Submodule.mkQ _ (tmul a b)) = l.app ⊤ a (r.app ⊤ x b)) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v := by
  let J := B.fockIdeal m₀ j₀ m₁ j₁
  have hv (d) : v d = d ![] • x := hvx ▸ eq_smul_constOfIsEmpty v d
  refine ⟨h₀, h₁, hk, hV, fun d => ⟨?_, fun a₁ a₀ ha => ?_⟩, fun {W} l' r' hW v' hv' => ?_⟩
  · rw [hv]
    exact (map_smul (V.parity ⊤) _ _).trans ((congrArg _ hx).trans (smul_comm _ _ _))
  · have h := (hqx _ _).symm.trans ((congrArg q (mkQ_tmul_eq h₀ h₁ ha)).trans (hqx _ _))
    rw [(hV.1 _).2, (hV.1 _).1] at h
    rw [hv, map_smul, map_smul, LinearMap.smul_apply, h, pow_zero, one_smul]
  set x' := v' (.constOfIsEmpty ℂ _ _ 1)
  let U : UniformSpace (Tensor A₁ A₀ ⧸ J) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Tensor A₁ A₀ ⧸ J) := isUniformAddGroup_of_addCommGroup
  let g : Tensor A₁ A₀ ⧸ J →L[ℂ] W.sections ⊤ :=
    ⟨J.liftQ _ (fockIdeal_le_ker hW (hv' (.constOfIsEmpty ℂ _ _ 1))),
      J.isQuotientMap_mkQ.continuous_iff.2 (continuous_vacuumMap _)⟩
  let i : Tensor A₁ A₀ ⧸ J →L[ℂ] V.sections ⊤ := ⟨q, hq.continuous⟩
  let K := g.extend i
  have hK (a b) : K (l.app ⊤ a (r.app ⊤ x b)) = l'.app ⊤ a (r'.app ⊤ x' b) :=
    (congrArg K (hqx a b)).symm.trans (g.extend_eq (e := i) hq.dense
      (AddMonoidHom.isUniformInducing_of_isInducing hq.isInducing) _)
  have hext {f g : V.sections ⊤ →ₗ[ℂ] W.sections ⊤} (hf : Continuous f) (hg : Continuous g)
      (hfg : ∀ a b, f (l.app ⊤ a (r.app ⊤ x b)) = g (l.app ⊤ a (r.app ⊤ x b))) (y) : f y = g y :=
    (hq.dense.comp J.mkQ_surjective.denseRange hq.continuous).induction_on y (isClosed_eq hf hg)
      fun y => LinearMap.congr_fun (Tensor.ext (f := f ∘ₗ q ∘ₗ J.mkQ) (g := g ∘ₗ q ∘ₗ J.mkQ)
        fun a b => (congrArg f (hqx a b)).trans ((hfg a b).trans (congrArg g (hqx a b)).symm)) y
  have hKP (y) : K (V.parity ⊤ y) = W.parity ⊤ (K y) :=
    hext (f := K.toLinearMap ∘ₗ V.parity ⊤) (g := W.parity ⊤ ∘ₗ K.toLinearMap)
      (K.continuous.comp (V.continuous_parity ⊤)) ((W.continuous_parity ⊤).comp K.continuous)
      (fun a b => by
        change K (V.parity ⊤ (l.app ⊤ a (r.app ⊤ x b))) = W.parity ⊤ (K (l.app ⊤ a (r.app ⊤ x b)))
        rw [l.app_parity, r.app_parity, hx, pow_zero, one_smul, hK, hK, l'.app_parity,
          r'.app_parity, (hv' _).1, pow_zero, one_smul]) y
  have hKl (a y) : K (l.app ⊤ a y) = l'.app ⊤ a (K y) :=
    hext (f := K.toLinearMap ∘ₗ l.app ⊤ a) (g := l'.app ⊤ a ∘ₗ K.toLinearMap)
      (K.continuous.comp ((l.continuous ⊤).comp (.prodMk_right a)))
      (((l'.continuous ⊤).comp (.prodMk_right a)).comp K.continuous) (fun a' b => by
        change K (l.app ⊤ a (l.app ⊤ a' (r.app ⊤ x b))) =
          l'.app ⊤ a (K (l.app ⊤ a' (r.app ⊤ x b)))
        rw [← hV.2.1, hK, hK, hW.2.1]) y
  have hKr (y a) : K (r.app ⊤ y a) = r'.app ⊤ (K y) a :=
    hext (f := K.toLinearMap ∘ₗ (r.app ⊤).flip a) (g := (r'.app ⊤).flip a ∘ₗ K.toLinearMap)
      (K.continuous.comp ((r.continuous ⊤).comp (.prodMk_left a)))
      (((r'.continuous ⊤).comp (.prodMk_left a)).comp K.continuous) (fun a' b => by
        change K (r.app ⊤ (l.app ⊤ a' (r.app ⊤ x b)) a) =
          r'.app ⊤ (K (l.app ⊤ a' (r.app ⊤ x b))) a
        rw [← hV.2.2.2, ← hV.2.2.1, hK, hK, hW.2.2.1, hW.2.2.2]) y
  have hKx : K x = x' := by
    have h := hK e₁ e₀
    rwa [(hV.1 _).2, (hV.1 _).1, (hW.1 _).2, (hW.1 _).1] at h
  obtain ⟨F, hF, hF'⟩ := existsUnique_hom_point (V := V) (W := W) (fun U y hy => h₀.1.2.2.elim
    fun s => top_unique fun z _ => Subsingleton.elim y z ▸ hy) h₀.1.exists_eq_algebraMap
      (F := K.toLinearMap) K.continuous hKP
  refine ⟨F, ⟨fun a y => ?_, fun y a => ?_, fun d => ?_⟩, fun F' h => hF' F' fun y => ?_⟩
  · exact (hF _).trans ((hKl a y).trans (congrArg _ (hF y).symm))
  · exact (hF _).trans ((hKr y a).trans (congrArg (r'.app ⊤ · a) (hF y).symm))
  · refine (hF _).trans ((congrArg K (hv d)).trans ?_)
    rw [map_smul, hKx, eq_smul_constOfIsEmpty v' d]
  · refine hext (f := (F'.linearMap ⊤).restrictScalars ℂ) (g := K.toLinearMap) (F'.continuous ⊤)
      K.continuous (fun a b => ?_) y
    exact (h.1 a _).trans ((congrArg (l'.app ⊤ a) ((h.2.1 x b).trans (congrArg (r'.app ⊤ · b)
      ((congrArg (F'.app ⊤) hvx).symm.trans (h.2.2 _))))).trans (hK a b).symm)

/-- **The Fock module is the Fock space of the boundary values.**  A bimodule over the Clifford
algebras `A₁` and `A₀` of the collars is the Fock module of a bordism without closed components
exactly if it is a completion of the quotient of the graded tensor product of `A₁` and the opposite
of `A₀`, with the product `μ`, by the left ideal `J` that the boundary values of the harmonic
spinors generate, and the vacuum `x` is the class of the unit. -/
theorem isFockModule_iff_isDenseInducing (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (hB : ∀ y ∈ B.core, ¬ connectedComponent y ⊆ B.core)
    {μ : ProjectiveTensorProduct ℂ (A₁.sections ⊤) (A₀.sections ⊤) →ₗ[ℂ]
      Module.End ℂ (ProjectiveTensorProduct ℂ (A₁.sections ⊤) (A₀.sections ⊤))}
    (hμ : ∀ a b a' b' p q q', A₀.HasDegree b p → A₁.HasDegree a' q → A₀.HasDegree b' q' →
      μ (tmul a b) (tmul a' b') =
        (-1 : ℤ) ^ (p * (q + q')) • tmul (m₁.app ⊤ a a') (m₀.app ⊤ b' b))
    {J : Submodule ℂ (ProjectiveTensorProduct ℂ (A₁.sections ⊤) (A₀.sections ⊤))}
    (hJ : J = .span ℂ {y | ∃ s a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧
      μ s (tmul (j₁ a₁) e₀ - tmul e₁ (j₀ a₀)) = y})
    {x : V.sections ⊤} (hx : v (.constOfIsEmpty ℂ _ _ 1) = x) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v ↔ IsBimodule m₀ e₀ m₁ e₁ l r ∧ V.HasDegree x 0 ∧
      ∃ q : _ ⧸ J →ₗ[ℂ] V.sections ⊤, IsDenseInducing q ∧
        ∀ a b, q (J.mkQ (tmul a b)) = l.app ⊤ a (r.app ⊤ x b) := by
  obtain rfl := hJ.trans (span_eq_fockIdeal h₀ h₁ hμ)
  subst hx
  refine ⟨fun h => ⟨h.2.2.2.1, (h.2.2.2.2.1 _).1, h.exists_isDenseInducing_fockIdeal⟩,
    fun ⟨hV, hx, q, hq, hqx⟩ => isFockModule_of_isDenseInducing h₀ h₁ ?_ hV hx rfl hq hqx⟩
  rw [B.closedSpinors_eq_bot h₀.1 hB, finrank_bot]

end Bordism

end FurtherTheory

end
