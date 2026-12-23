import Canon.AGS.ModuliAlgebra
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Hopf.RMatrix
import Mathlib.Algebra.Star.TensorProduct

/-!
# Matrices with entries in an algebra over a quasi-triangular symmetry

The source forms the adjoint of a matrix with entries in the semidirect product of the graph algebra
with the symmetry.  This file has the linear algebra of such matrices: their rows and columns, the
cross relations of the symmetry and the scalar product of a tensor product of representations.

## Main definitions

* `FurtherTheory.AGS.legEntry`, `FurtherTheory.AGS.rowMul`, `FurtherTheory.AGS.adjMul`: the entries
  of a matrix from the symmetry, and its products with a column and with the adjoint of a column.
* `FurtherTheory.AGS.mapMatrix`: the image of a matrix under a monoidal functor.

## Main results

* `FurtherTheory.AGS.legEntry_tensor`: the entries in a tensor product of representations.
* `FurtherTheory.AGS.sum_comul_mul`: adjoints are compatible with the action of the symmetry.
-/

open TensorProduct Hopf

namespace FurtherTheory.AGS

section Entries

variable {H S E E' L : Type*} [Ring H] [Bialgebra ℂ H] [Ring S] [Algebra ℂ S]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup L] [Module ℂ L]

/-- The entry of the matrix `τ ∈ H ⊗ H` in the representation `ρ` of the first leg: for
`τ = ∑ h ⊗ h'` it is `∑ f(h x) h'`, with values in the algebra `S` over `H`. -/
noncomputable def legEntry (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (f : E →ₗ[ℂ] ℂ) :
    H ⊗[ℂ] H →ₗ[ℂ] E →ₗ[ℂ] S :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun h h' => (f ∘ₗ ρ h).smulRight (i h'))
    (fun _ _ _ => LinearMap.ext fun _ => by simp [add_smul])
    (fun _ _ _ => LinearMap.ext fun _ => by simp [mul_smul])
    (fun _ _ _ => LinearMap.ext fun _ => by simp)
    fun _ _ _ => LinearMap.ext fun _ => by simpa using smul_comm _ _ _)

@[simp]
theorem legEntry_tmul (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (f : E →ₗ[ℂ] ℂ) (h h' : H)
    (x : E) : legEntry i ρ f (h ⊗ₜ h') x = f (ρ h x) • i h' := rfl

/-- A product of two matrices in `H ⊗ H`. -/
theorem legEntry_mul (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (f : E →ₗ[ℂ] ℂ)
    (σ τ : H ⊗[ℂ] H) (x : E) : legEntry i ρ f (σ * τ) x =
      LinearMap.mul' ℂ S (TensorProduct.map (legEntry i ρ f σ ∘ₗ ρ.toLinearMap.flip x)
        i.toLinearMap τ) := by
  induction σ using TensorProduct.induction_on with
  | zero => simp
  | add σ σ' hσ hσ' => simp [add_mul, hσ, hσ', LinearMap.add_comp, TensorProduct.map_add_left]
  | tmul a b =>
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | add τ τ' hτ hτ' => simp [mul_add, hτ, hτ']
    | tmul c d => simp

/-- The matrix `τ` times a row with entries in `S`. -/
noncomputable def rowMul (j : L →ₗ[ℂ] S) (F : E →ₗ[ℂ] S) : E ⊗[ℂ] L →ₗ[ℂ] S :=
  LinearMap.mul' ℂ S ∘ₗ TensorProduct.map F j

@[simp]
theorem rowMul_tmul (j : L →ₗ[ℂ] S) (F : E →ₗ[ℂ] S) (x : E) (l : L) :
    rowMul j F (x ⊗ₜ l) = F x * j l := rfl

/-- **The symmetry acts on the entries of a matrix through its cross relations.** -/
theorem map_comul_mul {i : H →ₐ[ℂ] S} {j : L →ₗ[ℂ] S} {ρ : H →ₐ[ℂ] Module.End ℂ E}
    {σ : H →ₐ[ℂ] Module.End ℂ L}
    (h : ∀ q l, i q * j l = LinearMap.mul' ℂ S (TensorProduct.map (j ∘ₗ σ.toLinearMap.flip l)
      i.toLinearMap (Coalgebra.comul (R := ℂ) q))) (F : E →ₗ[ℂ] S) (q : H) (x : E) (l : L) :
    LinearMap.mul' ℂ S (TensorProduct.map (F ∘ₗ ρ.toLinearMap.flip x) i.toLinearMap
        (Coalgebra.comul (R := ℂ) q)) * j l =
      LinearMap.mul' ℂ S (TensorProduct.map (rowMul j F ∘ₗ (tensorRep ρ σ).toLinearMap.flip
        (x ⊗ₜ l)) i.toLinearMap (Coalgebra.comul (R := ℂ) q)) := by
  let Ξ : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] S := LinearMap.mul' ℂ S ∘ₗ TensorProduct.map
    (F ∘ₗ ρ.toLinearMap.flip x) (LinearMap.mul' ℂ S ∘ₗ
      TensorProduct.map (j ∘ₗ σ.toLinearMap.flip l) i.toLinearMap)
  have h₁ : ∀ z : H ⊗[ℂ] H, LinearMap.mul' ℂ S (TensorProduct.map (F ∘ₗ ρ.toLinearMap.flip x)
      i.toLinearMap z) * j l = Ξ ((Coalgebra.comul (R := ℂ)).lTensor H z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, add_mul, hz, hz']
    | tmul a b => simp [Ξ, mul_assoc, h]
  have h₂ : ∀ z : H ⊗[ℂ] H, LinearMap.mul' ℂ S (TensorProduct.map (rowMul j F ∘ₗ
      (tensorRep ρ σ).toLinearMap.flip (x ⊗ₜ l)) i.toLinearMap z) =
        Ξ (TensorProduct.assoc ℂ H H H ((Coalgebra.comul (R := ℂ)).rTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a b =>
      have h₃ : ∀ w : H ⊗[ℂ] H, rowMul j F (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map ρ σ w) (x ⊗ₜ l)) * i b =
            Ξ (TensorProduct.assoc ℂ H H H (w ⊗ₜ b)) := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w w' hw hw' =>
          simp only [map_add, LinearMap.add_apply, add_mul, hw, hw', TensorProduct.add_tmul]
        | tmul c d => simp [Ξ, mul_assoc, Module.endTensorEndAlgHom_apply]
      exact h₃ _
  rw [h₁, h₂, Coalgebra.coassoc_apply]

/-- The entries of `τ` are additive in the linear form. -/
theorem legEntry_add (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (f f' : E →ₗ[ℂ] ℂ)
    (τ : H ⊗[ℂ] H) : legEntry i ρ (f + f') τ = legEntry i ρ f τ + legEntry i ρ f' τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | add τ τ' hτ hτ' => simp only [map_add, hτ, hτ']; abel
  | tmul h h' => ext; simp [add_smul]

/-- The entries of `τ` are homogeneous in the linear form. -/
theorem legEntry_smul (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (c : ℂ) (f : E →ₗ[ℂ] ℂ)
    (τ : H ⊗[ℂ] H) : legEntry i ρ (c • f) τ = c • legEntry i ρ f τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | add τ τ' hτ hτ' => simp only [map_add, hτ, hτ', smul_add]
  | tmul h h' => ext; simp [mul_smul]

/-- The entries of `τ` along a map of representations. -/
theorem legEntry_comp {i : H →ₐ[ℂ] S} {ρ : H →ₐ[ℂ] Module.End ℂ E} {ρ' : H →ₐ[ℂ] Module.End ℂ E'}
    {f : E →ₗ[ℂ] E'} (hf : IsRepHom ρ ρ' f) (g : E' →ₗ[ℂ] ℂ) (τ : H ⊗[ℂ] H) (a : E) :
    legEntry i ρ' g τ (f a) = legEntry i ρ (g ∘ₗ f) τ a := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | add τ τ' hτ hτ' => simp only [map_add, LinearMap.add_apply, hτ, hτ']
  | tmul h h' =>
    have h₁ := LinearMap.congr_fun (hf h) a
    simp only [LinearMap.comp_apply] at h₁
    simp [h₁]

end Entries

section Star

variable {H S E L : Type*} [Ring H] [Bialgebra ℂ H] [Ring S] [Algebra ℂ S] [StarRing S]
  [StarModule ℂ S] [AddCommGroup E] [Module ℂ E] [AddCommGroup L]
  [Module ℂ L]

variable (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)

/-- The product of the entries of `τ` in the column `a` with the adjoint of a column. -/
noncomputable def adjMul (i : H →ₐ[ℂ] S) (j : L →ₗ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E)
    (τ : H ⊗[ℂ] H) (a : E) : E ⊗[ℂ] L →+ S :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun l => star (j l) * legEntry i ρ (B x) τ a)
      fun _ _ => by simp [add_mul]) fun _ _ => AddMonoidHom.ext fun _ => by
        simp [legEntry_add, mul_add])
    fun c x l => by simp [legEntry_smul]

@[simp]
theorem adjMul_tmul (i : H →ₐ[ℂ] S) (j : L →ₗ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E)
    (τ : H ⊗[ℂ] H) (a x : E) (l : L) :
    adjMul B i j ρ τ a (x ⊗ₜ l) = star (j l) * legEntry i ρ (B x) τ a := rfl

/-- Two ways to multiply an adjoint column, a matrix in `H ⊗ H` and a column. -/
theorem rowMul_eq_adjMul {i : H →ₐ[ℂ] S} {j : L →ₗ[ℂ] S} {ρ : H →ₐ[ℂ] Module.End ℂ E}
    {τ : H ⊗[ℂ] H} {F : E →ₗ[ℂ] S} {G : E → S} {t t' : E ⊗[ℂ] L}
    {G' : E ⊗[ℂ] L →+ S}
    (hG' : ∀ w l, G' (w ⊗ₜ l) = star (j l) * G w)
    (hF : ∀ y, F y = adjMul B i j ρ τ y t')
    (hG : ∀ w, G w = rowMul j (legEntry i ρ (B w) τ) t) : rowMul j F t = G' t' := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  obtain ⟨s', hs'⟩ := TensorProduct.exists_finset t'
  have h₁ : rowMul j F t = ∑ p ∈ s, ∑ q ∈ s', star (j q.2) *
      (legEntry i ρ (B q.1) τ p.1 * j p.2) := by
    conv_lhs => rw [hs]
    simp only [map_sum, rowMul_tmul, hF]
    simp only [hs', map_sum, adjMul_tmul, Finset.sum_mul, mul_assoc]
  have h₂ : G' t' = ∑ q ∈ s', ∑ p ∈ s, star (j q.2) *
      (legEntry i ρ (B q.1) τ p.1 * j p.2) := by
    conv_lhs => rw [hs']
    simp only [map_sum, hG', hG]
    simp only [hs, map_sum, rowMul_tmul, Finset.mul_sum]
  rw [h₁, h₂, Finset.sum_comm]

/-- The adjoint of the entries of `τ`. -/
theorem star_legEntry [StarRing H] [StarModule ℂ H] {i : H →ₐ[ℂ] S}
    (hi : ∀ h, i (star h) = star (i h)) {ρ : H →ₐ[ℂ] Module.End ℂ E}
    (hB : ∀ a b, star (B a b) = B b a)
    (hρ : ∀ h a b, B (ρ h a) b = B a (ρ (star h) b)) (τ : H ⊗[ℂ] H) (a b : E) :
    star (legEntry i ρ (B a) τ b) = legEntry i ρ (B b) (star τ) a := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | add τ τ' hτ hτ' => simp only [map_add, LinearMap.add_apply, star_add, hτ, hτ']
  | tmul h h' =>
    rw [TensorProduct.star_tmul, legEntry_tmul, legEntry_tmul, star_smul, hB, hρ, hi]

end Star

section Tensor

variable {H S E E' : Type*} [Ring H] [HopfAlgebra ℂ H] [Ring S] [Algebra ℂ S]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- **The scalar product of a tensor product of representations is a cocycle.** -/
theorem tensor_cocycle {W : H ⊗[ℂ] H} (hW : IsUniversalRMatrix ℂ W) {κ κ' : H} (hκ' : κ' * κ = 1) :
    (((κ ⊗ₜ[ℂ] κ) * W * Coalgebra.comul (R := ℂ) κ') ⊗ₜ[ℂ] (1 : H)) *
        (Coalgebra.comul (R := ℂ)).rTensor H ((κ ⊗ₜ[ℂ] κ) * W) =
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
        ((κ ⊗ₜ[ℂ] ((κ ⊗ₜ[ℂ] κ) * W)) * (Coalgebra.comul (R := ℂ)).lTensor H W) := by
  have h₁ : (Coalgebra.comul (R := ℂ)).rTensor H ((κ ⊗ₜ[ℂ] κ) * W) =
      (Coalgebra.comul (R := ℂ) κ ⊗ₜ[ℂ] κ) * (leg13 ℂ W * leg23 ℂ W) := by
    rw [← hW.comul_fst]
    exact map_mul (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ H) (AlgHom.id ℂ H)) _ _
  have h₂ : (Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
      ((κ ⊗ₜ[ℂ] ((κ ⊗ₜ[ℂ] κ) * W)) * (Coalgebra.comul (R := ℂ)).lTensor H W) =
        ((κ ⊗ₜ[ℂ] κ) ⊗ₜ[ℂ] κ) * leg23 ℂ W * (leg13 ℂ W * leg12 ℂ W) := by
    rw [← hW.comul_snd, map_mul]
    refine congrArg₂ (· * ·) ?_ rfl
    generalize W = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [mul_add, map_add, hw, hw', TensorProduct.tmul_add]
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h₃ : ((κ ⊗ₜ[ℂ] κ) * W * Coalgebra.comul (R := ℂ) κ') * Coalgebra.comul (R := ℂ) κ =
      (κ ⊗ₜ[ℂ] κ) * W := by
    rw [mul_assoc, ← Bialgebra.comul_mul, hκ', Bialgebra.comul_one, mul_one]
  have h₄ : (((κ ⊗ₜ[ℂ] κ) * W) ⊗ₜ[ℂ] κ) = ((κ ⊗ₜ[ℂ] κ) ⊗ₜ[ℂ] κ) * leg12 ℂ W := by
    rw [leg12_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [h₁, h₂, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h₃, one_mul, h₄, mul_assoc,
    mul_assoc, ← mul_assoc (leg12 ℂ W), ← mul_assoc (leg23 ℂ W), hW.yangBaxter]

/-- The entries of a matrix in the tensor product of two representations. -/
theorem legEntry_tensor {W : H ⊗[ℂ] H} (hW : IsUniversalRMatrix ℂ W) {κ κ' : H}
    (hκ' : κ' * κ = 1) (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E)
    (σ : H →ₐ[ℂ] Module.End ℂ E') (f : E →ₗ[ℂ] ℂ) (g : E' →ₗ[ℂ] ℂ) (w : E) (y : E') :
    legEntry i (tensorRep ρ σ) (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g ∘ₗ
        Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (Algebra.TensorProduct.map ρ σ
          ((κ ⊗ₜ[ℂ] κ) * W * Coalgebra.comul (R := ℂ) κ'))) ((κ ⊗ₜ[ℂ] κ) * W) (w ⊗ₜ y) =
      TensorProduct.lid ℂ S (TensorProduct.map (f ∘ₗ ρ.toLinearMap.flip w ∘ₗ LinearMap.mulLeft ℂ κ)
        (LinearMap.mul' ℂ S ∘ₗ TensorProduct.map
          (legEntry i σ g ((κ ⊗ₜ[ℂ] κ) * W) ∘ₗ σ.toLinearMap.flip y) i.toLinearMap ∘ₗ
            Coalgebra.comul (R := ℂ)) W) := by
  let act := (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := E) (N := E')).comp
    (Algebra.TensorProduct.map ρ σ)
  let φ : H ⊗[ℂ] H →ₗ[ℂ] ℂ :=
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g ∘ₗ act.toLinearMap.flip (w ⊗ₜ y)
  let Φ : (H ⊗[ℂ] H) ⊗[ℂ] H →ₗ[ℂ] S :=
    (TensorProduct.lid ℂ S).toLinearMap ∘ₗ TensorProduct.map φ i.toLinearMap
  have h₁ : ∀ (T : H ⊗[ℂ] H) (τ : H ⊗[ℂ] H), legEntry i (tensorRep ρ σ)
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g ∘ₗ act T) τ (w ⊗ₜ y) =
        Φ ((T ⊗ₜ[ℂ] (1 : H)) * (Coalgebra.comul (R := ℂ)).rTensor H τ) := fun T τ => by
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | add τ τ' hτ hτ' => simp only [map_add, LinearMap.add_apply, mul_add, hτ, hτ']
    | tmul h h' =>
      rw [legEntry_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      show _ = φ (T * Coalgebra.comul (R := ℂ) h) • i h'
      refine congrArg (· • i h') ?_
      show _ = LinearMap.mul' ℂ ℂ (TensorProduct.map f g (act (T * Coalgebra.comul (R := ℂ) h)
        (w ⊗ₜ y)))
      rw [map_mul]
      rfl
  have h₂ : ∀ (h : H) (z : H ⊗[ℂ] H), Φ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
      (h ⊗ₜ z)) = f (ρ h w) • legEntry i σ g z y := fun h z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, smul_add, hz, hz']
    | tmul a b =>
      simp [Φ, φ, act, Module.endTensorEndAlgHom_apply, mul_smul]
  have h₃ : ∀ z : H ⊗[ℂ] H, TensorProduct.lid ℂ S (TensorProduct.map
      (f ∘ₗ ρ.toLinearMap.flip w ∘ₗ LinearMap.mulLeft ℂ κ) (LinearMap.mul' ℂ S ∘ₗ TensorProduct.map
        (legEntry i σ g ((κ ⊗ₜ[ℂ] κ) * W) ∘ₗ σ.toLinearMap.flip y) i.toLinearMap ∘ₗ
          Coalgebra.comul (R := ℂ)) z) = Φ ((Algebra.TensorProduct.assoc ℂ ℂ ℂ H H H).symm
            ((κ ⊗ₜ[ℂ] ((κ ⊗ₜ[ℂ] κ) * W)) * (Coalgebra.comul (R := ℂ)).lTensor H z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, h₂, legEntry_mul]
      rfl
  rw [h₃, ← tensor_cocycle hW hκ', ← h₁]
  rfl

end Tensor

section Whisker

variable {H S E E' L : Type*} [Ring H] [Bialgebra ℂ H] [Ring S] [Algebra ℂ S] [StarRing S]
  [StarModule ℂ S] [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup L]
  [Module ℂ L] {i : H →ₐ[ℂ] S} {j : L →ₗ[ℂ] S} {ρ : H →ₐ[ℂ] Module.End ℂ E}
  {ρ' : H →ₐ[ℂ] Module.End ℂ E'} {σ : H →ₐ[ℂ] Module.End ℂ L} (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)

/-- The relation of a matrix with its adjoint persists under the action of the symmetry. -/
theorem sum_comul_mul
    (h : ∀ q l, i q * j l = LinearMap.mul' ℂ S (TensorProduct.map (j ∘ₗ σ.toLinearMap.flip l)
      i.toLinearMap (Coalgebra.comul (R := ℂ) q)))
    {x : E →ₗ[ℂ] E' ⊗[ℂ] L} (hx : ∀ q a, x (ρ q a) = tensorRep ρ' σ q (x a)) {g : E' →ₗ[ℂ] ℂ}
    {τ : H ⊗[ℂ] H} {t' : E ⊗[ℂ] L}
    (hP : ∀ a, rowMul j (legEntry i ρ' g τ) (x a) = adjMul B i j ρ τ a t') {a : E}
    {s : Finset (E' × L)} (hs : x a = ∑ p ∈ s, p.1 ⊗ₜ p.2) {s' : Finset (E × L)}
    (hs' : t' = ∑ p ∈ s', p.1 ⊗ₜ p.2) (q : H) :
    ∑ p ∈ s, LinearMap.mul' ℂ S (TensorProduct.map (legEntry i ρ' g τ ∘ₗ ρ'.toLinearMap.flip p.1)
        i.toLinearMap (Coalgebra.comul (R := ℂ) q)) * j p.2 =
      ∑ p ∈ s', star (j p.2) * LinearMap.mul' ℂ S (TensorProduct.map
        (legEntry i ρ (B p.1) τ ∘ₗ ρ.toLinearMap.flip a) i.toLinearMap
          (Coalgebra.comul (R := ℂ) q)) := by
  simp only [map_comul_mul h]
  generalize Coalgebra.comul (R := ℂ) q = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, mul_add, Finset.sum_add_distrib, hz, hz']
  | tmul c d =>
    have h₁ := hP (ρ c a)
    rw [hx, hs, hs', map_sum, map_sum, map_sum] at h₁
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, ← mul_assoc, ← Finset.sum_mul]
    exact congrArg (· * i d) h₁

end Whisker

section Columns

variable {H S E E' E'' L : Type*} [Ring H] [Bialgebra ℂ H] [Ring S] [Algebra ℂ S]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] [AddCommGroup E''] [Module ℂ E'']
  [AddCommGroup L] [Module ℂ L] {i : H →ₐ[ℂ] S} {j : L →ₗ[ℂ] S}

/-- The product of a matrix with a column. -/
noncomputable def mulColumn (m : L ⊗[ℂ] L →ₗ[ℂ] L) (y : E' →ₗ[ℂ] E'' ⊗[ℂ] L) :
    E' ⊗[ℂ] L →ₗ[ℂ] E'' ⊗[ℂ] L :=
  m.lTensor E'' ∘ₗ (TensorProduct.assoc ℂ E'' L L).toLinearMap ∘ₗ y.rTensor L

/-- A row times the product of a matrix with a column. -/
theorem rowMul_mulColumn {m : L ⊗[ℂ] L →ₗ[ℂ] L} (hj : ∀ l l', j (m (l ⊗ₜ l')) = j l * j l')
    (y : E' →ₗ[ℂ] E'' ⊗[ℂ] L) (F : E'' →ₗ[ℂ] S) (t : E' ⊗[ℂ] L) :
    rowMul j F (mulColumn m y t) = rowMul j (rowMul j F ∘ₗ y) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul b l =>
    simp only [mulColumn, LinearMap.comp_apply, LinearMap.rTensor_tmul, rowMul_tmul]
    induction y b using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht', add_mul]
    | tmul c l' => simp [hj, mul_assoc]

/-- Rows add. -/
theorem rowMul_add (j : L →ₗ[ℂ] S) (F F' : E →ₗ[ℂ] S) (t : E ⊗[ℂ] L) :
    rowMul j (F + F') t = rowMul j F t + rowMul j F' t := by
  simp [rowMul, TensorProduct.map_add_left]

variable [StarRing S] [StarModule ℂ S]

/-- The adjoint of a column times the product of a matrix with a column. -/
theorem adjMul_mulColumn {m : L ⊗[ℂ] L →ₗ[ℂ] L} (hj : ∀ l l', j (m (l ⊗ₜ l')) = j l * j l')
    (B : E'' →ₗ⋆[ℂ] E'' →ₗ[ℂ] ℂ) (ρ : H →ₐ[ℂ] Module.End ℂ E'') (τ : H ⊗[ℂ] H) (a : E'')
    (y : E' →ₗ[ℂ] E'' ⊗[ℂ] L) (b : E') (l : L) :
    adjMul B i j ρ τ a (mulColumn m y (b ⊗ₜ l)) = star (j l) * adjMul B i j ρ τ a (y b) := by
  simp only [mulColumn, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction y b using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht', mul_add]
  | tmul c l' => simp [hj, mul_assoc]

/-- The product with the adjoint of a column is additive in the column of `τ`. -/
theorem adjMul_add (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (ρ : H →ₐ[ℂ] Module.End ℂ E) (τ : H ⊗[ℂ] H) (a a' : E)
    (t : E ⊗[ℂ] L) :
    adjMul B i j ρ τ (a + a') t = adjMul B i j ρ τ a t + adjMul B i j ρ τ a' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel
  | tmul x l => simp [mul_add]

/-- The product with the adjoint of a column, for the column `0` of `τ`. -/
theorem adjMul_zero (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (ρ : H →ₐ[ℂ] Module.End ℂ E) (τ : H ⊗[ℂ] H)
    (t : E ⊗[ℂ] L) : adjMul B i j ρ τ 0 t = 0 := by
  have h := adjMul_add (i := i) (j := j) B ρ τ 0 0 t
  rwa [add_zero, left_eq_add] at h

end Columns

section Operators

variable {H S E L : Type*} [Ring H] [Bialgebra ℂ H] [Ring S] [Algebra ℂ S]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]

/-- The matrices of the symmetry act on the vectors with entries in `S` from the left. -/
noncomputable def legOp (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) :
    H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ (E ⊗[ℂ] S) :=
  (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)).comp
    (Algebra.TensorProduct.map ρ ((Algebra.lmul ℂ S).comp i))

@[simp]
theorem legOp_tmul (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (h h' : H) (x : E) (s : S) :
    legOp i ρ (h ⊗ₜ h') (x ⊗ₜ s) = ρ h x ⊗ₜ (i h' * s) := rfl

/-- A matrix as an operator on the vectors with entries in `S`. -/
noncomputable def matrixOp (j : L →ₗ[ℂ] S) (x : E →ₗ[ℂ] E ⊗[ℂ] L) : Module.End ℂ (E ⊗[ℂ] S) :=
  (LinearMap.mul' ℂ S).lTensor E ∘ₗ (TensorProduct.assoc ℂ E S S).toLinearMap ∘ₗ
    (j.lTensor E ∘ₗ x).rTensor S

/-- A linear form on the vectors, with values in `S` on those with entries in `S`. -/
noncomputable def formOp (f : E →ₗ[ℂ] ℂ) : E ⊗[ℂ] S →ₗ[ℂ] S :=
  (TensorProduct.lid ℂ S).toLinearMap ∘ₗ f.rTensor S

@[simp]
theorem formOp_tmul (f : E →ₗ[ℂ] ℂ) (x : E) (s : S) : formOp f (x ⊗ₜ[ℂ] s) = f x • s := by
  simp [formOp]

/-- The columns of a matrix are the values of its operator. -/
theorem matrixOp_tmul_one (j : L →ₗ[ℂ] S) (x : E →ₗ[ℂ] E ⊗[ℂ] L) (a : E) :
    matrixOp j x (a ⊗ₜ 1) = j.lTensor E (x a) := by
  simp only [matrixOp, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction x a using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
  | tmul b l => simp

/-- The operator of a product of matrices. -/
theorem matrixOp_mulColumn {j : L →ₗ[ℂ] S} {m : L ⊗[ℂ] L →ₗ[ℂ] L}
    (hj : ∀ l l', j (m (l ⊗ₜ l')) = j l * j l') {x y z : E →ₗ[ℂ] E ⊗[ℂ] L}
    (hz : ∀ a, z a = mulColumn m y (x a)) : matrixOp j z = matrixOp j y * matrixOp j x := by
  refine TensorProduct.ext' fun a s => ?_
  simp only [Module.End.mul_apply, matrixOp, LinearMap.comp_apply, LinearMap.rTensor_tmul, hz]
  induction x a using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
  | tmul b l =>
    simp only [mulColumn, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.mul'_apply]
    induction y b using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
    | tmul c l' => simp [hj, mul_assoc]

/-- The operator of the unit matrix. -/
theorem matrixOp_one {j : L →ₗ[ℂ] S} {e : L} (he : j e = 1) {z : E →ₗ[ℂ] E ⊗[ℂ] L}
    (hz : ∀ a, z a = a ⊗ₜ e) : matrixOp j z = 1 :=
  TensorProduct.ext' fun a s => by simp [matrixOp, hz, he]

/-- A row of a product of matrices, by their operators. -/
theorem formOp_legOp (i : H →ₐ[ℂ] S) (j : L →ₗ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (f : E →ₗ[ℂ] ℂ)
    (σ : H ⊗[ℂ] H) (t : E ⊗[ℂ] L) :
    formOp f (legOp i ρ σ (j.lTensor E t)) = rowMul j (legEntry i ρ f σ) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul b l =>
    induction σ using TensorProduct.induction_on with
    | zero => simp
    | add σ σ' hσ hσ' =>
      simp only [map_add, LinearMap.add_apply, hσ, hσ', rowMul_tmul, add_mul]
    | tmul h h' => simp

/-- Multiplication of the entries from the right. -/
noncomputable def entryScale (E : Type*) [AddCommGroup E] [Module ℂ E] (s : S) :
    Module.End ℂ (E ⊗[ℂ] S) :=
  (LinearMap.mulRight ℂ s).lTensor E

/-- The matrices of the symmetry act from the left. -/
theorem commute_legOp (i : H →ₐ[ℂ] S) (ρ : H →ₐ[ℂ] Module.End ℂ E) (σ : H ⊗[ℂ] H) (s : S) :
    Commute (legOp i ρ σ) (entryScale E s) := by
  induction σ using TensorProduct.induction_on with
  | zero => simp
  | add σ σ' hσ hσ' => rw [map_add]; exact hσ.add_left hσ'
  | tmul h h' => exact TensorProduct.ext' fun x t => by simp [entryScale, mul_assoc]

/-- The matrices act from the left. -/
theorem commute_matrixOp (j : L →ₗ[ℂ] S) (x : E →ₗ[ℂ] E ⊗[ℂ] L) (s : S) :
    Commute (matrixOp j x) (entryScale E s) := by
  refine TensorProduct.ext' fun a t => ?_
  simp only [Module.End.mul_apply, entryScale, matrixOp, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
  induction x a using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, ht, ht']
  | tmul b l => simp [mul_assoc]

/-- Linear forms on the vectors respect the multiplication from the right. -/
theorem formOp_entryScale (f : E →ₗ[ℂ] ℂ) (s : S) (u : E ⊗[ℂ] S) :
    formOp f (entryScale E s u) = formOp f u * s := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', add_mul]
  | tmul b l => simp [entryScale]

variable [StarRing H] [StarModule ℂ H] [StarRing S] [StarModule ℂ S] {B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
  {i : H →ₐ[ℂ] S} {j : L →ₗ[ℂ] S} {ρ : H →ₐ[ℂ] Module.End ℂ E}

/-- The adjoint of a row. -/
theorem star_formOp (hi : ∀ h, i (star h) = star (i h)) (hB : ∀ a b, star (B a b) = B b a)
    (hρ : ∀ h a b, B (ρ h a) b = B a (ρ (star h) b)) (σ : H ⊗[ℂ] H) (a : E) (t : E ⊗[ℂ] L) :
    star (formOp (B a) (legOp i ρ (star σ) (j.lTensor E t))) = adjMul B i j ρ σ a t := by
  rw [formOp_legOp]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, star_add, ht, ht']
  | tmul x l => rw [rowMul_tmul, star_mul, star_legEntry B hi hB hρ, star_star, adjMul_tmul]

/-- The adjoint of an operator, on all vectors with entries in the symmetry. -/
theorem formOp_adjoint (hi : ∀ h, i (star h) = star (i h))
    (hρ : ∀ h a b, B (ρ h a) b = B a (ρ (star h) b)) {M A : Module.End ℂ (E ⊗[ℂ] S)}
    (hA : ∀ s, Commute A (entryScale E s)) {a : E}
    (h : ∀ b, star (formOp (B b) (M (a ⊗ₜ 1))) = formOp (B a) (A (b ⊗ₜ 1))) (σ : H ⊗[ℂ] H) (b : E) :
    formOp (B a) (A (legOp i ρ σ (b ⊗ₜ 1))) =
      star (formOp (B b) (legOp i ρ (star σ) (M (a ⊗ₜ 1)))) := by
  induction σ using TensorProduct.induction_on with
  | zero => simp
  | add σ σ' hσ hσ' => simp only [map_add, star_add, LinearMap.add_apply, hσ, hσ']
  | tmul c d =>
    have h₁ : A (ρ c b ⊗ₜ i d) = entryScale E (i d) (A (ρ c b ⊗ₜ 1)) := by
      have h₂ := LinearMap.congr_fun (hA (i d)) (ρ c b ⊗ₜ 1)
      simp only [Module.End.mul_apply] at h₂
      rw [← h₂]
      simp [entryScale]
    rw [legOp_tmul, mul_one, h₁, formOp_entryScale, ← h, TensorProduct.star_tmul]
    induction M (a ⊗ₜ 1) using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, star_add, add_mul, ht, ht']
    | tmul x s => simp [hi, hρ]

/-- **The source's adjoint of a matrix**, in terms of its inverse, is an adjoint for the scalar
product twisted by the symmetry. -/
theorem rowMul_eq_adjMul_of_star (hi : ∀ h, i (star h) = star (i h))
    (hB : ∀ a b, star (B a b) = B b a) (hρ : ∀ h a b, B (ρ h a) b = B a (ρ (star h) b))
    {R : H ⊗[ℂ] H} (hR : IsUnit R) {κ : H} (hκ : ∀ h, κ * h = h * κ) (hκ₁ : star κ * κ = 1)
    {x y : E →ₗ[ℂ] E ⊗[ℂ] L} (hxy : matrixOp j x * matrixOp j y = 1)
    (hyx : matrixOp j y * matrixOp j x = 1) (hx : ∀ a, x (ρ κ a) = (ρ κ).rTensor L (x a))
    (h : ∀ a b, star (formOp (B b) (matrixOp j x (a ⊗ₜ 1))) =
      formOp (B a) ((legOp i ρ (1 ⊗ₜ star κ) * legOp i ρ R * Ring.inverse (matrixOp j x) *
        legOp i ρ (Ring.inverse R) * legOp i ρ (1 ⊗ₜ κ)) (b ⊗ₜ 1))) (a b : E) :
    rowMul j (legEntry i ρ (B b) ((κ ⊗ₜ κ) * star R)) (x a) =
      adjMul B i j ρ ((κ ⊗ₜ κ) * star R) a (y b) := by
  have hκ₂ : κ * star κ = 1 := (hκ _).trans hκ₁
  have hinv : Ring.inverse (matrixOp j x) = matrixOp j y :=
    Ring.inverse_unit (⟨matrixOp j x, matrixOp j y, hxy, hyx⟩ : (Module.End ℂ (E ⊗[ℂ] S))ˣ)
  have hcomm : ∀ σ : H ⊗[ℂ] H, Commute (κ ⊗ₜ[ℂ] κ) σ := fun σ => by
    induction σ using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | add σ σ' hσ hσ' => exact hσ.add_right hσ'
    | tmul c d => simp [Commute, SemiconjBy, hκ]
  have h₁ := formOp_adjoint (i := i) hi hρ (fun s => ((((commute_legOp i ρ _ s).mul_left
    (commute_legOp i ρ _ s)).mul_left (hinv ▸ commute_matrixOp j y s)).mul_left
      (commute_legOp i ρ _ s)).mul_left (commute_legOp i ρ _ s)) (h (ρ κ a))
        ((1 ⊗ₜ star κ) * R) b
  have h₂ : (legOp i ρ (1 ⊗ₜ star κ) * legOp i ρ R * Ring.inverse (matrixOp j x) *
      legOp i ρ (Ring.inverse R) * legOp i ρ (1 ⊗ₜ κ)) * legOp i ρ ((1 ⊗ₜ star κ) * R) =
        legOp i ρ ((1 ⊗ₜ star κ) * R) * matrixOp j y := by
    have h₃ : (1 ⊗ₜ[ℂ] κ : H ⊗[ℂ] H) * ((1 ⊗ₜ[ℂ] star κ) * R) = R := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hκ₂, mul_one,
        ← Algebra.TensorProduct.one_def, one_mul]
    rw [hinv, mul_assoc, ← map_mul, ← map_mul, h₃, mul_assoc, ← map_mul,
      Ring.inverse_mul_cancel _ hR, map_one, mul_one]
  have h₄ : ∀ u : E ⊗[ℂ] S, formOp (B (ρ κ a)) u = formOp (B a) (legOp i ρ (star κ ⊗ₜ 1) u) :=
    fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul c s => simp [hρ]
  have h₅ : matrixOp j x (ρ κ a ⊗ₜ 1) = legOp i ρ (κ ⊗ₜ 1) (j.lTensor E (x a)) := by
    rw [matrixOp_tmul_one, hx]
    induction x a using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul c s => simp
  have h₆ : (star κ ⊗ₜ[ℂ] (1 : H)) * ((1 ⊗ₜ[ℂ] star κ) * R) = star ((κ ⊗ₜ[ℂ] κ) * star R) := by
    have h₇ := (hcomm (star R)).star_star
    rw [star_star, TensorProduct.star_tmul] at h₇
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, star_mul, star_star,
      TensorProduct.star_tmul, h₇.eq]
  have h₈ : star ((1 ⊗ₜ[ℂ] star κ) * R) * (κ ⊗ₜ[ℂ] (1 : H)) = (κ ⊗ₜ[ℂ] κ) * star R := by
    rw [star_mul, TensorProduct.star_tmul, star_star, star_one, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, (hcomm _).eq]
  have h₉ : ∀ u : E ⊗[ℂ] S, legOp i ρ (star ((1 ⊗ₜ star κ) * R)) (legOp i ρ (κ ⊗ₜ 1) u) =
      legOp i ρ ((κ ⊗ₜ κ) * star R) u := fun u => by
    rw [← Module.End.mul_apply, ← map_mul, h₈]
  rw [← Module.End.mul_apply, h₂, Module.End.mul_apply, h₄, ← Module.End.mul_apply, ← map_mul, h₆,
    h₅, h₉, matrixOp_tmul_one] at h₁
  rw [← star_formOp hi hB hρ, h₁, star_star, formOp_legOp]

end Operators

section Fibre

open CategoryTheory MonoidalCategory MonObj _root_.AGS
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (δ)

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  (ω : C ⥤ D) [ω.Monoidal] {A : C}

/-- The image of a matrix under a monoidal functor. -/
def mapMatrix {X Y : C} (x : X ⟶ Y ⊗ A) : ω.obj X ⟶ ω.obj Y ⊗ ω.obj A :=
  ω.map x ≫ δ ω Y A

/-- The associator under a monoidal functor. -/
theorem map_associator_δ (X Y Z : C) : ω.map (α_ X Y Z).hom ≫ δ ω X (Y ⊗ Z) =
    δ ω (X ⊗ Y) Z ≫ δ ω X Y ▷ ω.obj Z ≫ (α_ _ _ _).hom ≫
      ω.obj X ◁ Functor.LaxMonoidal.μ ω Y Z := by
  have h := Functor.OplaxMonoidal.associativity (F := ω) X Y Z
  rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The image of a product of matrices. -/
theorem mapMatrix_mul [MonObj A] {X Y Z : C} (x : X ⟶ Y ⊗ A) (y : Y ⟶ Z ⊗ A) :
    mapMatrix ω (matrixMul x y) = mapMatrix ω x ≫ mapMatrix ω y ▷ ω.obj A ≫ (α_ _ _ _).hom ≫
      ω.obj Z ◁ (Functor.LaxMonoidal.μ ω A A ≫ ω.map μ[A]) := by
  rw [mapMatrix, matrixMul, Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_right,
    reassoc_of% map_associator_δ ω, ← Functor.OplaxMonoidal.δ_natural_left_assoc]
  simp only [mapMatrix, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The image of a constant matrix. -/
theorem mapMatrix_const [MonObj A] {X Y : C} (f : X ⟶ Y) :
    mapMatrix ω (constMatrix A f) = ω.map f ≫ (ρ_ _).inv ≫ ω.obj Y ◁ (ε ω ≫ ω.map η[A]) := by
  have h : ω.map (ρ_ Y).inv ≫ δ ω Y (𝟙_ C) = (ρ_ _).inv ≫ ω.obj Y ◁ ε ω := by
    rw [Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  rw [mapMatrix, constMatrix, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_right, reassoc_of% h, MonoidalCategory.whiskerLeft_comp]

/-- The image of the product of a matrix with an object. -/
theorem μ_mapMatrix_whiskerLeft (W : C) {X Y : C} (x : X ⟶ Y ⊗ A) :
    Functor.LaxMonoidal.μ ω W X ≫ mapMatrix ω (W ◁ x ≫ (α_ W Y A).inv) =
      ω.obj W ◁ mapMatrix ω x ≫ (α_ _ _ _).inv ≫ Functor.LaxMonoidal.μ ω W Y ▷ ω.obj A := by
  have h : ω.map (α_ W Y A).inv ≫ δ ω (W ⊗ Y) A = δ ω W (Y ⊗ A) ≫ ω.obj W ◁ δ ω Y A ≫
      (α_ _ _ _).inv ≫ Functor.LaxMonoidal.μ ω W Y ▷ ω.obj A := by
    rw [Functor.Monoidal.map_associator_inv]
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [mapMatrix, Functor.map_comp, Category.assoc, h, ← Functor.OplaxMonoidal.δ_natural_right_assoc,
    Functor.Monoidal.μ_δ_assoc, mapMatrix, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The image of an invariant element, as a matrix with one entry. -/
theorem ε_mapMatrix_invariant (x : 𝟙_ C ⟶ A) : ε ω ≫ mapMatrix ω (x ≫ (λ_ A).inv) =
    (ε ω ≫ ω.map x) ≫ (λ_ _).inv ≫ ε ω ▷ ω.obj A := by
  have h : ω.map (λ_ A).inv ≫ δ ω (𝟙_ C) A = (λ_ _).inv ≫ ε ω ▷ ω.obj A := by
    rw [Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  rw [mapMatrix, Functor.map_comp, Category.assoc, h, Category.assoc]

end Fibre

end FurtherTheory.AGS
