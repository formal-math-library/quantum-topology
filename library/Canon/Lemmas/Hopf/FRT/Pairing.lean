/-
The bilinear form on the bialgebra of a solution of the quantum Yang–Baxter equation.
-/
import Canon.Lemmas.Hopf.FRT.YangBaxter
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The pairing of the bialgebra of `R T₁ T₂ = T₂ T₁ R` with itself

If `R` solves the quantum Yang–Baxter equation then there is exactly one bilinear form `r` with
`r (T i j) (T c d) = R (i, c) (j, d)` which is multiplicative in each variable in the sense of a
coquasitriangular structure.

## Main results

* `Bialgebra.IsPairing`: the multiplicativity conditions on a form.
* `Bialgebra.IsPairing.rep`: the matrix representation attached to a comatrix.
* `Bialgebra.IsPairing.ext`: a form is determined on the entries of a generating comatrix.
* `Bialgebra.FRT.exists_pairing`: existence.
-/

open scoped TensorProduct

open Matrix Coalgebra WithConv

universe u v

namespace Bialgebra

variable {k : Type u} [CommRing k]

section Pairing

variable {A : Type v} [Ring A] [Bialgebra k A]

/-- A bilinear form that turns products into convolution products in each variable. -/
structure IsPairing (r : A →ₗ[k] A →ₗ[k] k) : Prop where
  one_left : ∀ l, r 1 l = counit l
  one_right : ∀ h, r h 1 = counit h
  mul_left : ∀ g h l, r (g * h) l = LinearMap.mul' k k (TensorProduct.map (r g) (r h) (comul l))
  mul_right : ∀ h g l,
    r h (l * g) = LinearMap.mul' k k (TensorProduct.map (r.flip g) (r.flip l) (comul h))

variable {r : A →ₗ[k] A →ₗ[k] k}

/-- The representation `x ↦ (r x (X a b))` attached to a comatrix. -/
noncomputable def IsPairing.rep (hr : IsPairing r) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ A} (hX : IsComatrix (k := k) X) : A →ₐ[k] Matrix κ κ k :=
  AlgHom.ofLinearMap
    { toFun := fun x => Matrix.of fun a b => r x (X a b)
      map_add' := fun x y => by ext a b; simp
      map_smul' := fun c x => by ext a b; simp }
    (by ext a b; simp [hr.one_left, hX.counit_apply, Matrix.one_apply])
    (fun x y => by
      ext a b
      simp [hr.mul_left, hX.mul'_map_comul, Matrix.mul_apply])

/-- The entries of the representation given by a pairing and a comatrix. -/
@[simp]
theorem IsPairing.rep_apply (hr : IsPairing r) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix κ κ A} (hX : IsComatrix (k := k) X) (x : A) (a b : κ) :
    hr.rep hX x a b = r x (X a b) := rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι A}

/-- Two pairings that agree on the entries of a generating comatrix are equal. -/
theorem IsPairing.ext {r' : A →ₗ[k] A →ₗ[k] k} (hr : IsPairing r) (hr' : IsPairing r')
    (hT : IsComatrix (k := k) T)
    (hgen : Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) = ⊤)
    (h : ∀ i j c d, r (T i j) (T c d) = r' (T i j) (T c d)) : r = r' := by
  refine LinearMap.ext fun x => LinearMap.ext_on (span_comatrix_eq_top hT hgen
    (fun _ _ _ X => ∀ i j a b, r (T i j) (X a b) = r' (T i j) (X a b)) ?_ h ?_) ?_
  · intro i j a b
    simp [hr.one_right, hr'.one_right]
  · intro κ κ' _ _ _ _ X Y _ _ qX qY i j a b
    simp [mulKron_apply, hr.mul_right, hr'.mul_right, hT.mul'_map_comul, qX, qY]
  · rintro _ ⟨κ, _, _, X, hX, qX, a, b, rfl⟩
    have e : hr.rep hX = hr'.rep hX := AlgHom.ext_of_adjoin_eq_top hgen (by
      rintro _ ⟨p, rfl⟩
      ext c d
      exact qX p.1 p.2 c d)
    exact congrFun (congrFun (DFunLike.congr_fun e x) a) b

end Pairing

namespace FRT

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Matrix (ι × ι) (ι × ι) k}
variable {A : Type u} [Ring A] [Bialgebra k A] {T : Matrix ι ι A}

/-- The matrices of the values `R (i, c) (j, d)` satisfy the relation, by the Yang–Baxter
equation. -/
theorem IsQYBE.isRTT_values (hR : IsQYBE R) :
    IsRTT R (Matrix.of fun i j => (Matrix.of fun c d => R (i, c) (j, d) : Matrix ι ι k)) := by
  intro i j m n
  ext c e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, of_apply, smul_eq_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun d _ => (mul_assoc _ _ _).symm).trans ((hR i j c m n e).trans ?_)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun d _ => by ring

/-- Existence of the pairing of a solution of the quantum Yang–Baxter equation. -/
theorem exists_pairing (h : IsUniversal R T) (hT : IsComatrix (k := k) T) (hR : IsQYBE R) :
    ∃ r : A →ₗ[k] A →ₗ[k] k, IsPairing r ∧ ∀ i j c d, r (T i j) (T c d) = R (i, c) (j, d) := by
  obtain ⟨L, hL⟩ := h.exists_hom _ hR.isRTT_values
  have hLT : ∀ i j c d, L (T i j) c d = R (i, c) (j, d) := fun i j c d => by rw [hL]; rfl
  let ψ : A →ₐ[k] Matrix (ι × ι) (ι × ι) k := kronHom L L
  let ψ' : A →ₐ[k] Matrix (ι × ι) (ι × ι) k :=
    (Matrix.reindexAlgEquiv k k (Equiv.prodComm ι ι)).toAlgHom.comp ψ
  have hψ : ∀ x, R * ψ' x = ψ x * R := by
    intro x
    have hx : x ∈ Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) :=
      h.adjoin_eq_top ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨c, d⟩, rfl⟩ := hx
      ext ⟨i, j⟩ ⟨m, n⟩
      simp only [ψ', ψ, Matrix.mul_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, kronHom_apply,
        hT.mul'_map_comul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Matrix.entryLinearMap_apply, hLT, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      have e := hR c i j d m n
      calc _ = ∑ a, ∑ b, ∑ f, R (i, j) (b, f) * R (c, f) (a, n) * R (a, b) (d, m) := by
            rw [Finset.sum_comm_cycle]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun f _ => ?_
            ring
        _ = ∑ a, ∑ b, ∑ f, R (c, i) (a, b) * R (a, j) (d, f) * R (b, f) (m, n) := e.symm
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    | algebraMap c => simp [Algebra.commutes]
    | add x y _ _ hx hy => simp [Matrix.mul_add, Matrix.add_mul, hx, hy]
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
  let F : Matrix ι ι (WithConv (A →ₗ[k] k))ᵐᵒᵖ := Matrix.of fun c d =>
    MulOpposite.op (toConv (Matrix.entryLinearMap k k c d ∘ₗ L.toLinearMap))
  have hF : IsRTT R F := by
    intro i j m n
    apply MulOpposite.unop_injective
    simp only [F, of_apply, Finset.unop_sum, MulOpposite.unop_smul, MulOpposite.unop_mul,
      MulOpposite.unop_op]
    apply WithConv.ofConv_injective
    apply LinearMap.ext
    intro x
    have e := congrFun (congrFun (hψ x) (i, j)) (m, n)
    simp only [ψ', ψ, Matrix.mul_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, kronHom_apply,
      Fintype.sum_prod_type] at e
    simp only [WithConv.ofConv_sum, WithConv.ofConv_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.convMul_def]
    simp only [LinearMap.comp_apply]
    exact e.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _)
  obtain ⟨Φ, hΦ⟩ := h.exists_hom F hF
  let r : A →ₗ[k] A →ₗ[k] k := LinearMap.flip
    { toFun := fun y => (MulOpposite.unop (Φ y)).ofConv
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hrT : ∀ x c d, r x (T c d) = L x c d := fun x c d => by simp [r, hΦ, F]
  have mulR : ∀ h g l, r h (l * g) =
      LinearMap.mul' k k (TensorProduct.map (r.flip g) (r.flip l) (comul h)) := by
    intro x g l
    simp [r, LinearMap.convMul_def]
  have oneR : ∀ x, r x 1 = counit x := fun x => by simp [r]
  refine ⟨r, ⟨?_, oneR, ?_, mulR⟩, fun i j c d => by rw [hrT, hLT]⟩
  · intro l
    let ev : A →ₐ[k] k := AlgHom.ofLinearMap (r 1) (by simp [oneR])
      (fun a b => by simp [mulR, Algebra.TensorProduct.one_def, mul_comm])
    refine DFunLike.congr_fun (h.hom_ext (f := ev) (g := counitAlgHom k A) fun i j => ?_) l
    simp [ev, hrT, hT.counit_apply, Matrix.one_apply]
  · intro g x l
    let Q : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Matrix κ κ A → Prop :=
      fun κ _ _ X => ∃ ρ : A →ₐ[k] Matrix κ κ k, ∀ z a b, ρ z a b = r z (X a b)
    have hmul : ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
        (X : Matrix κ κ A) (Y : Matrix κ' κ' A), IsComatrix (k := k) X → IsComatrix (k := k) Y →
          Q κ X → Q κ' Y → Q (κ × κ') (mulKron X Y) := by
      rintro κ κ' _ _ _ _ X Y _ _ ⟨ρ, hρ⟩ ⟨σ, hσ⟩
      refine ⟨(Matrix.reindexAlgEquiv k k (Equiv.prodComm κ' κ)).toAlgHom.comp (kronHom σ ρ),
        fun z a b => ?_⟩
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv,
        Matrix.reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        kronHom_apply, mulKron_apply, mulR]
      congr 2
      congr 1 <;> ext w
      · exact hσ w a.2 b.2
      · exact hρ w a.1 b.1
    refine LinearMap.congr_fun (LinearMap.ext_on (f := r (g * x))
      (g := LinearMap.mul' k k ∘ₗ TensorProduct.map (r g) (r x) ∘ₗ comul) (span_comatrix_eq_top hT
      h.adjoin_eq_top Q
      ⟨(Algebra.ofId k (Matrix Unit Unit k)).comp (counitAlgHom k A), fun z a b => by
        simp [oneR, Matrix.algebraMap_matrix_apply]⟩ ⟨L, fun z a b => (hrT z a b).symm⟩ hmul) ?_) l
    rintro _ ⟨κ, _, _, X, hX, ⟨ρ, hρ⟩, a, b, rfl⟩
    simp [hX.mul'_map_comul, ← hρ, Matrix.mul_apply]

end FRT

end Bialgebra
