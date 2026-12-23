/-
The gauge algebra, the link representations and the Clebsch–Gordan maps of the links, computed
from the local data of a lattice gauge theory.
-/
import Canon.Hopf.LatticeAlgebra
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.GaugeData.Basic

/-!
# The gauge algebra of a lattice gauge theory in terms of its local data

* `Hopf.LatticeAlgebra.gaugeComul_single`: the coproduct on the factor of one vertex.
* `Hopf.LatticeAlgebra.GaugeData.edgeRep_single_source`, `edgeRep_single_target`,
  `edgeRep_single_of_ne`: the link representation on the factors of the vertices.
* `Hopf.LatticeAlgebra.GaugeData.edgeCg_intertwine`: the map `C^a(IJ|K)^i` intertwines
  `τ^{I,i} ⊠ τ^{J,i}` with `τ^{K,i}`, the equation (3.17) of the source.
* `Hopf.LatticeAlgebra.GaugeData.univR_mul_gaugeComul`: `R Δ = Δ′ R` in the gauge algebra.
-/

open TensorProduct Coalgebra
open scoped Kronecker

noncomputable section

namespace Hopf.LatticeAlgebra

variable {S : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]

variable [∀ x, HopfAlgebra ℂ (G x)]

/-- On the factor of a vertex the coproduct of the gauge algebra is the local coproduct. -/
theorem gaugeComul_single (x : S) (a : G x) :
    gaugeComul G (PiTensorProduct.singleAlgHom x a) =
      Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom x) (PiTensorProduct.singleAlgHom x)
        (comul a) :=
  liftCommuting_single _ _ x a

namespace GaugeData

variable {L ι : Type*} {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (D : GaugeData G n) (Γ : Combinatorics.CiliatedLinkGraph S L)

/-- At the source of a link the link representation is the contragredient on the first index. -/
theorem edgeRep_single_source (i : L) (I : ι) (a : G (Γ.target (Γ.reverse i))) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom (Γ.target (Γ.reverse i)) a) =
      (D.rep _ I (HopfAlgebra.antipode ℂ a)).transpose ⊗ₖ (1 : Matrix (n I) (n I) ℂ) := by
  refine (liftCommuting_single _ _ _ a).trans ?_
  rw [linkFactor, if_pos rfl, AlgHom.comp_apply, kronLeft_apply,
    contragredient_apply]

/-- At the target of a link the link representation is `τ_y^I` on the second index. -/
theorem edgeRep_single_target (i : L) (I : ι) (hi : Γ.target (Γ.reverse i) ≠ Γ.target i)
    (a : G (Γ.target i)) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom (Γ.target i) a) =
      (1 : Matrix (n I) (n I) ℂ) ⊗ₖ D.rep _ I a := by
  refine (liftCommuting_single _ _ _ a).trans ?_
  rw [linkFactor, if_neg hi.symm, if_pos rfl, AlgHom.comp_apply,
    kronRight_apply]

/-- Away from the ends of a link the link representation is the counit. -/
theorem edgeRep_single_of_ne (i : L) (I : ι) {z : S} (hs : z ≠ Γ.target (Γ.reverse i))
    (ht : z ≠ Γ.target i) (a : G z) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom z a) =
      counit (R := ℂ) a • (1 : Matrix (n I × n I) (n I × n I) ℂ) := by
  refine (liftCommuting_single _ _ _ a).trans ?_
  rw [linkFactor, if_neg hs, if_neg ht, AlgHom.comp_apply,
    Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rfl

variable {I J K : ι}

/-- The rearrangement `((a₁, a₂), (b₁, b₂)) ↦ ((a₁, b₁), (a₂, b₂))` of the indices of two links. -/
abbrev swapIndex (m p : Type*) : (m × m) × (p × p) ≃ (m × p) × (m × p) :=
  Equiv.prodProdProdComm m m p p

omit [Fintype S] [DecidableEq S] in
/-- `C^a(IJ|K)^i` is the Kronecker product of `ᵗ(C_x*)` and `C_y`. -/
theorem edgeCg_eq (i : L) (a : Fin (D.mult I J K)) :
    D.edgeCg Γ i I J K a =
      ((D.cg (Γ.target (Γ.reverse i)) I J K a).conjTranspose.transpose ⊗ₖ
        D.cg (Γ.target i) I J K a).submatrix id (swapIndex (n I) (n J)) := by
  ext γ x
  simp [edgeCg, mul_comm]

/-- A matrix equation between Kronecker products passes to the rearranged indices. -/
theorem submatrix_swap_mul {m p q : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix (q × q) ((m × p) × (m × p)) ℂ) (M : Matrix ((m × p) × (m × p)) ((m × p) × (m × p)) ℂ) :
    A.submatrix id (swapIndex m p) * M.submatrix (swapIndex m p) (swapIndex m p) =
      (A * M).submatrix id (swapIndex m p) :=
  Matrix.submatrix_mul_equiv A M id (swapIndex m p) _

/-- The map `C^a(IJ|K)^i` intertwines the tensor product of `τ^{I,i}` and `τ^{J,i}` with
`τ^{K,i}`. -/
theorem edgeCg_intertwine (hΓ : ∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) (i : L)
    (a : Fin (D.mult I J K)) (ξ : ⨂[ℂ] x, G x) :
    D.edgeRep Γ i K ξ * D.edgeCg Γ i I J K a =
      D.edgeCg Γ i I J K a *
        tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ i J) (gaugeComul G ξ) := by
  set T := (tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ i J)).comp (gaugeComul G) with hT
  let P : Subalgebra ℂ (⨂[ℂ] x, G x) :=
    { carrier := {ξ | D.edgeRep Γ i K ξ * D.edgeCg Γ i I J K a = D.edgeCg Γ i I J K a * T ξ}
      mul_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        rw [map_mul, map_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]
      one_mem' := by simp
      add_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hb, hc]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one] }
  suffices h : P = ⊤ from (h ▸ Algebra.mem_top : ξ ∈ P)
  refine eq_top_of_single_mem P fun z b => ?_
  change D.edgeRep Γ i K (PiTensorProduct.singleAlgHom z b) * _ = _ * T _
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset (comul (R := ℂ) b)
  have hTb : T (PiTensorProduct.singleAlgHom z b) = ∑ u ∈ t,
      D.edgeRep Γ i I (PiTensorProduct.singleAlgHom z u.1) ⊗ₖ
        D.edgeRep Γ i J (PiTensorProduct.singleAlgHom z u.2) := by
    rw [hT, AlgHom.comp_apply, gaugeComul_single, ht, map_sum, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, tensorMatrix_tmul]
  have hkron : ∀ (A A' : Matrix (n I) (n I) ℂ) (B B' : Matrix (n J) (n J) ℂ),
      (A ⊗ₖ A') ⊗ₖ (B ⊗ₖ B') =
        ((A ⊗ₖ B) ⊗ₖ (A' ⊗ₖ B')).submatrix (swapIndex (n I) (n J)) (swapIndex (n I) (n J)) := by
    intro A A' B B'
    ext ⟨⟨x₁, x₂⟩, x₃, x₄⟩ ⟨⟨y₁, y₂⟩, y₃, y₄⟩
    simp [swapIndex]
    ring
  have hsub : ∀ (M : Matrix (n K × n K) (n K × n K) ℂ)
      (A : Matrix (n K × n K) ((n I × n J) × (n I × n J)) ℂ),
      M * A.submatrix id (swapIndex (n I) (n J)) =
        (M * A).submatrix id (swapIndex (n I) (n J)) := by
    intro M A
    ext x y
    simp [Matrix.mul_apply]
  rw [edgeCg_eq, hTb, Matrix.mul_sum, hsub]
  rcases eq_or_ne z (Γ.target (Γ.reverse i)) with rfl | hs
  · simp only [edgeRep_single_source, hkron, Matrix.one_kronecker_one, submatrix_swap_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.transpose_mul]
    rw [D.cg_adjoint, comul_antipode, ht]
    simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul, tensorMatrix_tmul,
      Matrix.transpose_mul, Matrix.transpose_sum, ← Matrix.kroneckerMap_transpose, Matrix.mul_sum]
    ext x y
    simp [Matrix.sum_apply, Finset.sum_mul]
  · rcases eq_or_ne z (Γ.target i) with rfl | htz
    · simp only [edgeRep_single_target _ _ _ _ (hΓ i), hkron, Matrix.one_kronecker_one,
        submatrix_swap_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [D.cg_intertwine, ht]
      simp only [map_sum, tensorMatrix_tmul, Matrix.mul_sum]
      ext x y
      simp [Matrix.sum_apply, Finset.mul_sum]
    · have hε : ∑ u ∈ t, counit (R := ℂ) u.2 * counit (R := ℂ) u.1 = counit (R := ℂ) b := by
        have h := congrArg (TensorProduct.lid ℂ (G z)) (rTensor_counit_comul (R := ℂ) b)
        rw [ht] at h
        simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, one_smul] at h
        rw [← h, map_sum]
        simp [mul_comm]
      simp only [edgeRep_single_of_ne _ _ _ _ hs htz, Matrix.smul_kronecker, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, ← Finset.sum_smul, hε, Matrix.submatrix_smul, Pi.smul_apply]

/-- The R-matrix of the gauge algebra intertwines its coproduct with the opposite one. -/
theorem univR_mul_gaugeComul (ξ : ⨂[ℂ] x, G x) :
    D.univR * gaugeComul G ξ =
      Algebra.TensorProduct.comm ℂ _ _ (gaugeComul G ξ) * D.univR := by
  let T := ((Algebra.TensorProduct.comm ℂ (⨂[ℂ] x, G x) (⨂[ℂ] x, G x)).toAlgHom).comp (gaugeComul G)
  let P : Subalgebra ℂ (⨂[ℂ] x, G x) :=
    { carrier := {ξ | D.univR * gaugeComul G ξ = T ξ * D.univR}
      mul_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        rw [map_mul, map_mul, ← mul_assoc, hb, mul_assoc, hc, mul_assoc]
      one_mem' := by simp
      add_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        rw [map_add, map_add, mul_add, add_mul, hb, hc]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        exact (Algebra.commutes r D.univR).symm }
  suffices h : P = ⊤ from (h ▸ Algebra.mem_top : ξ ∈ P)
  refine eq_top_of_single_mem P fun z a => ?_
  set F := fun x => Algebra.TensorProduct.map (PiTensorProduct.singleAlgHom (R := ℂ) (A := G) x)
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := G) x) with hF
  have hflip : ∀ u : G z ⊗[ℂ] G z,
      Algebra.TensorProduct.comm ℂ _ _ (F z u) = F z (TensorProduct.comm ℂ (G z) (G z) u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [hF]
  change D.univR * gaugeComul G (PiTensorProduct.singleAlgHom z a) =
    Algebra.TensorProduct.comm ℂ _ _ (gaugeComul G (PiTensorProduct.singleAlgHom z a)) * D.univR
  rw [gaugeComul_single, hflip, univR,
    ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ z) _
      fun _ _ _ _ h => commute_map_map (commute_singleAlgHom h) (commute_singleAlgHom h) _ _]
  have hrest : ∀ u : G z ⊗[ℂ] G z, Commute (F z u)
      ((Finset.univ.erase z).noncommProd (fun x => F x (D.rMatrix x))
        fun _ _ _ _ h => commute_map_map (commute_singleAlgHom h) (commute_singleAlgHom h) _ _) :=
    fun u => Finset.noncommProd_commute _ _ _ _ fun x hx =>
      commute_map_map (commute_singleAlgHom (Finset.ne_of_mem_erase hx).symm)
        (commute_singleAlgHom (Finset.ne_of_mem_erase hx).symm) _ _
  rw [mul_assoc, ← (hrest _).eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    (D.isUniversal z).mul_comul]

end GaugeData

section Coefficients

variable {L ι : Type*} {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (Γ : Combinatorics.CiliatedLinkGraph S L) (D : GaugeData G n)

/-- On the factor of a vertex `(τ^{I,i}_{βα} ⊗ id) Δ` takes the coefficients of the link
representation on that factor. -/
theorem coeffComul_single (i : L) (I : ι) (β α : n I × n I) (z : S) (a : G z) {κ : Type*}
    {t : Finset κ} {l r : κ → G z} (h : comul (R := ℂ) a = ∑ u ∈ t, l u ⊗ₜ[ℂ] r u) :
    coeffComul Γ D i I β α (PiTensorProduct.singleAlgHom z a) =
      ∑ u ∈ t, D.edgeRep Γ i I (PiTensorProduct.singleAlgHom z (l u)) β α •
        PiTensorProduct.singleAlgHom z (r u) := by
  simp only [coeffComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaugeComul_single, h,
    map_sum, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, Matrix.entryLinearMap_apply]

/-- On a product `(τ^{I,i}_{βα} ⊗ id) Δ` is computed by matrix multiplication. -/
theorem coeffComul_mul (i : L) (I : ι) (β α : n I × n I) (ξ η : ⨂[ℂ] x, G x) :
    coeffComul Γ D i I β α (ξ * η) =
      ∑ γ, coeffComul Γ D i I β γ ξ * coeffComul Γ D i I γ α η := by
  simp only [coeffComul, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
  generalize gaugeComul G ξ = u
  generalize gaugeComul G η = v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂, Finset.sum_add_distrib]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂, Finset.sum_add_distrib]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, Matrix.mul_apply, Finset.sum_smul, smul_smul,
        mul_comm]

/-- `(τ^{I,i}_{βα} ⊗ id) Δ` of the unit is the unit matrix. -/
theorem coeffComul_one (i : L) (I : ι) (β α : n I × n I) :
    coeffComul Γ D i I β α 1 = (1 : Matrix (n I × n I) (n I × n I) ℂ) β α • 1 := by
  simp [coeffComul, Algebra.TensorProduct.one_def]

/-- Covariance holds for all elements of the gauge algebra once it holds on the factor of every
vertex. -/
theorem covariant_of_single {B : Type*} [Ring B] [Algebra ℂ B] (φ : (⨂[ℂ] x, G x) →ₐ[ℂ] B)
    (i : L) (I : ι) (u : n I × n I → B)
    (h : ∀ z (a : G z) α, φ (PiTensorProduct.singleAlgHom z a) * u α =
      ∑ β, u β * φ (coeffComul Γ D i I β α (PiTensorProduct.singleAlgHom z a)))
    (ξ : ⨂[ℂ] x, G x) (α : n I × n I) :
    φ ξ * u α = ∑ β, u β * φ (coeffComul Γ D i I β α ξ) := by
  let P : Subalgebra ℂ (⨂[ℂ] x, G x) :=
    { carrier := {ξ | ∀ α, φ ξ * u α = ∑ β, u β * φ (coeffComul Γ D i I β α ξ)}
      mul_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        intro α
        rw [map_mul, mul_assoc, hc, Finset.mul_sum]
        simp only [← mul_assoc, hb, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, ← coeffComul_mul]
      one_mem' := fun α => by
        simp [coeffComul_one, Matrix.one_apply, ite_smul, apply_ite φ, Finset.sum_ite_eq']
      add_mem' := fun {b c} hb hc => by
        simp only [Set.mem_ofPred_eq] at hb hc ⊢
        intro α
        simp only [map_add, add_mul, mul_add, hb, hc, Finset.sum_add_distrib]
      zero_mem' := fun α => by simp
      algebraMap_mem' := fun c α => by
        simp [Algebra.algebraMap_eq_smul_one, coeffComul_one, Matrix.one_apply, ite_smul,
          apply_ite φ, Finset.sum_ite_eq'] }
  suffices hP : P = ⊤ from (hP ▸ Algebra.mem_top : ξ ∈ P) α
  exact eq_top_of_single_mem P fun z a α => h z a α

/-- The exchange coefficients are the entries of the product over the vertices of the local
matrices. -/
theorem braidCoeff_eq (i j : L) (I J : ι) (δ α : n I × n I) (γ β : n J × n J) :
    braidCoeff Γ D i j I J δ α γ β =
      tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J)
        (Finset.univ.noncommProd (fun x => Algebra.TensorProduct.map
          (PiTensorProduct.singleAlgHom x) (PiTensorProduct.singleAlgHom x) (D.rMatrix x))
          fun _ _ _ _ h => commute_map_map (commute_singleAlgHom h) (commute_singleAlgHom h) _ _)
        (δ, γ) (α, β) :=
  rfl

/-- If every local R-matrix is `1` then the exchange coefficients are those of the identity. -/
theorem braidCoeff_of_rMatrix_one (h : ∀ x, D.rMatrix x = 1) (i j : L) (I J : ι)
    (δ α : n I × n I) (γ β : n J × n J) :
    braidCoeff Γ D i j I J δ α γ β = if δ = α ∧ γ = β then 1 else 0 := by
  have hR : D.univR = 1 := by
    rw [GaugeData.univR]
    exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun x _ => by rw [h, map_one]).trans (one_pow _)
  simp [braidCoeff, hR, Matrix.one_apply, Prod.ext_iff]

end Coefficients

end Hopf.LatticeAlgebra
