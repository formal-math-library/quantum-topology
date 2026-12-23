import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulExactness
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Vector spaces with exterior generators

On a vector space `Λ ⊗ V`, for an exterior algebra `Λ`, the generators of `Λ` act by multiplications
and contractions, and the degree of `Λ` gives a decomposition into parts.

## Main definitions

* `FurtherTheory.exteriorPart`: the part of some degree of an element of `Λ`.
* `FurtherTheory.mulGen`, `FurtherTheory.conGen`: the multiplications and contractions.

## Main results

* `FurtherTheory.isExteriorFamily_gens`: the relations of the multiplications and contractions.
* `FurtherTheory.exists_gens_one_eq`: the vectors that all contractions kill have degree zero.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open scoped TensorProduct

namespace FurtherTheory

section Exterior

variable {ι : Type} [Fintype ι]

/-- The part of degree `k` of an element of the exterior algebra. -/
def exteriorPart (ι : Type) [Fintype ι] (k : ℕ) : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ)) :=
  GradedAlgebra.proj (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) k

theorem exteriorPart_of_mem {j : ℕ} {ω : ExteriorAlgebra ℂ (ι → ℂ)} (hω : ω ∈ ⋀[ℂ]^j (ι → ℂ))
    (k : ℕ) : exteriorPart ι k ω = if k = j then ω else 0 := by
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) hω
  · exact DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) hω (Ne.symm h)

theorem exteriorPart_mem (k : ℕ) (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    exteriorPart ι k ω ∈ ⋀[ℂ]^k (ι → ℂ) :=
  SetLike.coe_mem _

theorem sum_exteriorPart (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), exteriorPart ι k ω = ω := by
  classical
  have h := DirectSum.sum_support_decompose (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) ω
  refine Eq.trans (Finset.sum_subset ?_ ?_).symm h
  · intro k hk
    by_contra hk'
    have h0 : Module.finrank ℂ (⋀[ℂ]^k (ι → ℂ)) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.choose_eq_zero_of_lt]
      simpa using hk'
    have := Module.finrank_zero_iff.1 h0
    exact (DFinsupp.mem_support_iff.1 hk) (Subsingleton.elim _ _)
  · intro k _ hk
    exact congrArg Subtype.val (by simpa using hk)

theorem exteriorPart_ι_mul (k : ℕ) (x : ι → ℂ) (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    exteriorPart ι (k + 1) (ExteriorAlgebra.ι ℂ x * ω) =
      ExteriorAlgebra.ι ℂ x * exteriorPart ι k ω :=
  (DirectSum.coe_decompose_mul_of_left_mem_of_le (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) (n := k + 1) (i := 1)
    (by simp [ExteriorAlgebra.exteriorPower]) (Nat.le_add_left 1 k))

theorem exteriorPart_zero_ι_mul (x : ι → ℂ) (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    exteriorPart ι 0 (ExteriorAlgebra.ι ℂ x * ω) = 0 :=
  (DirectSum.coe_decompose_mul_of_left_mem_of_not_le (fun i : ℕ => ⋀[ℂ]^i (ι → ℂ)) (n := 0) (i := 1)
    (by simp [ExteriorAlgebra.exteriorPower]) (by simp))

section Map

variable {s : ExteriorAlgebra ℂ (ι → ℂ) →ₐ[ℂ] ExteriorAlgebra ℂ (ι → ℂ)}

theorem map_exteriorPart {θ : (ι → ℂ) → ι → ℂ}
    (hs : ∀ x, s (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ (θ x)) (k : ℕ)
    (ω : ExteriorAlgebra ℂ (ι → ℂ)) : s (exteriorPart ι k ω) = exteriorPart ι k (s ω) := by
  induction ω using CliffordAlgebra.left_induction generalizing k with
  | algebraMap r =>
    have h : algebraMap ℂ (ExteriorAlgebra ℂ (ι → ℂ)) r ∈ ⋀[ℂ]^0 (ι → ℂ) := by
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.mem_one.2 ⟨r, rfl⟩
    rw [AlgHom.commutes, exteriorPart_of_mem h]
    split_ifs <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul ω x h =>
    have e : ∀ ω, s (ExteriorAlgebra.ι ℂ x * ω) = ExteriorAlgebra.ι ℂ (θ x) * s ω := fun ω => by
      rw [map_mul, hs]
    rw [show CliffordAlgebra.ι _ x = ExteriorAlgebra.ι ℂ x from rfl, e]
    cases k with
    | zero => rw [exteriorPart_zero_ι_mul, exteriorPart_zero_ι_mul, map_zero]
    | succ k => rw [exteriorPart_ι_mul, exteriorPart_ι_mul, e, h]

variable [DecidableEq ι]

/-- The contraction with a coordinate is an antiderivation. -/
theorem contract_ι_mul (k : ι) (x : ι → ℂ) (ω : ExteriorAlgebra ℂ (ι → ℂ)) :
    exteriorPair (0, Pi.single k 1) (ExteriorAlgebra.ι ℂ x * ω) =
      x k • ω - ExteriorAlgebra.ι ℂ x * exteriorPair (0, Pi.single k 1) ω := by
  have e : ∀ ω, exteriorPair (x, 0) ω = ExteriorAlgebra.ι ℂ x * ω := fun ω => by
    simp [exteriorPair_apply]
  rw [← e, ← e]
  refine (pair_anticomm (γ := exteriorPair (R := ℂ) (ι := ι)) exteriorPair_exteriorPair
    _ _ ω).trans ?_
  simp [Pi.single_apply]

/-- The contraction with a coordinate, after an algebra map that rescales the generators. -/
theorem map_contract {c : ι → ℂˣ}
    (hs : ∀ x, s (ExteriorAlgebra.ι ℂ x) = ExteriorAlgebra.ι ℂ fun k => c k * x k) (k : ι)
    (ω : ExteriorAlgebra ℂ (ι → ℂ)) : s (exteriorPair (0, Pi.single k 1) ω) =
      (((c k)⁻¹ : ℂˣ) : ℂ) • exteriorPair (0, Pi.single k 1) (s ω) := by
  induction ω using CliffordAlgebra.left_induction with
  | algebraMap r => simp [exteriorPair_apply, CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | ι_mul ω x h =>
    have e : ∀ ω, s (ExteriorAlgebra.ι ℂ x * ω) =
        (ExteriorAlgebra.ι ℂ fun k => c k * x k) * s ω := fun ω => by rw [map_mul, hs]
    rw [show CliffordAlgebra.ι _ x = ExteriorAlgebra.ι ℂ x from rfl, e, contract_ι_mul,
      contract_ι_mul, map_sub, _root_.map_smul, e, h, smul_sub, smul_smul, ← mul_assoc,
      Units.inv_mul, one_mul, mul_smul_comm]

end Map

/-- The elements with values in a vector space that all contractions kill have degree zero. -/
theorem exists_one_tmul_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    {q : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V}
    (h : ∀ y : ι → ℂ, (exteriorPair (0, y)).rTensor V q = 0) : ∃ v : V, 1 ⊗ₜ v = q := by
  let b := Module.Basis.ofVectorSpace ℂ V
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b q
  have hc : ∀ k, ∃ r, algebraMap ℂ _ r = c k := fun k => exists_algebraMap_eq fun y => by
    have e := h y
    rw [Finsupp.sum, map_sum] at e
    simp only [LinearMap.rTensor_tmul] at e
    have e' := TensorProduct.sum_tmul_basis_right_eq_zero b
      (c.mapRange (exteriorPair (0, y)) (map_zero _))
      ((Finsupp.sum_mapRange_index (h := fun k m => m ⊗ₜ[ℂ] b k)
        fun _ => TensorProduct.zero_tmul _ _).trans e)
    exact (Finsupp.mapRange_apply (hf := map_zero _)).symm.trans (DFunLike.congr_fun e' k)
  choose r hr using hc
  refine ⟨c.sum fun k _ => r k • b k, ?_⟩
  rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end Exterior

section Gens

variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An operator of the exterior algebra acts on a vector space with exterior generators. -/
def onGens (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W)
    (f : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ))) : Module.End ℂ W :=
  gens.toLinearMap ∘ₗ f.rTensor V ∘ₗ gens.symm.toLinearMap

@[simp] theorem onGens_apply (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W)
    (f : Module.End ℂ (ExteriorAlgebra ℂ (ι → ℂ))) (ω : ExteriorAlgebra ℂ (ι → ℂ)) (v : V) :
    onGens gens f (gens (ω ⊗ₜ v)) = gens (f ω ⊗ₜ v) := by
  simp [onGens]

open Classical in
/-- The multiplication with a generator. -/
def mulGen (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W) (k : ι) : Module.End ℂ W :=
  onGens gens (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single k 1)))

variable {gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W}

theorem gens_ext {X : Type*} [AddCommGroup X] [Module ℂ X] {f g : W →ₗ[ℂ] X}
    (h : ∀ ω v, f (gens (ω ⊗ₜ v)) = g (gens (ω ⊗ₜ v))) : f = g :=
  LinearMap.ext fun w => by
    obtain ⟨q, rfl⟩ := gens.surjective w
    exact LinearMap.congr_fun (f := f ∘ₗ gens.toLinearMap) (g := g ∘ₗ gens.toLinearMap)
      (TensorProduct.ext' h) q

variable [Fintype ι]

open Classical in
/-- The contraction with a generator. -/
def conGen (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] W) (k : ι) : Module.End ℂ W :=
  onGens gens (exteriorPair (0, Pi.single k 1))

theorem sum_smul_mulGen (x : ι → ℂ) (w : W) : ∑ k, x k • mulGen gens k w =
    onGens gens (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)) w := by
  classical
  have e : ExteriorAlgebra.ι ℂ x = ∑ k, x k • ExteriorAlgebra.ι ℂ (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h := LinearMap.congr_fun (g := onGens gens (LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ x)))
    (gens_ext (gens := gens) (f := ∑ k, x k • mulGen gens k) fun ω v => by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, mulGen, onGens_apply,
        LinearMap.mulLeft_apply, e, Finset.sum_mul, TensorProduct.sum_tmul, map_sum,
        smul_mul_assoc, ← TensorProduct.smul_tmul', map_smul]) w
  rw [← h, LinearMap.sum_apply]
  rfl

/-- The vectors that all contractions kill have degree zero. -/
theorem exists_gens_one_eq {w : W} (h : ∀ k, conGen gens k w = 0) : ∃ v, gens (1 ⊗ₜ v) = w := by
  classical
  obtain ⟨q, rfl⟩ := gens.surjective w
  have h' : ∀ k, (exteriorPair (0, Pi.single k 1)).rTensor V q = 0 := fun k =>
    gens.injective (by simpa [conGen, onGens] using h k)
  obtain ⟨v, hv⟩ := exists_one_tmul_eq (q := q) fun y => by
    have e : ((0 : ι → ℂ), y) = ∑ k, y k • ((0 : ι → ℂ), Pi.single k (1 : ℂ)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using pi_eq_sum_univ' y)
    refine (congrArg (fun u => (LinearMap.rTensorHom V ∘ₗ exteriorPair) u q) e).trans ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [map_smul, LinearMap.smul_apply]
      exact (congrArg (y k • ·) (h' k)).trans (smul_zero _)
  exact ⟨v, congrArg gens hv⟩

/-! ### The part of some degree -/

theorem part_part (k l : ℕ) (w : W) :
    onGens gens (exteriorPart ι k) (onGens gens (exteriorPart ι l) w) =
      if k = l then onGens gens (exteriorPart ι l) w else 0 := by
  refine (LinearMap.congr_fun (g := if k = l then onGens gens (exteriorPart ι l) else 0) (gens_ext
    (gens := gens) (f := onGens gens _ ∘ₗ onGens gens _) fun ω v => ?_) w).trans ?_
  · rw [LinearMap.comp_apply, onGens_apply, onGens_apply,
      exteriorPart_of_mem (exteriorPart_mem l ω)]
    split_ifs <;> simp
  · split_ifs <;> rfl

theorem sum_part (w : W) :
    ∑ k ∈ Finset.range (Fintype.card ι + 1), onGens gens (exteriorPart ι k) w = w := by
  have h := LinearMap.congr_fun (g := LinearMap.id) (gens_ext (gens := gens)
    (f := ∑ k ∈ Finset.range (Fintype.card ι + 1), onGens gens (exteriorPart ι k)) fun ω v => by
      simp only [LinearMap.sum_apply, onGens_apply, ← map_sum, ← TensorProduct.sum_tmul,
        sum_exteriorPart, LinearMap.id_apply]) w
  rwa [LinearMap.sum_apply] at h

theorem part_of_mem {k l : ℕ} (h : k ≤ l) {x : W} (hx : x ∈ exteriorLT gens k) :
    onGens gens (exteriorPart ι l) x = 0 := by
  refine (Submodule.span_le.2 ?_ : exteriorLT gens k ≤ LinearMap.ker (onGens gens _)) hx
  rintro _ ⟨j, hj, ω, hω, v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, onGens_apply, exteriorPart_of_mem hω,
    if_neg (hj.trans_le h).ne', TensorProduct.zero_tmul, map_zero]

theorem part_one (k : ℕ) (v : V) : onGens gens (exteriorPart ι k) (gens (1 ⊗ₜ v)) =
    if k = 0 then gens (1 ⊗ₜ v) else 0 := by
  have h : (1 : ExteriorAlgebra ℂ (ι → ℂ)) ∈ ⋀[ℂ]^0 (ι → ℂ) := by
    rw [ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.one_le.1 le_rfl
  rw [onGens_apply, exteriorPart_of_mem h]
  split_ifs <;> simp

theorem part_succ_mulGen (k : ℕ) (j : ι) (w : W) :
    onGens gens (exteriorPart ι (k + 1)) (mulGen gens j w) =
      mulGen gens j (onGens gens (exteriorPart ι k) w) :=
  LinearMap.congr_fun (g := mulGen gens j ∘ₗ onGens gens _) (gens_ext (gens := gens)
    (f := onGens gens _ ∘ₗ mulGen gens j) fun ω v => by
      simp only [LinearMap.comp_apply, mulGen, onGens_apply, LinearMap.mulLeft_apply,
        exteriorPart_ι_mul]) w

theorem part_zero_mulGen (j : ι) (w : W) :
    onGens gens (exteriorPart ι 0) (mulGen gens j w) = 0 :=
  LinearMap.congr_fun (g := 0) (gens_ext (gens := gens)
    (f := onGens gens _ ∘ₗ mulGen gens j) fun ω v => by
      simp only [LinearMap.comp_apply, mulGen, onGens_apply, LinearMap.mulLeft_apply,
        exteriorPart_zero_ι_mul, TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]) w

/-! ### Group actions and signs -/

variable {n ℓ : ℕ} {G : Type} [Group G] {ρ₀ : Representation ℂ (EquivGroup G n ℓ) V}
  {σ₀ : V →ₗ[ℂ] V} {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {χ : ι → EquivGroup G n ℓ →* ℂˣ}

theorem rep_part (hρ : ∀ h ω v, ρ h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
      (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ ρ₀ h v)) (h : EquivGroup G n ℓ) (k : ℕ)
    (w : W) : ρ h (onGens gens (exteriorPart ι k) w) = onGens gens (exteriorPart ι k) (ρ h w) :=
  LinearMap.congr_fun (g := onGens gens _ ∘ₗ ρ h) (gens_ext (gens := gens)
    (f := ρ h ∘ₗ onGens gens _) fun ω v => by
      have e := map_exteriorPart (s := ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun k =>
        (χ k h : ℂ))) (fun x => ExteriorAlgebra.map_apply_ι _ x) k ω
      simp only [LinearMap.comp_apply, onGens_apply, hρ, e]) w

theorem sign_part (hσ : ∀ ω v, σ (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ σ₀ v))
    (k : ℕ) (w : W) : σ (onGens gens (exteriorPart ι k) w) =
      onGens gens (exteriorPart ι k) (σ w) :=
  LinearMap.congr_fun (g := onGens gens _ ∘ₗ σ) (gens_ext (gens := gens)
    (f := σ ∘ₗ onGens gens _) fun ω v => by
      have e := map_exteriorPart (ι := ι) (s := CliffordAlgebra.involute)
        (fun x => (CliffordAlgebra.involute_ι x).trans (map_neg _ x).symm) k ω
      simp only [LinearMap.comp_apply, onGens_apply, hσ, e]) w

/-- The multiplications and contractions of the generators. -/
theorem isExteriorFamily_gens (hρ : ∀ h ω v, ρ h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
      (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ ρ₀ h v))
    (hσ : ∀ ω v, σ (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ σ₀ v)) :
    IsExteriorFamily ρ σ (fun k s => χ k (strongIncl G n ℓ s)) (mulGen gens) (conGen gens) where
  mul_mul k l := LinearMap.congr_fun (g := -(mulGen gens l ∘ₗ mulGen gens k)) <|
    gens_ext (gens := gens) (f := mulGen gens k ∘ₗ mulGen gens l) fun ω v => by
      classical
      have h := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single k 1 : ι → ℂ) (Pi.single l 1)
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulGen, onGens_apply,
        LinearMap.mulLeft_apply, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul,
        TensorProduct.neg_tmul, map_neg]
  con_con k l := LinearMap.congr_fun (g := -(conGen gens l ∘ₗ conGen gens k)) <|
    gens_ext (gens := gens) (f := conGen gens k ∘ₗ conGen gens l) fun ω v => by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, conGen, onGens_apply]
      rw [killed_anticomm (γ := exteriorPair (R := ℂ) (ι := ι)) exteriorPair_exteriorPair,
        TensorProduct.neg_tmul, map_neg]
  con_mul_self k := LinearMap.congr_fun (g := LinearMap.id - mulGen gens k ∘ₗ conGen gens k) <|
    gens_ext (gens := gens) (f := conGen gens k ∘ₗ mulGen gens k) fun ω v => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, mulGen, conGen,
        onGens_apply, LinearMap.mulLeft_apply, contract_ι_mul, Pi.single_eq_same, one_smul,
        TensorProduct.sub_tmul, map_sub]
  con_mul k l hkl := LinearMap.congr_fun (g := -(mulGen gens l ∘ₗ conGen gens k)) <|
    gens_ext (gens := gens) (f := conGen gens k ∘ₗ mulGen gens l) fun ω v => by
      classical
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulGen, conGen, onGens_apply,
        LinearMap.mulLeft_apply, contract_ι_mul, Pi.single_eq_of_ne hkl, zero_smul, zero_sub,
        TensorProduct.neg_tmul, map_neg]
  sign_mul k := LinearMap.congr_fun (g := -(mulGen gens k ∘ₗ σ)) <|
    gens_ext (gens := gens) (f := σ ∘ₗ mulGen gens k) fun ω v => by
      classical
      have h : CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ (Pi.single k 1 : ι → ℂ) * ω) =
          -(ExteriorAlgebra.ι ℂ (Pi.single k 1) * CliffordAlgebra.involute ω) := by
        rw [map_mul, show ExteriorAlgebra.ι ℂ (Pi.single k 1 : ι → ℂ) =
          CliffordAlgebra.ι _ (Pi.single k 1) from rfl, CliffordAlgebra.involute_ι, neg_mul]
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, mulGen, onGens_apply,
        LinearMap.mulLeft_apply, hσ, h, TensorProduct.neg_tmul, map_neg]
  sign_con k := LinearMap.congr_fun (g := -(conGen gens k ∘ₗ σ)) <|
    gens_ext (gens := gens) (f := σ ∘ₗ conGen gens k) fun ω v => by
      classical
      have h := map_contract (ι := ι) (s := CliffordAlgebra.involute) (c := fun _ => -1)
        (fun x => (CliffordAlgebra.involute_ι x).trans ((map_neg _ x).symm.trans
          (congrArg _ (funext fun k => by simp)))) k ω
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, conGen, onGens_apply, hσ, h]
      simp [TensorProduct.neg_tmul]
  rep_mul s k := LinearMap.congr_fun (g := (χ k (strongIncl G n ℓ s) : ℂ) • (mulGen gens k ∘ₗ
      ρ (strongIncl G n ℓ s))) <|
    gens_ext (gens := gens) (f := ρ (strongIncl G n ℓ s) ∘ₗ mulGen gens k) fun ω v => by
      classical
      have h : LinearMap.mulLeft ℂ (fun k => (χ k (strongIncl G n ℓ s) : ℂ)) (Pi.single k 1) =
          (χ k (strongIncl G n ℓ s) : ℂ) • (Pi.single k 1 : ι → ℂ) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, mulGen, onGens_apply,
        LinearMap.mulLeft_apply, hρ, map_mul, ExteriorAlgebra.map_apply_ι, h, map_smul,
        smul_mul_assoc, ← TensorProduct.smul_tmul']
  rep_con s k := LinearMap.congr_fun (g := (((χ k (strongIncl G n ℓ s))⁻¹ : ℂˣ) : ℂ) •
      (conGen gens k ∘ₗ ρ (strongIncl G n ℓ s))) <|
    gens_ext (gens := gens) (f := ρ (strongIncl G n ℓ s) ∘ₗ conGen gens k) fun ω v => by
      classical
      have h := map_contract (s := ExteriorAlgebra.map (LinearMap.mulLeft ℂ fun k =>
        (χ k (strongIncl G n ℓ s) : ℂ))) (c := fun k => χ k (strongIncl G n ℓ s))
          (fun x => ExteriorAlgebra.map_apply_ι _ x) k ω
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, conGen, onGens_apply, hρ, h,
        ← TensorProduct.smul_tmul', map_smul]

end Gens

end FurtherTheory
