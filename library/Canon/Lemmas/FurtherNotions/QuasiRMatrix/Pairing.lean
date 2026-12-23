/-
The pairing of the two Borel algebras of a quantum loop algebra.
-/
import Canon.Lemmas.FurtherNotions.QuasiRMatrix.BorelForm

/-!
# The pairing of the Borel algebras

There is exactly one bilinear pairing of `U_q(𝔟⁻)` and `U_q(𝔟)` that turns products into coproducts
and has the usual values on the generators.

## Main definitions

* `FurtherNotions.QuasiRMatrix.IsPairing`: the properties of the pairing.

## Main statements

* `FurtherNotions.QuasiRMatrix.exists_isPairing`: existence, with the values on words.
* `FurtherNotions.QuasiRMatrix.IsPairing.eq`: uniqueness.
-/

open Module TensorProduct Finsupp
open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop FurtherTheory

namespace FurtherNotions.QuasiRMatrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- The monomials in the `k_i` lie in the opposite Borel algebra. -/
theorem kmono_mem_oppositeBorel (μ : I → ℤ) :
    (kmono C q μ : QuantumLoop C q) ∈ oppositeBorel C q := by
  suffices h : ∀ ν : I →₀ ℤ, (kmono C q ν : QuantumLoop C q) ∈ oppositeBorel C q by
    simpa using h (Finsupp.equivFunOnFinite.symm μ)
  intro ν
  induction ν using Finsupp.induction with
  | zero => simp [one_mem]
  | single_add i n ν _ _ ih =>
    rw [Finsupp.coe_add, kmono_add, Units.val_mul, Finsupp.single_eq_pi_single, kmono_single]
    refine mul_mem ?_ ih
    have h (s : ℤˣ) : toLoop C q (k C q s i) ∈ oppositeBorel C q :=
      Algebra.subset_adjoin (.inl ⟨s, some i, rfl⟩)
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_mem (h 1) m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem (h (-1)) m

variable (C q) in
/-- The monomial of a lattice element in the `k_i`, in the opposite Borel algebra. -/
noncomputable def kLower (μ : I → ℤ) : oppositeBorel C q := ⟨kmono C q μ, kmono_mem_oppositeBorel μ⟩

/-- The monomial of zero. -/
@[simp]
theorem kLower_zero : kLower C q 0 = 1 := Subtype.ext (by simp [kLower])

/-- The generator `f_o` of a node, in the opposite Borel algebra. -/
noncomputable def fLower (hp : IsNodeZeroPair C q e₀ f₀) (o : Option I) : oppositeBorel C q :=
  ⟨nodeF C q f₀ o, Algebra.subset_adjoin (.inr ⟨e₀, f₀, o, hp, rfl⟩)⟩

/-- An algebra map with the values of the coproduct on the generators of the opposite Borel
algebra: `Δ k = k ⊗ k` and `Δ f_o = f_o ⊗ k_o⁻¹ + 1 ⊗ f_o`. -/
structure IsLowerCoproduct (hp : IsNodeZeroPair C q e₀ f₀)
    (Δ : oppositeBorel C q →ₐ[ℂ] oppositeBorel C q ⊗[ℂ] oppositeBorel C q) : Prop where
  /-- The monomials in the `k_i` are group-like. -/
  kLower : ∀ μ, Δ (kLower C q μ) = QuasiRMatrix.kLower C q μ ⊗ₜ QuasiRMatrix.kLower C q μ
  /-- The coproduct of the generator of a node. -/
  fLower : ∀ o, Δ (fLower hp o) = QuasiRMatrix.fLower hp o ⊗ₜ
    QuasiRMatrix.kLower C q (-nodeRoot C o) + 1 ⊗ₜ QuasiRMatrix.fLower hp o

/-- The bilinear pairing `⟨y, x⟩` of `y` in `U_q(𝔟⁻)` and `x` in `U_q(𝔟)`, by its rules for products
and its values on the generators. -/
structure IsPairing (hp : IsNodeZeroPair C q e₀ f₀)
    (P : oppositeBorel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ) : Prop where
  /-- `⟨y, x x'⟩ = ⟨Δ y, x' ⊗ x⟩`. -/
  apply_mul : ∃ Δ, IsLowerCoproduct hp Δ ∧ ∀ y x x', P y (x * x') = tensorForm P (Δ y) (x' ⊗ₜ x)
  /-- `⟨y y', x⟩ = ⟨y ⊗ y', Δ x⟩`. -/
  mul_apply : ∃ Δ, IsBorelCoproduct e₀ Δ ∧ ∀ y y' x, P (y * y') x = tensorForm P (y ⊗ₜ y') (Δ x)
  /-- `⟨k_μ, k_ν⟩ = q^{-(μ, ν)}`. -/
  k_k : ∀ μ ν, P (kLower C q μ) (kBorel C q ν) = ((q ^ (-C.form μ (C.toWeight ν)) : ℂˣ) : ℂ)
  /-- `⟨f_o, e_o⟩ = -(q_o - q_o⁻¹)⁻¹`, and `⟨f_o, e_o'⟩ = 0` for `o' ≠ o`. -/
  f_e : ∀ o o', P (fLower hp o) (nodeE C q e₀ o') =
    if o = o' then -((nodeParameter C q o : ℂ) - ((nodeParameter C q o)⁻¹ : ℂˣ))⁻¹ else 0
  /-- `⟨k_μ, e_o⟩ = 0`. -/
  k_e : ∀ μ o, P (kLower C q μ) (nodeE C q e₀ o) = 0
  /-- `⟨f_o, k_μ⟩ = 0`. -/
  f_k : ∀ o μ, P (fLower hp o) (kBorel C q μ) = 0

/-- The reversed evaluation at rescaled elements is that of the rescaled combination. -/
theorem evalRev_smul_family {J A : Type*} [Ring A] [Algebra ℂ A] (d : J → ℂ) (a : J → A)
    (x : List J →₀ ℂ) : Words.evalRev (fun o => d o • a o) x =
      Words.evalRev a (Words.scale (fun ν => (ν.map d).prod) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    rw [Words.evalRev_eq_eval_rev, Words.rev_single, eval_smul_family, Words.scale_single,
      Words.scale_single, Words.evalRev_eq_eval_rev, Words.rev_single, Multiset.coe_reverse]

section exists_pairing

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (hp : IsNodeZeroPair C q e₀ f₀)
include hC hind hq

/-- The two Borel algebras are isomorphic by an isomorphism that inverts the `k_i` and takes each
`f_o` to a multiple of `e_o`. -/
theorem exists_lowerEquiv : ∃ (ω : oppositeBorel C q ≃ₐ[ℂ] borel C q) (d : Option I → ℂ),
    (∀ o, d o ≠ 0) ∧ (∀ μ, ω (kLower C q μ) = kBorel C q (-μ)) ∧
      ∀ o, ω (fLower hp o) = (d o)⁻¹ • nodeE C q e₀ o := by
  obtain ⟨d, hd, hde⟩ := exists_flip_nodeE hC hind hq hp
  have hmap : oppositeBorel C q = (borel C q).map (Loop.flip C q) :=
    oppositeBorel_eq_map hC hind hq hp (Loop.flip C q) (fun s i => by
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact flip_kgen i
      · rw [neg_neg]
        have h := congrArg (Loop.flip C q) (flip_kgen (C := C) (q := q) i)
        rw [Loop.flip_flip] at h
        exact h.symm) (c := fun o => Units.mk0 (d o) (hd o)) hde
  have h1 : ∀ y ∈ oppositeBorel C q, Loop.flip C q y ∈ borel C q := by
    intro y hy
    rw [hmap] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    exact (Loop.flip_flip b).symm ▸ hb
  have h2 : ∀ b ∈ borel C q, Loop.flip C q b ∈ oppositeBorel C q := fun b hb =>
    hmap ▸ ⟨b, hb, rfl⟩
  refine ⟨AlgEquiv.ofAlgHom
    (((Loop.flip C q).comp (oppositeBorel C q).val).codRestrict _ fun y => h1 y y.2)
    (((Loop.flip C q).comp (borel C q).val).codRestrict _ fun b => h2 b b.2)
    (AlgHom.ext fun b => Subtype.ext (Loop.flip_flip _))
    (AlgHom.ext fun b => Subtype.ext (Loop.flip_flip _)), d, hd,
    fun μ => Subtype.ext (flip_kmono μ), fun o => Subtype.ext ?_⟩
  have h := congrArg (Loop.flip C q) (hde o)
  rw [Loop.flip_flip, map_smul] at h
  show Loop.flip C q (nodeF C q f₀ o) = (d o)⁻¹ • (nodeE C q e₀ o : QuantumLoop C q)
  rw [h, smul_smul, inv_mul_cancel₀ (hd o), one_smul]

omit hq in
/-- The parameter `q_o` of a node of the affine diagram. -/
theorem nodeParameter_eq (o : Option I) :
    nodeParameter C q o = q ^ (C.affineExtension hC hind).d o := by
  cases o with
  | some i => rfl
  | none =>
    obtain ⟨h1, -⟩ := CartanDatum.rootNorm_highestRoot_eq hC hind
    show q ^ (C.rootNorm C.highestRoot / 2) = q ^ C.affineScale none
    rw [h1, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]

/-- A pairing exists, with its values on the words. -/
theorem exists_isPairing : ∃ P : oppositeBorel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ, IsPairing hp P ∧
    ∀ u μ x ν, P (Words.evalRev (fLower hp) u * kLower C q μ)
        (Words.evalRev (nodeE C q e₀) x * kBorel C q ν) =
      ((q ^ (-C.form μ (C.toWeight ν)) : ℂˣ) : ℂ) * Words.form q (C.affineExtension hC hind)
        (Words.scale (fun ν => (-1) ^ ν.card) u) x := by
  obtain ⟨ω, d, hd, hk, hf⟩ := exists_lowerEquiv hC hind hq hp
  obtain ⟨B, hB⟩ := exists_borelForm hp hC hind hq (fun ν => (ν.map fun o => -d o).prod)
  obtain ⟨Δ, hΔ⟩ := exists_isBorelCoproduct hC hind hq hp
  let P : oppositeBorel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ := B ∘ₗ ω.toLinearMap
  have hP : ∀ u μ x ν, P (Words.evalRev (fLower hp) u * kLower C q μ)
        (Words.evalRev (nodeE C q e₀) x * kBorel C q ν) =
      ((q ^ (-C.form μ (C.toWeight ν)) : ℂˣ) : ℂ) * Words.form q (C.affineExtension hC hind)
        (Words.scale (fun ν => (-1) ^ ν.card) u) x := by
    intro u μ x ν
    have hω : ω (Words.evalRev (fLower hp) u * kLower C q μ) =
        Words.evalRev (nodeE C q e₀) (Words.scale (fun ν => (ν.map fun o => (d o)⁻¹).prod) u) *
          kBorel C q (-μ) := by
      rw [map_mul ω, hk, ← evalRev_smul_family]
      exact congrArg (· * _) ((Words.map_evalRev ω.toAlgHom _ u).trans
        (congrArg (fun a => Words.evalRev a u) (funext hf)))
    show B (ω _) _ = _
    rw [hω, hB, CartanDatum.form_neg_left]
    congr 2
    refine congrArg _ (Finsupp.ext fun w => ?_)
    rw [Words.scale_apply, Words.scale_apply, Words.scale_apply, ← mul_assoc,
      ← Multiset.prod_map_mul]
    simp [hd]
  refine ⟨P, ⟨⟨(Algebra.TensorProduct.comm ℂ _ _).toAlgHom.comp
    ((Algebra.TensorProduct.map ω.symm.toAlgHom ω.symm.toAlgHom).comp (Δ.comp ω.toAlgHom)),
      ⟨fun μ => ?_, fun o => ?_⟩, fun y x x' => ?_⟩, ⟨Δ, hΔ, fun y y' x => ?_⟩, fun μ ν => ?_,
      fun o o' => ?_, fun μ o => ?_, fun o μ => ?_⟩, hP⟩
  · have h : ω.symm (kBorel C q (-μ)) = kLower C q μ := by rw [← hk, ω.symm_apply_apply]
    show Algebra.TensorProduct.comm ℂ _ _ (Algebra.TensorProduct.map ω.symm.toAlgHom
      ω.symm.toAlgHom (Δ (ω (kLower C q μ)))) = _
    rw [hk, hΔ.kBorel, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
    exact congrArg₂ (· ⊗ₜ ·) h h
  · have h (μ : I → ℤ) : ω.symm (kBorel C q μ) = kLower C q (-μ) := by
      rw [← neg_neg μ, ← hk, ω.symm_apply_apply, neg_neg]
    have h' : (d o)⁻¹ • ω.symm (nodeE C q e₀ o) = fLower hp o := by
      rw [← map_smul, ← hf, ω.symm_apply_apply]
    show Algebra.TensorProduct.comm ℂ _ _ (Algebra.TensorProduct.map ω.symm.toAlgHom
      ω.symm.toAlgHom (Δ (ω (fLower hp o)))) = _
    rw [hf, map_smul, hΔ.nodeE, map_smul, map_smul, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul, smul_add, map_one]
    simp only [AlgEquiv.coe_toAlgHom, h, ← h', smul_tmul', tmul_smul]
    rw [add_comm]
  · show B (ω y) (x * x') = tensorForm P (Algebra.TensorProduct.comm ℂ _ _
      (Algebra.TensorProduct.map ω.symm.toAlgHom ω.symm.toAlgHom (Δ (ω y)))) (x' ⊗ₜ x)
    rw [borelForm_symm hp hq hB, borelForm_mul hp hq hB hΔ]
    induction Δ (ω y) using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, tensorForm_tmul,
        tensorForm_tmul, borelForm_symm hp hq hB x, borelForm_symm hp hq hB x', mul_comm]
      exact congrArg₂ (fun u v => B u x' * B v x) (ω.apply_symm_apply b).symm
        (ω.apply_symm_apply a).symm
  · exact (congrArg (fun a => B a x) (map_mul ω y y')).trans (borelForm_mul hp hq hB hΔ _ _ _)
  · simpa [Words.form_nil] using hP (single [] 1) μ (single [] 1) ν
  · have h := hP (single [o] 1) 0 (single [o'] 1) 0
    have e : Words.scale (fun ν => (-1 : ℂ) ^ ν.card) (single [o] 1) =
        Words.consL o (single [] (-1)) := by simp
    rw [e, Words.form_consL, Words.derL_single] at h
    rw [nodeParameter_eq hC hind]
    simp only [Words.evalRev_single, List.reverse_singleton, List.map_singleton, one_smul,
      List.prod_singleton, kLower_zero, kBorel_zero, mul_one, Words.derLWord, map_zero, smul_zero,
      add_zero, Words.form_nil] at h
    rw [h]
    rcases eq_or_ne o o' with rfl | hne
    · simp [Words.cst, CartanDatum.form]
    · simp [hne, hne.symm]
  · simpa [Words.form_nil] using hP (single [] 1) μ (single [o] 1) 0
  · simpa [Words.form_apply_nil] using hP (single [o] 1) 0 (single [] 1) μ

omit hind in
include hp in
/-- The Borel algebra is generated by the monomials in the `k_i` and the `e_o`. -/
theorem adjoin_borel_eq_top :
    Algebra.adjoin ℂ (Set.range (kBorel C q) ∪ Set.range (nodeE C q e₀)) = ⊤ := by
  refine eq_top_iff.2 fun b _ => borel_induction hp hC hq (p := (· ∈ _))
    (fun _ _ => add_mem) (fun c a h => Subalgebra.smul_mem _ h c) (fun w μ => mul_mem ?_
      (Algebra.subset_adjoin (.inl ⟨μ, rfl⟩))) b
  rw [Words.evalRev_single, one_smul]
  refine Subalgebra.list_prod_mem _ fun x hx => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hx
  exact Algebra.subset_adjoin (.inr ⟨o, rfl⟩)

/-- The opposite Borel algebra is generated by the monomials in the `k_i` and the `f_o`. -/
theorem adjoin_lower_eq_top :
    Algebra.adjoin ℂ (Set.range (kLower C q) ∪ Set.range (fLower hp)) = ⊤ := by
  obtain ⟨ω, d, hd, hk, hf⟩ := exists_lowerEquiv hC hind hq hp
  refine eq_top_iff.2 fun y _ => ?_
  have h : ω y ∈ (Algebra.adjoin ℂ (Set.range (kLower C q) ∪ Set.range (fLower hp))).map
      ω.toAlgHom := by
    have hle : (⊤ : Subalgebra ℂ (borel C q)) ≤ _ := (adjoin_borel_eq_top hC hq hp).symm.le.trans
      (Algebra.adjoin_le (S := (Algebra.adjoin ℂ (Set.range (kLower C q) ∪
        Set.range (fLower hp))).map ω.toAlgHom) ?_)
    · exact hle trivial
    rintro _ (⟨μ, rfl⟩ | ⟨o, rfl⟩)
    · exact ⟨_, Algebra.subset_adjoin (.inl ⟨-μ, rfl⟩), (hk _).trans (by rw [neg_neg])⟩
    · refine ⟨d o • fLower hp o, Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨o, rfl⟩)) _,
        ?_⟩
      show ω (d o • fLower hp o) = _
      rw [map_smul, hf, smul_smul, mul_inv_cancel₀ (hd o), one_smul]
  obtain ⟨y', hy', h'⟩ := h
  exact ω.injective h' ▸ hy'

/-- The pairing is unique. -/
theorem IsPairing.eq {P P' : oppositeBorel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ} (h : IsPairing hp P)
    (h' : IsPairing hp P') : P = P' := by
  obtain ⟨Δ, hΔ, h1⟩ := h.apply_mul
  obtain ⟨Δ', hΔ', h1'⟩ := h'.apply_mul
  obtain ⟨Γ, hΓ, h2⟩ := h.mul_apply
  obtain ⟨Γ', hΓ', h2'⟩ := h'.mul_apply
  obtain rfl : Γ' = Γ := AlgHom.ext_of_adjoin_eq_top (adjoin_borel_eq_top hC hq hp) (by
    rintro _ (⟨μ, rfl⟩ | ⟨o, rfl⟩)
    exacts [(hΓ'.kBorel μ).trans (hΓ.kBorel μ).symm, (hΓ'.nodeE o).trans (hΓ.nodeE o).symm])
  have hx (x : borel C q) : x ∈ Algebra.adjoin ℂ (Set.range (kBorel C q) ∪
      Set.range (nodeE C q e₀)) := (adjoin_borel_eq_top hC hq hp).symm ▸ Algebra.mem_top
  have hy (y : oppositeBorel C q) : y ∈ Algebra.adjoin ℂ (Set.range (kLower C q) ∪
      Set.range (fLower hp)) := (adjoin_lower_eq_top hC hind hq hp).symm ▸ Algebra.mem_top
  have hk : ∀ x μ, P (kLower C q μ) x = P' (kLower C q μ) x := by
    intro x
    induction hx x using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ | ⟨o, rfl⟩ := hx
      exacts [fun μ => (h.k_k μ ν).trans (h'.k_k μ ν).symm,
        fun μ => (h.k_e μ o).trans (h'.k_e μ o).symm]
    | algebraMap c =>
      intro μ
      rw [Algebra.algebraMap_eq_smul_one, ← kBorel_zero, map_smul, map_smul, h.k_k, h'.k_k]
    | add x x' _ _ hx hx' => exact fun μ => by rw [map_add, map_add, hx, hx']
    | mul x x' _ _ hx hx' =>
      exact fun μ => by
        rw [h1, h1', hΔ.kLower, hΔ'.kLower, tensorForm_tmul, tensorForm_tmul, hx, hx']
  have hf : ∀ x o, P (fLower hp o) x = P' (fLower hp o) x := by
    intro x
    induction hx x using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ | ⟨o', rfl⟩ := hx
      exacts [fun o => (h.f_k o ν).trans (h'.f_k o ν).symm,
        fun o => (h.f_e o o').trans (h'.f_e o o').symm]
    | algebraMap c =>
      intro o
      rw [Algebra.algebraMap_eq_smul_one, ← kBorel_zero, map_smul, map_smul, h.f_k, h'.f_k]
    | add x x' _ _ hx hx' => exact fun μ => by rw [map_add, map_add, hx, hx']
    | mul x x' _ _ hx hx' =>
      intro o
      rw [h1, h1', hΔ.fLower, hΔ'.fLower, ← kLower_zero]
      simp only [map_add, LinearMap.add_apply, tensorForm_tmul, hk, hx, hx']
  refine LinearMap.ext fun y => ?_
  induction hy y using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨ν, rfl⟩ | ⟨o, rfl⟩ := hy
    exacts [LinearMap.ext fun x => hk x ν, LinearMap.ext fun x => hf x o]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← kLower_zero, map_smul, map_smul,
      LinearMap.ext fun x => hk x 0]
  | add y y' _ _ hy hy' => rw [map_add, map_add, hy, hy']
  | mul y y' _ _ hy hy' =>
    refine LinearMap.ext fun x => ?_
    rw [h2, h2']
    show LinearMap.mul' ℂ ℂ (TensorProduct.map (P y) (P y') _) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (P' y) (P' y') _)
    rw [hy, hy']

end exists_pairing

end FurtherNotions.QuasiRMatrix
