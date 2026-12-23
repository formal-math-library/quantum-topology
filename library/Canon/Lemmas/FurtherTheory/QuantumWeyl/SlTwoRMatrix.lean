/-
The operator of the R-matrix of quantum `sl₂` of an index: uniqueness, existence and values.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Intertwining
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Operator
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The operator of `R_i`

For modules of `U_q(𝔤)` at `q = s ^ 4` spanned by weight vectors of integral weight:

* `FurtherTheory.QuantumWeyl.slTwoRMatrix_unique`: there is at most one operator of `R_i`, with
  no condition on `s` or on the dimensions.
* `FurtherTheory.QuantumWeyl.exists_isSlTwoRMatrix`: there is one if `q` is not a root of unity
  and `E_i` is locally nilpotent on the first module, in any dimension.
* `FurtherTheory.QuantumWeyl.slTwoRMatrix_natural`: naturality in both modules.
* `FurtherTheory.QuantumWeyl.existsUnique_slTwoRMatrix`, `slTwoRMatrix_apply_tmul`: the case of
  finite dimension and the values on products of eigenvectors of `K_i`.
-/

open scoped TensorProduct

namespace FurtherTheory.QuantumWeyl

open QuantumGroup QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]

/-- Linear maps that agree on the weight vectors of integral weight are equal on a module spanned
by them. -/
theorem linearMap_ext_coord {X : Type*} [AddCommGroup X] [Module K X]
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    {f g : M →ₗ[K] X}
    (hfg : ∀ x : I → ℤ, ∀ u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x),
      f u = g u) : f = g :=
  LinearMap.ext fun u => Submodule.iSup_induction _ (motive := fun u => f u = g u)
    (hM ▸ Submodule.mem_top : u ∈ _) hfg (by simp)
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])

/-- A module spanned by weight vectors of integral weight is the sum of its weight spaces. -/
theorem iSup_weightSpace_of_coord
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤) :
    ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤ :=
  top_le_iff.mp (hM ▸ iSup_le fun x => le_iSup (weightSpace (s ^ 4) _ M) (C.weight x))

/-- If weight vectors of integral weight span, every non-zero weight vector has integral
weight. -/
theorem exists_weight_eq (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    {wt : (I →₀ ℤ) →+ ℤ} {u : M}
    (hu : u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) (hu0 : u ≠ 0) :
    ∃ x : I → ℤ, C.weight x = wt := by
  by_contra h
  push Not at h
  refine hu0 (Submodule.disjoint_def.1
    ((iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := M) hs) wt) u hu ?_)
  have hle : (⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x)) ≤
      ⨆ (j) (_ : j ≠ wt), weightSpace (s ^ 4) (RootDatum.rootLattice C) M j :=
    iSup_le fun x => le_iSup₂ (f := fun j _ => weightSpace (s ^ 4) _ M j) (C.weight x) (h x)
  exact hle (hM ▸ Submodule.mem_top)

/-- A map with the scalars of `Q` on integral weight vectors has them on all weight vectors. -/
theorem tmul_weightSpace_of_coord (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    (hN : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight x) = ⊤) (i : I)
    {Q : Module.End K (M ⊗[K] N)}
    (hQ : ∀ x y : I → ℤ, ∀ u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x),
      ∀ u' ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight y),
        Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) * x i * y i) : Kˣ) : K) • (u ⊗ₜ[K] u'))
    (wt wt' : (I →₀ ℤ) →+ ℤ) (u : M)
    (hu : u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) (u' : N)
    (hu' : u' ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt') :
    Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) *
      (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) *
      (wt' ((RootDatum.rootLattice C).root i) / (C.d i : ℤ))) : Kˣ) : K) • (u ⊗ₜ[K] u') := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne u' 0 with rfl | hu0'
  · simp
  obtain ⟨x, rfl⟩ := exists_weight_eq hs hM hu hu0
  obtain ⟨y, rfl⟩ := exists_weight_eq hs hN hu' hu0'
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [weight_rootLattice_root, weight_rootLattice_root, Int.mul_ediv_cancel_left _ hd,
    Int.mul_ediv_cancel_left _ hd]
  exact hQ x y u hu u' hu'

/-- The map `Q` of the R-matrix exists on two sums of weight spaces. -/
theorem exists_weightPairing (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) (i : I) :
    ∃ Q : Module.End K (M ⊗[K] N),
      ∀ x y : I → ℤ, ∀ u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x),
        ∀ u' ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight y),
          Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) * x i * y i) : Kˣ) : K) • (u ⊗ₜ[K] u') := by
  classical
  have h : Function.Bijective (DirectSum.coeLinearMap
      (weightSpace (s ^ 4) (RootDatum.rootLattice C) M)) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace hs) hM
  let φ : ((I →₀ ℤ) →+ ℤ) → M →ₗ[K] N →ₗ[K] M ⊗[K] N := fun wt =>
    (TensorProduct.mk K M N).compl₂ (weightwise (s ^ 4) (RootDatum.rootLattice C) N fun wt' =>
      ((s ^ (2 * (C.d i : ℤ) * (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) *
        (wt' ((RootDatum.rootLattice C).root i) / (C.d i : ℤ))) : Kˣ) : K) • LinearMap.id)
  refine ⟨TensorProduct.lift ((DirectSum.toModule K _ _ fun wt =>
    φ wt ∘ₗ (weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt).subtype) ∘ₗ
      (LinearEquiv.ofBijective _ h).symm.toLinearMap), fun x y u hu u' hu' => ?_⟩
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have hsymm : (LinearEquiv.ofBijective _ h).symm u = DirectSum.lof K _
      (fun wt => weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) (C.weight x) ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of,
      DirectSum.coeLinearMap_of]
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    DirectSum.toModule_lof]
  simp only [φ, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.compl₂_apply]
  rw [weightwise_apply_of_mem (iSupIndep_weightSpace hs) hN _ hu', LinearMap.smul_apply,
    LinearMap.id_apply, TensorProduct.mk_apply, TensorProduct.tmul_smul,
    weight_rootLattice_root, weight_rootLattice_root, Int.mul_ediv_cancel_left _ hd,
    Int.mul_ediv_cancel_left _ hd]

/-- There is at most one operator of `R_i`, on any modules and at any parameter. -/
theorem slTwoRMatrix_unique {i : I} {Rm Rm' : Module.End K (M ⊗[K] N)}
    (h : IsSlTwoRMatrix (C := C) s M N i Rm) (h' : IsSlTwoRMatrix (C := C) s M N i Rm') :
    Rm = Rm' := by
  obtain ⟨hM, hN, Q, Θ, hQ, hΘ, rfl⟩ := h
  obtain ⟨-, -, Q', Θ', hQ', hΘ', rfl⟩ := h'
  have e : Θ = Θ' := LinearMap.ext fun t => by
    obtain ⟨L, hL⟩ := hΘ t
    obtain ⟨L', hL'⟩ := hΘ' t
    rw [hL (max L L') (le_max_left _ _), hL' (max L L') (le_max_right _ _)]
  subst e
  congr 1
  refine TensorProduct.ext (linearMap_ext_coord hM fun x u hu =>
    linearMap_ext_coord hN fun y u' hu' => ?_)
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply]
  rw [hQ x y u hu u' hu', hQ' x y u hu u' hu']

/-- A series `∑ c_n E^n ⊗ F^n` with `E` locally nilpotent is a linear map that agrees with all
large partial sums at each vector. -/
theorem exists_linearMap_series (c : ℕ → K) {e : Module.End K M} (f : Module.End K N)
    (he : ∀ x : M, ∃ n : ℕ, (e ^ n) x = 0) :
    ∃ Θ : Module.End K (M ⊗[K] N), ∀ t, ∃ L : ℕ, ∀ l, L ≤ l →
      Θ t = ∑ n ∈ Finset.range l, c n • TensorProduct.map (e ^ n) (f ^ n) t := by
  have hz : ∀ t : M ⊗[K] N, ∃ L : ℕ, ∀ n, L ≤ n → TensorProduct.map (e ^ n) (f ^ n) t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun _ _ => map_zero _⟩
    | tmul x y =>
      obtain ⟨L, hL⟩ := he x
      exact ⟨L, fun n hn => by rw [TensorProduct.map_tmul,
        Crystal.pow_apply_eq_zero_of_le hL hn, TensorProduct.zero_tmul]⟩
    | add a b ha hb =>
      obtain ⟨L, hL⟩ := ha
      obtain ⟨L', hL'⟩ := hb
      exact ⟨max L L', fun n hn => by
        rw [map_add, hL n (le_trans (le_max_left _ _) hn),
          hL' n (le_trans (le_max_right _ _) hn), add_zero]⟩
  have hfin : ∀ t : M ⊗[K] N,
      (Function.support fun n => c n • TensorProduct.map (e ^ n) (f ^ n) t).Finite := by
    intro t
    obtain ⟨L, hL⟩ := hz t
    refine (Set.finite_Iio L).subset fun n hn => ?_
    by_contra hlt
    exact hn (by simp only [hL n (not_lt.mp hlt), smul_zero])
  refine ⟨(isLinearMap_finsum_smul (V := M ⊗[K] N)
    (fun n => c n • TensorProduct.map (e ^ n) (f ^ n)) fun t => hfin t).mk' _, fun t => ?_⟩
  obtain ⟨L, hL⟩ := hz t
  refine ⟨L, fun l hl => finsum_eq_sum_of_support_subset _ fun n hn => ?_⟩
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  refine hn ?_
  change c n • TensorProduct.map (e ^ n) (f ^ n) t = 0
  rw [hL n (hl.trans (not_lt.mp hlt)), smul_zero]

/-- The operator of `R_i` exists on modules spanned by weight vectors of integral weight, with
`E_i` locally nilpotent on the first, in any dimension. -/
theorem exists_isSlTwoRMatrix (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    (hN : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight x) = ⊤) (i : I)
    (hE : ∀ x : M, ∃ n : ℕ, E K (s ^ 4) (RootDatum.rootLattice C) i ^ n • x = 0) :
    ∃ Rm, IsSlTwoRMatrix (C := C) s M N i Rm := by
  obtain ⟨Q, hQ⟩ := exists_weightPairing hs (iSup_weightSpace_of_coord hM)
    (iSup_weightSpace_of_coord hN) i
  obtain ⟨Θ, hΘ⟩ := exists_linearMap_series
    (fun n => ((((s ^ 4) ^ C.d i) ^ (n.choose 2) : Kˣ) *
      ((((s ^ 4) ^ C.d i : Kˣ) : K) - (((s ^ 4) ^ C.d i)⁻¹ : Kˣ)) ^ n *
      (qFactorial ((s ^ 4) ^ C.d i) n)⁻¹ : K))
    (e := Algebra.lsmul K K M (E K (s ^ 4) (RootDatum.rootLattice C) i))
    (Algebra.lsmul K K N (F K (s ^ 4) (RootDatum.rootLattice C) i))
    fun x => (hE x).imp fun n hn => by rw [← map_pow]; exact hn
  exact ⟨Q ∘ₗ Θ, hM, hN, Q, Θ, hQ,
    fun t => (hΘ t).imp fun L hL l hl => by simp only [hL l hl, map_pow], rfl⟩

/-- The operator of `R_i` is natural in both modules. -/
theorem slTwoRMatrix_natural {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M']
    [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M']
    {N' : Type*} [AddCommGroup N'] [Module K N']
    [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N']
    [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N'] {i : I}
    {Rm : Module.End K (M ⊗[K] N)} {Rm' : Module.End K (M' ⊗[K] N')}
    (h : IsSlTwoRMatrix (C := C) s M N i Rm) (h' : IsSlTwoRMatrix (C := C) s M' N' i Rm')
    (φ : M →ₗ[Uq K (s ^ 4) (RootDatum.rootLattice C)] M')
    (ψ : N →ₗ[Uq K (s ^ 4) (RootDatum.rootLattice C)] N') :
    Rm' ∘ₗ TensorProduct.map (φ.restrictScalars K) (ψ.restrictScalars K) =
      TensorProduct.map (φ.restrictScalars K) (ψ.restrictScalars K) ∘ₗ Rm := by
  obtain ⟨hM, hN, Q, Θ, hQ, hΘ, rfl⟩ := h
  obtain ⟨-, -, Q', Θ', hQ', hΘ', rfl⟩ := h'
  set Φ := TensorProduct.map (φ.restrictScalars K) (ψ.restrictScalars K) with hΦ
  have eΘ : Θ' ∘ₗ Φ = Φ ∘ₗ Θ := LinearMap.ext fun t => by
    obtain ⟨L, hL⟩ := hΘ t
    obtain ⟨L', hL'⟩ := hΘ' (Φ t)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hL (max L L') (le_max_left _ _),
      hL' (max L L') (le_max_right _ _), map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul]
    congr 1
    rw [hΦ, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp]
    congr 2
    · exact LinearMap.ext fun x => (map_smul φ _ x).symm
    · exact LinearMap.ext fun x => (map_smul ψ _ x).symm
  have eQ : Q' ∘ₗ Φ = Φ ∘ₗ Q := TensorProduct.ext (linearMap_ext_coord hM fun x u hu =>
    linearMap_ext_coord hN fun y u' hu' => by
      simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply, hΦ,
        TensorProduct.map_tmul, hQ x y u hu u' hu', map_smul]
      exact hQ' x y _ (fun μ => by
          rw [LinearMap.restrictScalars_apply, ← map_smul, hu μ]
          exact map_smul (φ.restrictScalars K) _ _) _ (fun μ => by
          rw [LinearMap.restrictScalars_apply, ← map_smul, hu' μ]
          exact map_smul (ψ.restrictScalars K) _ _))
  rw [LinearMap.comp_assoc, eΘ, ← LinearMap.comp_assoc, eQ, LinearMap.comp_assoc]

variable [FiniteDimensional K M] [FiniteDimensional K N]
  (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
  (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
  (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤)

include hs hM

omit [FiniteDimensional K N] in
/-- The weights of a finite-dimensional sum of weight spaces are integral. -/
theorem iSup_coord_eq_top :
    ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤ := by
  refine top_le_iff.mp (hM ▸ iSup_le fun wt u hu => ?_)
  rcases eq_or_ne u 0 with rfl | hu0
  · exact Submodule.zero_mem _
  refine Submodule.mem_iSup_of_mem
    (fun j => wt ((RootDatum.rootLattice C).root j) / (C.d j : ℤ)) ?_
  rwa [← eq_weight_div_of_dvd fun j => dvd_weight_root_of_finiteDimensional hs hu hu0 j]

include hN

/-- Existence and uniqueness of the operator of `R_i` in finite dimension. -/
theorem existsUnique_slTwoRMatrix (i : I) : ∃! Rm, IsSlTwoRMatrix (C := C) s M N i Rm := by
  obtain ⟨Rm, hR⟩ := exists_isSlTwoRMatrix hs (iSup_coord_eq_top hs hM) (iSup_coord_eq_top hs hN) i
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hs i)
  exact ⟨Rm, hR, fun Rm' h' => slTwoRMatrix_unique h' hR⟩

variable {i : I}

/-- The operator of `R_i` on a product of eigenvectors of `K_i`. -/
theorem slTwoRMatrix_apply_tmul {Rm : Module.End K (M ⊗[K] N)}
    (hR : IsSlTwoRMatrix (C := C) s M N i Rm) (x : M) (y : N) (m n : ℤ) (L : ℕ)
    (hx : toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) x =
      ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) • x)
    (hy : toEnd (s ^ 4) (RootDatum.rootLattice C) N
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) y =
      ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) • y)
    (hL : (toEnd (s ^ 4) (RootDatum.rootLattice C) M
      (E K (s ^ 4) (RootDatum.rootLattice C) i) ^ L) x = 0) :
    Rm (x ⊗ₜ[K] y) = ∑ k ∈ Finset.range L,
      (Crystal.thetaCoeff ((s ^ C.d i) ^ 4) k *
          (((s ^ C.d i) ^ (2 * (m + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
        ((toEnd (s ^ 4) (RootDatum.rootLattice C) M
            (E K (s ^ 4) (RootDatum.rootLattice C) i) ^ k) x ⊗ₜ[K]
          (toEnd (s ^ 4) (RootDatum.rootLattice C) N
            (F K (s ^ 4) (RootDatum.rootLattice C) i) ^ k) y) := by
  obtain ⟨hM', hN', Q, Θ, hQ, hΘ, rfl⟩ := hR
  have hQ' := tmul_weightSpace_of_coord hs hM' hN' i hQ
  obtain ⟨L', hL'⟩ := hΘ (x ⊗ₜ[K] y)
  have hM2 := isSl2_pow_four hs hM i
  have hN2 := isSl2_pow_four hs hN i
  rw [LinearMap.comp_apply, hL' (max L L') (le_max_right _ _), map_sum]
  -- `Q` on a product of eigenvectors
  have hQK : ∀ {a b : ℤ} {u : M} {u' : N},
      Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u =
        ((((s ^ 4) ^ C.d i) ^ a : Kˣ) : K) • u →
      Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u' =
        ((((s ^ 4) ^ C.d i) ^ b : Kˣ) : K) • u' →
      Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) * a * b) : Kˣ) : K) • (u ⊗ₜ[K] u') := by
    intro a b u u' hu hu'
    have h1 : ∀ wt', ∀ w ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt',
        Q (u ⊗ₜ[K] w) = ((s ^ (2 * (C.d i : ℤ) * a *
          (wt' ((RootDatum.rootLattice C).root i) / (C.d i : ℤ))) : Kˣ) : K) • (u ⊗ₜ[K] w) := by
      intro wt' w hw
      set b' := wt' ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)
      let ψ : ℤ → M →ₗ[K] M := fun a => ((s ^ (2 * (C.d i : ℤ) * a * b') : Kˣ) : K) • LinearMap.id
      have h : Q ∘ₗ (TensorProduct.mk K M N).flip w = (TensorProduct.mk K M N).flip w ∘ₗ
          weightwise (s ^ 4) (RootDatum.rootLattice C) M
            fun wt => ψ (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) := by
        refine linearMap_ext_coord hM' fun c v hv => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          weightwise_apply_of_mem (iSupIndep_weightSpace hs) hM _ hv]
        simp only [ψ, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.smul_apply,
          LinearMap.id_apply, ← TensorProduct.smul_tmul']
        exact hQ' _ wt' v hv w hw
      have h2 := LinearMap.congr_fun h u
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        weightwise_apply_of_K_root_smul hs hM i ψ hu] at h2
      simpa only [ψ, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.smul_apply,
        LinearMap.id_apply, ← TensorProduct.smul_tmul'] using h2
    let ψ : ℤ → N →ₗ[K] N := fun b => ((s ^ (2 * (C.d i : ℤ) * a * b) : Kˣ) : K) • LinearMap.id
    have h : Q ∘ₗ TensorProduct.mk K M N u = TensorProduct.mk K M N u ∘ₗ
        weightwise (s ^ 4) (RootDatum.rootLattice C) N
          fun wt => ψ (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) := by
      refine linearMap_ext_coord hN' fun c v hv => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        weightwise_apply_of_mem (iSupIndep_weightSpace hs) hN _ hv]
      simp only [ψ, TensorProduct.mk_apply, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.tmul_smul]
      exact h1 _ v hv
    have h2 := LinearMap.congr_fun h u'
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      weightwise_apply_of_K_root_smul hs hN i ψ hu'] at h2
    simpa only [ψ, TensorProduct.mk_apply, LinearMap.smul_apply, LinearMap.id_apply,
      TensorProduct.tmul_smul] using h2
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (Finset.sum_subset (Finset.range_mono (le_max_left L L')) fun k _ hk => by
      rw [Crystal.pow_apply_eq_zero_of_le hL (by simpa using hk), TensorProduct.zero_tmul,
        smul_zero]).symm
  have hxk := hM2.weight_raise_pow hx k
  have hyk := Crystal.weight_pow_lower hN2.weight_lower hy k
  rw [toEnd_apply, pow_symmetrizer_pow_four] at hxk hyk
  rw [map_smul, TensorProduct.map_tmul, Algebra.lsmul_coe, Algebra.lsmul_coe]
  simp only [← toEnd_pow_apply]
  rw [hQK hxk hyk, smul_smul, ← zpow_natCast s (C.d i), ← zpow_mul, Crystal.thetaCoeff,
    zpow_natCast s (C.d i), pow_symmetrizer_pow_four]
  congr 4
  ring

end FurtherTheory.QuantumWeyl
