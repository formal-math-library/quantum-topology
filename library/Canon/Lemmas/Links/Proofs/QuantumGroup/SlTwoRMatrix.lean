import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoTensor
import Canon.QuantumGroup.CartanSlTwo

/-!
# The R-matrix of quantum `sl₂` on a tensor product

`QuantumGroup.Uq.IsSlTwoRMatrix` describes the operator of the R-matrix of quantum `sl₂` on a tensor
product of two modules of a quantum group, as a composite of two maps.  `Crystal.IsTensorRMatrix`
describes it for two spaces with operators `E`, `F`, `T`, together with the operators of `E`, `F`,
`T` on the tensor product, by the values on products of weight vectors.  This file shows that the
two agree.

* `Published.Links.SlTwoRMatrix.isTensorRMatrix_iff`: the agreement for the operators of an index of
  any quantum group on modules spanned by weight vectors, with `E` locally nilpotent on the first.
* `Published.Links.SlTwoRMatrix.exists_rep`: operators with `Crystal.IsSl2` come from a
  representation of the quantum group of `sl₂`.
* `Published.Links.SlTwoRMatrix.isTensorRMatrix_iff_rep`: the agreement for any two such triples.
* `Published.Links.SlTwoRMatrix.isTensorRMatrix_signRep`: without weight vectors the two conditions
  differ.
-/

open QuantumGroup QuantumGroup.Uq FurtherTheory.QuantumWeyl
open scoped TensorProduct

namespace Published.Links.SlTwoRMatrix

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]

/-- Linear maps that agree on the weight vectors `u` with `K_i u = q_i ^ n u` agree on all vectors
with this property. -/
theorem apply_eq_of_K_root_smul {X : Type*} [AddCommGroup X] [Module K X]
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤) {i : I}
    {n : ℤ} {f g : M →ₗ[K] X}
    (hfg : ∀ wt : (I →₀ ℤ) →+ ℤ, wt ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * n →
      ∀ u ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt, f u = g u) {x : M}
    (hx : toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) x =
      ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) • x) : f x = g x := by
  have hle : (⨆ (wt : (I →₀ ℤ) →+ ℤ)
      (_ : wt ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * n),
        weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) ≤ LinearMap.eqLocus f g :=
    iSup₂_le hfg
  rw [toEnd_apply, pow_symmetrizer_pow_four] at hx
  exact hle (mem_iSup_weightSpace_of_K_root_smul hs (iSup_weightSpace_of_coord hM) i hx)

/-- The operator of the R-matrix of the index `i` on a product of eigenvectors of `K_i`. -/
theorem apply_tmul (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) {i : I} {Rm : Module.End K (M ⊗[K] N)}
    (hR : IsSlTwoRMatrix (C := C) s M N i Rm) {x : M} {y : N} {m n : ℤ} {L : ℕ}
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
  obtain ⟨hM, hN, Q, Θ, hQ, hΘ, rfl⟩ := hR
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  -- `Q` on a product of eigenvectors
  have hQK : ∀ {a b : ℤ} {u : M} {u' : N},
      toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) u =
        ((((s ^ C.d i) ^ 4) ^ a : Kˣ) : K) • u →
      toEnd (s ^ 4) (RootDatum.rootLattice C) N
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) u' =
        ((((s ^ C.d i) ^ 4) ^ b : Kˣ) : K) • u' →
      Q (u ⊗ₜ[K] u') = ((s ^ (2 * (C.d i : ℤ) * a * b) : Kˣ) : K) • (u ⊗ₜ[K] u') := by
    intro a b u u' hu hu'
    refine apply_eq_of_K_root_smul hs hN (f := Q ∘ₗ TensorProduct.mk K M N u)
      (g := ((s ^ (2 * (C.d i : ℤ) * a * b) : Kˣ) : K) • TensorProduct.mk K M N u)
      (fun wt' hwt' w' hw' => ?_) hu'
    refine apply_eq_of_K_root_smul hs hM (f := Q ∘ₗ (TensorProduct.mk K M N).flip w')
      (g := ((s ^ (2 * (C.d i : ℤ) * a * b) : Kˣ) : K) • (TensorProduct.mk K M N).flip w')
      (fun wt hwt w hw => ?_) hu
    have h := tmul_weightSpace_of_coord hs hM hN i hQ wt wt' w hw w' hw'
    rwa [hwt, hwt', Int.mul_ediv_cancel_left _ hd, Int.mul_ediv_cancel_left _ hd] at h
  obtain ⟨L', hL'⟩ := hΘ (x ⊗ₜ[K] y)
  rw [LinearMap.comp_apply, hL' (max L L') (le_max_right _ _), map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (Finset.sum_subset (Finset.range_mono (le_max_left L L')) fun k _ hk => by
      rw [Crystal.pow_apply_eq_zero_of_le hL (by simpa using hk), TensorProduct.zero_tmul,
        smul_zero]).symm
  have hxk : toEnd (s ^ 4) (RootDatum.rootLattice C) M
      (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i))
        ((toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (E K (s ^ 4) (RootDatum.rootLattice C) i) ^ k) x) =
      ((((s ^ C.d i) ^ 4) ^ (m + 2 * k) : Kˣ) : K) •
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (E K (s ^ 4) (RootDatum.rootLattice C) i) ^ k) x := by
    have h := LinearMap.congr_fun
      ((isQuantumSl2Triple (s ^ 4) (RootDatum.rootLattice C) M i).K_mul_E_pow k) x
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, hx, map_smul, smul_smul,
      ← pow_symmetrizer_pow_four, ← Units.val_mul] at h
    rw [h, ← pow_mul, ← zpow_natCast _ (2 * k), ← zpow_add, add_comm]
    push_cast
    rfl
  have hyk := Crystal.weight_pow_lower (fun a z => by
    rw [pow_symmetrizer_pow_four]
    exact (isQuantumSl2Triple (s ^ 4) (RootDatum.rootLattice C) N i).K_apply_F_apply a z) hy k
  rw [map_smul, TensorProduct.map_tmul, Algebra.lsmul_coe, Algebra.lsmul_coe]
  simp only [← toEnd_pow_apply]
  rw [hQK hxk hyk, smul_smul, ← zpow_natCast s (C.d i), ← zpow_mul, Crystal.thetaCoeff,
    zpow_natCast s (C.d i), pow_symmetrizer_pow_four]
  congr 4
  ring

/-- The operators on a tensor product are determined by `Crystal.IsTensorRMatrix` if the factors
are spanned by weight vectors and `E` is locally nilpotent on the first. -/
theorem eq_of_isTensorRMatrix {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {r : Kˣ} {E₁ F₁ T₁ : Module.End K V} {E₂ F₂ T₂ : Module.End K W}
    {EM FM TM R EM' FM' TM' R' : Module.End K (V ⊗[K] W)}
    (hV : ⨆ m : ℤ, Module.End.eigenspace T₁ (((r ^ 4) ^ m : Kˣ) : K) = ⊤)
    (hW : ⨆ m : ℤ, Module.End.eigenspace T₂ (((r ^ 4) ^ m : Kˣ) : K) = ⊤)
    (hE : ∀ x : V, ∃ n : ℕ, (E₁ ^ n) x = 0)
    (h : Crystal.IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM FM TM R)
    (h' : Crystal.IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM' FM' TM' R') :
    EM = EM' ∧ FM = FM' ∧ TM = TM' ∧ R = R' := by
  have ext : ∀ {f g : Module.End K (V ⊗[K] W)}, (∀ (m n : ℤ) (x : V) (y : W),
      T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x → T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y →
        f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y)) → f = g := by
    intro f g hfg
    refine TensorProduct.ext' fun x y => ?_
    refine Submodule.iSup_induction _ (motive := fun x => f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y))
      (hV ▸ Submodule.mem_top : x ∈ _) (fun m u hu => ?_) (by simp)
      (fun a b ha hb => by rw [TensorProduct.add_tmul, map_add, map_add, ha, hb])
    exact Submodule.iSup_induction _ (motive := fun y => f (u ⊗ₜ[K] y) = g (u ⊗ₜ[K] y))
      (hW ▸ Submodule.mem_top : y ∈ _)
      (fun n w hw => hfg m n u w (Module.End.mem_eigenspace_iff.1 hu)
        (Module.End.mem_eigenspace_iff.1 hw)) (by simp)
      (fun a b ha hb => by rw [TensorProduct.tmul_add, map_add, map_add, ha, hb])
  refine ⟨ext fun m n x y _ hy => ?_, ext fun m n x y hx _ => ?_, ext fun m n x y _ _ => ?_,
    ext fun m n x y hx hy => ?_⟩
  · rw [h.raise_tmul x y n hy, h'.raise_tmul x y n hy]
  · rw [h.lower_tmul x y m hx, h'.lower_tmul x y m hx]
  · rw [h.torus_tmul, h'.torus_tmul]
  · obtain ⟨L, hL⟩ := hE x
    rw [h.rmatrix_tmul x y m n L hx hy hL, h'.rmatrix_tmul x y m n L hx hy hL]

/-- A module spanned by weight vectors of integral weight is spanned by eigenvectors of `K_i` with
eigenvalues `q_i ^ m`. -/
theorem iSup_eigenspace_K_root
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤) (i : I) :
    ⨆ m : ℤ, Module.End.eigenspace (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
      ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) = ⊤ := by
  refine top_le_iff.mp (hM ▸ iSup_le fun x u hu => Submodule.mem_iSup_of_mem (x i) ?_)
  rw [Module.End.mem_eigenspace_iff, toEnd_apply, hu, weight_rootLattice_root,
    pow_symmetrizer_pow_four, zpow_mul, zpow_natCast]

/-- `Crystal.IsTensorRMatrix` agrees with `QuantumGroup.Uq.IsSlTwoRMatrix`.  Let `M` and `N` be
modules of a quantum group at `q = s ^ 4`, no root of unity, that are spanned by weight vectors of
integral weight, with `E_i` locally nilpotent on `M`.  For the operators of `E_i`, `F_i`, `K_i` on
`M` and on `N`, the operators `EM`, `FM`, `TM`, `R` satisfy `Crystal.IsTensorRMatrix` if and only if
`EM`, `FM`, `TM` are the operators of `E_i`, `F_i`, `K_i` on the module `M ⊗ N` and `R` satisfies
`QuantumGroup.Uq.IsSlTwoRMatrix`. -/
theorem isTensorRMatrix_iff (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) M (C.weight x) = ⊤)
    (hN : ⨆ x : I → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C) N (C.weight x) = ⊤) {i : I}
    (hE : ∀ x : M, ∃ n : ℕ, E K (s ^ 4) (RootDatum.rootLattice C) i ^ n • x = 0)
    {EM FM TM R : Module.End K (M ⊗[K] N)} :
    Crystal.IsTensorRMatrix (s ^ C.d i)
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) M
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) N (E K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) N (F K (s ^ 4) (RootDatum.rootLattice C) i))
        (toEnd (s ^ 4) (RootDatum.rootLattice C) N
          (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
        EM FM TM R ↔
      EM = Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N) (E K (s ^ 4) (RootDatum.rootLattice C) i) ∧
      FM = Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N) (F K (s ^ 4) (RootDatum.rootLattice C) i) ∧
      TM = Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Algebra.lsmul K K M)
        (Algebra.lsmul K K N)
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) ∧
      IsSlTwoRMatrix (C := C) s M N i R := by
  have key : ∀ {R : Module.End K (M ⊗[K] N)}, IsSlTwoRMatrix (C := C) s M N i R →
      Crystal.IsTensorRMatrix (s ^ C.d i) _ _ _ _ _ _ _ _ _ R := fun hR =>
    ⟨fun x _ _ hy => tensorRep_lsmul_E_tmul_of_weight i x hy,
      fun _ y _ hx => tensorRep_lsmul_F_tmul_of_weight i hx y, fun x y => tensorRep_K_tmul _ x y,
      fun _ _ _ _ _ hx hy hL => apply_tmul hs hR hx hy hL⟩
  constructor
  · intro h
    obtain ⟨R', hR'⟩ := exists_isSlTwoRMatrix hs hM hN i hE
    obtain ⟨h1, h2, h3, rfl⟩ := eq_of_isTensorRMatrix (iSup_eigenspace_K_root hM i)
      (iSup_eigenspace_K_root hN i) (fun x => (hE x).imp fun n hn => by rwa [toEnd_pow_apply])
      h (key hR')
    exact ⟨h1, h2, h3, hR'⟩
  · rintro ⟨rfl, rfl, rfl, hR⟩
    exact key hR

section Triple

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {v : Kˣ}
  {E F T : Module.End K V}

/-- The operator `T` of an integrable module of quantum `sl₂` is invertible. -/
theorem isUnit_torus (h : Crystal.IsSl2 v E F T) : IsUnit T := by
  rw [Module.End.isUnit_iff]
  constructor
  · have hle : (⊤ : Submodule K V) ≤ ⨆ (a : K) (_ : a ≠ 0), Module.End.eigenspace T a :=
      h.span_weight.ge.trans (iSup_le fun m => le_iSup₂ (f := fun a (_ : a ≠ 0) =>
        Module.End.eigenspace T a) ((v ^ m : Kˣ) : K) (Units.ne_zero _))
    rw [← LinearMap.ker_eq_bot, ← Module.End.eigenspace_zero, ← disjoint_top]
    exact (Module.End.eigenspaces_iSupIndep T 0).mono_right hle
  · rw [← LinearMap.range_eq_top, ← top_le_iff, ← h.span_weight]
    refine iSup_le fun m x hx => ⟨((v ^ (-m) : Kˣ) : K) • x, ?_⟩
    rw [map_smul, Module.End.mem_eigenspace_iff.1 hx, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The powers of an invertible operator on an eigenvector. -/
theorem zpow_apply_of_eigenvector {t : (Module.End K V)ˣ} {a : Kˣ} {x : V}
    (hx : (t : Module.End K V) x = (a : K) • x) (n : ℤ) :
    ((t ^ n : (Module.End K V)ˣ) : Module.End K V) x = ((a ^ n : Kˣ) : K) • x := by
  have hinv : ((t⁻¹ : (Module.End K V)ˣ) : Module.End K V) x = ((a⁻¹ : Kˣ) : K) • x := by
    have h := congrArg
      (fun y => ((a⁻¹ : Kˣ) : K) • ((t⁻¹ : (Module.End K V)ˣ) : Module.End K V) y) hx
    simp only [map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h
    rw [← h, ← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_apply]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, hx, map_smul, ih, smul_smul,
      ← Units.val_mul, mul_comm, ← zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, hinv, map_smul, ih, smul_smul,
      ← Units.val_mul, mul_comm, ← zpow_sub_one]

/-- Every integrable module of quantum `sl₂` in the sense of `Crystal.IsSl2` is a representation
of the quantum group of `CartanDatum.slTwo`. -/
theorem exists_rep (h : Crystal.IsSl2 v E F T) :
    ∃ ρ : Uq K v (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[K] Module.End K V,
      ρ (Uq.E K v _ 0) = E ∧ ρ (Uq.F K v _ 0) = F ∧
        ρ (Uq.K K v _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) = T := by
  obtain ⟨t, ht⟩ := isUnit_torus h
  have hd : ∀ i : Fin 1, CartanDatum.slTwo.d i = 1 := fun _ => rfl
  have hc : ∀ i j : Fin 1, CartanDatum.slTwo.cartan i j = 2 := fun i j => by
    rw [Subsingleton.elim i j]
    exact CartanDatum.slTwo.cartan_diag j
  have hp : ∀ (i : Fin 1) (μ : Fin 1 →₀ ℤ),
      (RootDatum.rootLattice CartanDatum.slTwo).pairing i μ = 2 * μ 0 := by
    intro i μ
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [RootDatum.rootLattice, Finsupp.liftAddHom_apply, Finsupp.sum_fintype, hd, hc, mul_comm]
  have hw : ∀ {m : ℤ} {x : V}, T x = ((v ^ m : Kˣ) : K) • x → ∀ n : ℤ,
      ((t ^ n : (Module.End K V)ˣ) : Module.End K V) x = ((v ^ (m * n) : Kˣ) : K) • x := by
    intro m x hx n
    rw [zpow_apply_of_eigenvector (ht ▸ hx), zpow_mul]
  refine ⟨Uq.lift (fun _ => E) (fun _ => F)
    (fun μ => ((t ^ μ 0 : (Module.End K V)ˣ) : Module.End K V)) (by simp)
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, Finsupp.add_apply]) (fun μ i => ?_)
    (fun μ i => ?_) (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij), by simp, by simp, ?_⟩
  · refine h.linearMap_ext fun m x hx => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
      hw (h.weight_raise m x hx), hw hx, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, hp]
    ring_nf
  · refine h.linearMap_ext fun m x hx => ?_
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
      hw (h.weight_lower m x hx), hw hx, map_smul, smul_smul, ← Units.val_mul, ← zpow_add, hp]
    ring_nf
  · refine h.linearMap_ext fun m x hx => ?_
    have hne : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact Crystal.sub_inv_ne_zero_of_not_root h.not_root
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h.comm m x hx,
      LinearMap.smul_apply, LinearMap.sub_apply, hw hx, hw hx, ← sub_smul, smul_smul, hd, pow_one]
    have hr : (RootDatum.rootLattice CartanDatum.slTwo).root i 0 = 1 := by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact Finsupp.single_eq_same
    rw [Finsupp.neg_apply, hr, mul_one, mul_neg_one, ← sub_inv_mul_qInt, inv_mul_cancel_left₀ hne]
  · rw [Uq.lift_K]
    simp [RootDatum.rootLattice, ht]

/-- In a representation of quantum `sl₂`, the eigenvectors of `K` with eigenvalue `q ^ m` are the
vectors of weight `m`. -/
theorem mem_weightSpace_of_eigenvector {q : Kˣ}
    {ρ : Uq K q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[K] Module.End K V} {m : ℤ} {u : V}
    (hu : ρ (Uq.K K q _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) u =
      ((q ^ m : Kˣ) : K) • u) :
    RepModule.of ρ u ∈ weightSpace q (RootDatum.rootLattice CartanDatum.slTwo) (RepModule ρ)
      (CartanDatum.slTwo.weight fun _ => m) := by
  let φ : Multiplicative (Fin 1 →₀ ℤ) →* Module.End K V :=
    { toFun := fun μ => ρ (Uq.K K q _ μ.toAdd)
      map_one' := by rw [toAdd_one, K_zero, map_one]
      map_mul' := fun a b => by rw [toAdd_mul, ← K_mul_K, map_mul] }
  intro μ
  have hμ : ρ (Uq.K K q _ μ) = ((φ.toHomUnits (Multiplicative.ofAdd
      ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) ^ μ 0 : (Module.End K V)ˣ) :
        Module.End K V) := by
    rw [← map_zpow, MonoidHom.coe_toHomUnits, ← ofAdd_zsmul]
    change _ = ρ (Uq.K K q _ (μ 0 • Finsupp.single 0 1))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg (fun μ => ρ (Uq.K K q _ μ)) (Finsupp.unique_single μ)
  rw [RepModule.smul_of, hμ, zpow_apply_of_eigenvector hu, ← zpow_mul]
  have hd : ∀ i : Fin 1, CartanDatum.slTwo.d i = 1 := fun _ => rfl
  have hw : CartanDatum.slTwo.weight (fun _ => m) μ = m * μ 0 := by
    simp [CartanDatum.weight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype, hd, mul_comm]
  rw [hw, map_smul]

end Triple

section Rep

variable {K : Type*} [Field K] {r : Kˣ} {V : Type*} [AddCommGroup V] [Module K V]
  {W : Type*} [AddCommGroup W] [Module K W]
  {ρ₁ : Uq K (r ^ 4) (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[K] Module.End K V}
  {ρ₂ : Uq K (r ^ 4) (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[K] Module.End K W}
  {E₁ F₁ T₁ : Module.End K V} {E₂ F₂ T₂ : Module.End K W}

/-- `Crystal.IsTensorRMatrix` agrees with `QuantumGroup.Uq.IsSlTwoRMatrix` for any two integrable
modules of quantum `sl₂`.  Let `ρ₁` and `ρ₂` be the representations given by the operators `E₁`,
`F₁`, `T₁` and `E₂`, `F₂`, `T₂` (they exist by `exists_rep`).  Then `EM`, `FM`, `TM`, `R` satisfy
`Crystal.IsTensorRMatrix` if and only if `EM`, `FM`, `TM` are the operators of the generators in the
tensor product of `ρ₁` and `ρ₂` and `R` satisfies `QuantumGroup.Uq.IsSlTwoRMatrix`. -/
theorem isTensorRMatrix_iff_rep (h₁ : Crystal.IsSl2 (r ^ 4) E₁ F₁ T₁)
    (h₂ : Crystal.IsSl2 (r ^ 4) E₂ F₂ T₂)
    (hE₁ : ρ₁ (Uq.E K (r ^ 4) _ 0) = E₁) (hF₁ : ρ₁ (Uq.F K (r ^ 4) _ 0) = F₁)
    (hT₁ : ρ₁ (Uq.K K (r ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) = T₁)
    (hE₂ : ρ₂ (Uq.E K (r ^ 4) _ 0) = E₂) (hF₂ : ρ₂ (Uq.F K (r ^ 4) _ 0) = F₂)
    (hT₂ : ρ₂ (Uq.K K (r ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) = T₂)
    {EM FM TM : Module.End K (V ⊗[K] W)} {R : Module.End K (RepModule ρ₁ ⊗[K] RepModule ρ₂)} :
    Crystal.IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM FM TM R ↔
      EM = Hopf.tensorRep ρ₁ ρ₂ (Uq.E K (r ^ 4) _ 0) ∧
      FM = Hopf.tensorRep ρ₁ ρ₂ (Uq.F K (r ^ 4) _ 0) ∧
      TM = Hopf.tensorRep ρ₁ ρ₂
        (Uq.K K (r ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) ∧
      IsSlTwoRMatrix (C := CartanDatum.slTwo) r (RepModule ρ₁) (RepModule ρ₂) 0 R := by
  subst hE₁ hF₁ hT₁ hE₂ hF₂ hT₂
  have hM : ⨆ x : Fin 1 → ℤ, weightSpace (r ^ 4) (RootDatum.rootLattice CartanDatum.slTwo)
      (RepModule ρ₁) (CartanDatum.slTwo.weight x) = ⊤ :=
    top_le_iff.mp (h₁.span_weight ▸ iSup_le fun m u hu => Submodule.mem_iSup_of_mem _
      (mem_weightSpace_of_eigenvector (Module.End.mem_eigenspace_iff.1 hu)))
  have hN : ⨆ x : Fin 1 → ℤ, weightSpace (r ^ 4) (RootDatum.rootLattice CartanDatum.slTwo)
      (RepModule ρ₂) (CartanDatum.slTwo.weight x) = ⊤ :=
    top_le_iff.mp (h₂.span_weight ▸ iSup_le fun m u hu => Submodule.mem_iSup_of_mem _
      (mem_weightSpace_of_eigenvector (Module.End.mem_eigenspace_iff.1 hu)))
  have h := isTensorRMatrix_iff (C := CartanDatum.slTwo) (M := RepModule ρ₁) (N := RepModule ρ₂)
    (s := r) (i := 0) (fun n hn => by exact_mod_cast h₁.not_root n (by exact_mod_cast hn)) hM hN
    (fun x => by
      obtain ⟨n, hn⟩ := h₁.nilpotent_raise x
      refine ⟨n, ?_⟩
      rw [← map_pow] at hn
      exact hn) (EM := EM) (FM := FM) (TM := TM) (R := R)
  have hr : r ^ CartanDatum.slTwo.d 0 = r := pow_one r
  rw [hr] at h
  exact h

end Rep

section Sign

variable (s : ℚˣ)

/-- The representation of quantum `sl₂` on the rational numbers that kills `E` and `F` and sends
`K` to `-1`. -/
noncomputable def signRep : Uq ℚ (s ^ 4) (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[ℚ]
    Module.End ℚ ℚ :=
  scalarRep ℚ (signHom (s ^ 4) (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.applyAddHom 0))

variable {s}

/-- No non-zero vector of `signRep` is an eigenvector of `K` with eigenvalue a power of `s ^ 4`. -/
theorem eq_zero_of_signRep_K {m : ℤ} {x : ℚ}
    (hx : signRep s (Uq.K ℚ (s ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) x =
      (((s ^ 4) ^ m : ℚˣ) : ℚ) • x) : x = 0 := by
  have hpos : (0 : ℚ) < (((s ^ 4) ^ m : ℚˣ) : ℚ) := by
    rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
    exact zpow_pos ((show Even 4 by decide).pow_pos s.ne_zero) m
  have hneg : signHom (s ^ 4) (RootDatum.rootLattice CartanDatum.slTwo) (Finsupp.applyAddHom 0)
      (Uq.K ℚ (s ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)) = -1 := by
    rw [signHom_K]
    simp [RootDatum.rootLattice]
  rw [signRep, scalarRep_apply, hneg, ← sub_eq_zero, ← sub_smul] at hx
  exact (smul_eq_zero.1 hx).resolve_left (by linarith)

/-- On modules without weight vectors the two conditions differ: on the tensor square of `signRep`
every operator `R` satisfies `Crystal.IsTensorRMatrix`, whereas none satisfies
`QuantumGroup.Uq.IsSlTwoRMatrix`, which requires that the modules be spanned by weight vectors. -/
theorem isTensorRMatrix_signRep
    (R : Module.End ℚ (RepModule (signRep s) ⊗[ℚ] RepModule (signRep s))) :
    Crystal.IsTensorRMatrix s (signRep s (Uq.E ℚ (s ^ 4) _ 0)) (signRep s (Uq.F ℚ (s ^ 4) _ 0))
        (signRep s (Uq.K ℚ (s ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)))
        (signRep s (Uq.E ℚ (s ^ 4) _ 0)) (signRep s (Uq.F ℚ (s ^ 4) _ 0))
        (signRep s (Uq.K ℚ (s ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0)))
        (Hopf.tensorRep (signRep s) (signRep s) (Uq.E ℚ (s ^ 4) _ 0))
        (Hopf.tensorRep (signRep s) (signRep s) (Uq.F ℚ (s ^ 4) _ 0))
        (Hopf.tensorRep (signRep s) (signRep s)
          (Uq.K ℚ (s ^ 4) _ ((RootDatum.rootLattice CartanDatum.slTwo).root 0))) R ∧
      ¬ IsSlTwoRMatrix (C := CartanDatum.slTwo) s (RepModule (signRep s)) (RepModule (signRep s)) 0
        R := by
  refine ⟨⟨fun x y n hy => ?_, fun x y m hx => ?_, fun x y => ?_, fun x y m n L hx hy hL => ?_⟩,
    fun h => ?_⟩
  · rw [eq_zero_of_signRep_K hy]; simp
  · rw [eq_zero_of_signRep_K hx]; simp
  · rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (isGroupLikeElem_K _), TensorProduct.map_tmul]
  · rw [eq_zero_of_signRep_K hx]
    refine (congrArg R (TensorProduct.zero_tmul ℚ y)).trans
      ((map_zero R).trans (Finset.sum_eq_zero fun k _ => ?_).symm)
    rw [map_zero, TensorProduct.zero_tmul, smul_zero]
    rfl
  · have : Nontrivial (RepModule (signRep s)) := inferInstanceAs (Nontrivial ℚ)
    refine bot_ne_top ((iSup_eq_bot.2 fun x => eq_bot_iff.2 fun u hu =>
      (Submodule.mem_bot ℚ).2 (eq_zero_of_signRep_K (s := s) (m := x 0) ?_)).symm.trans h.1)
    refine (hu _).trans ?_
    rw [weight_rootLattice_root, show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul]
    rfl

end Sign

end Published.Links.SlTwoRMatrix
