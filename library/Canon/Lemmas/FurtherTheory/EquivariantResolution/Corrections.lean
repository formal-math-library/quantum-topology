import Canon.Lemmas.FurtherTheory.EquivariantResolution.Projection

/-!
# Total differentials of a resolution

A map between resolutions `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` that commutes with `U(𝔫^ℓ)` and preserves the
subspaces `Λ 𝔫^ℓ ⊗ M` is given by an arbitrary linear map between these subspaces.  If its
commutator with the Chevalley–Eilenberg differentials also preserves the subspaces, then the map
commutes with the contractions, so it is itself the contraction with a form with values in the
linear maps between the modules.

## Main results

* `FurtherTheory.EquivariantResolution.eq_resMap_of_commutator`: the map is a contraction.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

variable {n ℓ : ℕ}

/-! ### The coefficient of a root vector -/

theorem isRootFamily_matrix : IsRootFamily fun a : Root n ℓ => (rootVector a).1 := fun a b => by
  rw [rootVector_mul, rootVector_mul]

/-- The coefficient of a root vector in an element of `U(𝔫^ℓ)` of degree at most one: an entry of
its matrix. -/
def rootCoeff (a : Root n ℓ) : Env n ℓ →ₗ[ℂ] Env n ℓ :=
  Algebra.linearMap ℂ (Env n ℓ) ∘ₗ Matrix.entryLinearMap ℂ ℂ a.row a.col ∘ₗ
    LinearMap.proj a.copy ∘ₗ (liftRoots _ isRootFamily_matrix).toLinearMap

theorem rootCoeff_one (a : Root n ℓ) : rootCoeff a 1 = 0 := by
  simp [rootCoeff, Matrix.one_apply_ne a.row_lt_col.ne]

theorem rootCoeff_envRoot (a b : Root n ℓ) :
    rootCoeff a (envRoot b) = if b = a then 1 else 0 := by
  have h : rootCoeff a (envRoot b) =
      algebraMap ℂ (Env n ℓ) ((rootVector b).1 a.copy a.row a.col) := by
    simp [rootCoeff]
  rw [h, ← Finsupp.single_apply]
  have h' : (rootVector b).1 a.copy a.row a.col = (rootBasis n ℓ).repr (rootVector b) a := rfl
  rw [h', ← rootBasis_apply, Module.Basis.repr_self]
  by_cases hab : b = a <;> simp [hab]

/-! ### Constant chains -/

variable (n ℓ) in
/-- The exterior algebra `Λ 𝔫^ℓ` in `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`. -/
def scalarChains : Submodule ℂ (Chains n ℓ) :=
  Submodule.span ℂ (Set.range monomial)

theorem monomial_mem_scalarChains (T : Finset (Root n ℓ)) : monomial T ∈ scalarChains n ℓ :=
  Submodule.subset_span ⟨T, rfl⟩

theorem scalarChains_le_comap {L : Module.End ℂ (Chains n ℓ)}
    (h : ∀ T, L (monomial T) ∈ scalarChains n ℓ) : ∀ v ∈ scalarChains n ℓ, L v ∈ scalarChains n ℓ :=
  fun _ hv => (Submodule.span_le (p := (scalarChains n ℓ).comap L)).2
    (Set.range_subset_iff.2 h) hv

theorem intChain_mem_scalarChains (a : Root n ℓ) :
    ∀ v ∈ scalarChains n ℓ, intChain a v ∈ scalarChains n ℓ :=
  scalarChains_le_comap fun T => by
    have h := congrFun (congrFun (ext_universalForm a) T) ()
    show intChain a (universalForm n ℓ T ()) ∈ scalarChains n ℓ
    rw [← h, Forms.ext_apply]
    split_ifs
    · exact Submodule.smul_mem _ _ (monomial_mem_scalarChains _)
    · exact Submodule.zero_mem _

theorem extChain_mem_scalarChains (a : Root n ℓ) :
    ∀ v ∈ scalarChains n ℓ, extChain a v ∈ scalarChains n ℓ :=
  scalarChains_le_comap fun T => by
    have h := congrFun (congrFun (int_universalForm a) T) ()
    show extChain a (universalForm n ℓ T ()) ∈ scalarChains n ℓ
    rw [← h, Forms.int]
    split_ifs
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (monomial_mem_scalarChains _)

theorem degreeSign_mem_scalarChains :
    ∀ v ∈ scalarChains n ℓ, degreeSign v ∈ scalarChains n ℓ :=
  scalarChains_le_comap fun T => by
    have h := degreeSign_smul_monomial (1 : Env n ℓ) T
    rw [one_smul] at h
    exact h ▸ Submodule.smul_mem _ _ (monomial_mem_scalarChains T)

theorem eq_of_mem_scalarChains {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L L' : Chains n ℓ →ₗ[ℂ] V} (h : ∀ T, L (monomial T) = L' (monomial T)) :
    ∀ v ∈ scalarChains n ℓ, L v = L' v := fun _ hv =>
  (Submodule.span_le (p := LinearMap.eqLocus L L')).2 (Set.range_subset_iff.2 h) hv

theorem rightRoot_eq_leftRoot (a : Root n ℓ) :
    ∀ v ∈ scalarChains n ℓ, rightRoot a v = leftRoot a v :=
  eq_of_mem_scalarChains fun T => funext fun S => by
    by_cases h : S = T
    · subst h; simp [monomial]
    · simp [monomial, h]

theorem coeffMap_rootCoeff (a : Root n ℓ) :
    ∀ v ∈ scalarChains n ℓ, coeffMap (rootCoeff a) v = 0 :=
  eq_of_mem_scalarChains (L' := 0) fun T => funext fun S => by
    by_cases h : S = T
    · subst h; simp [monomial, rootCoeff_one]
    · simp [monomial, h]

theorem coeffMap_rootCoeff_leftRoot (a b : Root n ℓ) : ∀ v ∈ scalarChains n ℓ,
    coeffMap (rootCoeff a) (leftRoot b v) = if b = a then v else 0 := by
  have h : ∀ v ∈ scalarChains n ℓ, (coeffMap (rootCoeff a) * leftRoot b) v =
      (if b = a then (1 : Module.End ℂ (Chains n ℓ)) else 0) v :=
    eq_of_mem_scalarChains fun T => funext fun S => by
      by_cases h : S = T
      · subst h
        by_cases hab : b = a <;> simp [monomial, rootCoeff_envRoot, hab]
      · by_cases hab : b = a <;> simp [monomial, hab, h]
  intro v hv
  refine (h v hv).trans ?_
  split_ifs <;> rfl

/-- The differential of a constant chain, up to constant chains. -/
theorem ceChain_add_mem (v : Chains n ℓ) (hv : v ∈ scalarChains n ℓ) :
    ceChain v + ∑ a, leftRoot a (intChain a (degreeSign v)) ∈ scalarChains n ℓ := by
  have hw := degreeSign_mem_scalarChains v hv
  have h : ∀ a : Root n ℓ, intChain a (rightRoot a (degreeSign v)) =
      leftRoot a (intChain a (degreeSign v)) := fun a => by
    rw [intChain_coeffMap]
    exact rightRoot_eq_leftRoot a _ (intChain_mem_scalarChains a _ hw)
  rw [ceChain_eq, boundary]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, h,
    Finset.sum_sub_distrib, neg_sub, sub_add_cancel]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun j _ =>
    extChain_mem_scalarChains _ _ (intChain_mem_scalarChains _ _ (intChain_mem_scalarChains _ _ hw))

/-! ### Constants in the resolution of a module -/

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {x : Root n ℓ → Module.End ℂ M} {x' : Root n ℓ → Module.End ℂ M'}

variable (n ℓ M) in
/-- The subspace `Λ 𝔫^ℓ ⊗ M` of the resolution. -/
def constants : Submodule ℂ (Chains n ℓ ⊗[ℂ] M) :=
  Submodule.span ℂ {t | ∃ v ∈ scalarChains n ℓ, ∃ m, t = v ⊗ₜ m}

theorem tmul_mem_constants {v : Chains n ℓ} (hv : v ∈ scalarChains n ℓ) (m : M) :
    v ⊗ₜ m ∈ constants n ℓ M :=
  Submodule.subset_span ⟨v, hv, m, rfl⟩

/-- The contraction with a root, on the resolution. -/
def contraction (a : Root n ℓ) : Module.End ℂ (Chains n ℓ ⊗[ℂ] M) :=
  (intChain a * degreeSign).rTensor M

/-- The coefficient of a root vector, on the resolution. -/
def rootPart (a : Root n ℓ) : Module.End ℂ (Chains n ℓ ⊗[ℂ] M) :=
  (coeffMap (rootCoeff a)).rTensor M

theorem constants_induction {N : Submodule ℂ (Chains n ℓ ⊗[ℂ] M)}
    (h : ∀ v ∈ scalarChains n ℓ, ∀ m, v ⊗ₜ m ∈ N) : constants n ℓ M ≤ N :=
  Submodule.span_le.2 fun _ ⟨v, hv, m, e⟩ => e ▸ h v hv m

theorem contraction_mem_constants (a : Root n ℓ) :
    ∀ t ∈ constants n ℓ M, contraction a t ∈ constants n ℓ M :=
  constants_induction (N := (constants n ℓ M).comap (contraction a)) fun v hv m =>
    tmul_mem_constants (intChain_mem_scalarChains a _ (degreeSign_mem_scalarChains v hv)) m

theorem rootPart_constants (a : Root n ℓ) : ∀ t ∈ constants n ℓ M, rootPart a t = 0 :=
  constants_induction (N := LinearMap.ker (rootPart a)) fun v hv m => by
    rw [LinearMap.mem_ker, rootPart, LinearMap.rTensor_tmul, coeffMap_rootCoeff a v hv,
      TensorProduct.zero_tmul]

theorem rootPart_tensorRoot (a b : Root n ℓ) : ∀ t ∈ constants n ℓ M,
    rootPart a (tensorRoot leftRoot x b t) = if b = a then t else 0 := by
  have h := constants_induction (N := LinearMap.eqLocus (rootPart a * tensorRoot leftRoot x b)
    (if b = a then (1 : Module.End ℂ (Chains n ℓ ⊗[ℂ] M)) else 0)) fun v hv m => by
      rw [LinearMap.mem_eqLocus, Module.End.mul_apply, tensorRoot_tmul, map_add, rootPart,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, coeffMap_rootCoeff a v hv,
        coeffMap_rootCoeff_leftRoot a b v hv, TensorProduct.zero_tmul, add_zero]
      split_ifs
      · rfl
      · exact TensorProduct.zero_tmul _ _
  intro t ht
  refine (h ht).trans ?_
  split_ifs <;> rfl

/-- The differential of a constant, up to constants. -/
theorem ceTensor_add_mem (x : Root n ℓ → Module.End ℂ M) {t : Chains n ℓ ⊗[ℂ] M}
    (ht : t ∈ constants n ℓ M) :
    ceTensor n ℓ M t + ∑ a, tensorRoot leftRoot x a (contraction a t) ∈ constants n ℓ M := by
  have h := constants_induction (N := (constants n ℓ M).comap
    (ceTensor n ℓ M + ∑ a, tensorRoot leftRoot x a * contraction a)) (fun v hv m => ?_) ht
  · simpa only [Submodule.mem_comap, LinearMap.add_apply, LinearMap.sum_apply,
      Module.End.mul_apply] using h
  · have h : (ceTensor n ℓ M + ∑ a, tensorRoot leftRoot x a * contraction a) (v ⊗ₜ m) =
        (ceChain v + ∑ a, leftRoot a (intChain a (degreeSign v))) ⊗ₜ m +
          ∑ a, intChain a (degreeSign v) ⊗ₜ x a m := by
      simp only [LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, contraction,
        LinearMap.rTensor_tmul, tensorRoot_tmul, Finset.sum_add_distrib, TensorProduct.add_tmul,
        TensorProduct.sum_tmul, add_assoc]
      rfl
    rw [Submodule.mem_comap, h]
    exact add_mem (tmul_mem_constants (ceChain_add_mem v hv) m) (Submodule.sum_mem _ fun a _ =>
      tmul_mem_constants (intChain_mem_scalarChains a _ (degreeSign_mem_scalarChains v hv)) _)

theorem rootPart_ceTensor (a : Root n ℓ) {t : Chains n ℓ ⊗[ℂ] M} (ht : t ∈ constants n ℓ M) :
    rootPart a (ceTensor n ℓ M t) = -contraction a t := by
  have h := rootPart_constants a _ (ceTensor_add_mem 0 ht)
  rw [map_add, map_sum, Finset.sum_congr rfl fun b _ => rootPart_tensorRoot a b _
    (contraction_mem_constants b t ht), Finset.sum_ite_eq' Finset.univ a,
    if_pos (Finset.mem_univ a)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- If a map preserves the constants, and so does its commutator with the differentials, for a sign
`ε`, then it commutes with the contractions up to this sign. -/
theorem contraction_comm {ε : ℂ} {Δ : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Chains n ℓ ⊗[ℂ] M'}
    (hroot : ∀ a t, Δ (tensorRoot leftRoot x a t) = tensorRoot leftRoot x' a (Δ t))
    (hΔ : ∀ t ∈ constants n ℓ M, Δ t ∈ constants n ℓ M')
    (hcomm : ∀ t ∈ constants n ℓ M,
      ceTensor n ℓ M' (Δ t) - ε • Δ (ceTensor n ℓ M t) ∈ constants n ℓ M')
    (a : Root n ℓ) {t : Chains n ℓ ⊗[ℂ] M} (ht : t ∈ constants n ℓ M) :
    contraction a (Δ t) = ε • Δ (contraction a t) := by
  have h := rootPart_constants a _ (hΔ _ (ceTensor_add_mem x ht))
  simp only [map_add, map_sum, hroot] at h
  rw [Finset.sum_congr rfl fun b _ => rootPart_tensorRoot a b _
    (hΔ _ (contraction_mem_constants b t ht)), Finset.sum_ite_eq' Finset.univ a,
    if_pos (Finset.mem_univ a)] at h
  have h' := rootPart_constants a _ (hcomm t ht)
  rw [map_sub, map_smul, rootPart_ceTensor a (hΔ t ht), eq_neg_of_add_eq_zero_left h, smul_neg,
    sub_neg_eq_add] at h'
  exact (neg_add_eq_zero.1 h')

/-- A constant is zero if its contractions and its component in degree zero are. -/
theorem eq_zero_of_contraction {t : Chains n ℓ ⊗[ℂ] M} (ht : t ∈ constants n ℓ M)
    (h : ∀ a, contraction a t = 0) (h₀ : (counit n ℓ).rTensor M t = 0) : t = 0 := by
  have hU : ∀ U : Finset (Root n ℓ),
      (LinearMap.proj U : Chains n ℓ →ₗ[ℂ] Env n ℓ).rTensor M t = 0 := fun U => by
    rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have e : LinearMap.rTensor M (LinearMap.proj ∅ : Chains n ℓ →ₗ[ℂ] Env n ℓ) t =
          (Algebra.linearMap ℂ (Env n ℓ)).rTensor M ((counit n ℓ).rTensor M t) :=
        constants_induction (N := LinearMap.eqLocus (LinearMap.rTensor M (LinearMap.proj ∅))
          ((Algebra.linearMap ℂ (Env n ℓ)).rTensor M ∘ₗ (counit n ℓ).rTensor M))
          (fun v hv m => ?_) ht
      · rw [e, h₀, map_zero]
      · have := eq_of_mem_scalarChains (L := LinearMap.proj ∅)
          (L' := Algebra.linearMap ℂ (Env n ℓ) ∘ₗ counit n ℓ) (fun T => ?_) v hv
        · exact congrArg (· ⊗ₜ[ℂ] m) this
        · by_cases hT : ∅ = T
          · subst hT; simp [counit, monomial]
          · simp [counit, monomial, hT]
    · have e : (LinearMap.proj (U.erase a) : Chains n ℓ →ₗ[ℂ] Env n ℓ) ∘ₗ
          (intChain a * degreeSign) =
          (Forms.shuffle {a} (U.erase a) * (-1 : ℂ) ^ U.card) • LinearMap.proj U := by
        refine LinearMap.ext fun v => ?_
        show Forms.int a (fun T (_ : Unit) => degreeSign v T) (U.erase a) () = _
        rw [Forms.int, if_neg (Finset.notMem_erase a U), Finset.insert_erase ha]
        simp [degreeSign, smul_smul]
      have h₁ := congrArg ((LinearMap.proj (U.erase a) : Chains n ℓ →ₗ[ℂ] Env n ℓ).rTensor M) (h a)
      rw [contraction, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e, LinearMap.rTensor_smul,
        map_zero, LinearMap.smul_apply] at h₁
      refine (smul_eq_zero.1 h₁).resolve_left (mul_ne_zero (fun h => ?_) (pow_ne_zero _ (by simp)))
      have := Forms.shuffle_mul_self {a} (U.erase a)
      simp [h] at this
  have e : ∑ U, LinearMap.single ℂ (fun _ : Finset (Root n ℓ) => Env n ℓ) U ∘ₗ
      LinearMap.proj U = LinearMap.id :=
    LinearMap.ext fun v => by simp [LinearMap.sum_apply, Finset.univ_sum_single]
  have h₁ := LinearMap.congr_fun (congrArg (LinearMap.rTensor M) e) t
  rw [LinearMap.rTensor_id, LinearMap.id_apply, ← LinearMap.coe_rTensorHom, map_sum,
    LinearMap.sum_apply] at h₁
  exact h₁.symm.trans (Finset.sum_eq_zero fun U _ => by
    rw [LinearMap.coe_rTensorHom, LinearMap.rTensor_comp, LinearMap.comp_apply, hU, map_zero])

/-- Two maps that commute with the contractions up to the same sign agree if their components in
degree zero do. -/
theorem eq_of_contraction_comm {ε : ℂ} {Δ Δ' : Chains n ℓ ⊗[ℂ] M →ₗ[ℂ] Chains n ℓ ⊗[ℂ] M'}
    (hroot : ∀ a t, Δ (tensorRoot leftRoot x a t) = tensorRoot leftRoot x' a (Δ t))
    (hroot' : ∀ a t, Δ' (tensorRoot leftRoot x a t) = tensorRoot leftRoot x' a (Δ' t))
    (hΔ : ∀ t ∈ constants n ℓ M, Δ t ∈ constants n ℓ M')
    (hΔ' : ∀ t ∈ constants n ℓ M, Δ' t ∈ constants n ℓ M')
    (hcomm : ∀ a, ∀ t ∈ constants n ℓ M, contraction a (Δ t) = ε • Δ (contraction a t))
    (hcomm' : ∀ a, ∀ t ∈ constants n ℓ M, contraction a (Δ' t) = ε • Δ' (contraction a t))
    (h : ∀ T m, (counit n ℓ).rTensor M' (Δ (monomial T ⊗ₜ m)) =
      (counit n ℓ).rTensor M' (Δ' (monomial T ⊗ₜ m))) : Δ = Δ' := by
  refine ext_of_monomial hroot hroot' fun T m => sub_eq_zero.1 ?_
  induction T using Finset.strongInduction generalizing m with
  | H T ih =>
    have ht := tmul_mem_constants (monomial_mem_scalarChains T) m
    refine eq_zero_of_contraction (sub_mem (hΔ _ ht) (hΔ' _ ht)) (fun a => ?_) ?_
    · have e : (contraction a (monomial T ⊗ₜ m) : Chains n ℓ ⊗[ℂ] M) =
          ((-1 : ℂ) ^ T.card • intChain a (monomial T)) ⊗ₜ m := by
        have h := degreeSign_smul_monomial (1 : Env n ℓ) T
        rw [one_smul] at h
        rw [contraction, LinearMap.rTensor_tmul, Module.End.mul_apply, h, map_smul]
      have e' : intChain a (monomial T) = if a ∈ T then
          Forms.shuffle {a} (T.erase a) • monomial (T.erase a) else (0 : Chains n ℓ) := by
        have h := congrFun (congrFun (ext_universalForm a) T) ()
        rw [Forms.ext_apply] at h
        exact h.symm
      rw [map_sub, hcomm a _ ht, hcomm' a _ ht, e, e']
      split_ifs with ha
      · have := ih (T.erase a) (Finset.erase_ssubset ha) m
        rw [smul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul, sub_eq_zero.1 this, sub_self]
      · simp
    · rw [map_sub, h, sub_self]

/-! ### The resolution of a factorization -/

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} {X Y : MixedFactorization S F graded}

theorem resMap_mem_constants (k : ℕ) (f : MapForm X Y) :
    ∀ t ∈ constants n ℓ (regularMaps S.ring X.carrier),
      resMap k f t ∈ constants n ℓ (regularMaps S.ring Y.carrier) :=
  constants_induction (N := (constants n ℓ _).comap (resMap k f)) fun v hv m =>
    (Submodule.span_le (p := (constants n ℓ _).comap
      (resMap k f ∘ₗ (TensorProduct.mk ℂ (Chains n ℓ) _).flip m))).2
      (Set.range_subset_iff.2 fun T => by
        show resMap k f (monomial T ⊗ₜ m) ∈ constants n ℓ _
        rw [formMap_monomial _ _ (sectionParity_sectionParity Y)]
        exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _
          (tmul_mem_constants (monomial_mem_scalarChains U) _)) hv

/-- A map of resolutions that preserves the constants, and whose commutator with the differentials
does, is the contraction with a form. -/
theorem eq_resMap_of_commutator (k : ℕ) {Δ : Resolved X →ₗ[ℂ] Resolved Y}
    (hroot : ∀ a t, Δ (resRoot X a t) = resRoot Y a (Δ t))
    (hΔ : ∀ t ∈ constants n ℓ _, Δ t ∈ constants n ℓ _)
    (hcomm : ∀ t ∈ constants n ℓ _,
      ceTensor n ℓ _ (Δ t) - (-1 : ℂ) ^ k • Δ (ceTensor n ℓ _ t) ∈ constants n ℓ _) :
    Δ = resMap k (valueForm k (resCounit Y ∘ₗ Δ)) := by
  set f : MapForm X Y := valueForm k (resCounit Y ∘ₗ Δ) with hf
  refine eq_of_contraction_comm hroot (resMap_root k f) hΔ (resMap_mem_constants k f)
    (fun a t => contraction_comm hroot hΔ hcomm a)
    (fun a t => contraction_comm (resMap_root k f) (resMap_mem_constants k f) (fun t ht => ?_) a)
    fun T m => ?_
  · have h := LinearMap.congr_fun (ceTensor_comp_resMap k f) t
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h
    rw [h]
    exact resMap_mem_constants _ _ t ht
  · have h := LinearMap.congr_fun (congrFun (congrFun (valueForm_resCounit_resMap k f) T) ()) m
    rw [hf] at h
    have h1 : (-1 : ℂ) ^ (k * T.card) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (TensorProduct.lid ℂ _).injective (smul_right_injective _ h1 h.symm)

end FurtherTheory.EquivariantResolution
