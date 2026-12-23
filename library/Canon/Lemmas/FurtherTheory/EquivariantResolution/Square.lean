import Canon.Lemmas.FurtherTheory.EquivariantResolution.Functor

/-!
# The square of the total differential of a resolution

The total differential of the resolution of a factorization of `F` has square `F`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (lieC isHomogeneousFor_diff)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} (X : MixedFactorization S F graded)

/-- The square of the form of the differentials, with their Chevalley–Eilenberg differential, is the
potential. -/
theorem square_diffForm : compMap (diffForm X) (diffForm X) +
    ceForm (homRoot (sectionRoot X) (sectionRoot X)) (diffForm X) =
      Forms.single ∅ fun _ => potentialMap X := by
  refine eq_of_evalForm (σ := sectionParity X) (σ' := sectionParity X) fun m =>
    points_injective ?_
  set m' : Finset (Root n ℓ) → Unit → regularMaps S.ring X.carrier := Forms.single ∅ fun _ => m
    with hm'
  have hs := sectionParity_sectionParity X
  have hx := sectionParity_sectionRoot X
  have ht := totalSign_fieldForm (X := X) (Y := X) X.isTorusHomogeneous
  have h₁ := ceForm_evalForm hs hs hx hx (diffForm X) m'
  have h₂ : X.total (X.total (points m')) = S.potentialMul F (points m') :=
    X.total_total _ (points_mem_cochains m')
  have h₃ := evalForm_compForm (σ := sectionParity X) (σ'' := sectionParity X) hs (diffForm X)
    (diffForm X) m'
  have h₄ : S.potentialMul F (points m') = points (evalForm (sectionParity X) (sectionParity X)
      (Forms.single ∅ fun _ => potentialMap X) m') := by
    rw [evalForm, hm', Forms.mul_single_empty]
    funext T z
    by_cases hT : T = ∅
    · subst hT
      simp only [potentialMul, points, Forms.single_apply_self]
      rfl
    · simp [potentialMul, points, Forms.single_apply_ne hT]
  rw [← h₄, ← h₂, total_points, total_points, ceForm_add, ceForm_ceForm
    (isRootFamily_lieLinear X.rational), zero_add, h₁, ht]
  congr 1
  simp only [evalForm, Forms.add_mul, Forms.mul_add, Forms.smul_const_mul] at h₃ ⊢
  rw [h₃, zpow_one]
  module

/-- The potential is invariant under the unipotent radicals. -/
theorem sectionRoot_potentialMap (a : Root n ℓ) (m : regularMaps S.ring X.carrier) :
    sectionRoot X a (potentialMap X m) = potentialMap X (sectionRoot X a m) := by
  have hv : ∀ v : regularMaps S.ring X.carrier, X.total (points (Forms.single ∅ fun _ => v)) {a} =
      (sectionRoot X a v + diffForm X {a} () v).1 := fun v => by
    funext z
    have h := ceForm_single_empty_singleton (sectionRoot X) (fun _ : Unit => v) a ()
    rw [total_points, evalForm, Forms.mul_single_empty, points, Pi.add_apply, Pi.add_apply, h]
    rfl
  have hF : S.potentialMul F (points (Forms.single ∅ fun _ => m)) =
      points (Forms.single ∅ fun _ => potentialMap X m) := by
    funext T z
    by_cases hT : T = ∅
    · subst hT
      simp only [potentialMul, points, Forms.single_apply_self]
      rfl
    · simp [potentialMul, points, Forms.single_apply_ne hT]
  have hm := points_mem_cochains (S := S) (Forms.single (∅ : Finset (Root n ℓ)) fun _ => m)
  have h : X.total (S.potentialMul F (points (Forms.single ∅ fun _ => m))) =
      S.potentialMul F (X.total (points (Forms.single ∅ fun _ => m))) :=
    (congrArg X.total (X.total_total _ hm)).symm.trans (X.total_total _ (X.total_mem_cochains hm))
  rw [hF] at h
  refine Subtype.ext (funext fun z => ?_)
  have h₁ := congrFun (congrFun h {a}) z
  rw [hv] at h₁
  have h₂ : (S.potentialMul F (X.total (points (Forms.single ∅ fun _ => m)))) {a} z =
      F z • (sectionRoot X a m + diffForm X {a} () m).1 z :=
    congrArg (F z • ·) (congrFun (hv m) z)
  have h₃ : (diffForm X {a} () (potentialMap X m)).1 z = F z • (diffForm X {a} () m).1 z :=
    map_smul (X.diff {a} z) _ _
  rw [h₂, Submodule.coe_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply, h₃, smul_add,
    add_left_inj] at h₁
  exact h₁

variable {X} {Y : MixedFactorization S F graded}

/-- The map of resolutions of a linear map that commutes with the root vectors. -/
theorem resMap_single {L : regularMaps S.ring X.carrier →ₗ[ℂ] regularMaps S.ring Y.carrier}
    (hL : ∀ a m, L (sectionRoot X a m) = sectionRoot Y a (L m)) (k : ℕ) :
    resMap k (Forms.single ∅ fun _ => L) =
      TensorProduct.map ((degreeSign : Module.End ℂ (Chains n ℓ)) ^ k) L := by
  have hs : ∀ (a : Root n ℓ) (v : Chains n ℓ),
      ((degreeSign : Module.End ℂ (Chains n ℓ)) ^ k) (leftRoot a v) =
        leftRoot a (((degreeSign : Module.End ℂ (Chains n ℓ)) ^ k) v) := fun a v => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      funext T
      simp [degreeSign]
  have hm : ∀ T : Finset (Root n ℓ), ((degreeSign : Module.End ℂ (Chains n ℓ)) ^ k) (monomial T) =
      (-1 : ℂ) ^ (k * T.card) • monomial T := fun T => by
    clear hs
    induction k with
    | zero => simp
    | succ k ih =>
      have h := degreeSign_smul_monomial (1 : Env n ℓ) T
      rw [one_smul] at h
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, add_mul, one_mul, pow_add]
  refine ext_of_monomial (resMap_root _ _) (fun a t => ?_) fun T m => ?_
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v m => simp only [tensorRoot_tmul, map_add, TensorProduct.map_tmul, hs, hL]
  · rw [formMap_monomial _ _ (sectionParity_sectionParity Y), TensorProduct.map_tmul, hm,
      Finset.sum_eq_single T]
    · simp [Forms.single_apply_self, TensorProduct.smul_tmul']
    · intro U hU h
      have : T \ U ≠ ∅ := by
        rw [Ne, Finset.sdiff_eq_empty_iff_subset]
        exact fun hTU => h ((Finset.mem_powerset.1 hU).antisymm hTU)
      simp [Forms.single_apply_ne this]
    · exact fun h => absurd (Finset.mem_powerset_self T) h

/-- The total differential of a resolution squares to the potential. -/
theorem resTotal_resTotal (t : Resolved X) :
    resTotal X (resTotal X t) = (potentialMap X).lTensor (Chains n ℓ) t := by
  have ht : ∀ t, resParity X (resMap 1 (diffForm X) t) =
      (-1 : ℂ) ^ 1 • resMap 1 (diffForm X) (resParity X t) := fun t =>
    (isResolvedMap_formMap (isHomogeneousFor_diff X)).parity t
  have h₁ := resMap_comp (l := 1) ht (diffForm X)
  have h₂ := ceTensor_comp_resMap 1 (diffForm X)
  have h₃ := resMap_add 2 (compMap (diffForm X) (diffForm X))
    (ceForm (homRoot (sectionRoot X) (sectionRoot X)) (diffForm X))
  rw [square_diffForm, resMap_single (fun a m => (sectionRoot_potentialMap X a m).symm)] at h₃
  have e₁ := LinearMap.congr_fun h₁ t
  have e₂ := LinearMap.congr_fun h₂ t
  have e₃ := LinearMap.congr_fun h₃ t
  have hσ : (degreeSign : Module.End ℂ (Chains n ℓ)) ^ 2 = 1 := LinearMap.ext fun v => by
    rw [pow_two, Module.End.mul_apply, degreeSign_degreeSign, Module.End.one_apply]
  rw [hσ] at e₃
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    pow_one] at e₁ e₂ e₃
  simp only [resTotal, LinearMap.add_apply, map_add, ceTensor_ceTensor, zero_add]
  refine Eq.trans ?_ e₃.symm
  rw [← e₂, ← e₁]
  module

end FurtherTheory.EquivariantResolution
