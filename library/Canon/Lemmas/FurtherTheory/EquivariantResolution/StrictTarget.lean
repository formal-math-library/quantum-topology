import Canon.Lemmas.FurtherTheory.EquivariantResolution.Acyclic
import Canon.Lemmas.FurtherTheory.EquivariantResolution.Square

/-!
# Maps to the resolution of a strict factorization

The resolution of a module projects to the module.  For a factorization without corrections this
projection commutes with the differentials, and a map to the resolution is null-homotopic if its
composite with the projection is zero.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (weightGroup)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} {X Y : MixedFactorization S F graded} {p : ℤ}

variable (X) in
theorem potential_mem_ring (h : F ∉ S.ring) (w : X.carrier) : w = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  by_contra hφ
  refine h ?_
  have h₁ := linearMap_comp_mem_regularMaps φ
    (potential_mem X ⟨fun _ => w, const_mem_regularMaps w⟩)
  have h₂ := S.ring.smul_mem (regularMaps_complex.1 h₁) (φ w)⁻¹
  convert h₂ using 1
  funext z
  show F z = (φ w)⁻¹ * φ (F z • w)
  rw [map_smul, smul_eq_mul]
  field_simp

/-- Maps of resolutions commute with the potential. -/
theorem IsResolvedMap.potential {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (h : IsResolvedMap X Y p Ψ)
    (t : Resolved X) : Ψ ((potentialMap X).lTensor (Chains n ℓ) t) =
      (potentialMap Y).lTensor (Chains n ℓ) (Ψ t) := by
  by_cases hF : F ∈ S.ring
  · exact h.mul ⟨F, hF⟩ t
  · have hX : ∀ t : Resolved X, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | add t t' ht ht' => rw [ht, ht', add_zero]
      | tmul v m =>
        rw [show m = 0 from Subtype.ext (funext fun z => potential_mem_ring X hF (m.1 z)),
          TensorProduct.tmul_zero]
    rw [hX t, map_zero, map_zero, map_zero]

/-! ### The projection to the module -/

variable (X) in
/-- The projection of the resolution to the module. -/
def resCounit : Resolved X →ₗ[ℂ] regularMaps S.ring X.carrier :=
  (TensorProduct.lid ℂ _).toLinearMap ∘ₗ (counit n ℓ).rTensor _

theorem resCounit_tmul (v : Chains n ℓ) (m : regularMaps S.ring X.carrier) :
    resCounit X (v ⊗ₜ m) = counit n ℓ v • m := by
  simp [resCounit]

theorem resCounit_resRoot (a : Root n ℓ) (t : Resolved X) :
    resCounit X (resRoot X a t) = sectionRoot X a (resCounit X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    have h : counit n ℓ (leftRoot a v) = 0 := by simp [counit]
    rw [tensorRoot_tmul, map_add, resCounit_tmul, resCounit_tmul, resCounit_tmul, h, zero_smul,
      zero_add, map_smul]

/-- A map that commutes with the root vectors and vanishes on the monomials below a degree. -/
theorem comp_ceTensor_eq_zero {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {y : Root n ℓ → Module.End ℂ Q} {Θ : Resolved X →ₗ[ℂ] Q}
    (hΘ : ∀ a t, Θ (resRoot X a t) = y a (Θ t)) {T : Finset (Root n ℓ)}
    (h : ∀ U : Finset (Root n ℓ), U.card < T.card → ∀ m, Θ (monomial U ⊗ₜ m) = 0)
    (m : regularMaps S.ring X.carrier) : Θ (ceTensor n ℓ _ (monomial T ⊗ₜ m)) = 0 := by
  have e := LinearMap.congr_fun (congrFun (congrFun (valueForm_comp_ceTensor hΘ 0) T) ()) m
  have e₀ : ceForm (homRoot (sectionRoot X) y) (valueForm 0 Θ) T () = 0 :=
    ceForm_apply_eq_zero _ (fun U hU => funext fun _ => LinearMap.ext fun m => by
      simp [valueForm, h U hU m]) ()
  rw [Pi.smul_apply, Pi.smul_apply, e₀, smul_zero] at e
  have h1 : (-1 : ℂ) ^ ((0 + 1) * T.card) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (smul_eq_zero.1 e).resolve_left h1

/-! ### Strict factorizations -/

theorem diffForm_eq_single (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0) :
    diffForm Y = Forms.single ∅ fun _ => diffForm Y ∅ () := by
  funext T u
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self]
  · rw [Forms.single_apply_ne hT]
    refine LinearMap.ext fun m => Subtype.ext (funext fun z => ?_)
    show Y.diff T z (m.1 z) = 0
    rw [hY T hT]
    rfl

/-- The differential of a strict factorization commutes with the root vectors. -/
theorem diffForm_sectionRoot (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0) (a : Root n ℓ)
    (m : regularMaps S.ring Y.carrier) :
    diffForm Y ∅ () (sectionRoot Y a m) = sectionRoot Y a (diffForm Y ∅ () m) := by
  have h := congrFun (congrFun (square_diffForm Y) {a}) ()
  have hne : ({a} : Finset (Root n ℓ)) ≠ ∅ := Finset.singleton_ne_empty a
  rw [diffForm_eq_single hY, Pi.add_apply, Pi.add_apply, ceForm_single_empty_singleton,
    Forms.single_apply_ne hne] at h
  have h₁ : compMap (Forms.single ∅ fun _ => diffForm Y ∅ () : MapForm Y Y)
      (Forms.single ∅ fun _ => diffForm Y ∅ ()) {a} () = 0 := by
    refine (congrFun (congrFun (Forms.mul_single_empty _ _ _ _) {a}) ()).trans ?_
    rw [Forms.single_apply_ne hne]
    simp
  rw [h₁, zero_add] at h
  have h₂ := LinearMap.congr_fun h m
  rw [homRoot_apply] at h₂
  exact (sub_eq_zero.1 h₂).symm

theorem resTotal_tmul (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0) (v : Chains n ℓ)
    (m : regularMaps S.ring Y.carrier) : resTotal Y (v ⊗ₜ m) =
      ceChain v ⊗ₜ m + degreeSign v ⊗ₜ diffForm Y ∅ () m := by
  have h := LinearMap.congr_fun (resMap_single (diffForm_sectionRoot hY) 1) (v ⊗ₜ m)
  rw [← diffForm_eq_single hY, pow_one, TensorProduct.map_tmul] at h
  exact congrArg (ceChain v ⊗ₜ m + ·) h

theorem resCounit_resTotal (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0) (t : Resolved Y) :
    resCounit Y (resTotal Y t) = diffForm Y ∅ () (resCounit Y t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    rw [resTotal_tmul hY, map_add, resCounit_tmul, resCounit_tmul, resCounit_tmul, counit_ceChain,
      counit_degreeSign, zero_smul, zero_add, map_smul]

/-! ### The homotopy -/

/-- A closed map of resolutions with zero projection is a boundary in the lowest degree where it is
not zero. -/
theorem exists_homotopy_below (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0)
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (hcomm : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) (h₀ : ∀ t, resCounit Y (Ψ t) = 0) {d : ℕ}
    (hd : ∀ T : Finset (Root n ℓ), T.card < d → ∀ m, Ψ (monomial T ⊗ₜ m) = 0) :
    ∃ k, IsResolvedMap X Y (-1) k ∧ (∀ t, resCounit Y (k t) = 0) ∧
      ∀ T : Finset (Root n ℓ), T.card ≤ d → ∀ m, Ψ (monomial T ⊗ₜ m) =
        resTotal Y (k (monomial T ⊗ₜ m)) + k (resTotal X (monomial T ⊗ₜ m)) := by
  obtain ⟨c, hc, hc₀, hcσ, hcw⟩ := exists_contraction G n ℓ
  let C : Module.End ℂ (Resolved Y) := c.rTensor _
  have hC : ∀ t, resTotal Y (C t) + C (resTotal Y t) = t - monomial ∅ ⊗ₜ resCounit Y t :=
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' =>
        simp only [map_add, TensorProduct.tmul_add]
        linear_combination (norm := module) ht + ht'
      | tmul v m =>
        have h : ceChain (c v) ⊗ₜ[ℂ] m + c (ceChain v) ⊗ₜ[ℂ] m =
            v ⊗ₜ[ℂ] m - monomial ∅ ⊗ₜ[ℂ] (counit n ℓ v • m) := by
          rw [← TensorProduct.add_tmul, hc, TensorProduct.sub_tmul, TensorProduct.smul_tmul]
        simp only [C, LinearMap.rTensor_tmul, resTotal_tmul hY, map_add, hcσ, resCounit_tmul,
          TensorProduct.neg_tmul]
        rw [← h]
        abel
  have hC₀ : ∀ t, resCounit Y (C t) = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
    | tmul v m =>
      simp only [C, LinearMap.rTensor_tmul]
      rw [resCounit_tmul, hc₀, zero_smul]
  have hCm : ∀ r t, C (resMul Y r t) = resMul Y r (C t) := fun r t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v m => rfl
  have hCp : ∀ t, resParity Y (C t) = -C (resParity Y t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', neg_add]
    | tmul v m =>
      simp only [C, totalParity, LinearMap.rTensor_tmul, TensorProduct.map_tmul, hcσ,
        TensorProduct.neg_tmul]
  have hCw : ∀ (s : StrongGroup G n ℓ) t,
      C (resWeight Y s t) = (s.2.2.2 : ℂ)⁻¹ • resWeight Y s (C t) := fun s t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
    | tmul v m =>
      simp only [C, resWeight, LinearMap.rTensor_tmul, TensorProduct.map_tmul, hcw,
        TensorProduct.smul_tmul']
  let k : Resolved X →ₗ[ℂ] Resolved Y := extend (isRootFamily_lieLinear X.rational)
    (isRootFamily_tensorRoot isRootFamily_leftRoot (isRootFamily_lieLinear Y.rational)) fun T =>
      C ∘ₗ Ψ ∘ₗ TensorProduct.mk ℂ (Chains n ℓ) _ (monomial T)
  have hk : ∀ T m, k (monomial T ⊗ₜ m) = C (Ψ (monomial T ⊗ₜ m)) := fun T m =>
    extend_monomial _ _ _ T m
  have hkr : ∀ a t, k (resRoot X a t) = resRoot Y a (k t) := fun a t => extend_tensorRoot _ _ _ a t
  have hkm : IsResolvedMap X Y (-1) k := by
    refine isResolvedMap_of_monomial hkr (fun r T m => ?_) (fun T m => ?_) fun s hs T m => ?_
    · rw [hk, hk, ← hCm, ← hΨ.mul]
      rfl
    · have h1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
      rw [hk, hk, hCp, hΨ.parity, zpow_zero, one_smul, totalParity_monomial, map_smul, map_smul,
        zpow_add₀ (by norm_num), zpow_natCast, h1, neg_one_mul]
      exact (neg_smul _ _).symm
    · have h : monomial T ⊗ₜ sectionWeight X s m =
          (monomialWeight G T s : ℂ) • resWeight X s (monomial T ⊗ₜ m) := by
        rw [resWeight, TensorProduct.map_tmul, chainWeight_monomial, TensorProduct.smul_tmul',
          smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
      rw [hk, hk, h, map_smul, hΨ.weight s hs, zpow_zero, one_smul, map_smul, hCw, smul_smul,
        zpow_neg_one]
  refine ⟨k, hkm, fun t => ?_, fun T hT m => ?_⟩
  · refine tensor_generated (sectionRoot X) (LinearMap.ker (resCounit Y ∘ₗ k)) (fun T m => ?_)
      (fun a t ht => ?_) t
    · show resCounit Y (k _) = 0
      rw [hk, hC₀]
    · replace ht : resCounit Y (k t) = 0 := ht
      show resCounit Y (k (resRoot X a t)) = 0
      rw [hkr, resCounit_resRoot, ht, map_zero]
  · have e := hC (Ψ (monomial T ⊗ₜ m))
    have h₁ : k (ceTensor n ℓ _ (monomial T ⊗ₜ m)) = 0 :=
      comp_ceTensor_eq_zero hkr (fun U hU m => by rw [hk, hd U (hU.trans_le hT), map_zero]) m
    have h₂ : Ψ (ceTensor n ℓ _ (monomial T ⊗ₜ m)) = 0 :=
      comp_ceTensor_eq_zero hΨ.root (fun U hU m => hd U (hU.trans_le hT) m) m
    have h₃ : k (resTotal X (monomial T ⊗ₜ m)) = C (Ψ (resTotal X (monomial T ⊗ₜ m))) := by
      rw [resTotal, LinearMap.add_apply, map_add, map_add, map_add, h₁, h₂, map_zero, zero_add,
        zero_add, formMap_monomial _ _ (sectionParity_sectionParity X)]
      simp only [map_sum, map_smul, hk]
    rw [h₀, TensorProduct.tmul_zero, sub_zero, ← hcomm, ← h₃, ← hk] at e
    exact e.symm

/-- A closed map to the resolution of a strict factorization is null-homotopic if its projection is
zero. -/
theorem exists_homotopy (hY : ∀ T : Finset (Root n ℓ), T ≠ ∅ → Y.diff T = 0)
    {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (hΨ : IsResolvedMap X Y 0 Ψ)
    (hcomm : ∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) (h₀ : ∀ t, resCounit Y (Ψ t) = 0) :
    ∃ k, IsResolvedMap X Y (-1) k ∧ ∀ t, Ψ t = resTotal Y (k t) + k (resTotal X t) := by
  suffices h : ∀ (j : ℕ) (Ψ : Resolved X →ₗ[ℂ] Resolved Y), IsResolvedMap X Y 0 Ψ →
      (∀ t, Ψ (resTotal X t) = resTotal Y (Ψ t)) → (∀ t, resCounit Y (Ψ t) = 0) →
      (∀ T : Finset (Root n ℓ), T.card + j < Fintype.card (Root n ℓ) + 1 →
        ∀ m, Ψ (monomial T ⊗ₜ m) = 0) →
      ∃ k, IsResolvedMap X Y (-1) k ∧ ∀ t, Ψ t = resTotal Y (k t) + k (resTotal X t) from
    h (Fintype.card (Root n ℓ) + 1) Ψ hΨ hcomm h₀ fun T hT => absurd hT (by omega)
  intro j
  induction j with
  | zero =>
    intro Ψ hΨ _ _ hd
    have h : Ψ = 0 := ext_of_monomial hΨ.root (fun a t => (map_zero (resRoot Y a)).symm) fun T m =>
      hd T (by have := Finset.card_le_univ T; omega) m
    exact ⟨0, IsResolvedMap.zero, fun t => by simp [h]⟩
  | succ j ih =>
    intro Ψ hΨ hcomm h₀ hd
    obtain ⟨k, hk, hk₀, hkT⟩ := exists_homotopy_below hY hΨ hcomm h₀
      (d := Fintype.card (Root n ℓ) - j) fun T hT => hd T (by omega)
    obtain ⟨Φ, hΦ, hΦt⟩ : ∃ Φ : Resolved X →ₗ[ℂ] Resolved Y, IsResolvedMap X Y 0 Φ ∧
        ∀ t, Φ t = Ψ t - (resTotal Y (k t) + k (resTotal X t)) := by
      have h₁ := (isResolvedMap_resTotal Y).comp hk
      have h₂ := hk.comp (isResolvedMap_resTotal X)
      rw [add_neg_cancel] at h₁
      rw [neg_add_cancel] at h₂
      exact ⟨_, hΨ.add (h₁.add h₂).neg, fun t => (sub_eq_add_neg _ _).symm⟩
    have h₁ : ∀ t, Φ (resTotal X t) = resTotal Y (Φ t) := fun t => by
      have e : k (resTotal X (resTotal X t)) = resTotal Y (resTotal Y (k t)) := by
        rw [resTotal_resTotal, resTotal_resTotal, hk.potential]
      rw [hΦt, hΦt, map_sub, map_add, hcomm, e, add_comm]
    have h₂ : ∀ t, resCounit Y (Φ t) = 0 := fun t => by
      rw [hΦt, map_sub, map_add, h₀, resCounit_resTotal hY, hk₀, hk₀, map_zero, add_zero, sub_zero]
    have h₃ : ∀ T : Finset (Root n ℓ), T.card + j < Fintype.card (Root n ℓ) + 1 →
        ∀ m, Φ (monomial T ⊗ₜ m) = 0 := fun T hT m => by
      rw [hΦt, ← hkT T (by omega) m, sub_self]
    obtain ⟨k', hk', h⟩ := ih Φ hΦ h₁ h₂ h₃
    refine ⟨k + k', hk.add hk', fun t => ?_⟩
    have e := h t
    rw [hΦt] at e
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add]
    linear_combination (norm := module) e

end FurtherTheory.EquivariantResolution
