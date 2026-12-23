import Canon.Lemmas.FurtherTheory.EquivariantResolution.Resolution
import Canon.Lemmas.FurtherTheory.EquivariantResolution.Weights
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object

/-!
# Maps of resolutions

The maps between the resolutions `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` of two equivariant factorizations: linear over
the regular functions and over `U(𝔫^ℓ)`, and equivariant for the torus.

## Main definitions

* `FurtherTheory.EquivariantResolution.Resolved`: the resolution of a factorization.
* `FurtherTheory.EquivariantResolution.resTotal`: its total differential.
* `FurtherTheory.EquivariantResolution.IsResolvedMap`: the maps of resolutions.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace FurtherTheory.EquivariantResolution

open EquivariantSplitting (lieC weightGroup)

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {graded : Bool} (X : MixedFactorization S F graded)

/-- The resolution `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ ⊗ M` of an equivariant factorization. -/
abbrev Resolved : Type :=
  Chains n ℓ ⊗[ℂ] regularMaps S.ring X.carrier

/-- The diagonal action of a root vector on the resolution. -/
abbrev resRoot (a : Root n ℓ) : Module.End ℂ (Resolved X) :=
  tensorRoot leftRoot (sectionRoot X) a

/-- The sign of the total degree on the resolution. -/
abbrev resParity : Resolved X →ₗ[ℂ] Resolved X :=
  totalParity n ℓ (sectionParity X)

/-- The total differential of the resolution. -/
def resTotal : Module.End ℂ (Resolved X) :=
  ceTensor n ℓ (regularMaps S.ring X.carrier) + formMap (isRootFamily_lieLinear X.rational)
    (isRootFamily_lieLinear X.rational) (sectionParity X) 1 (diffForm X)

/-- Multiplication of the regular maps with a regular function. -/
def sectionMul (r : S.ring) : Module.End ℂ (regularMaps S.ring X.carrier) where
  toFun m := ⟨fun z => r.1 z • m.1 z, smul_mem_regularMaps r.2 m.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => smul_comm _ _ _)

/-- Multiplication of the resolution with a regular function. -/
def resMul (r : S.ring) : Module.End ℂ (Resolved X) :=
  (sectionMul X r).lTensor (Chains n ℓ)

/-- The action of `G × T^ℓ × T_sc` on the regular maps. -/
def sectionWeight (s : StrongGroup G n ℓ) : Module.End ℂ (regularMaps S.ring X.carrier) where
  toFun m := ⟨S.mapRep X.rep (strongIncl G n ℓ s) m.1, mapRep_mem_regularMaps _ m.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The action of `G × T^ℓ × T_sc` on the resolution. -/
def resWeight (s : StrongGroup G n ℓ) : Module.End ℂ (Resolved X) :=
  TensorProduct.map (chainWeight s) (sectionWeight X s)

theorem sectionRoot_sectionMul (a : Root n ℓ) (r : S.ring) (m : regularMaps S.ring X.carrier) :
    sectionRoot X a (sectionMul X r m) =
      sectionMul X (lieC a r) m + sectionMul X r (sectionRoot X a m) :=
  Subtype.ext (lie_bilinear isRationalRep_trivial X.rational (LinearMap.lsmul ℂ X.carrier)
    (fun h c v => by simp) a (regularMaps_complex.2 r.2) m.2)

theorem resRoot_resMul (a : Root n ℓ) (r : S.ring) (t : Resolved X) :
    resRoot X a (resMul X r t) = resMul X (lieC a r) t + resMul X r (resRoot X a t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel
  | tmul v m =>
    simp only [resMul, LinearMap.lTensor_tmul, tensorRoot_tmul, map_add, sectionRoot_sectionMul,
      TensorProduct.tmul_add]
    abel

theorem sectionRoot_sectionWeight (a : Root n ℓ) (s : StrongGroup G n ℓ)
    (m : regularMaps S.ring X.carrier) : sectionWeight X s (sectionRoot X a m) =
      rootChar s a • sectionRoot X a (sectionWeight X s m) :=
  Subtype.ext (mapRep_lie s X.rational a m.2)

theorem chainWeight_leftRoot (a : Root n ℓ) (s : StrongGroup G n ℓ) (v : Chains n ℓ) :
    chainWeight s (leftRoot a v) = rootChar s a • leftRoot a (chainWeight s v) := by
  funext T
  simp [chainWeight_apply, smul_comm (rootChar s a)]

theorem resWeight_resRoot (a : Root n ℓ) (s : StrongGroup G n ℓ) (t : Resolved X) :
    resWeight X s (resRoot X a t) = rootChar s a • resRoot X a (resWeight X s t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
  | tmul v m =>
    simp only [resWeight, TensorProduct.map_tmul, tensorRoot_tmul, map_add, chainWeight_leftRoot,
      sectionRoot_sectionWeight, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_add]

theorem resParity_resRoot (a : Root n ℓ) (t : Resolved X) :
    resParity X (resRoot X a t) = resRoot X a (resParity X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul v m =>
    have h : degreeSign (leftRoot a v) = leftRoot a (degreeSign v) := by
      funext T
      simp [degreeSign]
    simp only [totalParity, TensorProduct.map_tmul, tensorRoot_tmul, map_add, h,
      sectionParity_sectionRoot]

theorem chainWeight_monomial (s : StrongGroup G n ℓ) (T : Finset (Root n ℓ)) :
    chainWeight s (monomial T : Chains n ℓ) = (monomialWeight G T s : ℂ)⁻¹ • monomial T := by
  funext S
  by_cases h : S = T
  · subst h; simp [chainWeight_apply, monomial]
  · simp [chainWeight_apply, monomial, h]

/-- The maps of resolutions of degree `p`: linear over the regular functions, commuting with
`U(𝔫^ℓ)`, of parity `p`, and equivariant with the weight of `t ^ p`. -/
structure IsResolvedMap (X Y : MixedFactorization S F graded) (p : ℤ)
    (Ψ : Resolved X →ₗ[ℂ] Resolved Y) : Prop where
  root : ∀ a t, Ψ (resRoot X a t) = resRoot Y a (Ψ t)
  mul : ∀ r t, Ψ (resMul X r t) = resMul Y r (Ψ t)
  parity : ∀ t, resParity Y (Ψ t) = (-1 : ℂ) ^ p • Ψ (resParity X t)
  weight : ∀ s ∈ weightGroup G n ℓ graded, ∀ t,
    Ψ (resWeight X s t) = (s.2.2.2 : ℂ) ^ p • resWeight Y s (Ψ t)

variable {X} {Y Z : MixedFactorization S F graded} {p q : ℤ}

/-- A map that commutes with the root vectors is a map of resolutions if its values on monomials are
homogeneous. -/
theorem isResolvedMap_of_monomial {Ψ : Resolved X →ₗ[ℂ] Resolved Y}
    (root : ∀ a t, Ψ (resRoot X a t) = resRoot Y a (Ψ t))
    (mul : ∀ r T m, Ψ (monomial T ⊗ₜ sectionMul X r m) = resMul Y r (Ψ (monomial T ⊗ₜ m)))
    (parity : ∀ T m, resParity Y (Ψ (monomial T ⊗ₜ m)) =
      (-1 : ℂ) ^ (p + T.card) • Ψ (monomial T ⊗ₜ sectionParity X m))
    (weight : ∀ s ∈ weightGroup G n ℓ graded, ∀ T m, Ψ (monomial T ⊗ₜ sectionWeight X s m) =
      ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) • resWeight Y s (Ψ (monomial T ⊗ₜ m))) :
    IsResolvedMap X Y p Ψ where
  root := root
  mul r t := by
    let N : Submodule ℂ (Resolved X) :=
      { carrier := {t | ∀ r, Ψ (resMul X r t) = resMul Y r (Ψ t)}
        add_mem' := fun h h' r => by simp only [map_add, h r, h' r]
        zero_mem' := fun r => by simp
        smul_mem' := fun c t h r => by simp only [map_smul, h r] }
    refine tensor_generated (sectionRoot X) N (fun T m r => mul r T m) (fun a t ht r => ?_) t r
    have h₁ := resRoot_resMul X a r t
    have h₂ := resRoot_resMul Y a r (Ψ t)
    rw [← sub_eq_iff_eq_add'] at h₁ h₂
    rw [← h₁, map_sub, root, root, ht, ht, h₂]
  parity t := by
    refine tensor_generated (sectionRoot X) (LinearMap.eqLocus (resParity Y ∘ₗ Ψ)
      ((-1 : ℂ) ^ p • Ψ ∘ₗ resParity X)) (fun T m => ?_) (fun a t ht => ?_) t
    · refine (parity T m).trans ?_
      rw [LinearMap.smul_apply, LinearMap.comp_apply, totalParity_monomial, map_smul, smul_smul,
        zpow_add₀ (by norm_num), zpow_natCast]
    · replace ht : resParity Y (Ψ t) = (-1 : ℂ) ^ p • Ψ (resParity X t) := ht
      show resParity Y (Ψ (resRoot X a t)) = (-1 : ℂ) ^ p • Ψ (resParity X (resRoot X a t))
      rw [root, resParity_resRoot, resParity_resRoot, root, ht, map_smul]
  weight s hs t := by
    refine tensor_generated (sectionRoot X) (LinearMap.eqLocus (Ψ ∘ₗ resWeight X s)
      ((s.2.2.2 : ℂ) ^ p • resWeight Y s ∘ₗ Ψ)) (fun T m => ?_) (fun a t ht => ?_) t
    · have h := weight s hs T m
      show Ψ (chainWeight s (monomial T) ⊗ₜ sectionWeight X s m) = _
      rw [chainWeight_monomial, ← TensorProduct.smul_tmul', map_smul, h, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ (Units.ne_zero _), one_mul]
      rfl
    · replace ht : Ψ (resWeight X s t) = (s.2.2.2 : ℂ) ^ p • resWeight Y s (Ψ t) := ht
      show Ψ (resWeight X s (resRoot X a t)) =
        (s.2.2.2 : ℂ) ^ p • resWeight Y s (Ψ (resRoot X a t))
      rw [resWeight_resRoot, map_smul, root, ht, root, resWeight_resRoot, map_smul, smul_comm]

/-- The differential of `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` is a map of degree one. -/
theorem isResolvedMap_ceTensor (X : MixedFactorization S F graded) :
    IsResolvedMap X X 1 (ceTensor n ℓ (regularMaps S.ring X.carrier)) where
  root a t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v m =>
      simp only [ceTensor, tensorRoot_tmul, map_add, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply, leftRoot_apply, map_smul]
  mul r t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v m => rfl
  parity t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
    | tmul v m =>
      have h : degreeSign (ceChain v) = -ceChain (degreeSign v) := by
        rw [ceChain_eq, ceChain_eq, map_neg, degreeSign_boundary]
      simp only [ceTensor, totalParity, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, h, TensorProduct.neg_tmul, zpow_one]
      exact (neg_one_smul ℂ _).symm
  weight s _ t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
    | tmul v m =>
      simp only [ceTensor, resWeight, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
        LinearMap.restrictScalars_apply, ceChain_chainWeight, zpow_one, TensorProduct.smul_tmul']

open EquivariantSplitting (IsHomogeneousFor) in
/-- The map of resolutions of a homogeneous field. -/
theorem isResolvedMap_formMap {f : S.Field X.carrier Y.carrier}
    (hf : IsHomogeneousFor S (weightGroup G n ℓ graded) X.rep X.sign Y.rep Y.sign p f) {k : ℕ} :
    IsResolvedMap X Y p (formMap (isRootFamily_lieLinear X.rational)
      (isRootFamily_lieLinear Y.rational) (sectionParity Y) k (fieldForm f hf.regular)) := by
  have h₁ : ∀ T r m, fieldForm f hf.regular T () (sectionMul X r m) =
      sectionMul Y r (fieldForm f hf.regular T () m) := fun T r m =>
    Subtype.ext (funext fun z => map_smul (f T z) _ _)
  have h₂ : ∀ T m, sectionParity Y (fieldForm f hf.regular T () m) =
      (-1 : ℂ) ^ (p + T.card) • fieldForm f hf.regular T () (sectionParity X m) := fun T m =>
    Subtype.ext (funext fun z => hf.parity T z _)
  have h₃ : ∀ s ∈ weightGroup G n ℓ graded, ∀ T m,
      fieldForm f hf.regular T () (sectionWeight X s m) =
        ((monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ p) •
          sectionWeight Y s (fieldForm f hf.regular T () m) := fun s hs T m =>
    Subtype.ext (funext fun z => by
      have h := hf.equivariant s hs T ((strongIncl G n ℓ s)⁻¹ • z)
        (m.1 ((strongIncl G n ℓ s)⁻¹ • z))
      rwa [smul_inv_smul] at h)
  refine isResolvedMap_of_monomial (fun a t => extend_tensorRoot _ _ _ a t) (fun r T m => ?_)
    (fun T m => ?_) fun s hs T m => ?_
  · rw [formMap_monomial _ _ (sectionParity_sectionParity Y),
      formMap_monomial _ _ (sectionParity_sectionParity Y), map_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_smul, h₁]
    rfl
  · rw [formMap_monomial _ _ (sectionParity_sectionParity Y),
      formMap_monomial _ _ (sectionParity_sectionParity Y), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [map_smul, totalParity_monomial, h₂, TensorProduct.tmul_smul, smul_smul, smul_smul,
      smul_smul, ← Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.1 hU)]
    congr 1
    simp only [Nat.cast_add, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), zpow_natCast]
    ring
  · rw [formMap_monomial _ _ (sectionParity_sectionParity Y),
      formMap_monomial _ _ (sectionParity_sectionParity Y), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hw : resWeight Y s (monomial U ⊗ₜ fieldForm f hf.regular (T \ U) () m) =
        (monomialWeight G U s : ℂ)⁻¹ •
          monomial U ⊗ₜ sectionWeight Y s (fieldForm f hf.regular (T \ U) () m) := by
      rw [resWeight, TensorProduct.map_tmul, chainWeight_monomial, TensorProduct.smul_tmul']
    rw [map_smul, hw, h₃ s hs, TensorProduct.tmul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    have hT : monomialWeight G T s = monomialWeight G U s * monomialWeight G (T \ U) s := by
      rw [← MonoidHom.mul_apply, ← monomialWeight_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)]
    rw [hT, Units.val_mul]
    have := (monomialWeight G U s).ne_zero
    field_simp

namespace IsResolvedMap

theorem zero : IsResolvedMap X Y p 0 where
  root _ _ := by simp
  mul _ _ := by simp
  parity _ := by simp
  weight _ _ _ := by simp

theorem id : IsResolvedMap X X 0 LinearMap.id where
  root _ _ := rfl
  mul _ _ := rfl
  parity _ := by simp
  weight _ _ _ := by simp

theorem comp {Ψ : Resolved Y →ₗ[ℂ] Resolved Z} {Φ : Resolved X →ₗ[ℂ] Resolved Y}
    (hΨ : IsResolvedMap Y Z p Ψ) (hΦ : IsResolvedMap X Y q Φ) :
    IsResolvedMap X Z (p + q) (Ψ ∘ₗ Φ) where
  root a t := by simp only [LinearMap.comp_apply, hΦ.root, hΨ.root]
  mul r t := by simp only [LinearMap.comp_apply, hΦ.mul, hΨ.mul]
  parity t := by
    simp only [LinearMap.comp_apply, hΨ.parity, hΦ.parity, map_smul, smul_smul]
    rw [zpow_add₀ (by norm_num)]
  weight s hs t := by
    simp only [LinearMap.comp_apply, hΦ.weight s hs, hΨ.weight s hs, map_smul, smul_smul]
    rw [zpow_add₀ (Units.ne_zero _), mul_comm]

theorem add {Ψ Ψ' : Resolved X →ₗ[ℂ] Resolved Y} (h : IsResolvedMap X Y p Ψ)
    (h' : IsResolvedMap X Y p Ψ') : IsResolvedMap X Y p (Ψ + Ψ') where
  root a t := by simp only [LinearMap.add_apply, map_add, h.root, h'.root]
  mul r t := by simp only [LinearMap.add_apply, map_add, h.mul, h'.mul]
  parity t := by simp only [LinearMap.add_apply, map_add, h.parity, h'.parity, smul_add]
  weight s hs t := by
    simp only [LinearMap.add_apply, map_add, h.weight s hs, h'.weight s hs, smul_add]

theorem neg {Ψ : Resolved X →ₗ[ℂ] Resolved Y} (h : IsResolvedMap X Y p Ψ) :
    IsResolvedMap X Y p (-Ψ) where
  root a t := by simp only [LinearMap.neg_apply, map_neg, h.root]
  mul r t := by simp only [LinearMap.neg_apply, map_neg, h.mul]
  parity t := by simp only [LinearMap.neg_apply, map_neg, h.parity, smul_neg]
  weight s hs t := by simp only [LinearMap.neg_apply, map_neg, h.weight s hs, smul_neg]

end IsResolvedMap

/-- The total differential is a map of degree one. -/
theorem isResolvedMap_resTotal (X : MixedFactorization S F graded) :
    IsResolvedMap X X 1 (resTotal X) :=
  (isResolvedMap_ceTensor X).add
    (isResolvedMap_formMap (EquivariantSplitting.isHomogeneousFor_diff X))

end FurtherTheory.EquivariantResolution
