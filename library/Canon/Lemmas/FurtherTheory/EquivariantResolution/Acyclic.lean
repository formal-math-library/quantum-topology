import Canon.Lemmas.FurtherTheory.EquivariantResolution.Weights
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Chevalley–Eilenberg resolution is contractible

The commutator of the contraction and the differential is diagonalisable, and its kernel is spanned
by the unit.  Dividing by it gives a homotopy between the identity and the projection to the unit.
-/

noncomputable section

open MatrixFactorization FurtherTheory.EquivariantSplitting

namespace FurtherTheory.EquivariantResolution

/-- A vector that is generated from one in the kernel by operators that raise the eigenvalue. -/
theorem bijective_of_generated {V ι : Type*} [AddCommGroup V] [Module ℂ V] (L : Module.End ℂ V)
    {v₀ : V} {ε : V →ₗ[ℂ] ℂ} {A : ι → Module.End ℂ V} {k : ι → ℕ} (hL : L v₀ = 0)
    (hεL : ∀ v, ε (L v) = 0) (hε : ε v₀ = 1) (hk : ∀ i, 0 < k i)
    (hA : ∀ i v, L (A i v) = (k i : ℂ) • A i v + A i (L v))
    (hgen : ∀ N : Submodule ℂ V, v₀ ∈ N → (∀ i, ∀ v ∈ N, A i v ∈ N) → N = ⊤) :
    Function.Bijective fun v => L v + ε v • v₀ := by
  set E := ℂ ∙ v₀ ⊔ ⨆ j : ℕ, L.eigenspace ((j + 1 : ℕ) : ℂ) with hE
  have hmem : ∀ (j : ℕ) v, 0 < j → L v = (j : ℂ) • v → v ∈ E := fun j v hj h => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Module.End.mem_eigenspace_iff.2 h))
  have htop : E = ⊤ := by
    refine hgen E (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₀)) fun i v hv => ?_
    refine (Submodule.map_le_iff_le_comap.1 ?_ : E ≤ E.comap (A i)) hv
    rw [hE, Submodule.map_sup, Submodule.map_iSup, ← hE]
    refine sup_le ?_ (iSup_le fun j => ?_)
    · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hmem (k i) _ (hk i) (by rw [hA, hL, map_zero, add_zero])
    · rintro _ ⟨v, hv, rfl⟩
      refine hmem (k i + (j + 1)) _ (by omega) ?_
      rw [hA, Module.End.mem_eigenspace_iff.1 hv, map_smul, ← add_smul, ← Nat.cast_add]
  have hε0 : ∀ (j : ℕ) v, v ∈ L.eigenspace ((j + 1 : ℕ) : ℂ) → ε v = 0 := fun j v hv => by
    have h := hεL v
    rw [Module.End.mem_eigenspace_iff.1 hv, map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 j.succ_ne_zero)
  let P : Module.End ℂ V := L + ε.smulRight v₀
  show Function.Bijective P
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : ε v = 0 := by
      have h := congrArg ε hv
      simpa [P, hεL, hε] using h
    have hLv : L v = 0 := by simpa [P, h0] using hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (show v ∈ E from htop ▸ Submodule.mem_top)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hy₀ : L y = 0 := by simpa [hL] using hLv
    have hz : y = 0 := by
      refine Submodule.disjoint_def.1 (L.eigenspaces_iSupIndep 0) y
        (Module.End.mem_eigenspace_iff.2 (by rw [hy₀, zero_smul])) ?_
      refine (iSup_le fun k => ?_ : _ ≤ ⨆ μ, ⨆ (_ : μ ≠ (0 : ℂ)), L.eigenspace μ) hy
      exact le_iSup₂_of_le ((k + 1 : ℕ) : ℂ) (Nat.cast_ne_zero.2 k.succ_ne_zero) le_rfl
    subst hz
    have hc : c = 0 := by simpa [hε] using h0
    rw [hc, zero_smul, add_zero]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
    refine sup_le ?_ (iSup_le fun j v hv => ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨v₀, by simp [P, hL, hε]⟩
    · refine ⟨((j + 1 : ℕ) : ℂ)⁻¹ • v, ?_⟩
      rw [map_smul, LinearMap.add_apply, LinearMap.smulRight_apply, hε0 j v hv, zero_smul, add_zero,
        Module.End.mem_eigenspace_iff.1 hv, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.succ_ne_zero), one_smul]

variable {n ℓ : ℕ}

/-- The augmentation of the enveloping algebra. -/
def augmentation (n ℓ : ℕ) : Env n ℓ →ₐ[ℂ] ℂ :=
  liftRoots 0 fun _ _ => by simp

@[simp] theorem augmentation_envRoot (a : Root n ℓ) : augmentation n ℓ (envRoot a) = 0 :=
  liftRoots_envRoot _ a

/-- The augmentation of the resolution. -/
def counit (n ℓ : ℕ) : Chains n ℓ →ₗ[ℂ] ℂ :=
  (augmentation n ℓ).toLinearMap ∘ₗ LinearMap.proj ∅

theorem counit_monomial_empty : counit n ℓ (monomial ∅) = 1 := by
  simp [counit, monomial]

/-- The commutator of the contraction and the differential. -/
def heightChain (n ℓ : ℕ) : Module.End ℂ (Chains n ℓ) :=
  ∑ a : Root n ℓ, rightRoot a * coeffMap (coneCoeff a) +
    ∑ a : Root n ℓ, (rootHeight a : ℂ) • (extChain a * intChain a)

theorem heightChain_apply (v : Chains n ℓ) : heightChain n ℓ v =
    ∑ a : Root n ℓ, rightRoot a (coeffMap (coneCoeff a) v) +
      ∑ a : Root n ℓ, (rootHeight a : ℂ) • extChain a (intChain a v) := by
  simp [heightChain, LinearMap.sum_apply]

theorem heightChain_monomial_empty : heightChain n ℓ (monomial ∅) = 0 := by
  have h₁ : ∀ a : Root n ℓ, coeffMap (coneCoeff a) (monomial ∅) = 0 := fun a => by
    funext T
    by_cases h : T = ∅
    · subst h
      show coneMatrix n ℓ ((monomial ∅ : Chains n ℓ) ∅) a.copy a.row a.col = 0
      rw [monomial, Pi.single_eq_same, coneMatrix_one]
      exact Matrix.diagonal_apply_ne _ a.row_lt_col.ne
    · simp [monomial, h]
  have h₂ : ∀ a : Root n ℓ, intChain a (monomial ∅) = 0 := fun a => by
    refine (congrFun (congrFun (ext_universalForm a) ∅) ()).symm.trans ?_
    rw [Forms.ext_apply, if_neg (Finset.notMem_empty a)]
  simp [heightChain_apply, h₁, h₂]

theorem counit_extChain (a : Root n ℓ) (v : Chains n ℓ) : counit n ℓ (extChain a v) = 0 := by
  have h : extChain a v ∅ = 0 := by
    show Forms.ext a (fun T (_ : Unit) => v T) ∅ () = 0
    rw [Forms.ext_apply, if_neg (Finset.notMem_empty a)]
  simp [counit, h]

theorem counit_heightChain (v : Chains n ℓ) : counit n ℓ (heightChain n ℓ v) = 0 := by
  have h : ∀ (a : Root n ℓ) w, counit n ℓ (rightRoot a w) = 0 := fun a w => by
    simp [counit]
  simp [heightChain_apply, h, counit_extChain]

theorem heightChain_extChain (b : Root n ℓ) (v : Chains n ℓ) :
    heightChain n ℓ (extChain b v) =
      (rootHeight b : ℂ) • extChain b v + extChain b (heightChain n ℓ v) := by
  have h : ∀ a : Root n ℓ, (rootHeight a : ℂ) • extChain a (intChain a (extChain b v)) =
      (if b = a then (rootHeight a : ℂ) • extChain a v else 0) +
        (rootHeight a : ℂ) • extChain b (extChain a (intChain a v)) := fun a => by
    rw [intChain_extChain, map_sub, extChain_extChain a b, sub_neg_eq_add, smul_add]
    split_ifs <;> simp
  simp only [heightChain_apply, map_add, map_sum, map_smul, extChain_coeffMap, h,
    Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq Finset.univ b, if_pos (Finset.mem_univ b)]
  abel

theorem heightChain_rightRoot (b : Root n ℓ) (v : Chains n ℓ) :
    heightChain n ℓ (rightRoot b v) =
      (rootHeight b : ℂ) • rightRoot b v + rightRoot b (heightChain n ℓ v) := by
  have h : ∑ a : Root n ℓ, rightRoot a (coeffMap (coneCoeff a) (rightRoot b v)) =
      rightRoot b (∑ a : Root n ℓ, rightRoot a (coeffMap (coneCoeff a) v)) +
        (rootHeight b : ℂ) • rightRoot b v := by
    funext T
    simp only [Finset.sum_apply, Pi.add_apply]
    refine Eq.trans ?_ ((sum_coneCoeff_mul (v T) b).trans ?_)
    · rfl
    · simp only [Finset.sum_apply, LinearMap.compLeft_apply, Function.comp_apply]
      rfl
  simp only [heightChain_apply, map_add, h, intChain_coeffMap, extChain_coeffMap, map_sum, map_smul]
  abel

/-- The unit generates the resolution under multiplication from the right and exterior products. -/
theorem chains_generated (N : Submodule ℂ (Chains n ℓ)) (h₀ : monomial ∅ ∈ N)
    (hr : ∀ a, ∀ v ∈ N, rightRoot a v ∈ N) (he : ∀ a, ∀ v ∈ N, extChain a v ∈ N) : N = ⊤ := by
  have hm : ∀ T : Finset (Root n ℓ), monomial T ∈ N := fun T => by
    induction T using Finset.induction_on with
    | empty => exact h₀
    | insert a T ha ih =>
      have h : extChain a (monomial T) = Forms.shuffle {a} T • monomial (insert a T) := by
        refine (congrFun (congrFun (int_universalForm a) T) ()).symm.trans ?_
        rw [Forms.int, if_neg ha]
        rfl
      have h' := N.smul_mem (Forms.shuffle {a} T) (he a _ ih)
      rwa [h, smul_smul, Forms.shuffle_mul_self, one_smul] at h'
  refine eq_top_iff.2 fun v _ => ?_
  rw [← sum_smul_monomial v]
  refine N.sum_mem fun T _ => ?_
  generalize v T = u
  induction u using env_induction_right with
  | one => rw [one_smul]; exact hm T
  | add u v hu hv => rw [add_smul]; exact N.add_mem hu hv
  | smul c u hu => rw [smul_assoc]; exact N.smul_mem c hu
  | mul a u hu =>
    convert hr a _ hu using 1
    funext S
    by_cases h : S = T
    · subst h; simp [monomial]
    · simp [monomial, h]

theorem counit_ceChain (v : Chains n ℓ) : counit n ℓ (ceChain v) = 0 := by
  have h : ∀ (a : Root n ℓ) w, counit n ℓ (rightRoot a w) = 0 := fun a w => by
    simp [counit]
  rw [ceChain_eq, map_neg, boundary]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sum, map_sub,
    intChain_coeffMap, h, counit_extChain]
  simp

theorem ceChain_monomial_empty : ceChain (monomial ∅ : Chains n ℓ) = 0 := by
  have h : degreeSign (monomial ∅ : Chains n ℓ) = monomial ∅ := by
    simpa using degreeSign_smul_monomial (1 : Env n ℓ) ∅
  have hi : ∀ a : Root n ℓ, intChain a (monomial ∅) = 0 := fun a => by
    refine (congrFun (congrFun (ext_universalForm a) ∅) ()).symm.trans ?_
    rw [Forms.ext_apply, if_neg (Finset.notMem_empty a)]
  simp [ceChain_eq, h, boundary, intChain_coeffMap, hi, LinearMap.sum_apply]

theorem heightChain_eq (v : Chains n ℓ) : heightChain n ℓ v =
    boundary n ℓ (coneChain n ℓ v) + coneChain n ℓ (boundary n ℓ v) :=
  (heightChain_apply v).trans (boundary_coneChain v).symm

theorem ceChain_coneChain (v : Chains n ℓ) : ceChain (coneChain n ℓ (degreeSign v)) +
    coneChain n ℓ (degreeSign (ceChain v)) = heightChain n ℓ v := by
  rw [heightChain_eq, ceChain_eq, ceChain_eq, degreeSign_coneChain, map_neg, map_neg,
    degreeSign_boundary]
  simp only [degreeSign_degreeSign, neg_neg]

theorem degreeSign_monomial_empty : degreeSign (monomial ∅ : Chains n ℓ) = monomial ∅ := by
  simpa using degreeSign_smul_monomial (1 : Env n ℓ) ∅

theorem counit_degreeSign (v : Chains n ℓ) : counit n ℓ (degreeSign v) = counit n ℓ v := by
  simp [counit, degreeSign]

section Weight

variable {G : Type} [Group G] (s : StrongGroup G n ℓ)

theorem chainWeight_monomial_empty : chainWeight s (monomial ∅ : Chains n ℓ) = monomial ∅ := by
  funext T
  by_cases h : T = ∅
  · subst h; simp [chainWeight_apply, monomial]
  · simp [chainWeight_apply, monomial, h]

theorem counit_chainWeight (v : Chains n ℓ) : counit n ℓ (chainWeight s v) = counit n ℓ v := by
  have h : (augmentation n ℓ).comp (envWeight s) = augmentation n ℓ := envHom_ext fun a => by
    simp
  simpa [counit, chainWeight_apply] using AlgHom.congr_fun h (v ∅)

theorem heightChain_chainWeight (v : Chains n ℓ) :
    heightChain n ℓ (chainWeight s v) = chainWeight s (heightChain n ℓ v) := by
  have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
  rw [heightChain_eq, heightChain_eq, coneChain_chainWeight, boundary_chainWeight, map_smul,
    map_smul, boundary_chainWeight, coneChain_chainWeight, map_add, smul_smul, smul_smul,
    inv_mul_cancel₀ hμ, mul_inv_cancel₀ hμ, one_smul, one_smul]

end Weight

/-- The resolution is contractible onto the unit, compatibly with the torus. -/
theorem exists_contraction (G : Type) [Group G] (n ℓ : ℕ) : ∃ c : Module.End ℂ (Chains n ℓ),
    (∀ v, ceChain (c v) + c (ceChain v) = v - counit n ℓ v • monomial ∅) ∧
    (∀ v, counit n ℓ (c v) = 0) ∧ (∀ v, degreeSign (c v) = -c (degreeSign v)) ∧
    ∀ (s : StrongGroup G n ℓ) v,
      c (chainWeight s v) = (s.2.2.2 : ℂ)⁻¹ • chainWeight s (c v) := by
  let P : Module.End ℂ (Chains n ℓ) := heightChain n ℓ + (counit n ℓ).smulRight (monomial ∅)
  have hP : ∀ v, P v = heightChain n ℓ v + counit n ℓ v • monomial ∅ := fun v => rfl
  have hbij : Function.Bijective P := bijective_of_generated (heightChain n ℓ)
    (A := Sum.elim rightRoot extChain) (k := Sum.elim rootHeight rootHeight)
    heightChain_monomial_empty counit_heightChain counit_monomial_empty
    (fun i => by cases i <;> exact rootHeight_pos _)
    (fun i v => by
      cases i
      · exact heightChain_rightRoot _ v
      · exact heightChain_extChain _ v)
    fun N h₀ h => chains_generated N h₀ (fun a => h (Sum.inl a)) fun a => h (Sum.inr a)
  let e := LinearEquiv.ofBijective P hbij
  have hcomm : ∀ (A : Module.End ℂ (Chains n ℓ)), (∀ v, P (A v) = A (P v)) →
      ∀ v, e.symm (A v) = A (e.symm v) := fun A hA v => by
    rw [LinearEquiv.symm_apply_eq]
    exact (congrArg A (e.apply_symm_apply v)).symm.trans (hA _).symm
  have hd := hcomm (ceChain.restrictScalars ℂ) fun v => by
    have h₁ := ceChain_coneChain (ceChain v)
    have h₂ := congrArg ceChain (ceChain_coneChain v)
    rw [ceChain_ceChain, map_zero, map_zero, add_zero] at h₁
    rw [map_add, ceChain_ceChain, zero_add, h₁] at h₂
    simp only [hP, LinearMap.restrictScalars_apply, map_add, counit_ceChain, zero_smul, add_zero,
      LinearMap.map_smul_of_tower, ceChain_monomial_empty, smul_zero, h₂]
  have hσ := hcomm degreeSign fun v => by
    rw [hP, hP, heightChain_eq, heightChain_eq, map_add, map_add, map_smul,
      degreeSign_monomial_empty, counit_degreeSign, degreeSign_boundary, degreeSign_coneChain,
      degreeSign_coneChain, degreeSign_boundary, map_neg, map_neg, neg_neg, neg_neg]
  refine ⟨coneChain n ℓ * degreeSign * e.symm.toLinearMap, fun v => ?_, fun v => ?_, fun v => ?_,
    fun s v => ?_⟩
  · have hv : heightChain n ℓ (e.symm v) + counit n ℓ (e.symm v) • monomial ∅ = v :=
      e.apply_symm_apply v
    have hc : counit n ℓ v = counit n ℓ (e.symm v) := by
      rw [← hv, map_add, counit_heightChain, map_smul, counit_monomial_empty, zero_add, smul_eq_mul,
        mul_one, hv]
    refine (congrArg (fun w => ceChain (coneChain n ℓ (degreeSign (e.symm v))) +
      coneChain n ℓ (degreeSign w)) (hd v)).trans ((ceChain_coneChain (e.symm v)).trans ?_)
    rw [hc, eq_sub_iff_add_eq, hv]
  · simp [coneChain, LinearMap.sum_apply, counit_extChain]
  · refine (degreeSign_coneChain _).trans (congrArg (fun w => -coneChain n ℓ (degreeSign w)) ?_)
    exact (hσ v).symm
  · have hW := hcomm (chainWeight s) fun v => by
      rw [hP, hP, heightChain_chainWeight, map_add, map_smul, chainWeight_monomial_empty,
        counit_chainWeight]
    refine (congrArg (fun w => coneChain n ℓ (degreeSign w)) (hW v)).trans ?_
    rw [← chainWeight_degreeSign, coneChain_chainWeight]
    rfl

end FurtherTheory.EquivariantResolution
