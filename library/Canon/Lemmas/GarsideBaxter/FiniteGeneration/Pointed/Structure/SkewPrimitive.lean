import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.LowerBound
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Powers
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Separation

/-!
# Skew primitives of a trivial self-braiding

Let `F` be a skew family in a finite-dimensional bialgebra in characteristic zero.  An element `y`
that is skew primitive of degree `(G, χ')` up to tensors of group-like elements, with `χ' G = 1`,
is a combination of group-like elements: otherwise it would be a family of one element with
diagonal entry one, and the Nichols algebra of that would be infinite.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.mem_groupSpan_of_skew`
-/

noncomputable section

open TensorProduct

namespace GarsideBaxter.FiniteGeneration.Pointed.SkewFamily

variable {k A Γ ι : Type*} [Field k] [Ring A] [Bialgebra k A] [CommGroup Γ]
  (F : SkewFamily k A Γ ι)

/-- The span of the group-like elements of a subset of the group. -/
def groupSpan (S : Set Γ) : Submodule k A := Submodule.span k (F.group '' S)

/-- The elements of the set lie in its span. -/
theorem group_mem_groupSpan {S : Set Γ} {a : Γ} (ha : a ∈ S) : F.group a ∈ F.groupSpan S :=
  Submodule.subset_span (Set.mem_image_of_mem _ ha)

/-- Elements of the span of the group commute with the group. -/
theorem group_mul_of_mem_groupSpan {S : Set Γ} {y : A} (hy : y ∈ F.groupSpan S) (a : Γ) :
    F.group a * y = y * F.group a := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, -, rfl⟩ := hy
    rw [← map_mul, ← map_mul, mul_comm]
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add, add_mul, hy, hz]
  | smul r y _ hy => rw [mul_smul_comm, smul_mul_assoc, hy]

/-- A combination of group-like elements of a nontrivial character is zero. -/
theorem eq_zero_of_mem_groupSpan {S : Set Γ} {y : A} (hy : y ∈ F.groupSpan S) {a : Γ} {c : k}
    (hc : c ≠ 1) (h : F.group a * y = c • (y * F.group a)) : y = 0 := by
  rw [F.group_mul_of_mem_groupSpan hy] at h
  have h0 : (1 - c) • (y * F.group a) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h1 := congrArg (· * F.group a⁻¹) ((smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc.symm))
  simpa [mul_assoc, ← map_mul] using h1

/-- The contraction of the right factor by a functional. -/
def contractRight (δ : A →ₗ[k] k) : A ⊗[k] A →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap ∘ₗ δ.lTensor A

@[simp]
theorem contractRight_tmul (δ : A →ₗ[k] k) (y c : A) : contractRight δ (y ⊗ₜ c) = δ c • y := by
  simp [contractRight]

/-- A functional that sees the unit among the group-like elements. -/
theorem exists_unit_functional [DecidableEq Γ] :
    ∃ δ : A →ₗ[k] k, ∀ b, δ (F.group b) = if b = 1 then 1 else 0 := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_dual_group F.isGroupLikeElem
    (F.linearIndependent.comp _ Sum.inl_injective).injective (1 : Γ)
  refine ⟨φ.ofConv, fun b => ?_⟩
  by_cases h : b = 1
  · subst h
    rw [if_pos rfl]
    exact hφ
  · rw [if_neg h]
    exact hφ' b h

/-- A skew primitive up to tensors of group-like elements is skew primitive up to a combination of
these elements. -/
theorem exists_skew_correction [DecidableEq Γ] {S : Set Γ} {y : A} {G : Γ}
    (hΔ : Coalgebra.comul y - y ⊗ₜ[k] 1 - F.group G ⊗ₜ y ∈
      Submodule.span k {z | ∃ a ∈ S, ∃ b ∈ S, z = F.group a ⊗ₜ[k] F.group b}) :
    ∃ w ∈ F.groupSpan S, Coalgebra.comul (y + w) = (y + w) ⊗ₜ[k] 1 + F.group G ⊗ₜ (y + w) := by
  obtain ⟨δ, hδ⟩ := F.exists_unit_functional
  set P := contractRight (A := A) δ
  set R := Coalgebra.comul (R := k) y - y ⊗ₜ[k] 1 - F.group G ⊗ₜ y with hR
  have hc : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + F.group G ⊗ₜ y + R := by rw [hR]; abel
  set m : A →ₗ[k] A := P ∘ₗ Coalgebra.comul
  have hm : ∀ b, m (F.group b) = if b = 1 then 1 else 0 := fun b => by
    simp only [m, P, LinearMap.comp_apply, (F.isGroupLikeElem b).comul_eq_tmul_self,
      contractRight_tmul, hδ]
    split_ifs with h
    · rw [h, map_one, one_smul]
    · rw [zero_smul]
  -- coassociativity, contracted
  have hco : Coalgebra.comul (P (Coalgebra.comul y)) = m.lTensor A (Coalgebra.comul y) := by
    have hnat : ∀ t : A ⊗[k] A, Coalgebra.comul (R := k) (P t) =
        P.lTensor A (TensorProduct.assoc k A A A (Coalgebra.comul.rTensor A t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p c =>
        rw [LinearMap.rTensor_tmul]
        simp only [P, contractRight_tmul, map_smul]
        generalize Coalgebra.comul (R := k) p = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul s₁ s₂ => simp [smul_tmul', tmul_smul]
        | add s s' hs hs' => rw [add_tmul, map_add, map_add, smul_add, hs, hs']
      | add t t' ht ht' => simp only [map_add, ht, ht']
    rw [hnat, Coalgebra.coassoc_apply, ← LinearMap.lTensor_comp_apply]
  have hRm : m.lTensor A R = P R ⊗ₜ[k] 1 := by
    clear_value R
    clear hR hc
    induction hΔ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, -, b, -, rfl⟩ := hz
      rw [LinearMap.lTensor_tmul, hm, contractRight_tmul, hδ]
      split_ifs <;> simp
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add, map_add, add_tmul, hz, hz']
    | smul r z _ hz => rw [map_smul, map_smul, hz, ← smul_tmul']
  set w := δ y • F.group G + P R with hw
  have hwS : P R ∈ F.groupSpan S := by
    clear_value R
    clear hR hc hRm hw
    induction hΔ using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, -, rfl⟩ := hz
      rw [contractRight_tmul]
      exact Submodule.smul_mem _ _ (F.group_mem_groupSpan ha)
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul r z _ hz => rw [map_smul]; exact Submodule.smul_mem _ r hz
  refine ⟨P R, hwS, ?_⟩
  have hP : P (Coalgebra.comul y) = δ 1 • y + δ y • F.group G + P R := by
    rw [hc, map_add, map_add, contractRight_tmul, contractRight_tmul]
  have h1 : δ 1 = 1 := by rw [← map_one F.group, hδ, if_pos rfl]
  have hm1 : m 1 = 1 := by rw [← map_one F.group, hm, if_pos rfl, map_one]
  have hmy : m y = y + δ y • F.group G + P R := by
    simp only [m, LinearMap.comp_apply, hP, h1, one_smul]
  rw [hP, h1, one_smul, map_add, map_add, hc, map_add, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, hRm, hm1, hmy, map_smul,
    (F.isGroupLikeElem G).comul_eq_tmul_self] at hco
  rw [map_add, hc]
  have e := hco
  simp only [tmul_add, add_tmul, tmul_smul] at e ⊢
  linear_combination (norm := module) e

variable [Fintype Γ] [CharZero k] [Module.Finite k A]

/-- An exact skew primitive of trivial self-braiding is a combination of group-like elements. -/
theorem mem_groupSpan_univ_of_comul {y : A} {G : Γ} {χ' : Γ →* kˣ}
    (hΔ : Coalgebra.comul y = y ⊗ₜ[k] 1 + F.group G ⊗ₜ y)
    (hχ : ∀ a, F.group a * y = (χ' a : k) • (y * F.group a)) (hG : χ' G = 1) :
    y ∈ F.groupSpan Set.univ := by
  rw [groupSpan, Set.image_univ]
  by_contra hy
  have hinj : Function.Injective F.group :=
    (F.linearIndependent.comp _ Sum.inl_injective).injective
  have hind : ∀ c : k, c • y ∈ Submodule.span k (Set.range F.group) → c = 0 := fun c hc => by
    by_contra h0
    have := Submodule.smul_mem _ c⁻¹ hc
    rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    exact hy this
  have hli : LinearIndependent k
      (Sum.elim F.group fun p : Γ × Fin 1 => F.group p.1 * (fun _ => y) p.2) :=
    @linearIndependent_sumElim k _ A Γ _ _ _ F.group (Fin 1) (fun _ => G) (fun _ => y) _
      F.isGroupLikeElem hinj (fun _ => hΔ)
      fun g c _ hc => funext fun i => by
        rw [Fin.sum_univ_one] at hc
        rw [Subsingleton.elim i 0, Pi.zero_apply]
        exact hind (c 0) hc
  have key : ∀ F' : SkewFamily k A Γ (Fin 1), F'.χ 0 (F'.g 0) ≠ 1 := fun F' h => by
    have := F'.moduleFinite_nullQuotient
    exact diag_ne_one (q := F'.braiding) 0 (by rw [Datum.braiding, h, Units.val_one])
  exact key ⟨⟨fun _ => G, fun _ => χ'⟩, F.group, F.isGroupLikeElem, fun _ => y, fun _ => hΔ,
    fun a _ => hχ a, hli⟩ hG

/-- **A skew primitive modulo the group with trivial self-braiding lies in the span of the
group.**  It is zero for a nontrivial character; its support lies in every subgroup that holds
its degree and the supports of the tensors in its comultiplication. -/
theorem mem_groupSpan_of_skew {S : Subgroup Γ} {y : A} {G : Γ} {χ' : Γ →* kˣ}
    (hΔ : Coalgebra.comul y - y ⊗ₜ[k] 1 - F.group G ⊗ₜ y ∈
      Submodule.span k {z | ∃ a ∈ S, ∃ b ∈ S, z = F.group a ⊗ₜ[k] F.group b})
    (hχ : ∀ a, F.group a * y = (χ' a : k) • (y * F.group a)) (hG : χ' G = 1)
    (hS : χ' = 1 → G ∈ S) : y ∈ F.groupSpan S ∧ (χ' ≠ 1 → y = 0) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : Γ, χ' ≠ 1 → (χ' a : k) ≠ 1 := by
    by_cases h : χ' = 1
    · exact ⟨1, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ : ∃ a, χ' a ≠ 1 := by
        by_contra! h'
        exact h (MonoidHom.ext h')
      exact ⟨a, fun _ => by simpa using ha⟩
  by_cases htriv : χ' = 1
  · obtain ⟨w, hw, hyw⟩ := F.exists_skew_correction (S := (S : Set Γ)) hΔ
    have hyu : y + w ∈ F.groupSpan Set.univ := F.mem_groupSpan_univ_of_comul hyw
      (χ' := χ') (fun b => by
        have e : (χ' b : k) = 1 := by rw [htriv]; simp
        rw [e, one_smul, mul_add, add_mul, hχ, e, one_smul, F.group_mul_of_mem_groupSpan hw]) hG
    refine ⟨?_, fun h => absurd htriv h⟩
    -- a skew primitive in the span of the group is a multiple of `1 - G`
    rw [groupSpan, Set.image_univ] at hyu
    obtain ⟨c, hc⟩ := eq_smul_one_sub_of_mem_span F.isGroupLikeElem
      (F.linearIndependent.comp _ Sum.inl_injective).injective hyw hyu
    rw [eq_sub_of_add_eq hc, ← map_one F.group, smul_sub]
    exact sub_mem (sub_mem (Submodule.smul_mem _ _ (F.group_mem_groupSpan S.one_mem))
      (Submodule.smul_mem _ _ (F.group_mem_groupSpan (hS htriv)))) hw
  · obtain ⟨w, hw, hyw⟩ := F.exists_skew_correction (S := (Set.univ : Set Γ))
      (Submodule.span_mono (by
        rintro z ⟨b, -, c, -, hz⟩
        exact ⟨b, Set.mem_univ b, c, Set.mem_univ c, hz⟩) hΔ)
    -- conjugation by `a` shows that the correction is skew primitive itself
    have hcancel : ∀ z, F.group a * z * F.group a⁻¹ = (χ' a : k) • z →
        ∀ v ∈ F.groupSpan (Set.univ : Set Γ), F.group a * (z + v) * F.group a⁻¹ -
          (χ' a : k) • (z + v) = (1 - (χ' a : k)) • v := fun z hz v hv => by
      rw [mul_add, add_mul, hz, F.group_mul_of_mem_groupSpan hv, mul_assoc, ← map_mul,
        mul_inv_cancel, map_one, mul_one]
      module
    have hya : F.group a * y * F.group a⁻¹ = (χ' a : k) • y := by
      rw [hχ, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hu' : Coalgebra.comul (R := k) (F.group a * (y + w) * F.group a⁻¹) =
        (F.group a * (y + w) * F.group a⁻¹) ⊗ₜ[k] 1 +
          F.group G ⊗ₜ (F.group a * (y + w) * F.group a⁻¹) := by
      have e : a * G * a⁻¹ = G := by rw [mul_comm a G, mul_inv_cancel_right]
      rw [Bialgebra.comul_mul, Bialgebra.comul_mul, (F.isGroupLikeElem a).comul_eq_tmul_self,
        (F.isGroupLikeElem a⁻¹).comul_eq_tmul_self, hyw]
      simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul,
        mul_inv_cancel, map_one, e]
    have hskew : Coalgebra.comul (R := k) ((1 - (χ' a : k)) • w) =
        ((1 - (χ' a : k)) • w) ⊗ₜ[k] 1 + F.group G ⊗ₜ ((1 - (χ' a : k)) • w) := by
      rw [← hcancel y hya w hw, map_sub, map_smul, hu', hyw, sub_tmul, tmul_sub, ← smul_tmul',
        tmul_smul]
      module
    rw [map_smul, ← smul_tmul', tmul_smul, ← smul_add] at hskew
    have hw₀ := smul_right_injective _ (sub_ne_zero.2 (Ne.symm (ha htriv))) hskew
    have hy' : Coalgebra.comul (R := k) y = y ⊗ₜ[k] 1 + F.group G ⊗ₜ y := by
      have := hyw
      rw [map_add, hw₀, add_tmul, tmul_add] at this
      linear_combination (norm := module) this
    have hy0 := F.eq_zero_of_mem_groupSpan (F.mem_groupSpan_univ_of_comul hy' hχ hG) (ha htriv)
      (hχ a)
    exact ⟨hy0 ▸ zero_mem _, fun _ => hy0⟩

end GarsideBaxter.FiniteGeneration.Pointed.SkewFamily
