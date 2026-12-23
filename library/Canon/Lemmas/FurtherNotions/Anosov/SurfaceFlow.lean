/-
The geodesic flow of a compact hyperbolic surface.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.Coding
import Canon.Lemmas.FurtherNotions.Anosov.CodedFlow

/-!
# The geodesic flow of a hyperbolic surface

The unit tangent bundle of the hyperbolic plane is the group `PSL(2, ℝ)`, with the isometries acting
by left translations and the geodesic flow by right translations.  For a discrete cocompact group of
isometries the word length and the time that a flow line takes between two translates of a compact
set bound each other linearly.

## Main definitions

* `FurtherNotions.Anosov.geodesicFlow`
* `FurtherNotions.Anosov.surfaceFlow`: the action of the group of a compact hyperbolic surface on the
  unit tangent bundle of the hyperbolic plane, with the geodesic flow.

## Main results

* `FurtherNotions.Anosov.exists_le_wordLength`
* `FurtherNotions.Anosov.exists_flow_mem`
-/

open Matrix FockGoncharov Topology GarsideBaxter.Anosov
open scoped MatrixGroups

namespace FurtherNotions.Anosov

/-! ### The geodesic flow -/

/-- The matrix `diag (exp (t / 2), exp (-t / 2))`. -/
noncomputable def boost (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (t / 2), 0; 0, Real.exp (-t / 2)], by
    rw [det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]⟩

/-- The **geodesic flow** on the unit tangent bundle `PSL(2, ℝ)` of the hyperbolic plane, as right
translation by the class of `diag (exp (t / 2), exp (-t / 2))`. -/
noncomputable def geodesicFlow (t : ℝ) : PSL(2, ℝ) :=
  (boost t : PSL(2, ℝ))

theorem boost_add (s t : ℝ) : boost (s + t) = boost s * boost t := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [boost, mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring_nf

theorem geodesicFlow_add (s t : ℝ) : geodesicFlow (s + t) = geodesicFlow s * geodesicFlow t := by
  rw [geodesicFlow, boost_add]
  rfl

theorem geodesicFlow_zero : geodesicFlow 0 = 1 := by
  have h := geodesicFlow_add 0 0
  rwa [add_zero, left_eq_mul] at h

theorem continuous_geodesicFlow : Continuous geodesicFlow := by
  refine QuotientGroup.continuous_mk.comp
    (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The half turn of the tangent vectors, as right translation by the class of a rotation. -/
noncomputable def halfTurn : PSL(2, ℝ) :=
  (planeRotation (Real.pi / 2) : PSL(2, ℝ))

theorem mk_neg_one : ((-1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun g => by simp)

theorem halfTurn_mul_halfTurn : halfTurn * halfTurn = 1 := by
  rw [halfTurn, ← QuotientGroup.mk_mul, ← planeRotation_add, ← mk_neg_one]
  congr 1
  refine Subtype.ext ?_
  simp [coe_planeRotation, Matrix.one_fin_two]

theorem geodesicFlow_mul_halfTurn (t : ℝ) :
    geodesicFlow t * halfTurn = halfTurn * geodesicFlow (-t) := by
  rw [halfTurn, geodesicFlow, geodesicFlow, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_planeRotation]
  fin_cases i <;> fin_cases j <;> simp [boost, mul_apply, Fin.sum_univ_two]

/-! ### The size of an isometry -/

open scoped Matrix.Norms.L2Operator in
/-- The norm of the matrices over an element of `PSL(2, ℝ)`. -/
noncomputable def size (u : PSL(2, ℝ)) : ℝ :=
  Quotient.liftOn' u (fun M : SL(2, ℝ) => ‖M.val‖) fun M N h => by
    rw [QuotientGroup.leftRel_apply, Matrix.SpecialLinearGroup.mem_center_iff] at h
    obtain ⟨r, hr, h2⟩ := h
    have h3 : N.val = r • M.val := by
      rw [show N = M * (M⁻¹ * N) by group, Matrix.SpecialLinearGroup.coe_mul, ← h2, scalar_apply,
        ← smul_one_eq_diagonal, Matrix.mul_smul, mul_one]
    have h4 : |r| = 1 := by
      rw [Fintype.card_fin] at hr
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg r) two_ne_zero).1 (by rw [sq_abs, hr])
    show ‖M.val‖ = ‖N.val‖
    rw [h3, norm_smul, Real.norm_eq_abs, h4, one_mul]

open scoped Matrix.Norms.L2Operator in
theorem size_mk (M : SL(2, ℝ)) : size (M : PSL(2, ℝ)) = ‖M.val‖ :=
  rfl

open scoped Matrix.Norms.L2Operator in
theorem continuous_size : Continuous size :=
  Continuous.quotient_liftOn' (continuous_subtype_val.norm) _

open scoped Matrix.Norms.L2Operator in
theorem size_mul_le (u v : PSL(2, ℝ)) : size (u * v) ≤ size u * size v := by
  induction u using QuotientGroup.induction_on with | _ M
  induction v using QuotientGroup.induction_on with | _ N
  rw [← QuotientGroup.mk_mul, size_mk, size_mk, size_mk, Matrix.SpecialLinearGroup.coe_mul]
  exact norm_mul_le _ _

open scoped Matrix.Norms.L2Operator in
theorem size_pos (u : PSL(2, ℝ)) : 0 < size u := by
  induction u using QuotientGroup.induction_on with | _ M
  refine norm_pos_iff.2 fun h => ?_
  have := M.2
  rw [h, det_zero] at this
  exact zero_ne_one this

open scoped Matrix.Norms.L2Operator in
theorem exp_le_size_geodesicFlow (t : ℝ) : Real.exp (t / 2) ≤ size (geodesicFlow t) := by
  rw [geodesicFlow, size_mk]
  have h : (boost t).val = diagonal ![Real.exp (t / 2), Real.exp (-t / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [boost]
  rw [h, l2_opNorm_diagonal]
  have := norm_le_pi_norm ![Real.exp (t / 2), Real.exp (-t / 2)] 0
  rwa [cons_val_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at this

/-- The group of isometries is locally compact. -/
theorem locallyCompactSpace_psl : LocallyCompactSpace PSL(2, ℝ) := by
  have h : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    IsClosed.isClosedEmbedding_subtypeVal (isClosed_eq continuous_id.matrix_det continuous_const)
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have : LocallyCompactSpace SL(2, ℝ) := h.locallyCompactSpace
  exact QuotientGroup.instLocallyCompactSpace _

/-- Only finitely many elements of a discrete group lie in a compact set. -/
theorem finite_setOf_mem_of_isCompact {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}
    (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)} (hK : IsCompact K) :
    {γ | ρ₀ γ ∈ K}.Finite := by
  have : IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : DiscreteTopology ρ₀.range := h₀.2
  have hfin : (K ∩ (ρ₀.range : Set PSL(2, ℝ))).Finite :=
    (hK.inter_right Subgroup.isClosed_of_discrete).finite
      ((isDiscrete_iff_discreteTopology.2 h₀.2).mono Set.inter_subset_right)
  exact (hfin.preimage h₀.1.injOn).subset fun γ hγ => ⟨hγ, γ, rfl⟩

/-! ### The unit tangent bundle of a surface -/

section Flow

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}

/-- A compact set whose translates cover the unit tangent bundle may be taken invariant under half
turns, with all vectors at one point in it, and such that the translates of its interior cover. -/
theorem exists_core {K₀ : Set PSL(2, ℝ)} (hK₀ : IsCompact K₀)
    (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ K₀) : ∃ K : Set PSL(2, ℝ), IsCompact K ∧
      (∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ interior K) ∧ (∀ u ∈ K, u * halfTurn ∈ K) ∧
        ∀ θ : ℝ, (planeRotation θ : PSL(2, ℝ)) ∈ K := by
  have := locallyCompactSpace_psl
  obtain ⟨K, hK, hKK⟩ := exists_compact_superset
    (hK₀.union (isCompact_box.image (QuotientGroup.continuous_mk (N := Subgroup.center SL(2, ℝ)))))
  refine ⟨K ∪ (· * halfTurn) '' K, hK.union (hK.image (continuous_mul_const _)), fun u => ?_, ?_,
    fun θ => Or.inl (interior_subset (hKK (Or.inr ⟨planeRotation θ, fun i j =>
      (abs_planeRotation_le θ i j).trans (by norm_num), rfl⟩)))⟩
  · obtain ⟨γ, hγ⟩ := hcov u
    exact ⟨γ, interior_mono Set.subset_union_left (hKK (Or.inl hγ))⟩
  · rintro u (hu | ⟨v, hv, rfl⟩)
    · exact Or.inr ⟨u, hu, rfl⟩
    · left
      show v * halfTurn * halfTurn ∈ K
      rwa [mul_assoc, halfTurn_mul_halfTurn, mul_one]

/-- The group of a compact hyperbolic surface acting on the unit tangent bundle of the hyperbolic
plane, with the geodesic flow. -/
noncomputable def surfaceFlow (h₀ : IsDiscreteFaithful ρ₀) {K : Set PSL(2, ℝ)} (hK : IsCompact K)
    (hcov : ∀ u, ∃ γ, (ρ₀ γ)⁻¹ * u ∈ interior K) : CocompactFlow Γ PSL(2, ℝ) where
  hol :=
    { toFun := fun γ => Homeomorph.mulLeft (ρ₀ γ)
      map_one' := by
        ext u
        simp
      map_mul' := fun γ δ => by
        ext u
        simp [mul_assoc] }
  flow :=
    { toFun := fun t u => u * geodesicFlow t
      cont' := continuous_snd.mul (continuous_geodesicFlow.comp continuous_fst)
      map_add' := fun s t u => by rw [mul_assoc, ← geodesicFlow_add, add_comm]
      map_zero' := fun u => by rw [geodesicFlow_zero, mul_one] }
  core := K
  flow_hol := fun t γ u => mul_assoc _ _ _
  isCompact_core := hK
  exists_mem_interior := hcov
  finite_return := by
    refine (finite_setOf_mem_of_isCompact h₀ (hK.mul hK.inv)).subset ?_
    rintro γ ⟨u, hu, hγ⟩
    refine Set.mem_mul.2 ⟨u, hu, _, Set.inv_mem_inv.2 hγ, ?_⟩
    show u * ((ρ₀ γ)⁻¹ * u)⁻¹ = ρ₀ γ
    group

/-- The size of an isometry grows at most exponentially in the word length. -/
theorem exists_size_le (ρ₀ : Γ →* PSL(2, ℝ)) {S : Set Γ} (hS : S.Finite)
    (hgen : Subgroup.closure S = ⊤) :
    ∃ L, 0 < L ∧ ∀ γ, size (ρ₀ γ) ≤ Real.exp (L * (wordLength S γ + 1)) := by
  obtain ⟨M, hM⟩ := ((hS.union hS.inv).image fun γ => size (ρ₀ γ)).bddAbove
  set L := max (max M (size (1 : PSL(2, ℝ)))) 1 with hL
  have hexp : L ≤ Real.exp L := (lt_add_one L).le.trans (Real.add_one_le_exp L)
  refine ⟨L, by positivity, fun γ => ?_⟩
  obtain ⟨l, hl, hmem, hp⟩ := Nat.sInf_mem (s := {k | ∃ l : List Γ, l.length = k ∧
      (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = γ}) <| by
    obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure
      (show γ ∈ Submonoid.closure (S ∪ S⁻¹) by
        rw [← Subgroup.closure_toSubmonoid, hgen]; exact Submonoid.mem_top γ)
    exact ⟨_, l, rfl, fun x hx => by simpa using hl x hx, hp⟩
  change l.length = wordLength S γ at hl
  rw [← hl, ← hp]
  clear hl hp
  induction l with
  | nil =>
    simp only [List.prod_nil, map_one, List.length_nil, Nat.cast_zero, zero_add, mul_one]
    exact ((le_max_right M _).trans (le_max_left _ _)).trans hexp
  | cons x l ih =>
    rw [List.prod_cons, map_mul, List.length_cons]
    have h1 : size (ρ₀ x) ≤ L := (hM ⟨x, hmem x (by simp), rfl⟩).trans
      ((le_max_left M _).trans (le_max_left _ _))
    refine (size_mul_le _ _).trans ((mul_le_mul (h1.trans hexp)
      (ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)) (size_pos _).le
      (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring

/-- The time between two translates of a compact set is at most linear in the word length. -/
theorem exists_le_wordLength (ρ₀ : Γ →* PSL(2, ℝ)) {K : Set PSL(2, ℝ)} (hK : IsCompact K)
    {S : Set Γ} (hS : S.Finite) (hgen : Subgroup.closure S = ⊤) :
    ∃ L : ℝ, 0 < L ∧ ∀ δ, ∃ M, ∀ x, (ρ₀ δ)⁻¹ * x ∈ K → ∀ t γ,
      (ρ₀ γ)⁻¹ * (x * geodesicFlow t) ∈ K → t ≤ L * wordLength S γ + M := by
  obtain ⟨L, hL, h⟩ := exists_size_le ρ₀ hS hgen
  obtain ⟨B, hB⟩ := (hK.image continuous_size).bddAbove
  obtain ⟨B', hB'⟩ := (hK.image (continuous_size.comp continuous_inv)).bddAbove
  refine ⟨2 * L, by positivity, fun δ => ⟨2 * (L + Real.log (B' * size (ρ₀ δ)⁻¹ * B)),
    fun x hx t γ hγ => ?_⟩⟩
  have hx' : size ((ρ₀ δ)⁻¹ * x)⁻¹ ≤ B' := hB' ⟨_, hx, rfl⟩
  have hy' : size ((ρ₀ γ)⁻¹ * (x * geodesicFlow t)) ≤ B := hB ⟨_, hγ, rfl⟩
  have hB0 : 0 < B := (size_pos _).trans_le hy'
  have hB0' : 0 < B' := (size_pos _).trans_le hx'
  have h0 := size_pos (ρ₀ δ)⁻¹
  have h1 : geodesicFlow t = ((ρ₀ δ)⁻¹ * x)⁻¹ * (ρ₀ δ)⁻¹ * ρ₀ γ *
      ((ρ₀ γ)⁻¹ * (x * geodesicFlow t)) := by group
  have h2 : Real.exp (t / 2) ≤ B' * size (ρ₀ δ)⁻¹ * B * Real.exp (L * (wordLength S γ + 1)) := by
    refine (exp_le_size_geodesicFlow t).trans ?_
    rw [h1, mul_right_comm (B' * _)]
    refine (size_mul_le _ _).trans (mul_le_mul ((size_mul_le _ _).trans (mul_le_mul
      ((size_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx' h0.le)) (h γ) (size_pos _).le
      (by positivity))) hy' (size_pos _).le (by positivity))
  rw [← Real.exp_log (show 0 < B' * size (ρ₀ δ)⁻¹ * B by positivity), ← Real.exp_add,
    Real.exp_le_exp] at h2
  linarith

/-- Every element is met by a flow line that starts in the core. -/
theorem exists_flow_mem {K : Set PSL(2, ℝ)} (hflip : ∀ u ∈ K, u * halfTurn ∈ K)
    (hrot : ∀ θ : ℝ, (planeRotation θ : PSL(2, ℝ)) ∈ K) (u : PSL(2, ℝ)) :
    ∃ x ∈ K, ∃ t, 0 ≤ t ∧ u⁻¹ * (x * geodesicFlow t) ∈ K := by
  induction u using QuotientGroup.induction_on with | _ M
  obtain ⟨φ, θ, D, s, hs, hD, rfl⟩ := exists_rotation_diagonal M
  have hb : boost (2 * Real.log s) = D := by
    refine Subtype.ext ?_
    rw [hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [boost, Real.exp_log hs, neg_div, Real.exp_neg]
  have h1 : ((planeRotation φ * D * planeRotation θ : SL(2, ℝ)) : PSL(2, ℝ))⁻¹ *
      ((planeRotation φ : PSL(2, ℝ)) * geodesicFlow (2 * Real.log s)) =
        (planeRotation (-θ) : PSL(2, ℝ)) := by
    rw [geodesicFlow, hb, ← planeRotation_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv]
    group
  rcases le_total 0 (2 * Real.log s) with ht | ht
  · exact ⟨_, hrot φ, _, ht, by rw [h1]; exact hrot _⟩
  · refine ⟨_, hflip _ (hrot φ), -(2 * Real.log s), by linarith, ?_⟩
    have h2 : (planeRotation φ : PSL(2, ℝ)) * halfTurn * geodesicFlow (-(2 * Real.log s)) =
        planeRotation φ * geodesicFlow (2 * Real.log s) * halfTurn := by
      rw [mul_assoc (planeRotation φ : PSL(2, ℝ)), mul_assoc (planeRotation φ : PSL(2, ℝ)),
        geodesicFlow_mul_halfTurn]
    rw [h2, ← mul_assoc, h1]
    exact hflip _ (hrot _)

end Flow

end FurtherNotions.Anosov
