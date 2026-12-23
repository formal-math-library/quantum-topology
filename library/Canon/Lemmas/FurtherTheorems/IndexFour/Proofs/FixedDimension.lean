import Canon.Lemmas.FurtherTheorems.IndexFour.ConfigCount
import Canon.Lemmas.FurtherTheorems.IndexFour.CrossedCommutant
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PhaseTower

/-!
# The dimensions of the fixed points

Let the circle act on a star-algebra `D`, so that every weight that is a multiple of `n` occurs
once and no other weight occurs. The fixed points in `M₂^{⊗ k} ⊗ D` are then as many as the closed
walks of length `2 k` on the cycle of length `2 n`, and half as many if an involution is added that
turns the circle around.

## Main definitions

* `FurtherTheorems.IndexFour.weightSpace`: the elements of a given weight.
* `FurtherTheorems.IndexFour.HasSimpleWeights`: the weights are the multiples of `n`, once each.

## Main results

* `FurtherTheorems.IndexFour.HasSimpleWeights.finrank_fixedLevel`,
  `FurtherTheorems.IndexFour.HasSimpleWeights.two_mul_finrank_fixedLevel`: the dimensions.
* `FurtherTheorems.IndexFour.hasSimpleWeights_laurent`,
  `FurtherTheorems.IndexFour.hasSimpleWeights_scalar`: the two actions that occur.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheorems.IndexFour

open Finset Module TensorTower Subfactor Subfactor.JonesAmplification

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]

/-- The elements of weight `j` for an action of the circle. -/
def weightSpace (δ : Circle → D →⋆ₐ[ℂ] D) (j : ℤ) : Submodule ℂ D where
  carrier := {b | ∀ c, δ c b = ((c ^ j : Circle) : ℂ) • b}
  zero_mem' c := by rw [map_zero, smul_zero]
  add_mem' hx hy c := by rw [map_add, hx, hy, smul_add]
  smul_mem' z x hx c := by rw [map_smul, hx, smul_comm]

/-- The weights of an action of the circle are the multiples of `n`, and each of them occurs
once. -/
structure HasSimpleWeights (δ : Circle → D →⋆ₐ[ℂ] D) (n : ℕ) : Prop where
  /-- The multiples of `n` occur once. -/
  finrank_eq_one : ∀ j, (n : ℤ) ∣ j → finrank ℂ (weightSpace δ j) = 1
  /-- Other weights do not occur. -/
  eq_bot : ∀ j, ¬ (n : ℤ) ∣ j → weightSpace δ j = ⊥

/-- The element of the amplified local algebra with given matrix entries. -/
def ofEntries (T : Finset ℕ) : (Config 2 T × Config 2 T → D) →ₗ[ℂ] TensorTower 2 ⊗[ℂ] D where
  toFun b := ∑ j, of T (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ] b j
  map_add' b b' := by simp only [Pi.add_apply, TensorProduct.tmul_add, sum_add_distrib]
  map_smul' z b := by
    simp only [Pi.smul_apply, TensorProduct.tmul_smul, smul_sum, RingHom.id_apply]

omit [StarRing D] in
/-- The matrix entries of such an element. -/
theorem slice_entry_ofEntries (T : Finset ℕ) (b : Config 2 T × Config 2 T → D)
    (j : Config 2 T × Config 2 T) : slice (entry T j) (ofEntries T b) = b j := by
  show slice (entry T j) (∑ l, _) = _
  rw [map_sum, sum_eq_single j, slice_tmul, entry_of_single, if_pos rfl, one_smul]
  · exact fun l _ hl => by rw [slice_tmul, entry_of_single, if_neg (Ne.symm hl), zero_smul]
  · exact fun h => absurd (mem_univ j) h

omit [StarRing D] in
/-- The matrix entries determine the element. -/
theorem ofEntries_injective (T : Finset ℕ) :
    Function.Injective (ofEntries (D := D) T) := fun b b' h => funext fun j => by
  rw [← slice_entry_ofEntries T b j, h, slice_entry_ofEntries]

variable [StarModule ℂ D]

/-- The circle acts on the matrix entries. -/
theorem tensorHom_phase_ofEntries (c : Circle) (g : D →⋆ₐ[ℂ] D) (T : Finset ℕ)
    (b : Config 2 T × Config 2 T → D) :
    tensorHom (phase c) g (ofEntries T b) =
      ofEntries T fun j => ((c ^ (charge T j.1 - charge T j.2) : Circle) : ℂ) • g (b j) := by
  refine (map_sum _ _ _).trans (sum_congr rfl fun j _ => ?_)
  have h : phaseLoc c T (Matrix.single j.1 j.2 (1 : ℂ)) =
      ((c ^ (charge T j.1 - charge T j.2) : Circle) : ℂ) • Matrix.single j.1 j.2 (1 : ℂ) := by
    funext p q
    rw [phaseLoc_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs with h
    · rw [← h.1, ← h.2, weight_eq_zpow, weight_eq_zpow, zpow_sub, div_eq_mul_inv]
    · rw [mul_zero, mul_zero]
  rw [tensorHom_tmul, phase_of, h, map_smul, TensorProduct.smul_tmul]

variable {δ : Circle → D →⋆ₐ[ℂ] D}

/-- The fixed points of the circle are the elements whose matrix entries have the right weights. -/
theorem ofEntries_mem_fixedLevel {k : ℕ} {b : Config 2 (range k) × Config 2 (range k) → D} :
    ofEntries (range k) b ∈ fixedLevel phase δ k ↔
      ∀ j, b j ∈ weightSpace δ (charge (range k) j.2 - charge (range k) j.1) := by
  have h1 : ofEntries (range k) b ∈ ampLevel D (level 2 k) :=
    sum_mem fun j _ => tmul_mem_ampLevel (of_mem_loc _) _
  have h2 : ∀ (c : Circle) (i : ℤ) (x y : D),
      ((c ^ i : Circle) : ℂ) • x = y ↔ x = ((c ^ (-i) : Circle) : ℂ) • y := fun c i x y => by
    constructor <;> rintro rfl <;> rw [smul_smul, ← Circle.coe_mul, ← zpow_add]
    · rw [neg_add_cancel, zpow_zero, Circle.coe_one, one_smul]
    · rw [add_neg_cancel, zpow_zero, Circle.coe_one, one_smul]
  refine FixedTower.mem_level.trans ((and_iff_right h1).trans ?_)
  simp only [tensorHom_phase_ofEntries, (ofEntries_injective _).eq_iff, funext_iff, h2, neg_sub]
  exact forall_comm

/-- The fixed points of the circle are given by their matrix entries. -/
theorem exists_ofEntries_eq {k : ℕ} {x : TensorTower 2 ⊗[ℂ] D} (hx : x ∈ fixedLevel phase δ k) :
    ∃ b, ofEntries (range k) b = x := by
  obtain ⟨b, hb⟩ := exists_eq_sum_of_single_tmul (FixedTower.mem_level.1 hx).1
  exact ⟨b, hb.symm⟩

/-- The fixed points of the circle as a product of spaces of elements of given weights. -/
def fixedLevelEquiv (δ : Circle → D →⋆ₐ[ℂ] D) (k : ℕ) :
    ((j : Config 2 (range k) × Config 2 (range k)) →
      weightSpace δ (charge (range k) j.2 - charge (range k) j.1)) ≃ₗ[ℂ] fixedLevel phase δ k :=
  LinearEquiv.ofBijective
    { toFun := fun b => ⟨ofEntries (range k) fun j => b j,
        ofEntries_mem_fixedLevel.2 fun j => (b j).2⟩
      map_add' := fun b b' => Subtype.ext (map_add (ofEntries (range k)) _ _)
      map_smul' := fun z b => Subtype.ext (map_smul (ofEntries (range k)) _ _) }
    ⟨fun b b' h => funext fun j => Subtype.ext
        (congrFun (ofEntries_injective _ (congrArg Subtype.val h)) j), fun x => by
      obtain ⟨b, hb⟩ := exists_ofEntries_eq x.2
      exact ⟨fun j => ⟨b j, ofEntries_mem_fixedLevel.1 (hb ▸ x.2) j⟩, Subtype.ext hb⟩⟩

namespace HasSimpleWeights

variable {n : ℕ}

omit [StarModule ℂ D] in
/-- The elements of a given weight form a space of finite dimension. -/
theorem finite (h : HasSimpleWeights δ n) (j : ℤ) : Module.Finite ℂ (weightSpace δ j) := by
  by_cases hj : (n : ℤ) ∣ j
  · exact finite_of_finrank_pos (by rw [h.finrank_eq_one j hj]; exact one_pos)
  · rw [h.eq_bot j hj]
    infer_instance

/-- The fixed points have finite dimension. -/
theorem finite_fixedLevel (h : HasSimpleWeights δ n) (k : ℕ) :
    Module.Finite ℂ (fixedLevel phase δ k) :=
  have := h.finite
  Module.Finite.equiv (fixedLevelEquiv δ k)

/-- **The dimension of the fixed points of the circle.** -/
theorem finrank_fixedLevel (h : HasSimpleWeights δ n) (k : ℕ) :
    finrank ℂ (fixedLevel phase δ k) = cycleCount n k := by
  have := h.finite
  have h1 : ∀ j, finrank ℂ (weightSpace δ j) = if (n : ℤ) ∣ j then 1 else 0 := fun j => by
    split_ifs with hj
    · exact h.finrank_eq_one j hj
    · rw [h.eq_bot j hj, finrank_bot]
  rw [← (fixedLevelEquiv δ k).finrank_eq, finrank_pi_fintype, ← card_charge_eq_cycleCount,
    card_filter]
  exact sum_congr rfl fun j _ => h1 _

end HasSimpleWeights

section Exchange

/-- The exchange of the basis vectors turns the circle around. -/
theorem permute_phase (c : Circle) (t : TensorTower 2) :
    permute (Equiv.swap 0 1) (phase c t) = phase c⁻¹ (permute (Equiv.swap 0 1) t) := by
  obtain ⟨T, x, rfl⟩ := exists_of t
  have h : ∀ p q, weight c T (permuteConfig (Equiv.swap 0 1) T p) /
      weight c T (permuteConfig (Equiv.swap 0 1) T q) = weight c⁻¹ T p / weight c⁻¹ T q := by
    intro p q
    rw [weight_eq_zpow, weight_eq_zpow, weight_eq_zpow, weight_eq_zpow, div_eq_mul_inv,
      div_eq_mul_inv, ← zpow_sub, ← zpow_sub, charge_permuteConfig_sub, inv_zpow']
  rw [phase_of, permute_of, permute_of, phase_of]
  congr 1
  funext p q
  rw [permuteLoc_apply, phaseLoc_apply, phaseLoc_apply, permuteLoc_apply, Equiv.swap_inv, h]

/-- The difference of the two diagonal matrix units at the site zero. -/
def signUnit (D : Type*) [Ring D] [Algebra ℂ D] : TensorTower 2 ⊗[ℂ] D :=
  (siteUnit 0 0 0 - siteUnit 0 1 1) ⊗ₜ[ℂ] 1

omit [StarRing D] [StarModule ℂ D] in
/-- It is an involution. -/
theorem signUnit_mul_self : signUnit D * signUnit D = 1 := by
  have h := sum_siteUnit_diag (n := 2) 0
  rw [Fin.sum_univ_two] at h
  unfold signUnit
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, sub_mul, mul_sub, mul_sub,
    siteUnit_mul_siteUnit_same, siteUnit_mul_siteUnit_same,
    siteUnit_mul_siteUnit_of_ne 0 zero_ne_one, siteUnit_mul_siteUnit_of_ne 0 one_ne_zero, sub_zero,
    zero_sub, sub_neg_eq_add, h, Algebra.TensorProduct.one_def]

/-- The circle fixes it. -/
theorem signUnit_mem_fixedLevel {k : ℕ} (hk : 0 < k) : signUnit D ∈ fixedLevel phase δ k := by
  have h : ∀ i, siteUnit 0 i i ∈ level 2 k := fun i => siteUnit_mem_level hk i i
  refine FixedTower.mem_level.2 ⟨tmul_mem_ampLevel (sub_mem (h 0) (h 1)) 1, fun c => ?_⟩
  unfold signUnit
  rw [tensorHom_tmul, map_one, map_sub, phase_siteUnit, phase_siteUnit, div_self', div_self',
    Circle.coe_one, one_smul, one_smul]

/-- The exchange of the basis vectors changes its sign. -/
theorem tensorHom_permute_signUnit (ε : D →⋆ₐ[ℂ] D) :
    tensorHom (permute (Equiv.swap 0 1)) ε (signUnit D) = -signUnit D := by
  unfold signUnit
  rw [tensorHom_tmul, map_one, map_sub, permute_siteUnit, permute_siteUnit, Equiv.swap_apply_left,
    Equiv.swap_apply_right, ← TensorProduct.neg_tmul, neg_sub]

variable {n : ℕ} {ε : D →⋆ₐ[ℂ] D}

/-- Membership in the fixed points of the circle and the involution. -/
theorem mem_fixedLevel_elim {k : ℕ} {x : TensorTower 2 ⊗[ℂ] D} :
    x ∈ fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase) (Option.elim' ε δ) k ↔
      x ∈ fixedLevel phase δ k ∧ tensorHom (permute (Equiv.swap 0 1)) ε x = x := by
  refine FixedTower.mem_level.trans ⟨fun h => ⟨FixedTower.mem_level.2
    ⟨h.1, fun c => h.2 (some c)⟩, h.2 none⟩, fun h => ?_⟩
  exact ⟨(FixedTower.mem_level.1 h.1).1, fun i => i.rec h.2 (FixedTower.mem_level.1 h.1).2⟩

/-- The involution preserves the fixed points of the circle. -/
theorem tensorHom_permute_mem_fixedLevel (hδ : ∀ c b, ε (δ c b) = δ c⁻¹ (ε b)) {k : ℕ}
    {x : TensorTower 2 ⊗[ℂ] D} (hx : x ∈ fixedLevel phase δ k) :
    tensorHom (permute (Equiv.swap 0 1)) ε x ∈ fixedLevel phase δ k := by
  have h : ∀ c x, tensorHom (permute (Equiv.swap 0 1)) ε (tensorHom (phase c⁻¹) (δ c⁻¹) x) =
      tensorHom (phase c) (δ c) (tensorHom (permute (Equiv.swap 0 1)) ε x) := fun c =>
    tensor_ext (fun x y => by rw [map_add, map_add]) (fun x y => by rw [map_add, map_add])
      fun t a => by
        rw [tensorHom_tmul, tensorHom_tmul, tensorHom_tmul, tensorHom_tmul, permute_phase, hδ,
          inv_inv]
  obtain ⟨h1, h2⟩ := FixedTower.mem_level.1 hx
  exact FixedTower.mem_level.2 ⟨tensorHom_mem_ampLevel (fun _ => permute_mem_loc _) h1,
    fun c => by rw [← h, h2]⟩

/-- The fixed points of an involution of a space form one half of it if there is an operator that
anticommutes with the involution. -/
private theorem two_mul_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {P F : Submodule ℂ V}
    [Module.Finite ℂ F] {E U : V →ₗ[ℂ] V} (hF : ∀ x, x ∈ P ↔ x ∈ F ∧ E x = x)
    (hEF : ∀ x ∈ F, E x ∈ F) (hUF : ∀ x ∈ F, U x ∈ F) (hE : ∀ x, E (E x) = x)
    (hU : ∀ x, U (U x) = x) (hEU : ∀ x, E (U x) = -U (E x)) :
    2 * finrank ℂ P = finrank ℂ F := by
  have hinj : Function.Injective U := Function.LeftInverse.injective hU
  have hQ : ∀ x, x ∈ P.map U ↔ x ∈ F ∧ E x = -x := fun x => by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hUF y ((hF y).1 hy).1, by rw [hEU, ((hF y).1 hy).2]⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨U x, (hF _).2 ⟨hUF x hx, by rw [hEU, hx', map_neg, neg_neg]⟩, hU x⟩
  have h1 : P ⊓ P.map U = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h3 := ((hF x).1 hx.1).2.symm.trans ((hQ x).1 hx.2).2
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h3
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have h2 : P ⊔ P.map U = F := by
    refine le_antisymm (sup_le (fun x hx => ((hF x).1 hx).1) fun x hx => ((hQ x).1 hx).1)
      fun x hx => Submodule.mem_sup.2 ⟨(2 : ℂ)⁻¹ • (x + E x), (hF _).2
        ⟨F.smul_mem _ (F.add_mem hx (hEF x hx)), ?_⟩, (2 : ℂ)⁻¹ • (x - E x), (hQ _).2
        ⟨F.smul_mem _ (F.sub_mem hx (hEF x hx)), ?_⟩, ?_⟩
    · rw [map_smul, map_add, hE, add_comm]
    · rw [map_smul, map_sub, hE, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
  have : Module.Finite ℂ P := Submodule.finiteDimensional_of_le (h2 ▸ le_sup_left : P ≤ F)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq P (P.map U)
  rw [h1, h2, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective U hinj P).finrank_eq,
    ← two_mul] at h3
  exact h3.symm

/-- **The dimension of the fixed points of the circle and an involution** that turns the circle
around. -/
theorem HasSimpleWeights.two_mul_finrank_fixedLevel (h : HasSimpleWeights δ n)
    (hε : ∀ b, ε (ε b) = b) (hδ : ∀ c b, ε (δ c b) = δ c⁻¹ (ε b)) {k : ℕ} (hk : 0 < k) :
    2 * finrank ℂ (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase)
      (Option.elim' ε δ) k) = cycleCount n k := by
  have := h.finite_fixedLevel k
  rw [← h.finrank_fixedLevel k]
  refine two_mul_finrank_eq (F := (fixedLevel phase δ k).toSubalgebra.toSubmodule)
    (P := (fixedLevel (Option.elim' (permute (Equiv.swap 0 1)) phase)
      (Option.elim' ε δ) k).toSubalgebra.toSubmodule)
    (E := (tensorHom (permute (Equiv.swap 0 1)) ε).toAlgHom.toLinearMap)
    (U := LinearMap.mulLeft ℂ (signUnit D)) (fun x => mem_fixedLevel_elim)
    (fun x hx => tensorHom_permute_mem_fixedLevel hδ hx)
    (fun x hx => show signUnit D * x ∈ fixedLevel phase δ k from
      mul_mem (signUnit_mem_fixedLevel hk) hx) ?_ (fun x => ?_) fun x => ?_
  · refine tensor_ext (fun x y => by rw [map_add, map_add]) (fun _ _ => rfl) fun t a => ?_
    show permute (Equiv.swap 0 1) (permute (Equiv.swap 0 1) t) ⊗ₜ[ℂ] ε (ε a) = _
    rw [hε, ← permute_mul, Equiv.swap_mul_self, permute_one]
  · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, signUnit_mul_self, one_mul]
  · show tensorHom (permute (Equiv.swap 0 1)) ε (signUnit D * x) =
      -(signUnit D * tensorHom (permute (Equiv.swap 0 1)) ε x)
    rw [map_mul, tensorHom_permute_signUnit, neg_mul]

end Exchange

section Laurent

open Crossed

/-- A complex number of modulus one with a given nonzero power different from one. -/
theorem exists_zpow_ne_one {j : ℤ} (hj : j ≠ 0) : ∃ c : Circle, ((c ^ j : Circle) : ℂ) = -1 := by
  refine ⟨Circle.exp (Real.pi / j), ?_⟩
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hj)]
  exact (Circle.coe_exp _).trans Complex.exp_pi_mul_I

/-- An element of two different weights vanishes. -/
theorem eq_zero_of_zpow_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} {i j : ℤ}
    (hij : i ≠ j) (h : ∀ c : Circle, ((c ^ i : Circle) : ℂ) • v = ((c ^ j : Circle) : ℂ) • v) :
    v = 0 := by
  obtain ⟨c, hc⟩ := exists_zpow_ne_one (sub_ne_zero.2 hij)
  have h1 : ((c ^ (i - j) : Circle) : ℂ) • v = v := by
    rw [sub_eq_neg_add, zpow_add, Circle.coe_mul, ← smul_smul, h, smul_smul, ← Circle.coe_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one, one_smul]
  rw [hc, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h1
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- The weights of the Laurent polynomials, if the circle acts through its `n`-th power. -/
theorem hasSimpleWeights_laurent {n : ℕ} (hn : 0 < n) :
    HasSimpleWeights (fun c => rot (1 : ℂ ≃⋆ₐ[ℂ] ℂ) (c ^ n)) n := by
  have h0 : ∀ {j : ℤ} {x : Laurent}, x ∈ weightSpace (fun c => rot (1 : ℂ ≃⋆ₐ[ℂ] ℂ) (c ^ n)) j →
      ∀ i : ℤ, n * i ≠ j → at' x i = 0 := fun {j x} hx i hij => by
    refine eq_zero_of_zpow_smul hij fun c => ?_
    have h1 := at_rot (c ^ n) x i
    rw [hx c, ← zpow_natCast c n, ← zpow_mul] at h1
    exact h1.symm
  constructor
  · rintro _ ⟨q, rfl⟩
    have h1 : term 1 1 q ∈ weightSpace (fun c => rot (1 : ℂ ≃⋆ₐ[ℂ] ℂ) (c ^ n)) (n * q) :=
      fun c => by rw [rot_term, ← zpow_natCast c n, ← zpow_mul]
    refine finrank_eq_one (⟨term 1 1 q, h1⟩ : weightSpace _ _) (fun h2 => ?_) fun x =>
      ⟨at' x.1 q, Subtype.ext (ext_at fun i => ?_)⟩
    · have h3 : term (1 : ℂ ≃⋆ₐ[ℂ] ℂ) 1 q = 0 := congrArg Subtype.val h2
      have h4 := at_term (θ := (1 : ℂ ≃⋆ₐ[ℂ] ℂ)) 1 q q
      rw [if_pos rfl, h3] at h4
      exact one_ne_zero (α := ℂ) h4.symm
    · show at' x.1 q • at' (term 1 1 q) i = at' x.1 i
      rw [at_term]
      split_ifs with hi
      · subst hi
        exact mul_one _
      · rw [smul_zero, h0 x.2 i fun h => hi (mul_left_cancel₀ (by exact_mod_cast hn.ne') h).symm]
  · intro j hj
    exact (Submodule.eq_bot_iff _).2 fun x hx => ext_at fun i => h0 hx i fun h => hj ⟨i, h.symm⟩

/-- The weights of the scalars. -/
theorem hasSimpleWeights_scalar : HasSimpleWeights (fun _ => StarAlgHom.id ℂ ℂ) 0 := by
  constructor
  · intro j hj
    obtain rfl : j = 0 := by simpa using hj
    have h : weightSpace (fun _ => StarAlgHom.id ℂ ℂ) 0 = ⊤ := by
      refine eq_top_iff.2 fun x _ c => ?_
      rw [zpow_zero, Circle.coe_one, one_smul]
      rfl
    rw [h, finrank_top, finrank_self]
  · intro j hj
    refine (Submodule.eq_bot_iff _).2 fun x hx =>
      eq_zero_of_zpow_smul (i := 0) (j := j) ?_ fun c => ?_
    · rintro rfl
      exact hj (dvd_refl _)
    · rw [zpow_zero, Circle.coe_one, one_smul]
      exact hx c

end Laurent

end FurtherTheorems.IndexFour

end
