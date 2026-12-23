/-
The translates of the axis of a deck transformation.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.AxisWeight
import Canon.Lemmas.Teichmuller.Penner.WPHyperbolic

/-!
# The translates of an axis

A discrete group of isometries of the upper half-plane is given by matrices up to sign.  The axis of
a hyperbolic element `g` has one translate for every coset of the powers of `g`.  As `g` moves the
points near its axis into a compact set, boundedly many translates come near any given point.

## Main definitions and statements

* `FurtherNotions.WeilPetersson.IsMatrixSystem`: matrices for a group of isometries.
* `FurtherNotions.WeilPetersson.translate`: the generators of the translations along the translates.
* `FurtherNotions.WeilPetersson.exists_frame`: hyperbolic matrices are dilations.
* `FurtherNotions.WeilPetersson.IsMatrixSystem.translate_smul`: the group permutes the translates.
* `FurtherNotions.WeilPetersson.IsMatrixSystem.exists_card_le`: the translates near a point.
-/

open UpperHalfPlane Matrix Teichmuller Teichmuller.Penner
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- A hyperbolic matrix is a dilation in suitable coordinates. -/
theorem exists_frame {M : SL(2, ℝ)} (h : 2 < |M 0 0 + M 1 1|) :
    ∃ (m : SL(2, ℝ)) (t : ℝ), 0 < t ∧
      axisMat (M : Matrix (Fin 2) (Fin 2) ℝ) = m * dilation * (m⁻¹ : SL(2, ℝ)) ∧
      (M = m * dil t * m⁻¹ ∨ M = -(m * dil t * m⁻¹)) := by
  obtain ⟨ε, c, s, hε, hs, hsc, hcs, hdet, hM⟩ := exists_hyperbolic_decomp M.det_coe h
  obtain ⟨m, hm⟩ := exists_conj_eq (axisMat_trace _) hdet
  have hpos : 0 < c + s := by linarith
  have h1 : 1 < c + s := by nlinarith
  have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linear_combination hcs)
  have hd : (dil (Real.log (c + s)) : Matrix (Fin 2) (Fin 2) ℝ) =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * s) • dilation := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dil_apply, dilation, Real.exp_neg, Real.exp_log hpos, hinv] <;> ring
  have he : ε • (M : Matrix (Fin 2) (Fin 2) ℝ) =
      ((m * dil (Real.log (c + s)) * m⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hM, hm, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hd,
      Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  refine ⟨m, _, Real.log_pos h1, hm, ?_⟩
  rcases hε with rfl | rfl
  · exact .inl (Subtype.ext (by rw [← he, one_smul]))
  · exact .inr (Subtype.ext (by
      rw [Matrix.SpecialLinearGroup.coe_neg, ← he, neg_one_smul, neg_neg]))

/-- The matrices `N a` represent the elements of the group `G` as the Möbius maps of `Δ`. -/
structure IsMatrixSystem {G : Type*} [Group G] (N : G → SL(2, ℝ)) (Δ : Subgroup SL(2, ℝ)) :
    Prop where
  /-- The matrices belong to `Δ`. -/
  mem : ∀ a, N a ∈ Δ
  /-- They are all elements of `Δ`, up to sign. -/
  exists_eq : ∀ γ ∈ Δ, ∃ a, γ = N a ∨ γ = -N a
  /-- Products are respected up to sign. -/
  mul : ∀ a b, N (a * b) = N a * N b ∨ N (a * b) = -(N a * N b)
  /-- Only the unit acts trivially. -/
  eq_one : ∀ a, N a = 1 ∨ N a = -1 → a = 1

variable {G : Type*} [Group G] {N : G → SL(2, ℝ)} {Δ : Subgroup SL(2, ℝ)}

namespace IsMatrixSystem

variable (h : IsMatrixSystem N Δ)
include h

/-- The matrices act as the group. -/
theorem mul_smul (a b : G) (z : ℍ) : N (a * b) • z = N a • N b • z := by
  rcases h.mul a b with e | e <;> rw [e]
  · rw [SemigroupAction.mul_smul]
  · rw [neg_smul_eq, SemigroupAction.mul_smul]

omit h in
/-- The action on the upper half-plane. -/
def toPerm (h : IsMatrixSystem N Δ) : G →* Equiv.Perm ℍ :=
  MonoidHom.mk' (fun a => MulAction.toPerm (N a)) fun a b => Equiv.ext fun z => h.mul_smul a b z

/-- The action is that of the matrices. -/
theorem toPerm_apply (a : G) (z : ℍ) : h.toPerm a z = N a • z := rfl

/-- The action is faithful. -/
theorem injective_toPerm : Function.Injective h.toPerm := by
  rw [injective_iff_map_eq_one]
  refine fun a ha => h.eq_one a
    (sl2_eq_one_or_neg_one_of_eventually_fix _ I (.of_forall fun w => ?_))
  rw [← h.toPerm_apply, ha]
  rfl

/-- The matrices are different. -/
theorem injective : Function.Injective N := fun a b hab => h.injective_toPerm <| by
  ext1 z
  rw [h.toPerm_apply, h.toPerm_apply, hab]

end IsMatrixSystem

/-- The generator of the translations along the translate `k` of the axis of `g`. -/
def translate (N : G → SL(2, ℝ)) (g : G) (k : G ⧸ Subgroup.zpowers g) : Matrix (Fin 2) (Fin 2) ℝ :=
  N k.out * axisMat (N g) * ((N k.out)⁻¹ : SL(2, ℝ))

/-- The translates have unit generators. -/
theorem translate_trace_det {g : G} (hg : 2 < |N g 0 0 + N g 1 1|) (k : G ⧸ Subgroup.zpowers g) :
    translate N g k 0 0 + translate N g k 1 1 = 0 ∧ 4 * (translate N g k).det = -1 := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := exists_hyperbolic_decomp (N g).det_coe hg
  rw [translate, Matrix.SpecialLinearGroup.coe_inv]
  refine ⟨by rw [conj_trace (N k.out).det_coe]; exact axisMat_trace _, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, (N k.out).det_coe, one_mul]
  simpa using h

namespace IsMatrixSystem

variable (h : IsMatrixSystem N Δ)
include h

/-- The generator of an axis does not change under elements that commute with it. -/
theorem conj_axisMat {a g : G} (hag : a * g = g * a) :
    N a * axisMat (N g) * ((N a)⁻¹ : SL(2, ℝ)) = axisMat (N g) := by
  have e : N a * N g * (N a)⁻¹ = N g ∨ N a * N g * (N a)⁻¹ = -N g := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, neg_mul]
    have h1 := h.mul a g
    rw [hag] at h1
    rcases h1 with h1 | h1 <;> rcases h.mul g a with h2 | h2 <;> rw [h1] at h2
    · exact .inl h2
    · exact .inr h2
    · exact .inr (by rw [← h2, neg_neg])
    · exact .inl (neg_injective h2)
  rw [Matrix.SpecialLinearGroup.coe_inv, ← axisMat_conj (N a).det_coe,
    ← Matrix.SpecialLinearGroup.coe_inv, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul]
  rcases e with e | e <;> rw [e]
  rw [Matrix.SpecialLinearGroup.coe_neg, axisMat_neg]

/-- The group permutes the translates of an axis. -/
theorem translate_smul (g a : G) (k : G ⧸ Subgroup.zpowers g) :
    translate N g (a • k) = N a * translate N g k * ((N a)⁻¹ : SL(2, ℝ)) := by
  obtain ⟨z, hz⟩ : ∃ z : Subgroup.zpowers g, (a • k).out = a * k.out * z := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers g) (a * k.out)
    refine ⟨z, ?_⟩
    rw [← hz]
    congr 1
    conv_lhs => rw [← QuotientGroup.out_eq' k]
    rfl
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 z.2
  have hfix := h.conj_axisMat (a := (z : G)) (g := g) (hn ▸ (Commute.refl g).zpow_left n)
  have key : ∀ x y : SL(2, ℝ), x = y ∨ x = -y → ∀ B : Matrix (Fin 2) (Fin 2) ℝ,
      (x : Matrix (Fin 2) (Fin 2) ℝ) * B * ((x⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
        (y : Matrix (Fin 2) (Fin 2) ℝ) * B * ((y⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rintro x y (rfl | rfl) B
    · rfl
    · have : (-y)⁻¹ = -y⁻¹ := inv_eq_of_mul_eq_one_right (by simp)
      simp only [this, Matrix.SpecialLinearGroup.coe_neg, neg_mul, mul_neg, neg_neg]
  have e : N (a • k).out = N a * N k.out * N z ∨ N (a • k).out = -(N a * N k.out * N z) := by
    rw [hz]
    rcases h.mul (a * k.out) z with e1 | e1 <;> rcases h.mul a k.out with e2 | e2 <;>
      rw [e1, e2] <;> simp
  rw [translate, key _ _ e, translate]
  conv_rhs => rw [← hfix]
  simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- The points near an axis come into a compact set under the translations along it. -/
theorem exists_isCompact {g : G} (hg : 2 < |N g 0 0 + N g 1 1|) :
    ∃ K : Set ℍ, IsCompact K ∧
      ∀ w, Real.exp (-2) ≤ axisWeight (axisMat (N g)) w → ∃ n : ℤ, N (g ^ n) • w ∈ K := by
  obtain ⟨m, t, ht, hA, hM⟩ := exists_frame hg
  have hpow (n : ℤ) (w : ℍ) : N (g ^ n) • m • w = m • dil (n * t) • w := by
    have e : h.toPerm g = MulAction.toPermHom SL(2, ℝ) ℍ (m * dil t * m⁻¹) := by
      ext1 z
      rw [h.toPerm_apply]
      rcases hM with hM | hM <;> rw [hM]
      · rfl
      · exact neg_smul_eq _ _
    rw [← h.toPerm_apply, map_zpow, e, ← map_zpow, conj_zpow, dil_zpow]
    simp [SemigroupAction.mul_smul]
  set K₀ : Set ℂ := {z | ‖z‖ ≤ Real.exp (2 * t) ∧ Real.exp (-1) ≤ z.im}
  have hK₀ : IsCompact K₀ := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im)
    · exact (Metric.isBounded_closedBall (x := 0) (r := Real.exp (2 * t))).subset fun z hz => by
        simpa using hz.1
  refine ⟨(fun w : ℍ => m • w) '' (UpperHalfPlane.coe ⁻¹' K₀),
    (isOpenEmbedding_coe.isInducing.isCompact_preimage' hK₀ fun z hz => ?_).image
      (continuous_const_smul m), fun w hw => ?_⟩
  · exact ⟨⟨z, (Real.exp_pos _).trans_le hz.2⟩, rfl⟩
  · obtain ⟨u, rfl⟩ : ∃ u, m • u = w := ⟨m⁻¹ • w, smul_inv_smul _ _⟩
    rw [hA, axisWeight_conj, axisWeight, killing_dilation] at hw
    have hu : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
    have him : Real.exp (-1) * ‖(u : ℂ)‖ ≤ u.im := by
      rw [le_div_iff₀ (by positivity), show (-2 : ℝ) = (2 : ℕ) * (-1) by norm_num,
        Real.exp_nat_mul, ← mul_pow] at hw
      exact le_of_pow_le_pow_left₀ two_ne_zero u.im_pos.le hw
    obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hu (Real.one_lt_exp_iff.2 (by linarith : 0 < 2 * t))
    have he : Real.exp (2 * ((-n : ℤ) * t)) * Real.exp (2 * t) ^ n = 1 := by
      rw [← Real.rpow_intCast, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_zero]
      congr 1
      push_cast
      ring
    have hpos := Real.exp_pos (2 * ((-n : ℤ) * t))
    refine ⟨-n, dil ((-n : ℤ) * t) • u, ⟨?_, ?_⟩, (hpow _ _).symm⟩
    · rw [dil_smul_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [zpow_add_one₀ (Real.exp_pos _).ne'] at hn'
      have := mul_lt_mul_of_pos_left hn' hpos
      rw [← mul_assoc (Real.exp _), he, one_mul] at this
      exact this.le
    · rw [dil_smul_coe, Complex.im_ofReal_mul, coe_im]
      calc Real.exp (-1) =
          Real.exp (2 * ((-n : ℤ) * t)) * (Real.exp (-1) * Real.exp (2 * t) ^ n) := by
            rw [mul_left_comm, he, mul_one]
        _ ≤ _ := by gcongr; exact le_trans (by gcongr) him

/-- **The translates of an axis near a point** are boundedly many. -/
theorem exists_card_le [DiscreteTopology Δ] {g : G} (hg : 2 < |N g 0 0 + N g 1 1|) :
    ∃ M : ℕ, ∀ (w : ℍ) (F : Finset (G ⧸ Subgroup.zpowers g)),
      (∀ k ∈ F, Real.exp (-2) ≤ axisWeight (translate N g k) w) → F.card ≤ M := by
  classical
  obtain ⟨K, hK, hn⟩ := h.exists_isCompact hg
  have hfin : {a : G | ((fun z => N a • z) '' K ∩ K).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ) hK hK).preimage
      (f := fun a => (⟨N a, h.mem a⟩ : Δ)) fun a _ b _ e => h.injective (congrArg Subtype.val e)
  refine ⟨hfin.toFinset.card, fun w F hF => ?_⟩
  obtain rfl | ⟨k₀, hk₀⟩ := F.eq_empty_or_nonempty
  · simp
  have hb : ∀ k : G ⧸ Subgroup.zpowers g, ∃ n : ℤ, k ∈ F → N (g ^ n * k.out⁻¹) • w ∈ K := by
    intro k
    by_cases hk : k ∈ F
    · have e := hF k hk
      rw [translate, ← smul_inv_smul (N k.out) w, axisWeight_conj] at e
      obtain ⟨n, hn⟩ := hn _ e
      refine ⟨n, fun _ => ?_⟩
      have e' : N k.out⁻¹ • w = (N k.out)⁻¹ • w := by
        rw [eq_inv_smul_iff, ← h.mul_smul, mul_inv_cancel, ← h.toPerm_apply, map_one]
        rfl
      rwa [h.mul_smul, e']
    · exact ⟨0, fun hk' => absurd hk' hk⟩
  choose n hb using hb
  refine Finset.card_le_card_of_injOn
    (fun k => g ^ n k * k.out⁻¹ * (g ^ n k₀ * k₀.out⁻¹)⁻¹) (fun k hk => ?_) fun k _ k' _ e => ?_
  · rw [Set.Finite.coe_toFinset]
    refine ⟨N (g ^ n k * k.out⁻¹) • w, ⟨_, hb k₀ hk₀, ?_⟩, hb k hk⟩
    simp only
    rw [← h.mul_smul, inv_mul_cancel_right]
  · have e := mul_right_cancel e
    rw [← QuotientGroup.out_eq' k, ← QuotientGroup.out_eq' k', QuotientGroup.eq]
    have : k.out⁻¹ * k'.out = (g ^ n k)⁻¹ * g ^ n k' := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, e, inv_mul_cancel_right]
    rw [this]
    exact mul_mem (inv_mem (zpow_mem (Subgroup.mem_zpowers g) _))
      (zpow_mem (Subgroup.mem_zpowers g) _)

end IsMatrixSystem

end FurtherNotions.WeilPetersson
