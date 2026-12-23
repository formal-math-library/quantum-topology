/-
The reducible representations on a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPeriod
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Hartogs
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Phases
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Torus

/-!
# The reducible points of a torus

A representation that rotates the coordinate lines is irreducible when the characters of the lines
differ on the kernel of the rotations.  On the torus through a monomial representation two
characters agree along a union of affine subspaces of codimension at least two, unless the surface
has genus two and the matrices have two rows.

## Main results

* `LaszloRigidity.isIrreducible_of_rotation`
* `LaszloRigidity.isThin_reducible`
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} [NeZero n]

/-- The rotations permute the lines transitively. -/
theorem exists_word_rotation (x : Fin g × Fin 2) (i j : Fin n) :
    ∃ w, rotationHom n x (PresentedGroup.mk _ w) i = j := by
  refine ⟨FreeGroup.of x ^ (ZMod.finEquiv n j - ZMod.finEquiv n i).val,
    (ZMod.finEquiv n).injective ?_⟩
  rw [finEquiv_rotationHom, map_pow, map_pow, toAdd_pow]
  have h1 : exponentSum n x (PresentedGroup.mk _ (FreeGroup.of x)) = .ofAdd 1 :=
    (exponentSum_of x x).trans (if_pos rfl)
  rw [h1, toAdd_ofAdd, nsmul_one, ZMod.natCast_val, ZMod.cast_id, add_sub_cancel]

/-- **A representation that rotates the coordinate lines is irreducible** when the characters of the
lines differ on the kernel of the rotations. -/
theorem isIrreducible_of_rotation {a : Tuple g n} {x : Fin g × Fin 2}
    (ha : ∀ w i j, i ≠ rotationHom n x (PresentedGroup.mk _ w) j → (FreeGroup.lift a w).1 i j = 0)
    (hsep : ∀ i j, i ≠ j → ∃ w, rotationHom n x (PresentedGroup.mk _ w) = 1 ∧
      (FreeGroup.lift a w).1 i i ≠ (FreeGroup.lift a w).1 j j) : IsIrreducible a := by
  rw [isIrreducible_iff (NeZero.pos n)]
  intro X hX
  have hw : ∀ w, (FreeGroup.lift a w).1 * X.1 = X.1 * (FreeGroup.lift a w).1 := fun w => by
    have h1 : suAd n (FreeGroup.lift a w) X = X := by
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of x => simpa using hX x
      | inv_of x h =>
        conv_lhs => rw [← h]
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
          Module.End.one_apply]
      | mul v w hv hw => rw [map_mul, map_mul, Module.End.mul_apply, hw, hv]
    have h2 := congrArg (fun Y : suAlgebra n => Y.1 * (FreeGroup.lift a w).1) h1
    simpa [coe_suAd, mul_assoc, su_star_mul] using h2
  have hoff : ∀ i j, i ≠ j → X.1 i j = 0 := fun i j hij => by
    obtain ⟨w, hσ, hne⟩ := hsep i j hij
    have h1 := congrFun (congrFun (hw w) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i, Finset.sum_eq_single j] at h1
    · exact (mul_eq_zero.1 (show ((FreeGroup.lift a w).1 i i - (FreeGroup.lift a w).1 j j) *
        X.1 i j = 0 by linear_combination h1)).resolve_left (sub_ne_zero.2 hne)
    · exact fun k _ hk => by rw [ha w k j (by rwa [hσ]), mul_zero]
    · simp
    · exact fun k _ hk => by rw [ha w i k (by rw [hσ]; exact hk.symm), zero_mul]
    · simp
  have hdiag : ∀ i j, X.1 i i = X.1 j j := fun i j => by
    obtain ⟨w, rfl⟩ := exists_word_rotation x j i
    set i := rotationHom n x (PresentedGroup.mk _ w) j
    have h1 := congrFun (congrFun (hw w) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single i] at h1
    · have h2 : (FreeGroup.lift a w).1 i j ≠ 0 := fun h0 => by
        have h3 := congrFun (congrFun (su_star_mul (FreeGroup.lift a w)) j) j
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ => ?_, Matrix.one_apply_eq] at h3
        · exact zero_ne_one h3
        · rcases eq_or_ne k i with rfl | hk
          · rw [h0, mul_zero]
          · rw [ha w k j hk, mul_zero]
      exact (mul_left_cancel₀ h2 (by rw [h1, mul_comm])).symm
    · exact fun k _ hk => by rw [hoff i k hk.symm, zero_mul]
    · simp
    · exact fun k _ hk => by rw [hoff k j hk, mul_zero]
    · simp
  have ht := X.2.2
  rw [Matrix.trace] at ht
  simp only [Matrix.diag_apply] at ht
  rw [Finset.sum_congr rfl fun i _ => hdiag i 0, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ht
  have h0 := (mul_eq_zero.1 ht).resolve_left (NeZero.ne _)
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  rcases eq_or_ne i j with rfl | hij
  · rw [hdiag i 0, h0]
    rfl
  · exact hoff i j hij

variable {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)} {x : Fin g × Fin 2}

omit [NeZero n] in
/-- Two lines have the same phases on the kernel of the permutations if they have the same phases
at generators of it. -/
theorem formPhase_sub_eq_zero {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {q : permutedForms ι σ}
    {i j : Fin n} {S : Set σ.ker} (hS : Subgroup.closure S = ⊤)
    (hq : ∀ γ ∈ S, formPhase q γ i = formPhase q γ j) (γ : RelatorGroup g) (hγ : σ γ = 1) :
    formPhase q γ i = formPhase q γ j := by
  let f : Fin n → σ.ker →* Multiplicative ℝ := fun i => MonoidHom.mk'
    (fun γ => .ofAdd (formPhase q γ i)) fun γ δ => by
      have h1 := formPhase_mul q γ δ i
      rw [MonoidHom.mem_ker.1 γ.2, Equiv.Perm.one_apply] at h1
      exact congrArg Multiplicative.ofAdd h1
  exact DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hS (f := f i) (g := f j) fun γ hγ =>
    congrArg Multiplicative.ofAdd (hq γ hγ)) (⟨γ, hγ⟩ : σ.ker)

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x)) {ρ₀ : IrreducibleRep g n d}

/-- **The reducible representations on a torus** lie in affine subspaces of codimension at least
two. -/
theorem isThin_reducible (h : IsProperCocompact ι) (hg : 2 ≤ g) (hgn : ¬(g = 2 ∧ n = 2))
    (hρ : IsMonomial ρ₀ (rotationHom n x)) :
    IsThin {a | ¬IsIrreducible (torusTuple ρ₀ (form a))} := by
  classical
  refine ⟨(isOpen_isIrreducible ρ₀ form).isClosed_compl, fun a₀ _ => ?_⟩
  let W : Fin n × Fin n → Submodule ℂ V := fun p =>
    (equalForms ι (rotationHom n x) p.1 p.2).comap form.toLinearMap
  refine ⟨(Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).image W, fun W' hW' => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hW'
    have h1 := finrank_equalForms h hg hgn x (Finset.mem_filter.1 hp).2
    have h2 : Module.finrank ℂ (W p) = Module.finrank ℂ (equalForms ι (rotationHom n x) p.1 p.2) :=
      (form.ofSubmodule' _).finrank_eq
    rw [form.finrank_eq, h2]
    exact h1
  -- the diagonal entries
  let e : V → FreeGroup (Fin g × Fin 2) → Fin n → ℂ := fun a w i =>
    (FreeGroup.lift (torusTuple ρ₀ (form a)) w).1 i i
  have he : ∀ a w i, e a w i =
      exp (formPhase (form a) (PresentedGroup.mk _ w) i * I) * ρ₀.holonomy w i i := fun a w i => by
    simp only [e, coe_lift_torusTuple hρ]
    exact Matrix.diagonal_mul _ _ _ _
  have hφ : ∀ γ i, Continuous fun a => formPhase (form a) γ i := fun γ i => by
    obtain ⟨L, hL⟩ := exists_potential_eq form
      (moebius_mem (ι γ) (z := I) (by simp [UpperHalfPlane.upperHalfPlaneSet])) i
    simp only [formPhase, hL]
    fun_prop
  have hec : ∀ w i, Continuous fun a => e a w i := fun w i => by
    simp only [he]
    have := hφ (PresentedGroup.mk _ w) i
    fun_prop
  obtain ⟨S, hS⟩ := Group.FG.out (G := (rotationHom n x).ker)
  have h1 : ∀ᶠ a in 𝓝 a₀, ∀ i j, (∀ w, rotationHom n x (PresentedGroup.mk _ w) = 1 →
      e a w i = e a w j) → ∀ w, rotationHom n x (PresentedGroup.mk _ w) = 1 →
        e a₀ w i = e a₀ w j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h0 : ∀ w, rotationHom n x (PresentedGroup.mk _ w) = 1 → e a₀ w i = e a₀ w j
    · exact .of_forall fun _ _ => h0
    · push Not at h0
      obtain ⟨w, hw, hne⟩ := h0
      filter_upwards [(isOpen_ne_fun (hec w i) (hec w j)).mem_nhds hne] with a ha ha'
      exact absurd (ha' w hw) ha
  have h2 : ∀ᶠ a in 𝓝 a₀, ∀ γ ∈ S, ∀ i j,
      |formPhase (form (a - a₀)) γ i - formPhase (form (a - a₀)) γ j| < 2 * Real.pi := by
    refine (Filter.eventually_all_finset S).2 fun γ _ => eventually_all.2 fun i =>
      eventually_all.2 fun j => ?_
    have h3 : Continuous fun a =>
        |formPhase (form (a - a₀)) γ i - formPhase (form (a - a₀)) γ j| :=
      (((hφ γ i).comp (continuous_sub_right a₀)).sub
        ((hφ γ j).comp (continuous_sub_right a₀))).abs
    refine h3.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [sub_self, map_zero, formPhase_zero, abs_zero]
    positivity
  filter_upwards [h1, h2] with a h1 h2 ha
  obtain ⟨i, j, hij, hP⟩ : ∃ i j, i ≠ j ∧ ∀ w, rotationHom n x (PresentedGroup.mk _ w) = 1 →
      e a w i = e a w j := by
    by_contra! h3
    refine ha (isIrreducible_of_rotation (x := x) (fun w i j hij => ?_) h3)
    rw [coe_lift_torusTuple hρ]
    exact (Matrix.diagonal_mul _ _ _ _).trans (by rw [hρ w i j hij, mul_zero])
  refine ⟨W (i, j), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩), ?_⟩
  refine eq_of_formPhase_eq h (formPhase_sub_eq_zero hS fun γ hγ => ?_)
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ γ.1
  have hσ : rotationHom n x (PresentedGroup.mk _ w) = 1 := by
    rw [hw]
    exact γ.2
  have h3 := hP w hσ
  have h4 := h1 i j hP w hσ
  have h5 : ∀ i, formPhase (form a) γ i =
      formPhase (form (a - a₀)) γ i + formPhase (form a₀) γ i := fun i => by
    have h6 := formPhase_add_smul 1 (form (a - a₀)) (form a₀) γ.1 i
    rwa [one_smul, one_mul, ← map_add, sub_add_cancel] at h6
  have hr : ρ₀.holonomy w i i ≠ 0 := by
    have h6 := hρ.apply_ne_zero w i
    rwa [hσ] at h6
  simp only [he, hw, h5] at h3 h4
  push_cast at h3
  simp only [add_mul, exp_add, mul_assoc, ← h4] at h3
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1
    (mul_right_cancel₀ (mul_ne_zero (exp_ne_zero _) hr) h3)
  have h7 : formPhase (form (a - a₀)) γ i - formPhase (form (a - a₀)) γ j = m * (2 * Real.pi) := by
    have h8 := congrArg im hm
    simp [-map_sub] at h8
    linarith
  have h8 := h2 γ hγ i j
  rw [h7, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
    ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h8
  rw [h8, Int.cast_zero, zero_mul] at h7
  exact sub_eq_zero.1 h7

end LaszloRigidity

end
