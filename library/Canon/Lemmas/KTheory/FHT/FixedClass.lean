/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AffineAction

/-!
# A splitting class fixed by a Weyl group

A finite group of reflections, realised by elements that normalise the torus and fix a point,
acts affinely on the classes over the point.  When the element of each simple reflection squares
to the torus point of half the coroot, the translation part of that reflection is a multiple of
the root, so one class is fixed by the simple reflections.  The sum of the translation parts of
all elements is then fixed by the simple reflections, so it is zero, and the class is fixed by
the whole group.

## Main results

* `KTheory.CompactOperatorBundle.SplittingClass.exists_eq_smul_of_mul_self`: the translation
  part of a simple reflection is a multiple of the root.
* `KTheory.CompactOperatorBundle.SplittingClass.exists_forall_map_eq`: the fixed class.
-/

open LieStrata

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}

namespace SplittingClass

/-- The translate depends on the element and the automorphism only. -/
theorem map_congr {g' : G} {A' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg' : ∀ y, a (A' y) = g' * a y * g'⁻¹}
    {hA' : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A'.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
    (h : g = g') (h' : A = A') (C : τ.SplittingClass a) :
    C.map g A hg hA = C.map g' A' hg' hA' := by
  subst h h'
  rfl

/-- An element that differs by the torus translates alike. -/
theorem map_mul_torus (v : ι → ℝ)
    {hg' : ∀ y, a (A y) = g * a v * a y * (g * a v)⁻¹}
    (ha_add : ∀ y y', a (y + y') = a y * a y') (C : τ.SplittingClass a) :
    C.map (g * a v) A hg' hA = C.map g A hg hA := by
  have hg₁ : ∀ y, a (LinearEquiv.refl ℝ (ι → ℝ) y) = a v * a y * (a v)⁻¹ := fun y => by
    rw [LinearEquiv.refl_apply, ← ha_add, add_comm, ha_add, mul_inv_cancel_right]
  have hA₁ : ∀ m : ι → ℤ, ∃ m' : ι → ℤ,
      (LinearEquiv.refl ℝ (ι → ℝ)).symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ) :=
    fun m => ⟨m, rfl⟩
  conv_rhs => rw [← map_torus v (hg := hg₁) (hA := hA₁) C]
  rw [map_map (hgg := fun y => by simpa using hg' y) (hAA := by simpa using hA)]
  exact map_congr rfl (by simp) C

/-- An element whose square is in the torus, with an automorphism of square one, translates as an
involution. -/
theorem map_map_of_mul_self (ha_add : ∀ y y', a (y + y') = a y * a y') {v : ι → ℝ}
    (hsq : g * g = a v) (hAA : ∀ y, A (A y) = y) (C : τ.SplittingClass a) :
    (C.map g A hg hA).map g A hg hA = C := by
  have hA' : A.trans A = LinearEquiv.refl ℝ (ι → ℝ) := LinearEquiv.ext hAA
  have hg₁ : ∀ y, a (LinearEquiv.refl ℝ (ι → ℝ) y) = a v * a y * (a v)⁻¹ := fun y => by
    rw [LinearEquiv.refl_apply, ← ha_add, add_comm, ha_add, mul_inv_cancel_right]
  rw [map_map (hgg := fun y => by rw [hA', hsq]; exact hg₁ y)
    (hAA := fun m => ⟨m, by rw [hA']; rfl⟩)]
  exact (map_congr hsq hA' C).trans
    (map_torus v (hg := hg₁) (hA := fun m => ⟨m, rfl⟩) C)

/-- **A translation part has trivial character at the square of its element**, when that lies
in the torus and is moved by the automorphism to its inverse modulo the lattice. -/
theorem weightExp_eq_one_of_mul_self {f : ι → ℤ} {C : τ.SplittingClass a}
    (hC : C.map g A hg hA = C.shift f) {v : ι → ℝ} (hsq : g * g = a v) {m : ι → ℤ}
    (hv : A.symm v = v + fun i => (m i : ℝ)) : weightExp f v = 1 := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  rw [map_toClass, shift_toClass] at hC
  obtain ⟨w, hw⟩ := TorusSplitting.toClass_eq_iff.1 hC.symm
  have hframe : g • S.frame = τ.act S.frame w := congrArg TorusSplitting.frame hw
  obtain ⟨z, hz⟩ := (τ.act_eq_act_iff S.frame (w * w) (S.rep v)).1 (by
    rw [← S.smul_frame, ← hsq, mul_smul, hframe, τ.smul_act, hframe, τ.act_mul])
  have hcomm : S.rep v * w = w * S.rep v := by
    refine Subtype.ext ?_
    have hz0 : z ≠ 0 := fun h => by
      rw [h, zero_smul] at hz
      obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
      have h2 := Unitary.norm_map (w * w) e
      rw [hz, he] at h2
      simp at h2
    refine smul_right_injective _ hz0 ?_
    show z • ((S.rep v : H →L[ℂ] H) * (w : H →L[ℂ] H)) =
      z • ((w : H →L[ℂ] H) * (S.rep v : H →L[ℂ] H))
    rw [← smul_mul_assoc, ← mul_smul_comm, ← hz, Submonoid.coe_mul, mul_assoc]
  have hrep : S.rep v = w⁻¹ * (weightUnitary f v * S.rep v) * w := by
    conv_lhs => rw [← mul_one (S.rep v), ← S.rep_int m, ← S.rep_add, ← hv]
    exact congrFun (congrArg TorusSplitting.rep hw) v
  rw [mul_assoc, mul_assoc, hcomm, ← mul_assoc _ w, weightUnitary_mul_comm, mul_assoc,
    inv_mul_cancel_left] at hrep
  have h1 : weightUnitary (H := H) f v = 1 := by
    conv at hrep => lhs; rw [← one_mul (S.rep v)]
    exact (mul_right_cancel hrep).symm
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have h2 := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) e) h1
  simp only [coe_weightUnitary, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
    OneMemClass.coe_one] at h2
  have h3 : weightExp (-f) v = 1 := Circle.ext (smul_left_injective ℂ
    (fun h0 => by simp [h0] at he) (h2.trans (one_smul ℂ e).symm))
  calc weightExp f v = weightExp f v * weightExp (-f) v := by rw [h3, mul_one]
    _ = 1 := by rw [← weightExp_add_weight, add_neg_cancel, weightExp_zero]

/-- The weights transform under a simple reflection by that reflection. -/
theorem weightForm_reflection [DecidableEq ι] {i : ι} {α μ : ι → ℤ} (hα : α i = 2)
    (hAr : ∀ y, A y = y - weightForm α y • Pi.single i 1) (y : ι → ℝ) :
    weightForm (μ - μ i • α) (A y) = weightForm μ y := by
  rw [hAr, map_sub, map_smul]
  simp only [weightForm_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, hα]
  rw [show ∑ j, y j * ((μ i : ℝ) * α j) = (μ i : ℝ) * ∑ j, y j * α j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
  push_cast
  ring

/-- **The translation part of a simple reflection is a multiple of the root.** -/
theorem exists_eq_smul_of_mul_self [DecidableEq ι] (ha_add : ∀ y y', a (y + y') = a y * a y')
    {i : ι} {α f : ι → ℤ} (hα : α i = 2) (hAr : ∀ y, A y = y - weightForm α y • Pi.single i 1)
    (hsq : g * g = a (Pi.single i (1 / 2))) {C : τ.SplittingClass a}
    (hC : C.map g A hg hA = C.shift f) : ∃ m : ℤ, f = m • α := by
  have hw : ∀ r : ℝ, weightForm α (Pi.single i r) = r * 2 := fun r => by
    simp [weightForm_apply, Pi.single_apply, hα]
  have hAA : ∀ y, A (A y) = y := fun y => by
    rw [hAr (A y), hAr y, map_sub, map_smul, hw, smul_eq_mul]
    module
  have hsymm : ∀ y, A.symm y = A y := fun y => A.injective (by rw [A.apply_symm_apply, hAA])
  have h0 : f - f i • α + f = 0 := by
    have h := map_map_of_mul_self (hg := hg) (hA := hA) ha_add hsq hAA C
    rw [hC, map_shift _ (weightForm_reflection hα hAr), hC, shift_shift] at h
    exact C.shift_injective (h.trans (shift_zero C).symm)
  have heven : ∃ m : ℤ, f i = 2 * m := by
    have h1 := weightExp_eq_one_of_mul_self hC hsq (m := -Pi.single i 1) (by
      rw [hsymm, hAr, hw, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      refine funext fun j => ?_
      rcases eq_or_ne j i with rfl | hj <;> simp [*, sub_eq_add_neg]
      )
    rw [weightExp, Circle.exp_eq_one] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    have hv : weightForm f (Pi.single i (1 / 2)) = (1 / 2 : ℝ) * f i := by
      simp [weightForm_apply, Pi.single_apply]
    rw [hv] at hk
    have hpi := Real.pi_ne_zero
    have : (f i : ℝ) = 2 * k := by field_simp at hk; linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ := heven
  refine ⟨m, funext fun j => ?_⟩
  have hj := congrFun h0 j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hm] at hj ⊢
  linarith

/-- **A class fixed by all elements of a finite Weyl group.** -/
theorem exists_forall_map_eq [DecidableEq ι] (ha_add : ∀ y y', a (y + y') = a y * a y')
    {Ω : Type*} [Group Ω] [Fintype Ω] (T : Ω →* ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))) {γ : Ω → G}
    (hγ : ∀ ω y, a (T ω y) = γ ω * a y * (γ ω)⁻¹)
    (hT : ∀ ω, ∀ m : ι → ℤ, ∃ m' : ι → ℤ, (T ω).symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ))
    (hmul : ∀ ω ω', ∃ v, γ (ω * ω') = γ ω * γ ω' * a v) {r : ι → Ω} {α : ι → ι → ℤ}
    (hα : ∀ i, α i i = 2) (hr : ∀ i y, T (r i) y = y - weightForm (α i) y • Pi.single i 1)
    (hsq : ∀ i, γ (r i) * γ (r i) = a (Pi.single i (1 / 2))) {x : X} (hx : ∀ ω, γ ω • x = x)
    {C : τ.SplittingClass a} (hC : C.point = x) :
    ∃ C' : τ.SplittingClass a, C'.point = x ∧
      ∀ ω, C'.map (γ ω) (T ω) (hγ ω) (hT ω) = C' := by
  have hex : ∀ ω (D : τ.SplittingClass a), D.point = x →
      ∃ f, D.map (γ ω) (T ω) (hγ ω) (hT ω) = D.shift f := fun ω D hD => by
    obtain ⟨f, hf, -⟩ := existsUnique_shift_eq (C := D) (D := D.map (γ ω) (T ω) (hγ ω) (hT ω))
      (by rw [point_map, hD, hx])
    exact ⟨f, hf.symm⟩
  -- fix the simple reflections
  choose f hf using fun i => hex (r i) C hC
  choose m hm using fun i => exists_eq_smul_of_mul_self ha_add (hα i) (hr i) (hsq i) (hf i)
  refine ⟨C.shift m, by rw [point_shift, hC], ?_⟩
  have hsimple : ∀ i, (C.shift m).map (γ (r i)) (T (r i)) (hγ _) (hT _) = C.shift m := fun i => by
    rw [map_shift _ (weightForm_reflection (hα i) (hr i)), hf i, shift_shift, hm i,
      sub_add_cancel]
  set D := C.shift m with hD
  have hDx : D.point = x := by rw [hD, point_shift, hC]
  choose c hc using fun ω => hex ω D hDx
  choose W hW using fun ω => fun μ : ι → ℤ => exists_weightForm_eq (hT ω) μ
  have hmap : ∀ ω μ, (D.shift μ).map (γ ω) (T ω) (hγ ω) (hT ω) = D.shift (W ω μ + c ω) :=
    fun ω μ => by rw [map_shift _ (hW ω μ), hc, shift_shift]
  have hcocycle : ∀ ω ω', c (ω * ω') = W ω (c ω') + c ω := fun ω ω' => by
    refine D.shift_injective ?_
    show D.shift (c (ω * ω')) = D.shift (W ω (c ω') + c ω)
    rw [← hc, ← hmap, ← hc]
    obtain ⟨v, hv⟩ := hmul ω ω'
    have hgg : ∀ y, a (((T ω').trans (T ω)) y) = γ ω * γ ω' * a y * (γ ω * γ ω')⁻¹ := fun y => by
      show a (T ω (T ω' y)) = _
      rw [hγ, hγ]
      group
    have hTT : T (ω * ω') = (T ω').trans (T ω) := by rw [map_mul]; rfl
    rw [map_map (hgg := hgg) (hAA := fun n => by rw [← hTT]; exact hT _ n)]
    have hgv : ∀ y, a (((T ω').trans (T ω)) y) =
        γ ω * γ ω' * a v * a y * (γ ω * γ ω' * a v)⁻¹ := fun y => by
      rw [← hTT, ← hv]
      exact hγ _ y
    exact (map_congr (hg' := hgv) hv hTT D).trans (map_mul_torus v ha_add D)
  -- the sum of the translation parts is zero
  have hsum : ∀ ω, weightForm (∑ ω', c ω') = weightForm (∑ ω', c (ω * ω')) := fun ω => by
    rw [Fintype.sum_equiv (Equiv.mulLeft ω) (fun ω' => c (ω * ω')) c fun _ => rfl]
  have hlin : ∀ μ ν : ι → ℤ, weightForm (μ + ν) = weightForm μ + weightForm ν := fun μ ν =>
    LinearMap.ext fun y => by simp [weightForm_apply, mul_add, Finset.sum_add_distrib]
  have hzero : ∀ ω y, weightForm (∑ ω', c ω') (T ω y) =
      weightForm (∑ ω', c ω') y + (Fintype.card Ω : ℝ) * weightForm (c ω) (T ω y) := fun ω y => by
    conv_lhs => rw [hsum ω]
    simp only [hcocycle, Finset.sum_add_distrib, Finset.sum_const, hlin, LinearMap.add_apply]
    congr 1
    · simp only [weightForm_apply, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (γ := ι)]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      simpa only [weightForm_apply] using hW ω (c ω') y
    · simp [weightForm_apply, Finset.mul_sum, Finset.card_univ, mul_left_comm]
  set p := ∑ ω', c ω'
  have hcr : ∀ i, c (r i) = 0 := fun i => D.shift_injective <| by
    show D.shift (c (r i)) = D.shift 0
    rw [← hc, hsimple, shift_zero]
  have hp : p = 0 := funext fun i => by
    have h := hzero (r i) (Pi.single i 1)
    rw [hcr, hr, map_sub, map_smul] at h
    simpa [weightForm_apply, Pi.single_apply, hα] using h
  intro ω
  have h0 : c ω = 0 := funext fun i => by
    have h := hzero ω ((T ω).symm (Pi.single i 1))
    rw [hp, LinearEquiv.apply_symm_apply] at h
    simp [weightForm_apply, Pi.single_apply] at h
    have h' : (c ω i : ℝ) = 0 := by simpa [Fintype.card_ne_zero] using h
    exact_mod_cast h'
  rw [hc, h0, shift_zero]

end SplittingClass

end KTheory.CompactOperatorBundle
