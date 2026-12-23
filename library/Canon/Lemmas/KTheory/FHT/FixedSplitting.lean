/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.FHT.Splitting
import Canon.Lemmas.KTheory.Sections.ChangeGroup
import Canon.Lemmas.KTheory.Sections.FixedFrame
import Canon.Lemmas.KTheory.Sections.InvariantLine
import Canon.Lemmas.Lie.CompactStrata.TorusRepresentation

/-!
# Splittings over every fixed point of a torus

The unitary operators that move a frame over a fixed point as the elements of a torus do commute:
their commutators are scalars, roots of unity by the determinant on an invariant subspace of
finite dimension, and a torus is divisible.  So they have a common eigenvector, and those that
fix it form a splitting.

## Main results

* `KTheory.CompactOperatorBundle.exists_splittingClass`: a class over every fixed point.
-/

open InnerProductSpace LieStrata Set

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) {a : (ι → ℝ) → G}

omit [Fintype ι] in
/-- **Over every point fixed by the torus there is a splitting class.** -/
theorem exists_splittingClass (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    {x : X} (hx : ∀ y, a y • x = x) : ∃ C : τ.SplittingClass a, C.point = x := by
  have ha0 : a 0 = 1 := by simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using ha_int 0
  let aHom : Multiplicative (ι → ℝ) →* G :=
    { toFun := fun y => a y.toAdd, map_one' := ha0, map_mul' := fun y y' => ha_add _ _ }
  let K : Subgroup G := aHom.range
  have hKc : IsCompact (K : Set G) := by
    have hK : (K : Set G) = a '' Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
      refine Subset.antisymm ?_ fun g hg => ?_
      · rintro _ ⟨y, rfl⟩
        refine ⟨fun i => Int.fract (y.toAdd i),
          fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        have h : a y.toAdd = a (fun i => Int.fract (y.toAdd i)) * a fun i => (⌊y.toAdd i⌋ : ℝ) := by
          rw [← ha_add]
          exact congrArg a (funext fun i => (Int.fract_add_floor _).symm)
        exact (h.trans (by rw [ha_int, mul_one])).symm
      · obtain ⟨y, -, rfl⟩ := hg
        exact ⟨Multiplicative.ofAdd y, rfl⟩
    rw [hK]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image ha
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : ContinuousSMul K X :=
    ⟨(ContinuousSMul.continuous_smul (M := G) (X := X)).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  let τK := τ.comapGroup K.subtype continuous_subtype_val (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨p, hp⟩ := τ.surjective_proj x
  have hfix : ∀ k : K, k • τK.proj p = τK.proj p := fun k => by
    obtain ⟨y, hy⟩ := k.2
    show (k : G) • τ.proj p = τ.proj p
    rw [← hy, hp]
    exact hx _
  have := τK.compactSpace_frameExtension p hfix
  let E := τK.FrameExtension p
  let W : E →* (H →L[ℂ] H) := τK.frameRep p
  -- an invariant subspace of finite dimension
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  obtain ⟨V, hV⟩ : ∃ V : FiniteInvariant W, V.1 ≠ ⊥ := by
    by_contra hno
    push Not at hno
    have h := topologicalClosure_iSup_finiteInvariant (W := W) (τK.continuous_frameRep_apply p)
      (τK.norm_frameRep_apply p)
    simp only [hno, iSup_bot] at h
    have hz : f ∈ ((⊥ : Submodule ℂ H).topologicalClosure : Submodule ℂ H) := by rw [h]; trivial
    rw [(Submodule.closed_of_finiteDimensional
      (⊥ : Submodule ℂ H)).submodule_topologicalClosure_eq, Submodule.mem_bot] at hz
    simp [hz] at hf
  have : Nontrivial V.1 := Submodule.nontrivial_iff_ne_bot.2 hV
  let res : E → Module.End ℂ V.1 := fun e =>
    (W e : H →ₗ[ℂ] H).restrict fun v hv => V.2.2 e v hv
  have hres : ∀ e e', res (e * e') = res e * res e' := fun e e' =>
    LinearMap.ext fun v => Subtype.ext (by
      show W (e * e') (v : H) = W e (W e' (v : H))
      rw [map_mul]; rfl)
  -- commutators are roots of unity
  have hz : ∀ e e', ∃ z : ℂ, W (e * e') = z • W (e' * e) ∧
      z ^ Module.finrank ℂ V.1 = 1 := fun e e' => by
    have hK : τK.frameHom p (e * e' * (e' * e)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
      obtain ⟨y, hy⟩ := (τK.frameHom p e).2
      obtain ⟨y', hy'⟩ := (τK.frameHom p e').2
      refine Subtype.ext ?_
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hy, ← hy', ← map_mul, ← map_mul, mul_comm]
    obtain ⟨z, hz⟩ := τK.exists_frameRep_eq_smul_one p hK
    have hmul : W (e * e') = z • W (e' * e) := by
      conv_lhs => rw [← inv_mul_cancel_right (e * e') (e' * e), map_mul]
      rw [show W (e * e' * (e' * e)⁻¹) = z • 1 from hz, smul_mul_assoc, one_mul]
    refine ⟨z, hmul, ?_⟩
    have hd : res (e * e') = z • res (e' * e) := LinearMap.ext fun v => Subtype.ext (by
      show W (e * e') (v : H) = z • W (e' * e) (v : H)
      rw [hmul]; rfl)
    have h := congrArg LinearMap.det hd
    rw [LinearMap.det_smul, hres, hres, map_mul, map_mul, mul_comm (LinearMap.det (res e'))] at h
    refine (mul_eq_right₀ ?_).1 h.symm
    rw [← map_mul, ← hres]
    refine IsUnit.ne_zero (IsUnit.map LinearMap.det ⟨⟨res (e * e'), res (e * e')⁻¹, ?_, ?_⟩, rfl⟩)
    all_goals
      rw [← hres]
      simp only [mul_inv_cancel, inv_mul_cancel]
      exact LinearMap.ext fun v => Subtype.ext (by
        show W 1 (v : H) = v
        rw [map_one]; rfl)
  -- so the operators commute
  have hlift : ∀ y, ∃ e : E, (τK.frameHom p e : G) = a y := fun y => by
    obtain ⟨e, he⟩ := τK.exists_frameHom_eq p (g := ⟨a y, Multiplicative.ofAdd y, rfl⟩) (hfix _)
    exact ⟨e, congrArg Subtype.val he⟩
  have hcomm : ∀ e e' : E, Commute (W e) (W e') := fun e e' => by
    set d := Module.finrank ℂ V.1
    have hd : 0 < d := Module.finrank_pos
    obtain ⟨y, hy⟩ := (τK.frameHom p e).2
    obtain ⟨e₀, he₀⟩ := hlift ((d : ℝ)⁻¹ • y.toAdd)
    have hpow : ∀ n : ℕ, (τK.frameHom p (e₀ ^ n) : G) =
        a ((n : ℝ) • ((d : ℝ)⁻¹ • y.toAdd)) := fun n => by
      induction n with
      | zero => simp [ha0]
      | succ n ih =>
        rw [pow_succ, map_mul, Subgroup.coe_mul, ih, he₀, ← ha_add, Nat.cast_succ, add_smul,
          one_smul]
    have hker : τK.frameHom p (e * (e₀ ^ d)⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]
      refine Subtype.ext ?_
      rw [hpow, smul_inv_smul₀ (Nat.cast_ne_zero.2 hd.ne')]
      exact hy.symm
    obtain ⟨s, hs⟩ := τK.exists_frameRep_eq_smul_one p hker
    have he : W e = s • W (e₀ ^ d) := by
      conv_lhs => rw [← inv_mul_cancel_right e (e₀ ^ d), map_mul]
      rw [show W (e * (e₀ ^ d)⁻¹) = s • 1 from hs, smul_mul_assoc, one_mul]
    obtain ⟨z, hz₁, hz₂⟩ := hz e₀ e'
    rw [map_mul, map_mul] at hz₁
    have hn : ∀ n : ℕ, W e₀ ^ n * W e' = z ^ n • (W e' * W e₀ ^ n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hz₁, smul_mul_assoc, smul_smul,
          pow_succ, mul_assoc]
    have hcd : Commute (W (e₀ ^ d)) (W e') := by
      show W (e₀ ^ d) * W e' = W e' * W (e₀ ^ d)
      rw [map_pow, hn, hz₂, one_smul]
    rw [he]
    exact hcd.smul_left s
  -- a common eigenvector
  let bV := Module.finBasis ℂ V.1
  let η : E → Matrix _ _ ℂ := fun e => LinearMap.toMatrix bV bV (res e)
  obtain ⟨v, hv0, hv⟩ := exists_common_eigenvector Module.finrank_pos η fun e e' => by
    show η e * η e' = η e' * η e
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    exact congrArg _ (LinearMap.ext fun v => Subtype.ext
      (congrArg (fun T : H →L[ℂ] H => T (v : H)) (hcomm e e')))
  set w : V.1 := bV.equivFun.symm v
  have hw0 : (w : H) ≠ 0 := fun h =>
    hv0 (bV.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h))
  have hev : ∀ e, ∃ c : ℂ, W e (w : H) = c • (w : H) := fun e => by
    obtain ⟨c, hc⟩ := hv e
    refine ⟨c, ?_⟩
    have hr : bV.repr w = v := bV.equivFun.apply_symm_apply v
    have h := LinearMap.toMatrix_mulVec_repr bV bV (res e) w
    rw [hr, show LinearMap.toMatrix bV bV (res e) = η e from rfl, hc, ← hr, ← Finsupp.coe_smul,
      ← map_smul] at h
    exact (congrArg Subtype.val (bV.repr.injective (DFunLike.coe_injective h))).symm
  obtain ⟨e₁, he₁, hev'⟩ : ∃ v : H, ‖v‖ = 1 ∧ ∀ e, ∃ c : ℂ, W e v = c • v := by
    refine ⟨((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H), ?_, fun e => ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · obtain ⟨c, hc⟩ := hev e
      exact ⟨c, by rw [map_smul, hc, smul_comm]⟩
  have he₁0 : e₁ ≠ 0 := fun h => by simp [h] at he₁
  -- the operators that fix it
  obtain ⟨φ, hφ⟩ := τ.exists_homeomorph_fibre (τ.proj p)
  set ψ₀ : Frame H := φ ⟨p, rfl⟩
  have hm : ∀ y, a y • p ∈ τ.proj ⁻¹' {τ.proj p} := fun y => by
    rw [mem_preimage, mem_singleton_iff, τ.proj_smul, hp, hx]
  have hψ : ∀ y (u : unitary (H →L[ℂ] H)), a y • p = τ.act p u →
      φ ⟨a y • p, hm y⟩ = ψ₀.act u := fun y u h => by
    rw [← hφ ⟨p, rfl⟩ u]
    exact congrArg φ (Subtype.ext h)
  have hex : ∀ y, ∃ u : unitary (H →L[ℂ] H),
      a y • p = τ.act p u ∧ (u : H →L[ℂ] H) e₁ = e₁ := fun y => by
    obtain ⟨e, he⟩ := hlift y
    obtain ⟨c, hc⟩ := hev' e
    have hcn : ‖c‖ = 1 := by
      have h := congrArg norm hc
      rw [τK.norm_frameRep_apply, norm_smul, he₁, mul_one] at h
      exact h.symm
    have hcc : starRingEnd ℂ c * c = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hcn]
      simp
    let s : unitary (H →L[ℂ] H) := ⟨starRingEnd ℂ c • 1, Unitary.mem_iff.2
      ⟨by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
        Complex.conj_conj, mul_comm, hcc, one_smul],
      by rw [star_smul, star_one, smul_mul_smul_comm, one_mul, Complex.star_def,
        Complex.conj_conj, hcc, one_smul]⟩⟩
    refine ⟨s * τK.frameUnitary p e, ?_, ?_⟩
    · rw [← τ.act_mul, τ.act_eq_self_of_eq_smul_one p s (starRingEnd ℂ c) rfl, ← he]
      exact τK.frameHom_smul p e
    · rw [Submonoid.coe_mul, mul_apply_eq_comp, ← frameRep_apply, hc, map_smul]
      simp [s, smul_smul, mul_comm c, hcc]
  choose u hu hue using hex
  have huniq : ∀ (v v' : unitary (H →L[ℂ] H)), τ.act p v = τ.act p v' →
      (v : H →L[ℂ] H) e₁ = e₁ → (v' : H →L[ℂ] H) e₁ = e₁ → v = v' := fun v v' h hv hv' => by
    refine Frame.eq_of_act_eq_of_fix ψ₀ ?_ he₁0 hv hv'
    rw [← hφ ⟨p, rfl⟩, ← hφ ⟨p, rfl⟩]
    exact congrArg φ (Subtype.ext h)
  have hadd : ∀ y y', u (y + y') = u y * u y' := fun y y' => huniq _ _
    (by rw [← hu, ha_add, mul_smul, hu, τ.smul_act, hu, τ.act_mul])
    (hue _) (by rw [Submonoid.coe_mul, mul_apply_eq_comp, hue, hue])
  have hint : ∀ m : ι → ℤ, u (fun i => (m i : ℝ)) = 1 := fun m => huniq _ _
    (by rw [← hu, ha_int, one_smul, τ.act_one]) (hue _) rfl
  have hcont : ∀ z : H, Continuous fun y => (u y : H →L[ℂ] H) z := fun z => by
    have hu0 : u 0 = 1 := by
      simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using hint 0
    have hK' : IsCompactOperator (rankOne ℂ z e₁ : H →L[ℂ] H) :=
      isCompactOperator_rankOne_apply z e₁
    have hval : ∀ y, (u y : H →L[ℂ] H) z =
        (φ ⟨a (-y) • p, hm (-y)⟩).1 (ψ₀.inverse (rankOne ℂ z e₁)) e₁ := fun y => by
      have hinv : u (-y) = (u y)⁻¹ := eq_inv_of_mul_eq_one_left (by
        rw [← hadd, neg_add_cancel, hu0])
      rw [hψ _ _ (hu (-y)), Frame.act_apply, Frame.apply_inverse, star_mul_rankOne_mul_apply,
        hue, inner_self_eq_one_of_norm_eq_one he₁, one_smul, hinv, ← Unitary.star_eq_inv,
        Unitary.coe_star, star_star]
    simp only [hval]
    exact (ContinuousLinearMap.apply ℂ H e₁).continuous.comp
      ((Frame.continuous_apply (ψ₀.isCompactOperator_inverse hK')).comp
        (φ.continuous.comp ((τ.continuous_smul.comp
          ((ha.comp continuous_neg).prodMk continuous_const)).subtype_mk _)))
  exact ⟨TorusSplitting.toClass ⟨p, u, hcont, hadd, hint, hu⟩, hp⟩

end KTheory.CompactOperatorBundle
