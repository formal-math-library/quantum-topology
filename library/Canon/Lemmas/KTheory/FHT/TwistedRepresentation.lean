/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.FHT.Trivialisation.Cocycle

/-!
# Twisted representations and splittings

For a frame of a twisting of a point, a unitary representation of the group that moves the frame as
the group does makes each representation of the group a twisted one, with the same classes.  In the
other direction a twisted representation of dimension one gives such a unitary representation, and
becomes the trivial representation.

## Main results

* `KTheory.CompactOperatorBundle.IsRepresentationClass.isSplitRepresentationClass`,
  `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.exists_isRepresentationClass`: the
  classes of a representation for a splitting.
* `KTheory.CompactOperatorBundle.IsRepresentationClass.isSplitRepresentationClass_one`: the class
  of a twisted representation of dimension one.
-/

noncomputable section

open Filter
open scoped Topology

namespace KTheory.CompactOperatorBundle

section extension

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- A representation `V` of the group gives one of the extension of a frame that `π` moves as the
group does: the scalar by which an operator differs from `π` acts as a scalar. -/
theorem exists_frameExtension_rep {p : P} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = τ.act p (π g)) {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) :
    ∃ W : τ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ, ∀ z, ∃ a : ℂ,
      τ.frameRep p z = a • (π (τ.frameHom p z) : H →L[ℂ] H) ∧ W z = a • V (τ.frameHom p z) := by
  have hex : ∀ z, ∃ a : ℂ, τ.frameRep p z = a • (π (τ.frameHom p z) : H →L[ℂ] H) := fun z =>
    (τ.act_eq_act_iff p _ _).1 ((τ.frameHom_smul p z).symm.trans (hπ _))
  choose a ha using hex
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv0 : ∀ g, (π g : H →L[ℂ] H) v ≠ 0 := fun g h => hv (by
    rw [← norm_eq_zero, ← Unitary.norm_map (π g), h, norm_zero])
  have hone : a 1 = 1 := smul_left_injective ℂ (hv0 1) (by
    have h := congrArg (fun A : H →L[ℂ] H => A v) (ha 1)
    simpa using h.symm)
  have hmul : ∀ z z', a (z * z') = a z * a z' := fun z z' =>
    smul_left_injective ℂ (hv0 (τ.frameHom p (z * z'))) (by
      have h := congrArg (fun A : H →L[ℂ] H => A v) (ha (z * z'))
      simp only [map_mul, ha z, ha z', smul_apply, Submonoid.coe_mul, mul_apply_eq_comp,
        map_smul] at h
      simpa [smul_smul, mul_comm] using h.symm)
  exact ⟨{ toFun := fun z => a z • V (τ.frameHom p z)
           map_one' := by rw [hone, map_one, map_one, one_smul]
           map_mul' := fun z z' => by
            rw [hmul, map_mul, map_mul, smul_mul_smul_comm] }, fun z => ⟨a z, ha z, rfl⟩⟩

end extension

variable {G Y H Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G Y H Q} {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} {p : Q}
  {c : σ.twistedK}

/-- The class of a twisted representation that a splitting makes a representation `V` is a class
of `V`. -/
theorem IsRepresentationClass.isSplitRepresentationClass
    {W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ} (h : σ.IsRepresentationClass p W c)
    {π : G →* unitary (H →L[ℂ] H)} (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hπ : ∀ g, g • p = σ.act p (π g))
    (hW : ∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z)) :
    σ.IsSplitRepresentationClass V c.1 := by
  obtain ⟨e, T, he, hc, hT, hr, hV⟩ := h
  refine ⟨p, π, e, T, hπc, hπ, he, hc, hT, hr, fun g v i => ?_⟩
  let z : σ.FrameExtension p := (⟨(g, π g), hπ g⟩ : σ.frameSubgroup p)
  have h := hV z v i
  rw [show W z = V g from hW z rfl] at h
  exact h

/-- A class of a representation `V` for a splitting is the class of the twisted representation
that the splitting makes of `V`. -/
theorem IsSplitRepresentationClass.exists_isRepresentationClass
    (h : σ.IsSplitRepresentationClass V c.1) :
    ∃ (p : Q) (π : G →* unitary (H →L[ℂ] H))
      (W : σ.FrameExtension p →* Matrix (Fin k) (Fin k) ℂ),
      (∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) ∧ (∀ g, g • p = σ.act p (π g)) ∧
      (∀ z, σ.frameUnitary p z = π (σ.frameHom p z) → W z = V (σ.frameHom p z)) ∧
      σ.IsRepresentationClass p W c := by
  obtain ⟨p, π, e, T, hπc, hπ, he, hc, hT, hr, hV⟩ := h
  obtain ⟨W, hW⟩ := exists_frameExtension_rep hπ V
  refine ⟨p, π, W, hπc, hπ, fun z hz => ?_, e, T, he, hc, hT, hr, fun z v i => ?_⟩
  · obtain ⟨a, ha, hWz⟩ := hW z
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv0 : (π (σ.frameHom p z) : H →L[ℂ] H) v ≠ 0 := fun h => hv (by
      rw [← norm_eq_zero, ← Unitary.norm_map (π (σ.frameHom p z)), h, norm_zero])
    have ha1 : a = 1 := smul_left_injective ℂ hv0 (by
      have h := congrArg (fun A : H →L[ℂ] H => A v) ha
      rw [frameRep_apply, hz] at h
      simpa using h.symm)
    rw [hWz, ha1, one_smul]
  · obtain ⟨a, ha, hWz⟩ := hW z
    rw [hWz, Matrix.smul_mulVec, map_smul, Pi.smul_apply, hV, Finset.smul_sum, ha]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The conjugates of a compact operator by unitary operators that move a frame as the group does
depend continuously on the group element. -/
theorem continuous_star_mul_mul {π : G → unitary (H →L[ℂ] H)} (hπ : ∀ g, g • p = σ.act p (π g))
    {S : H →L[ℂ] H} (hS : IsCompactOperator S) :
    Continuous fun g => star (π g : H →L[ℂ] H) * S * (π g : H →L[ℂ] H) := by
  obtain ⟨f, hf⟩ := σ.exists_frameEval_eq p hS
  refine (f.isSection.1.comp (σ.continuous_smul.comp
    (continuous_id.prodMk (continuous_const (y := p))))).congr fun g => ?_
  show f (g • p) = _
  rw [hπ, ← hf]
  exact f.isSection.2.2.1 p (π g)

/-- **The class of a twisted representation of dimension one** is a class of the trivial
representation, for the splitting that it gives. -/
theorem IsRepresentationClass.isSplitRepresentationClass_one
    {χ : σ.FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ} (h : σ.IsRepresentationClass p χ c) :
    σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c.1 := by
  obtain ⟨e, T, he, hc, hT, hr, hV⟩ := h
  have hs : Function.Surjective (σ.frameHom p) :=
    σ.surjective_frameHom p fun _ => Subsingleton.elim _ _
  -- the line is spanned by `w`, on which the extension acts by the character `a`
  let a : σ.FrameExtension p →* ℂ := Matrix.detMonoidHom.comp χ
  have hχ : ∀ z (v : Fin 1 → ℂ), (χ z).mulVec v = a z • v := fun z v => funext fun i => by
    rw [Subsingleton.elim i 0]
    simp [a, Matrix.mulVec, dotProduct]
  let w : Fin e.rank → H := T 1
  have hw : w ≠ 0 := fun h => one_ne_zero (hT (h.trans (map_zero T).symm))
  have hTv : ∀ v i, T v i = v 0 • w i := fun v i => by
    rw [← Pi.smul_apply, ← map_smul]
    exact congrArg (fun v => T v i) (funext fun j => by rw [Subsingleton.elim j 0]; simp)
  have haw : ∀ z i, a z • w i = ∑ j, e.rep (σ.frameHom p z) i j • σ.frameRep p z (w j) :=
    fun z i => by
      rw [← hV, hχ, map_smul, Pi.smul_apply]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw
  have hi₀' : w i₀ ≠ 0 := hi₀
  -- it is bounded, so of absolute value one
  have hB : ∃ B, ∀ z, ‖a z‖ ≤ B := by
    choose C hC using fun j =>
      (isCompact_range (e.continuous_rep.matrix_elem i₀ j)).isBounded.exists_norm_le
    refine ⟨(∑ j, C j * ‖w j‖) / ‖w i₀‖, fun z => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hi₀), ← norm_smul, haw]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_frameRep_apply]
    exact mul_le_mul_of_nonneg_right (hC j _ ⟨_, rfl⟩) (norm_nonneg _)
  have hle : ∀ z, ‖a z‖ ≤ 1 := fun z => le_of_not_gt fun h => by
    obtain ⟨B, hB⟩ := hB
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B h
    have := hB (z ^ k)
    rw [map_pow, norm_pow] at this
    linarith
  have ha1 : ∀ z, ‖a z‖ = 1 := fun z => by
    refine le_antisymm (hle z) ?_
    have h : ‖a z‖ * ‖a z⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    nlinarith [hle z⁻¹, norm_nonneg (a z)]
  -- the operators divided by it depend on the group element only
  let b : σ.FrameExtension p →* Circle :=
    { toFun := fun z => ⟨a z, mem_sphere_zero_iff_norm.2 (ha1 z)⟩
      map_one' := Subtype.ext (map_one a)
      map_mul' := fun z z' => Subtype.ext (map_mul a z z') }
  let Φ : σ.FrameExtension p →* unitary (H →L[ℂ] H) :=
    { toFun := fun z => circleSmul (b z)⁻¹ (σ.frameUnitary p z)
      map_one' := Subtype.ext (by simp)
      map_mul' := fun z z' => Subtype.ext (by
        simp only [coe_circleSmul, map_mul, mul_inv, Submonoid.coe_mul, smul_mul_smul_comm,
          Circle.coe_mul]) }
  have ha0 : ∀ z, a z ≠ 0 := fun z h => by simpa [h] using ha1 z
  have hΦ : ∀ z, σ.frameRep p z = a z • (Φ z : H →L[ℂ] H) := fun z => by
    show _ = a z • (((b z)⁻¹ : Circle) : ℂ) • σ.frameRep p z
    rw [Circle.coe_inv, show (b z : ℂ) = a z from rfl, smul_inv_smul₀ (ha0 z)]
  have hker : (σ.frameHom p).ker ≤ Φ.ker := fun z hz => by
    obtain ⟨t, ht⟩ := σ.exists_frameRep_eq_smul_one p (MonoidHom.mem_ker.1 hz)
    have hat : a z = t := smul_left_injective ℂ hi₀' (by
      have h := haw z i₀
      rw [MonoidHom.mem_ker.1 hz, map_one, ht] at h
      simpa [Matrix.one_apply] using h)
    refine MonoidHom.mem_ker.2 (Subtype.ext (smul_right_injective _ (ha0 z) ?_))
    show a z • (Φ z : H →L[ℂ] H) = a z • 1
    rw [← hΦ, ht, hat]
  let π : G →* unitary (H →L[ℂ] H) := (σ.frameHom p).liftOfSurjective hs ⟨Φ, hker⟩
  have hπΦ : ∀ z, π (σ.frameHom p z) = Φ z := fun z =>
    (σ.frameHom p).liftOfRightInverse_comp_apply _ _ ⟨Φ, hker⟩ z
  have hπ : ∀ g, g • p = σ.act p (π g) := fun g => by
    obtain ⟨z, rfl⟩ := hs g
    rw [frameHom_smul, hπΦ]
    exact (σ.act_eq_act_iff p _ _).2 ⟨a z, hΦ z⟩
  have hfix : ∀ g i, ∑ j, e.rep g i j • (π g : H →L[ℂ] H) (w j) = w i := fun g i => by
    obtain ⟨z, rfl⟩ := hs g
    refine smul_right_injective _ (ha0 z) ?_
    show a z • _ = a z • w i
    rw [haw, Finset.smul_sum, hπΦ, hΦ]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  refine ⟨p, π, e, T, fun v => ?_, hπ, he, hc, hT, hr, fun g v i => ?_⟩
  · refine continuous_iff_ultrafilter.2 fun g₀ l hl => ?_
    obtain ⟨u, ⟨t, ht⟩, hu⟩ := exists_tendsto_apply l (u := π) (u₀ := π g₀) fun S hS =>
      ((continuous_star_mul_mul hπ hS).tendsto g₀).mono_left hl
    have hlim := tendsto_finsetSum Finset.univ fun j _ =>
      (((e.continuous_rep.matrix_elem i₀ j).tendsto g₀).mono_left hl).smul (hu (w j))
    simp only [hfix, ht, smul_apply, smul_comm _ t, ← Finset.smul_sum] at hlim
    have ht1 : t = 1 := smul_left_injective ℂ hi₀'
      ((tendsto_nhds_unique hlim tendsto_const_nhds).trans (one_smul ℂ _).symm)
    have h := hu v
    rwa [ht, ht1, one_smul] at h
  · rw [MonoidHom.one_apply, Matrix.one_mulVec, hTv]
    simp only [hTv, map_smul, smul_comm _ (v 0), ← Finset.smul_sum, hfix]

end KTheory.CompactOperatorBundle

end
