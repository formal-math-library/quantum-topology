/-
Uniform bounds for holomorphic discs with one pole.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DerivComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExactTaming
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleValues

/-!
# Uniform bounds for discs with one pole

No exact form tames the structures on the target of the discs with poles, but one does on compact
parts without poles.  So the energy of the discs is bounded off their pole.  Near the pole they are
holomorphic maps with bounded values.  So the discs with one pole whose residue is not small have
common bounds, and converge up to breaking.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.exists_isBoundedStrip`: the bounds.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- The distances of complex numbers and of the pairs of their parts. -/
theorem dist_equivRealProd_le (z w : ℂ) :
    dist (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM w) ≤ dist z w ∧
      dist z w ≤ 2 * dist (Complex.equivRealProdCLM z) (Complex.equivRealProdCLM w) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  refine ⟨Complex.equivRealProd_apply_le _, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have h1 : |(z - w).re| ≤ _ := norm_fst_le (Complex.equivRealProdCLM (z - w))
  have h2 : |(z - w).im| ≤ _ := norm_snd_le (Complex.equivRealProdCLM (z - w))
  linarith

/-- The derivative of a bounded holomorphic map of the plane, read on pairs of real numbers. -/
theorem norm_fderiv_le_of_planeForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type*} {Ψ : X → F} {v : ℝ × ℝ → X} {a : ℂ} {ε R : ℝ} (hε : 0 < ε)
    (hd : DifferentiableOn ℂ (planeForm Ψ v) (ball a ε))
    (hR : ∀ z ∈ ball a ε, ‖planeForm Ψ v z‖ ≤ R) {z : ℂ} (hz : dist z a ≤ ε / 2) :
    ‖fderiv ℝ (Ψ ∘ v) (Complex.equivRealProdCLM z)‖ ≤ 8 * R / ε := by
  have hsub : closedBall z (ε / 4) ⊆ ball a ε := closedBall_subset_ball' (by linarith)
  have h1 : ‖deriv (planeForm Ψ v) z‖ ≤ R / (ε / 4) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (hd.diffContOnCl_ball hsub) fun z hz => hR z (hsub (sphere_subset_closedBall hz))
  have h2 := (((hd.differentiableAt (isOpen_ball.mem_nhds
    (hsub (mem_closedBall_self (by positivity))))).hasDerivAt).hasFDerivAt.restrictScalars ℝ)
  have h3 : Ψ ∘ v = planeForm Ψ v ∘ Complex.equivRealProdCLM.symm := funext fun z => by
    simp [planeForm]
  rw [← Complex.equivRealProdCLM.symm_apply_apply z] at h2
  rw [h3, (h2.comp _ Complex.equivRealProdCLM.symm.hasFDerivAt).fderiv]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR a (mem_ball_self hε))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  obtain ⟨b, rfl⟩ := Complex.equivRealProdCLM.surjective b
  have hb := (dist_equivRealProd_le b 0).2
  rw [map_zero, dist_zero_right, dist_zero_right] at hb
  have h4 : ‖b • deriv (planeForm Ψ v) z‖ ≤ 8 * R / ε * ‖Complex.equivRealProdCLM b‖ := by
    rw [norm_smul]
    refine (mul_le_mul hb h1 (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  rwa [← Complex.equivRealProdCLM.symm_apply_apply z,
    ← Complex.equivRealProdCLM.symm_apply_apply b] at h4

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F F' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X}
  {f : X → ℂ} {Ψ : X → F'} {S : Set ℂ} {Tα Tβ : Set X} {W W' : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {e : X → W}

/-- **The discs with one pole have common bounds**, if their residues are not small and the poles
stay in a compact set. -/
theorem HasPoleCoordinates.exists_isBoundedStrip [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
    (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) (hS : IsCompact S)
    (hT : IsStraightPair (d := d) Tα Tβ)
    (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e) (hJ : IsTamedPath Tα Tβ J)
    (htame : ∀ K, IsCompact K → K ⊆ {x | x ∈ U → f x ≠ 0} →
      ∃ (e' : X → W') (θ : W' → W' →L[ℝ] ℝ) (g₀ g₁ : W' → ℝ), IsExactTaming Tβ Tα J e' θ g₀ g₁ K)
    (R : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ K, IsCompact K ∧ ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℕ → ℝ, ∀ a ∈ S, ∀ r x y u,
      IsDiscBetween Tα Tβ J x y u → IsPoleDisc J Φ U f R ρ a r u → δ ≤ ‖r‖ →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z ∈ K) ∧
          IsBoundedStrip Tβ Tα e J A C (stripForm u) := by
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  have : ProperSpace F' := FiniteDimensional.proper ℂ F'
  -- the poles stay off the edges
  set Q := S ∩ {a : ℂ | a.re ∈ Icc (0 : ℝ) 1 ∧
    Real.pi * δ ≤ 2 * (‖ℓ‖ * R) * Real.sin (Real.pi * a.re)}
  have hQ : IsCompact Q := hS.inter_right ((isClosed_Icc.preimage Complex.continuous_re).inter
    (isClosed_le continuous_const ((Real.continuous_sin.comp
      (Complex.continuous_re.const_mul _)).const_mul _)))
  have hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1 := fun a ha => by
    have h1 : Real.sin (Real.pi * a.re) ≠ 0 := fun h0 => by
      have := ha.2.2
      rw [h0, mul_zero] at this
      exact this.not_gt (by positivity)
    refine ⟨ha.2.1.1.lt_of_ne' fun h0 => h1 (by simp [h0]), ha.2.1.2.lt_of_ne fun h0 => h1 ?_⟩
    simp [h0]
  have hSQ : ∀ a ∈ S, ∀ r u, IsPoleDisc J Φ U f R ρ a r u → δ ≤ ‖r‖ → a ∈ Q := fun a ha r u hu hr =>
    ⟨ha, Ioo_subset_Icc_self hu.hasResidue.re_mem, (mul_le_mul_of_nonneg_left hr
      Real.pi_pos.le).trans ((hu.isPoleMap h).pi_mul_norm_residue_le ℓ
        ((hu.tendsto_mul h).1.congr fun z => by rw [planeForm_stripForm]; rfl))⟩
  obtain ⟨ε₀, hε₀, R₂, hin⟩ := h.exists_norm_inner_le (J := J) hQ hQs R hρ hδ
  set ε := ε₀ / 16 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨R₁, hout⟩ := h.exists_norm_outer_le (J := J) hQ hQs R ρ hε0
  set K₁ := {x | x ∈ U → f x ≠ 0} ∩ Φ ⁻¹' closedBall 0 R₁
  set K₂ := U ∩ Ψ ⁻¹' closedBall 0 R₂
  have hK₁ : IsCompact K₁ := h.outer.isCompact_preimage _ (isCompact_closedBall _ _)
  have hK₂ : IsCompact K₂ := h.inner.isCompact_preimage _ (isCompact_closedBall _ _)
  obtain ⟨e', θ, g₀, g₁, ht⟩ := htame K₁ hK₁ inter_subset_left
  obtain ⟨C, hC, hCK⟩ := exists_norm_fderiv_comp_le h.inner.isOpen T.contMDiff.contMDiffOn
    h.inner.contMDiffOn h.inner.injective_mfderiv hK₂ inter_subset_left (ℝ × ℝ)
  obtain ⟨A, hA, C', hb⟩ := ht.exists_isBoundedStrip hJ.1 hε0 T ((hT.isStructureFamily
    (J := fun _ => J) (fun _ => hJ) hJ tendsto_const_nhds).comp fun _ : Unit => 0)
      (hK₁.union hK₂) (C * (8 * R₂ / ε₀))
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, A, hA, C', fun a haS r x y u hxy hu hr => ?_⟩
  have ha := hSQ a haS r u hu hr
  have hsol := isStripSolution_stripForm hJ.1.1 hxy.isWhitneyDisk hxy.isHolomorphicDisk
    (hT.smooth_disc hJ hxy.left_mem hxy.right_mem hxy.isWhitneyDisk hxy.isHolomorphicDisk).1
  obtain ⟨-, hin⟩ := hin a ha
  obtain ⟨hd, hin⟩ := hin r u hu hr
  have hval : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z ∈ K₁ ∪ K₂ ∧
      (z ∉ closedBall (Complex.equivRealProdCLM a) ε → stripForm u z ∈ K₁) := fun z hz => by
    obtain ⟨w, rfl⟩ := Complex.equivRealProdCLM.surjective z
    have h1 : ε ≤ dist w a → stripForm u (Complex.equivRealProdCLM w) ∈ K₁ := fun hw =>
      ⟨hu.ne_zero hz.1 fun h0 => (hε0.trans_le hw).ne' (by rw [h0, dist_self]),
        mem_closedBall_zero_iff.2 (hout a ha r u hu w hz.1 hw)⟩
    refine ⟨?_, fun hw => h1 ?_⟩
    · rcases le_total ε (dist w a) with hw | hw
      · exact .inl (h1 hw)
      · obtain ⟨h2, h3⟩ := hin w (hw.trans (by linarith))
        exact .inr ⟨h2, mem_closedBall_zero_iff.2 h3⟩
    · exact ((not_le.1 hw).trans_le (dist_equivRealProd_le w a).1).le
  refine ⟨fun z hz => (hval z hz).1, hb _ _ hsol hval fun z hz hza => ?_⟩
  obtain ⟨w, rfl⟩ := Complex.equivRealProdCLM.surjective z
  have hw : dist w a ≤ ε₀ / 2 := by
    linarith [(dist_equivRealProd_le w a).2, mem_closedBall.1 hza]
  obtain ⟨h1, h2⟩ := hin w (hw.trans (by linarith))
  have hv := hsol.mdifferentiableAt ⟨trivial, hz⟩
  exact (hCK _ _ ⟨h1, mem_closedBall_zero_iff.2 h2⟩ hv).trans (mul_le_mul_of_nonneg_left
    (norm_fderiv_le_of_planeForm hε₀ hd (fun z hz => (hin z (mem_ball.1 hz).le).2) hw) hC)

end SymplecticKhovanov
