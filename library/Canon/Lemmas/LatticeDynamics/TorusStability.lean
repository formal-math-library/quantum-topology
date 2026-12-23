import Canon.Lemmas.LatticeDynamics.FlowDecomposition
import Canon.Lemmas.LatticeDynamics.GapBootstrap
import Canon.Lemmas.LatticeDynamics.TorusLocalGround
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Quantum.EnergyLevel

/-!
# Energy levels of perturbed topologically ordered models on tori

For commuting local projectors on a torus, in regions inside the balls of radius `r`, with
topological order, a perturbation by exponentially decaying terms keeps the lowest levels together
and the others above a gap, with bounds in terms of constants that depend only on the dimension,
`r` and the rate of decay. The same holds for the sum of commuting terms of bounded norm that have
the kernels of the projectors and are at least as large.

* `LatticeDynamics.groundSpace_sum_eq_localGroundSpace`: the ground space of the unperturbed model.
* `LatticeDynamics.energyLevel_eq_zero_of_lt_finrank`: the lowest levels of the unperturbed model.
* `LatticeDynamics.exists_energyLevel_bounds_of_compression`: the perturbed levels, from scalar
  compressions.
* `LatticeDynamics.exists_energyLevel_bounds_of_isTopologicallyOrdered`: the same for models with
  topological order.
-/

open Finset Quantum Module
open scoped ComplexOrder

namespace LatticeDynamics

/-- A sum of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_sum_operator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type*} (s : Finset ι) {f : ι → E →L[ℂ] E}
    (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) :=
  isSelfAdjoint_sum (R := E →L[ℂ] E) s hf

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {q F G : E →L[ℂ] E}

/-- An operator that is at least a projection and has its kernel is self-adjoint and does not change
when multiplied by the projection. -/
theorem isSelfAdjoint_and_mul_eq_of_le (hq : IsStarProjection q)
    (hk : LinearMap.ker q.toLinearMap = LinearMap.ker F.toLinearMap) (hle : q ≤ F) :
    IsSelfAdjoint F ∧ F * q = F := by
  refine ⟨?_, ContinuousLinearMap.ext fun x => ?_⟩
  · simpa using (IsSelfAdjoint.of_nonneg (sub_nonneg.2 hle)).add hq.isSelfAdjoint
  · have h : x - q x ∈ LinearMap.ker F.toLinearMap := by
      rw [← hk, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, ← mul_apply_eq_comp,
        hq.isIdempotentElem.eq, sub_self]
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at h
    exact h.symm

/-- A self-adjoint operator that commutes with an operator commutes with the projection that has
its kernel. -/
theorem commute_projection_of_ker_eq (hq : IsStarProjection q)
    (hk : LinearMap.ker q.toLinearMap = LinearMap.ker F.toLinearMap) (hG : IsSelfAdjoint G)
    (hc : Commute G F) : Commute G q := by
  have h1 : q * (G * (1 - q)) = 0 := by
    ext x
    have hy : (1 - q) x ∈ LinearMap.ker F.toLinearMap := by
      rw [← hk, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp,
        hq.isIdempotentElem.mul_one_sub_self, zero_apply]
    have h2 : G ((1 - q) x) ∈ LinearMap.ker q.toLinearMap := by
      rw [hk, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp, ← hc.eq,
        mul_apply_eq_comp]
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
      rw [hy, map_zero]
    exact h2
  have h2 : q * G = q * G * q := by
    rw [mul_sub, mul_one, mul_sub, sub_eq_zero] at h1
    rwa [mul_assoc]
  have h3 := congrArg star h2
  simp only [star_mul, hq.isSelfAdjoint.star_eq, hG.star_eq] at h3
  rw [Commute, SemiconjBy, h3, h2, mul_assoc]

end

variable {D L d : ℕ} [NeZero L] {Q F : (Fin D → ZMod L) →
  EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
  {T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)}

/-- The projection onto the common kernel is killed by the sum of terms with the kernels of the
projections, and has complement at most that sum if each term is at least its projection. -/
theorem sum_mul_starProjection_localGroundSpace_of_le (h : IsCommutingLocalProjectors T Q)
    (hF : ∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (F u).toLinearMap ∧ Q u ≤ F u) :
    (∑ u, F u) * (localGroundSpace T Q univ).starProjection = 0 ∧
      1 - (localGroundSpace T Q univ).starProjection ≤ ∑ u, F u := by
  rw [starProjection_localGroundSpace_univ h]
  refine ⟨?_, (one_sub_noncommProd_le_sum h.isStarProjection h.commute univ).trans
    (sum_le_sum fun u _ => (hF u).2)⟩
  rw [sum_mul]
  refine sum_eq_zero fun u hu => ?_
  rw [← (isSelfAdjoint_and_mul_eq_of_le (h.isStarProjection u) (hF u).1 (hF u).2).2, mul_assoc]
  exact (congrArg (F u * ·) (mul_noncommProd_eq_zero h.isStarProjection h.commute hu)).trans
    (mul_zero _)

/-- The projection onto the common kernel is killed by the sum of the terms and has complement at
most that sum. -/
theorem sum_mul_starProjection_localGroundSpace (h : IsCommutingLocalProjectors T Q) :
    (∑ u, Q u) * (localGroundSpace T Q univ).starProjection = 0 ∧
      1 - (localGroundSpace T Q univ).starProjection ≤ ∑ u, Q u :=
  sum_mul_starProjection_localGroundSpace_of_le h fun _ => ⟨rfl, le_rfl⟩

/-- The ground space of a frustration-free model is the common kernel of its terms. -/
theorem groundSpace_sum_eq_localGroundSpace (h : IsCommutingLocalProjectors T Q)
    (hF : ∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (F u).toLinearMap ∧ Q u ≤ F u)
    (hne : localGroundSpace T Q univ ≠ ⊥) :
    groundSpace (∑ u, F u) = localGroundSpace T Q univ := by
  have h₀ : IsSelfAdjoint (∑ u, F u) := isSelfAdjoint_sum_operator _ fun u _ =>
    (isSelfAdjoint_and_mul_eq_of_le (h.isStarProjection u) (hF u).1 (hF u).2).1
  obtain ⟨hHp, hgap⟩ := sum_mul_starProjection_localGroundSpace_of_le h hF
  set G := localGroundSpace T Q univ
  have hp : IsStarProjection G.starProjection := isStarProjection_starProjection
  have hform : ∀ v, ‖(1 - G.starProjection) v‖ ^ 2 ≤ RCLike.re (inner ℂ ((∑ u, F u) v) v) :=
    fun v => by
      rw [← re_inner_projection_apply hp.one_sub]
      exact re_inner_le_of_le hgap v
  have hG : ∀ v ∈ G, (∑ u, F u) v = 0 := fun v hv => by
    rw [← Submodule.starProjection_eq_self_iff.2 hv]
    exact DFunLike.congr_fun hHp v
  have hker : LinearMap.ker (∑ u, F u).toLinearMap = G := by
    refine le_antisymm (fun v hv => ?_) fun v hv => hG v hv
    have h0 := hform v
    rw [show (∑ u, F u) v = 0 from hv, inner_zero_left, map_zero, sub_apply,
      one_apply_eq_self] at h0
    have h1 : ‖v - G.starProjection v‖ = 0 := by nlinarith [norm_nonneg (v - G.starProjection v)]
    rw [norm_eq_zero, sub_eq_zero] at h1
    rw [h1]
    exact G.starProjection_apply_mem v
  rw [groundSpace_eq_of_isLeast _ h₀ 0 ⟨?_, ?_⟩]
  · simpa [Module.End.eigenspace_def] using hker
  · simp only [Set.mem_ofPred_eq, Complex.ofReal_zero, Module.End.hasEigenvalue_iff,
      Module.End.eigenspace_def, zero_smul, sub_zero]
    rw [hker]
    exact hne
  · intro x hx
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hx
    have h1 : (∑ u, F u) v = (x : ℂ) • v := hv.apply_eq_smul
    have h2 := (sq_nonneg _).trans (hform v)
    rw [h1, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq] at h2
    exact nonneg_of_mul_nonneg_left h2 (pow_pos (norm_pos_iff.2 hv.2) 2)

/-- The unperturbed levels below the dimension of the common kernel vanish, for terms that are at
least the projections off their kernels. -/
theorem energyLevel_eq_zero_of_le (h : IsCommutingLocalProjectors T Q)
    (hF : ∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (F u).toLinearMap ∧ Q u ≤ F u)
    (i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)))
    (hi : (i : ℕ) < finrank ℂ (localGroundSpace T Q univ)) :
    energyLevel (∑ u, F u) i = 0 := by
  have h₀ : IsSelfAdjoint (∑ u, F u) := isSelfAdjoint_sum_operator _ fun u _ =>
    (isSelfAdjoint_and_mul_eq_of_le (h.isStarProjection u) (hF u).1 (hF u).2).1
  obtain ⟨hHp, hgap⟩ := sum_mul_starProjection_localGroundSpace_of_le h hF
  obtain ⟨g₁, g₂, -⟩ := bands_of_unitary_relBound h₀.isSymmetric finrank_euclideanSpace (one_mem _)
    isStarProjection_starProjection hHp hgap (W := 0) (R := 0) (e := 0) (b := 0) (δ := 0)
    zero_le_one (by simp) (by simp) (by simp) (by simp)
  rw [energyLevel, dif_pos h₀]
  refine le_antisymm ?_ (by simpa using g₁ i.rev)
  simpa using g₂ i.rev (by
    rw [Submodule.range_starProjection, Fin.val_rev]
    omega)

/-- The unperturbed levels below the dimension of the common kernel vanish. -/
theorem energyLevel_eq_zero_of_lt_finrank (h : IsCommutingLocalProjectors T Q)
    (i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)))
    (hi : (i : ℕ) < finrank ℂ (localGroundSpace T Q univ)) :
    energyLevel (∑ u, Q u) i = 0 :=
  energyLevel_eq_zero_of_le h (fun _ => ⟨rfl, le_rfl⟩) i hi

/-- **The perturbed levels.** Take commuting local projectors on a torus, in regions inside the
balls of radius `r`, such that the operators on the balls of radius up to `M` are scalars on the
ground spaces of concentric balls, and commuting terms of norm at most `J` in the balls of radius
`r` that have the kernels of the projectors and are at least as large. A small perturbation of the
sum of these terms by exponentially decaying ones keeps the lowest levels together and the others
above a gap. -/
theorem exists_energyLevel_bounds_of_compression (D r : ℕ) {J μ : ℝ} (hJ : 0 ≤ J) (hμ : 0 < μ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧ ∀ (L d : ℕ) [NeZero L] (Q F : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
      (T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)), (∀ v, T v ⊆ torusBall v r) →
      (∀ v, LinearMap.ker (Q v).toLinearMap = LinearMap.ker (F v).toLinearMap ∧ Q v ≤ F v ∧
        ‖F v‖ ≤ J ∧ F v ∈ operatorNet _ (fun _ => Fin d) (torusBall v r)) →
      (∀ u v, Commute (F u) (F v)) →
      ∀ h : IsCommutingLocalProjectors T Q, localGroundSpace T Q univ ≠ ⊥ →
      finrank ℂ (localGroundSpace T Q univ) < Fintype.card ((Fin D → ZMod L) → Fin d) →
      ∀ M : ℕ, 1 ≤ M → (∀ (u : Fin D → ZMod L) (R : ℕ), R ≤ M →
        ∀ a ∈ operatorNet _ (fun _ => Fin d) (torusBall u R), ∃ c : ℂ,
          groundProjection Q h.commute (torusBall u (R + 4 * r)) * a
              * groundProjection Q h.commute (torusBall u (R + 4 * r))
            = c • groundProjection Q h.commute (torusBall u (R + 4 * r))) →
      ∀ (N : ℕ) (w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ u, ∀ n < N, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
        ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ x : ℝ, (∀ j : ℕ, x ≤ (L : ℝ) ^ D * (η * CE j) / (1 + M : ℝ) ^ j) → x ≤ δ) →
      η * B + 2 * δ < 1 / 2 →
      ∀ H, H = (∑ u, F u) + ∑ u, ∑ n ∈ range N, w u n →
      ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
        (i : ℕ) < finrank ℂ (localGroundSpace T Q univ) →
        ((j : ℕ) < finrank ℂ (localGroundSpace T Q univ) →
          energyLevel H j - energyLevel H i ≤ 2 * δ) ∧
        (finrank ℂ (localGroundSpace T Q univ) ≤ (j : ℕ) →
          1 - η * B - 2 * δ ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨B, CE, hB, hflow⟩ := exists_flow_decomposition_of_le
    (by positivity : (0 : ℝ) ≤ 2 ^ D) D r (4 * r) hJ hμ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨B, CE, hB, ?_⟩
  intro L d _ Q F T hT hF hFc h hne hkn M hM hcomp N w η hη0 hη1 hw δ hδ0 hδ hsmall H hH i j hi
  have hF' : ∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (F u).toLinearMap ∧ Q u ≤ F u :=
    fun u => ⟨(hF u).1, (hF u).2.1⟩
  have hFsa : ∀ u, IsSelfAdjoint (F u) := fun u =>
    (isSelfAdjoint_and_mul_eq_of_le (h.isStarProjection u) (hF u).1 (hF u).2.1).1
  set G := localGroundSpace T Q univ with hG
  set k := finrank ℂ G with hk
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp
  have hsa : ∀ u, IsSelfAdjoint (∑ n ∈ range N, w u n) := fun u =>
    isSelfAdjoint_sum_operator _ fun n hn => (hw u n (mem_range.1 hn)).1
  have hVsa : IsSelfAdjoint (∑ u, ∑ n ∈ range N, w u n) :=
    isSelfAdjoint_sum_operator _ fun u _ => hsa u
  have h₀ : IsSelfAdjoint (∑ u, F u) :=
    isSelfAdjoint_sum_operator _ fun u _ => hFsa u
  obtain ⟨hHp, hgap⟩ := sum_mul_starProjection_localGroundSpace_of_le h hF'
  have hdec : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℝ → ℝ, ContinuousOn m (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        spectrum ℝ ((∑ u, F u) + s • (x • ∑ u, ∑ n ∈ range N, w u n)) ∩
          Set.Ioo (m s) (m s + 1 / 2) = ∅) →
      gapProjection (∑ u, F u) (m 0) = G.starProjection →
      ∃ (e : ℝ) (U W R : EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)),
        U ∈ unitary _ ∧
        star U * ((∑ u, F u) + x • ∑ u, ∑ n ∈ range N, w u n) * U =
          (e : ℂ) • 1 + (∑ u, F u) + W + R ∧
        -((η * B) • ∑ u, F u) ≤ W ∧ W ≤ (η * B) • ∑ u, F u ∧ ‖R‖ ≤ δ := by
    intro x hx m hm hsp hp0
    have hne' : groundProjection Q h.commute univ ≠ 0 := fun h0 => hne <| by
      rw [← starProjection_localGroundSpace_univ h] at h0
      rw [eq_bot_iff]
      intro v hv
      have h1 := DFunLike.congr_fun h0 v
      rw [Submodule.starProjection_eq_self_iff.2 hv] at h1
      simpa using h1
    have hxV : ∑ u, ∑ n ∈ range N, x • w u n = x • ∑ u, ∑ n ∈ range N, w u n := by
      simp only [smul_sum]
    obtain ⟨e, U, W, R, hU, hd, hW₁, hW₂, -, -, hR⟩ := hflow (torusGeometry D L) rfl rfl
      (isLocalNet_operatorNet _ (fun _ => Fin d)) (operatorNet_univ _ _) h.isStarProjection
      h.commute hne' hFsa (fun u => (hF u).2.2.1) (fun u => (hF u).2.2.2) hFc
      (fun u v => commute_projection_of_ker_eq (h.isStarProjection v) (hF v).1 (hFsa u) (hFc u v))
      (fun u => (hF u).2.1) M hM hcomp
      N (fun u n => x • w u n) η hη0 hη1
      (fun u n hn => ⟨IsSelfAdjoint.smul (IsSelfAdjoint.all x) (hw u n hn).1,
        (operatorNet _ (fun _ => Fin d) (torusBall u n)).toSubalgebra.toSubmodule.smul_of_tower_mem
          x (hw u n hn).2.1,
        by
          rw [norm_smul, Real.norm_of_nonneg hx.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (hw u n hn).2.2⟩)
      m hm (by simpa only [hxV] using hsp)
      (by rw [hp0, starProjection_localGroundSpace_univ h])
    rw [hxV] at hd
    refine ⟨e, U, W, R, hU, hd, hW₁, hW₂, hδ _ fun l => ?_⟩
    simpa [hcard] using hR l
  have hHsa : IsSelfAdjoint H := hH ▸ IsSelfAdjoint.add (R := EuclideanSpace ℂ
    ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) h₀ hVsa
  subst hH
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hi
  obtain ⟨e, g₁, g₂, g₃⟩ := exists_bands_of_gap_bootstrap h₀ hVsa isStarProjection_starProjection
    hHp hgap finrank_euclideanSpace (by rw [Submodule.range_starProjection, hk]) hk0 hkn hδ0 hsmall
    hdec hHsa.isSymmetric
  have hlev : ∀ l, energyLevel ((∑ u, F u) + ∑ u, ∑ n ∈ range N, w u n) l
      = hHsa.isSymmetric.eigenvalues finrank_euclideanSpace l.rev := fun l => by
    rw [energyLevel, dif_pos hHsa]
  rw [hlev, hlev]
  have hi' := g₂ i.rev (by rw [Fin.val_rev]; omega)
  refine ⟨fun _ => ?_, fun hj => ?_⟩
  · have := g₁ i.rev
    have hj' := g₂ j.rev (by rw [Fin.val_rev]; omega)
    linarith
  · have := g₃ j.rev (by rw [Fin.val_rev]; omega)
    linarith

/-- **The perturbed levels of a model with topological order.** Take commuting local projectors on a
torus, in regions inside the balls of radius `r`, with topological order up to a length, and
commuting terms of norm at most `J` in the balls of radius `r` that have the kernels of the
projectors and are at least as large. A small perturbation of the sum of these terms by
exponentially decaying ones keeps the lowest levels together and the others above a gap. -/
theorem exists_energyLevel_bounds_of_isTopologicallyOrdered (D r : ℕ) {J μ : ℝ} (hJ : 0 ≤ J)
    (hμ : 0 < μ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧ ∀ (L d : ℕ) [NeZero L] (Q F : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))
      (T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)), (∀ v, T v ⊆ torusBall v r) →
      (∀ v, LinearMap.ker (Q v).toLinearMap = LinearMap.ker (F v).toLinearMap ∧ Q v ≤ F v ∧
        ‖F v‖ ≤ J ∧ F v ∈ operatorNet _ (fun _ => Fin d) (torusBall v r)) →
      (∀ u v, Commute (F u) (F v)) →
      finrank ℂ (localGroundSpace T Q univ) < Fintype.card ((Fin D → ZMod L) → Fin d) →
      ∀ Lstar : ℝ, IsTopologicallyOrdered r Q Lstar T →
      ∀ M : ℕ, 1 ≤ M → ((2 * (M + 2 * r) + 1 : ℕ) : ℝ) ≤ Lstar →
      ∀ (N : ℕ) (w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ u, ∀ n < N, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
        ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ x : ℝ, (∀ j : ℕ, x ≤ (L : ℝ) ^ D * (η * CE j) / (1 + M : ℝ) ^ j) → x ≤ δ) →
      η * B + 2 * δ < 1 / 2 →
      ∀ H, H = (∑ u, F u) + ∑ u, ∑ n ∈ range N, w u n →
      ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
        (i : ℕ) < finrank ℂ (localGroundSpace T Q univ) →
        ((j : ℕ) < finrank ℂ (localGroundSpace T Q univ) →
          energyLevel H j - energyLevel H i ≤ 2 * δ) ∧
        (finrank ℂ (localGroundSpace T Q univ) ≤ (j : ℕ) →
          1 - η * B - 2 * δ ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨B, CE, hB, h1⟩ := exists_energyLevel_bounds_of_compression D r hJ hμ
  exact ⟨B, CE, hB, fun L d _ Q F T hT hF hFc hkn Lstar h M hM hML =>
    h1 L d Q F T hT hF hFc h.1 h.2.1 hkn M hM
    fun u R hR a ha => exists_compression_of_isTopologicallyOrdered hT h
      (le_trans (Nat.cast_le.2 (by omega)) hML) u ha⟩

/-- The perturbed levels for terms that fill the balls of radius `r`. -/
theorem exists_torus_energyLevel_bounds (D r : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (B : ℝ) (CE : ℕ → ℝ), 0 ≤ B ∧ ∀ (L d : ℕ) [NeZero L] (Q : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)),
      IsCommutingLocalProjectors (torusBall · r) Q →
      localGroundSpace (torusBall · r) Q univ ≠ ⊥ →
      finrank ℂ (localGroundSpace (torusBall · r) Q univ) <
        Fintype.card ((Fin D → ZMod L) → Fin d) →
      ∀ Lstar : ℝ, IsTopologicallyOrdered r Q Lstar (torusBall · r) →
      ∀ M : ℕ, 1 ≤ M → ((2 * (M + 2 * r) + 1 : ℕ) : ℝ) ≤ Lstar →
      ∀ (N : ℕ) (w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) (η : ℝ), 0 ≤ η → η ≤ 1 →
      (∀ u, ∀ n < N, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
        ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ x : ℝ, (∀ j : ℕ, x ≤ (L : ℝ) ^ D * (η * CE j) / (1 + M : ℝ) ^ j) → x ≤ δ) →
      η * B + 2 * δ < 1 / 2 →
      ∀ H, H = (∑ u, Q u) + ∑ u, ∑ n ∈ range N, w u n →
      ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
        (i : ℕ) < finrank ℂ (localGroundSpace (torusBall · r) Q univ) →
        ((j : ℕ) < finrank ℂ (localGroundSpace (torusBall · r) Q univ) →
          energyLevel H j - energyLevel H i ≤ 2 * δ) ∧
        (finrank ℂ (localGroundSpace (torusBall · r) Q univ) ≤ (j : ℕ) →
          1 - η * B - 2 * δ ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨B, CE, hB, h1⟩ :=
    exists_energyLevel_bounds_of_isTopologicallyOrdered D r zero_le_one hμ
  exact ⟨B, CE, hB, fun L d _ Q h _ => h1 L d Q Q _ (fun _ => subset_rfl) (fun v => ⟨rfl, le_rfl,
    norm_projection_le_one (h.isStarProjection v),
    mem_operatorNet_torusBall h (fun _ => subset_rfl) v⟩) h.commute⟩

end LatticeDynamics
