import Canon.Lemmas.LatticeDynamics.ExpPerturbation
import Canon.Lemmas.LatticeDynamics.TorusGroundDim
import Canon.Lemmas.LatticeDynamics.TorusStability
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gap stability for commuting terms with a unit gap

Bravyi, Hastings and Michalakis allow any commuting positive terms whose least positive eigenvalue
is at least one, not only projections. On the torus, with topological order for the projections off
the kernels of the terms, such a model keeps its gap and the closeness of its lowest levels under a
small perturbation, uniformly for terms of bounded norm.

* `LatticeDynamics.exists_uniformGap`: the gap above the lowest levels.
* `LatticeDynamics.exists_groundSplitting_le`: the splitting of the lowest levels.
* `LatticeDynamics.starProjection_ker_orthogonal_le`: a positive term that is at most its square is
  at least the projection off its kernel.
* `LatticeDynamics.exists_uniformGap_of_nonneg`: the gap for positive terms; by
  `LatticeDynamics.sum_projections_le_mul_self` the sum of several commuting projections at each
  site is one.
-/

open Filter Module Quantum
open scoped ComplexOrder InnerProductSpace

namespace LatticeDynamics

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The projection off the kernel of an operator has its kernel. -/
theorem ker_starProjection_ker_orthogonal (F : E →L[ℂ] E) :
    F.kerᗮ.starProjection.ker = F.ker := by
  ext x
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

/-- **A gap above zero.** A positive operator that is at most its square is at least the projection
off its kernel. -/
theorem starProjection_ker_orthogonal_le {F : E →L[ℂ] E} (hF : 0 ≤ F) (hF2 : F ≤ F * F) :
    F.kerᗮ.starProjection ≤ F := by
  set S := CFC.sqrt F with hSdef
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg F).isSelfAdjoint
  have hS : S * S = F := CFC.sqrt_mul_sqrt_self F hF
  have hsq : ∀ {T : E →L[ℂ] E}, IsSelfAdjoint T → ∀ y, RCLike.re ⟪(T * T) y, y⟫_ℂ = ‖T y‖ ^ 2 :=
    fun hT y => by
      rw [mul_apply_eq_comp]
      exact (congrArg RCLike.re (hT.isSymmetric _ y)).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have hk : S.ker = F.ker := by
    rw [← hS]
    have h := S.ker_adjoint_comp_self
    rw [← ContinuousLinearMap.star_eq_adjoint, hSsa.star_eq] at h
    exact h.symm
  have hcl : ∀ z ∈ F.kerᗮ, ‖z‖ ≤ ‖S z‖ := by
    rw [← hk, S.orthogonal_ker, ← ContinuousLinearMap.star_eq_adjoint, hSsa.star_eq]
    refine fun z hz => closure_minimal (t := {z | ‖z‖ ≤ ‖S z‖}) ?_
      (isClosed_le continuous_norm (S.continuous.norm)) hz
    rintro _ ⟨y, rfl⟩
    have h := re_inner_le_of_le hF2 y
    rw [hsq (.of_nonneg hF), ← hS, hsq hSsa, mul_apply_eq_comp] at h
    exact le_of_sq_le_sq h (norm_nonneg _)
  refine (ContinuousLinearMap.le_def _ _).2 ⟨?_, fun x => ?_⟩
  · exact ((IsSelfAdjoint.of_nonneg hF).sub
      isStarProjection_starProjection.isSelfAdjoint).isSymmetric
  · rw [ContinuousLinearMap.reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg,
      re_inner_projection_apply isStarProjection_starProjection, show F x = (S * S) x by rw [hS],
      hsq hSsa]
    have h := hcl _ (F.kerᗮ.starProjection_apply_mem x)
    have h2 : S (F.kerᗮ.starProjection x) = S x := by
      have h3 := Submodule.sub_starProjection_mem_orthogonal (K := F.kerᗮ) x
      rw [Submodule.orthogonal_orthogonal] at h3
      have h4 := hk.ge h3
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero] at h4
      exact h4.symm
    rw [h2] at h
    gcongr

/-- A sum of commuting projections is positive and at most its square. -/
theorem sum_projections_le_mul_self {ι : Type*} (s : Finset ι) {q : ι → E →L[ℂ] E}
    (hq : ∀ i ∈ s, IsStarProjection (q i)) (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (q i) (q j)) :
    0 ≤ ∑ i ∈ s, q i ∧ ∑ i ∈ s, q i ≤ (∑ i ∈ s, q i) * ∑ i ∈ s, q i := by
  refine ⟨Finset.sum_nonneg fun i hi => (hq i hi).nonneg, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq (hq i hi).isIdempotentElem.eq.symm)
    (Finset.single_le_sum (f := fun j => q i * q j) (fun j hj => ?_) hi)
  exact ((hq i hi).mul (hq j hj) (hc i hi j hj)).nonneg

end

/-- A power of the size beats the number of sites when its exponent is large enough. -/
theorem pow_div_one_add_pow_le {L : ℕ} (hL : 1 ≤ L) {α c : ℝ} (hc : 0 < c) {D k m M : ℕ}
    (hm : (D + k : ℕ) ≤ α * m) (hM : c * (L : ℝ) ^ α / 4 ≤ 1 + M) :
    (L : ℝ) ^ D / (1 + M : ℝ) ^ m ≤ (4 / c) ^ m / (L : ℝ) ^ k := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hp : (0 : ℝ) < (L : ℝ) ^ α := Real.rpow_pos_of_pos hL0 α
  have hLm : (L : ℝ) ^ (D + k) ≤ ((L : ℝ) ^ α) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast _ m, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) hm
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add]
  calc (L : ℝ) ^ (D + k) ≤ ((L : ℝ) ^ α) ^ m := hLm
    _ = (4 / c) ^ m * (c * (L : ℝ) ^ α / 4) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp
    _ ≤ (4 / c) ^ m * (1 + M : ℝ) ^ m := by gcongr

/-- A real multiple of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_ofReal_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (x : ℝ) {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((x : ℂ) • T) := by
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal, hT.star_eq]

/-- Radii for which the cubes of the local argument stay within a length. -/
theorem exists_radius {x : ℝ} {r : ℕ} (hx : 8 * (r : ℝ) + 4 ≤ x) :
    ∃ M : ℕ, 1 ≤ M ∧ ((2 * (M + 2 * r) + 1 : ℕ) : ℝ) ≤ x ∧ x / 4 ≤ 1 + M := by
  have hr := Nat.cast_nonneg (α := ℝ) r
  have h1 := Nat.floor_le (show (0 : ℝ) ≤ x / 4 by linarith)
  have h2 := Nat.lt_floor_add_one (x / 4)
  refine ⟨⌊x / 4⌋₊, Nat.le_floor (by push_cast; linarith), ?_, by linarith⟩
  push_cast
  linarith

/-- **Uniform gap stability for commuting terms** (Bravyi, Hastings, Michalakis). The terms `G u`
have norm at most `J`, and each has the kernel of a projection `Q u` and is at least as large; the
projections have topological order. -/
theorem exists_uniformGap (D d r : ℕ) (hd : 2 ≤ d) (α μ J : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
      ∀ Q G : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, (L : ℝ) ^ α ≤ Lstar → IsTopologicallyOrdered r Q Lstar (torusBall · r) →
        (∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (G u).toLinearMap ∧ Q u ≤ G u ∧
          ‖G u‖ ≤ J ∧ support (G u) ⊆ (torusBall u r : Set (Fin D → ZMod L))) →
        (∀ u v, Commute (G u) (G v)) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let k := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
            let H := (∑ u, G u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            k < Fintype.card ((Fin D → ZMod L) → Fin d) ∧
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) + 1 = k → (j : ℕ) = k →
                1 - C * |ε| ≤ energyLevel H j - energyLevel H i ∧
                  (|ε| ≤ 1 / (2 * C) → 1 / 2 ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨B, CE, hB, hbd⟩ :=
    exists_energyLevel_bounds_of_isTopologicallyOrdered D r (abs_nonneg J) hμ
  set m := ⌈(D : ℝ) / α⌉₊ with hm
  have hm' : ((D + 0 : ℕ) : ℝ) ≤ α * m := by
    rw [add_zero, hm, mul_comm, ← div_le_iff₀ hα]
    exact Nat.le_ceil _
  set CE' := |CE m| * (4 / 1) ^ m with hCE'
  have hCE'0 : 0 ≤ CE' := by positivity
  set C := B + 2 * CE' + 1 with hC
  have hC0 : 0 < C := by linarith
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hα).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (8 * (r : ℝ) + 4))
  refine ⟨min 1 (1 / (2 * C)), by positivity, C, hC0, L₀, ?_⟩
  intro L _ hL2 hLL Q G Lstar hLs hT hG hGc V hV ε hε k H
  have hx : 8 * (r : ℝ) + 4 ≤ (L : ℝ) ^ α := hL₀ L hLL
  obtain ⟨M, hM, hML, hMx⟩ := exists_radius hx
  have hk : k < Fintype.card ((Fin D → ZMod L) → Fin d) :=
    finrank_localGroundSpace_lt_card hd hT (le_trans (by
      linarith [Nat.cast_nonneg (α := ℝ) r]) hLs)
  refine ⟨hk, fun i j hi hj => ?_⟩
  have hε1 : |ε| ≤ 1 := (hε.trans_le (min_le_left _ _)).le
  have hεC : |ε| * C < 1 / 2 := by
    have := hε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  set w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) :=
    fun u s => if s ∈ Finset.Icc 1 L then (ε : ℂ) • V u s else 0 with hw
  have hH : H = (∑ u, G u) + ∑ u, ∑ s ∈ Finset.range (L + 1), w u s := by
    simp only [H, Finset.smul_sum, hw, ← Finset.sum_filter]
    refine congrArg _ (Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun s _ => rfl)
    ext s
    simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  have hwb : ∀ u, ∀ s < L + 1, IsSelfAdjoint (w u s) ∧
      w u s ∈ operatorNet _ (fun _ => Fin d) (torusBall u s) ∧
      ‖w u s‖ ≤ |ε| * Real.exp (-(μ * s)) := fun u s _ => by
    simp only [hw]
    split_ifs with hs
    · obtain ⟨h1, h2, h3⟩ := hV u s hs
      refine ⟨isSelfAdjoint_ofReal_smul ε h1,
        SMulMemClass.smul_mem _ (mem_operatorNet_iff_support_subset.2 h2), ?_⟩
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg ε)
    · exact ⟨IsSelfAdjoint.zero (EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)), zero_mem _, by rw [norm_zero]; positivity⟩
  have hrem : (L : ℝ) ^ D * (|ε| * CE m) / (1 + M : ℝ) ^ m ≤ |ε| * CE' :=
    calc (L : ℝ) ^ D * (|ε| * CE m) / (1 + M : ℝ) ^ m
        ≤ (L : ℝ) ^ D * (|ε| * |CE m|) / (1 + M : ℝ) ^ m := by
          gcongr
          exact le_abs_self _
      _ = |ε| * |CE m| * ((L : ℝ) ^ D / (1 + M : ℝ) ^ m) := by ring
      _ ≤ |ε| * |CE m| * ((4 / 1) ^ m / (L : ℝ) ^ 0) :=
          mul_le_mul_of_nonneg_left
            (pow_div_one_add_pow_le (by omega) one_pos hm' (by rwa [one_mul]))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by rw [hCE']; ring
  obtain ⟨-, hgap⟩ := hbd L d Q G _ (fun _ => Finset.Subset.refl _)
    (fun v => ⟨(hG v).1, (hG v).2.1, (hG v).2.2.1.trans (le_abs_self J),
      mem_operatorNet_iff_support_subset.2 (hG v).2.2.2⟩) hGc hk Lstar hT M hM (hML.trans hLs)
    (L + 1) w |ε| (abs_nonneg ε) hε1 hwb (|ε| * CE') (by positivity)
    (fun x hx' => (hx' m).trans hrem)
    (by linarith [abs_nonneg ε,
      show |ε| * C = |ε| * B + 2 * (|ε| * CE') + |ε| by rw [hC]; ring]) H hH i j (by omega)
  have h1 := hgap (by omega)
  have h2 : 1 - C * |ε| ≤ energyLevel H j - energyLevel H i := by
    linarith [abs_nonneg ε, show C * |ε| = |ε| * B + 2 * (|ε| * CE') + |ε| by rw [hC]; ring]
  refine ⟨h2, fun hε' => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hε'
  linarith

/-- **Splitting below every power of the size for commuting terms** (Bravyi, Hastings, Michalakis).
The terms `G u` have norm at most `J`, and each has the kernel of a projection `Q u` and is at least
as large; the projections have topological order. -/
theorem exists_groundSplitting_le (D d r : ℕ) (hd : 2 ≤ d) (μ α c J : ℝ) (hμ : 0 < μ) (hα : 0 < α)
    (hα₁ : α ≤ 1) (hc : 0 < c) :
    ∃ ε₀ > (0 : ℝ), ∀ k : ℕ, ∃ C : ℝ, ∀ (L : ℕ) [NeZero L],
      ∀ Q G : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        ∀ Lstar : ℝ, c * (L : ℝ) ^ α ≤ Lstar →
        IsTopologicallyOrdered r Q (min Lstar ((L : ℝ) - 2 * r)) (torusBall · r) →
        (∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (G u).toLinearMap ∧ Q u ≤ G u ∧
          ‖G u‖ ≤ J ∧ support (G u) ⊆ (torusBall u r : Set (Fin D → ZMod L))) →
        (∀ u v, Commute (G u) (G v)) →
          let g := Module.finrank ℂ (localGroundSpace (torusBall · r) Q Finset.univ)
          groundSpace (∑ u, G u) = localGroundSpace (torusBall · r) Q Finset.univ ∧
          (∀ i : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
            (i : ℕ) = 0 → energyLevel (∑ u, G u) i = 0) ∧
          ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
              EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
            (∀ u s, 1 ≤ s → IsSelfAdjoint (V u s) ∧
              support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
              ‖V u s‖ ≤ Real.exp (-(μ * s))) →
            ∀ ε : ℝ, |ε| < ε₀ →
              let H := (∑ u, G u) + (ε : ℂ) • ∑ u, ∑' s : ℕ, V u (s + 1)
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) = 0 → (j : ℕ) + 1 = g →
                energyLevel H j - energyLevel H i ≤ C / (L : ℝ) ^ k := by
  obtain ⟨B, CE, hB, hbd⟩ :=
    exists_energyLevel_bounds_of_isTopologicallyOrdered D r (abs_nonneg J) hμ
  set c' := min c (1 / 2) with hc'
  have hc'0 : 0 < c' := lt_min hc one_half_pos
  set c₀ := (1 - Real.exp (-μ))⁻¹ with hc₀
  have hq : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hc₀1 : 1 ≤ c₀ := (one_le_inv₀ (by linarith)).2 (by linarith [Real.exp_pos (-μ)])
  set ex : ℕ → ℕ := fun k => ⌈((D + k : ℕ) : ℝ) / α⌉₊ with hex
  have hex' : ∀ k, ((D + k : ℕ) : ℝ) ≤ α * ex k := fun k => by
    rw [mul_comm, ← div_le_iff₀ hα]
    exact Nat.le_ceil _
  set CE' : ℕ → ℝ := fun k => |CE (ex k)| * (4 / c') ^ ex k with hCE'
  have hCE'0 : ∀ k, 0 ≤ CE' k := fun k => by positivity
  have hB' : 0 < B + 2 * CE' 0 + 1 := by linarith [hCE'0 0]
  refine ⟨min (1 / c₀) (1 / (2 * c₀ * (B + 2 * CE' 0 + 1))), by positivity, fun k => ?_⟩
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((((tendsto_rpow_atTop hα).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc'0).eventually_ge_atTop (8 * (r : ℝ) + 4))
  refine ⟨max (2 * CE' k) (2 * c₀ * ((max L₁ (4 * r) : ℕ) : ℝ) ^ (D + k)), ?_⟩
  intro L _ Q G Lstar hLs hT hG hGc g
  have hG' : ∀ u, LinearMap.ker (Q u).toLinearMap = LinearMap.ker (G u).toLinearMap ∧ Q u ≤ G u :=
    fun u => ⟨(hG u).1, (hG u).2.1⟩
  have h := hT.1
  have hne := hT.2.1
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => hne (Submodule.finrank_eq_zero.1 h0)
  refine ⟨groundSpace_sum_eq_localGroundSpace h hG' hne,
    fun i hi => energyLevel_eq_zero_of_le h hG' i (show (i : ℕ) < g by omega),
    fun V hV ε hε => ?_⟩
  intro H i j hi hj
  have hεc : |ε| * c₀ ≤ 1 := by
    have := hε.trans_le (min_le_left _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    exact this.le
  have hεB : |ε| * c₀ * (B + 2 * CE' 0 + 1) < 1 / 2 := by
    have := hε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  choose W hW hWb using fun u => exists_sum_range_eq_tsum (P := operatorNet _ (fun _ => Fin d))
    (G := torusGeometry D L) hμ hL (u := u) (Z := V u)
    (by rw [show (torusGeometry D L).ball u L = Finset.univ from torusBall_eq_univ u,
      operatorNet_univ])
    (fun s hs => (hV u s hs).1)
    (fun s hs => mem_operatorNet_iff_support_subset.2 (hV u s hs).2.1)
    (fun s hs => (hV u s hs).2.2)
  set w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) := fun u s => (ε : ℂ) • W u s with hw
  have hH : H = (∑ u, G u) + ∑ u, ∑ s ∈ Finset.range (L + 1), w u s := by
    simp only [H, hw, ← Finset.smul_sum, hW]
  have hwb : ∀ u, ∀ s < L + 1, IsSelfAdjoint (w u s) ∧
      w u s ∈ operatorNet _ (fun _ => Fin d) (torusBall u s) ∧
      ‖w u s‖ ≤ |ε| * c₀ * Real.exp (-(μ * s)) := fun u s hs => by
    obtain ⟨h1, h2, h3⟩ := hWb u s hs
    refine ⟨isSelfAdjoint_ofReal_smul ε h1, SMulMemClass.smul_mem _ h2, ?_⟩
    rw [hw, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg ε)
  rcases le_or_gt (max L₁ (4 * r)) L with hLL | hLL
  · have hLrpow : (L : ℝ) ^ α ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL : (1 : ℝ) ≤ L) hα₁
    have hx : 8 * (r : ℝ) + 4 ≤ c' * (L : ℝ) ^ α := hL₁ L (le_trans (le_max_left _ _) hLL)
    have hxL : c' * (L : ℝ) ^ α ≤ min Lstar ((L : ℝ) - 2 * r) := by
      have hp : 0 ≤ (L : ℝ) ^ α := by positivity
      refine le_min (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hp) hLs) ?_
      have h4 : (4 * r : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hLL
      have := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) hp
      rw [← hc'] at this
      linarith
    obtain ⟨M, hM, hML, hMx⟩ := exists_radius hx
    have hgn := finrank_localGroundSpace_lt_card hd hT
      (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) r]) hxL)
    set η := |ε| * c₀
    have hη0 : 0 ≤ η := mul_nonneg (abs_nonneg ε) (zero_le_one.trans hc₀1)
    have hrem : ∀ n, (L : ℝ) ^ D * (η * CE (ex n)) / (1 + M : ℝ) ^ ex n
        ≤ η * CE' n / (L : ℝ) ^ n := fun n =>
      calc (L : ℝ) ^ D * (η * CE (ex n)) / (1 + M : ℝ) ^ ex n
          ≤ (L : ℝ) ^ D * (η * |CE (ex n)|) / (1 + M : ℝ) ^ ex n := by
            gcongr
            exact le_abs_self _
        _ = η * |CE (ex n)| * ((L : ℝ) ^ D / (1 + M : ℝ) ^ ex n) := by ring
        _ ≤ η * |CE (ex n)| * ((4 / c') ^ ex n / (L : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (pow_div_one_add_pow_le hL hc'0 (hex' n) hMx)
              (mul_nonneg hη0 (abs_nonneg _))
        _ = _ := by rw [hCE']; ring
    obtain ⟨hsplit, -⟩ := hbd L d Q G _ (fun _ => Finset.Subset.refl _)
      (fun v => ⟨(hG v).1, (hG v).2.1, (hG v).2.2.1.trans (le_abs_self J),
        mem_operatorNet_iff_support_subset.2 (hG v).2.2.2⟩) hGc hgn _ hT M hM (hML.trans hxL)
      (L + 1) w η hη0 hεc hwb
      (min (η * CE' 0) (η * CE' k / (L : ℝ) ^ k))
      (le_min (mul_nonneg hη0 (hCE'0 0)) (div_nonneg (mul_nonneg hη0 (hCE'0 k)) hLk.le))
      (fun x hx' => le_min ((hx' (ex 0)).trans (by simpa using hrem 0))
        ((hx' (ex k)).trans (hrem k)))
      (by linarith [min_le_left (η * CE' 0) (η * CE' k / (L : ℝ) ^ k),
        show η * (B + 2 * CE' 0 + 1) = η * B + 2 * (η * CE' 0) + η by ring])
      H hH i j (show (i : ℕ) < g by omega)
    refine le_trans (hsplit (show (j : ℕ) < g by omega)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) two_pos.le) ?_
    rw [← mul_div_assoc]
    gcongr
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hCE'0 k) hεc) two_pos.le
  · have hQsa : IsSelfAdjoint (∑ u, G u) :=
      isSelfAdjoint_sum_operator _ fun u _ =>
        (isSelfAdjoint_and_mul_eq_of_le (h.isStarProjection u) (hG u).1 (hG u).2.1).1
    have hWsa : IsSelfAdjoint (∑ u, ∑ s ∈ Finset.range (L + 1), w u s) :=
      isSelfAdjoint_sum_operator _ fun u _ =>
        isSelfAdjoint_sum_operator _ fun s hs => (hwb u s (Finset.mem_range.1 hs)).1
    have hHsa : IsSelfAdjoint H := hH ▸ IsSelfAdjoint.add (R := EuclideanSpace ℂ
      ((Fin D → ZMod L) → Fin d) →L[ℂ] EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) hQsa hWsa
    have hlip : ∀ l, |energyLevel H l - energyLevel (∑ u, G u) l| ≤ ‖H - ∑ u, G u‖ := fun l => by
      rw [energyLevel, energyLevel, dif_pos hHsa, dif_pos hQsa]
      exact abs_eigenvalues_sub_le _ _ _ _
    have hnorm : ‖H - ∑ u, G u‖ ≤ c₀ * ((max L₁ (4 * r) : ℕ) : ℝ) ^ D := by
      have hu : ∀ u, ‖∑' s : ℕ, V u (s + 1)‖ ≤ c₀ := fun u => by
        refine tsum_of_norm_bounded (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq)
          fun s => (hV u (s + 1) (by omega)).2.2.trans ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast
        linarith
      simp only [H, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _)
        ((le_mul_of_one_le_right (abs_nonneg ε) hc₀1).trans hεc)) ?_
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ => hu u).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Nat.cast_pow]
      gcongr
    have hi0 := energyLevel_eq_zero_of_le h hG' i (show (i : ℕ) < g by omega)
    have hj0 := energyLevel_eq_zero_of_le h hG' j (show (j : ℕ) < g by omega)
    have hli := abs_le.1 ((hlip i).trans hnorm)
    have hlj := abs_le.1 ((hlip j).trans hnorm)
    rw [hi0] at hli
    rw [hj0] at hlj
    refine le_trans (show _ ≤ 2 * (c₀ * ((max L₁ (4 * r) : ℕ) : ℝ) ^ D) by linarith) ?_
    rw [le_div_iff₀ hLk]
    refine le_trans ?_ (le_max_right _ _)
    rw [pow_add, ← mul_assoc (2 * c₀), ← mul_assoc (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg L)
      (Nat.cast_le.2 hLL.le) k) ?_
    have := zero_le_one.trans hc₀1
    positivity

/-- The common kernel of terms is that of the projections off their kernels. -/
theorem localGroundSpace_ker_orthogonal {D L d : ℕ} [NeZero L]
    (T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)) (G : (Fin D → ZMod L) →
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)) (S : Finset (Fin D → ZMod L)) :
    localGroundSpace T (fun u => (G u).kerᗮ.starProjection) S = localGroundSpace T G S := by
  simp only [localGroundSpace, ker_starProjection_ker_orthogonal]

/-- **Uniform gap stability for positive commuting terms** (Bravyi, Hastings, Michalakis). The terms
`G u` have norm at most `J` and least positive eigenvalue at least one, and the projections off
their kernels have topological order. A sum of commuting projections at each site is of this kind
(`LatticeDynamics.sum_projections_le_mul_self`). -/
theorem exists_uniformGap_of_nonneg (D d r : ℕ) (hd : 2 ≤ d) (α μ J : ℝ) (hα : 0 < α) (hμ : 0 < μ) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], 2 ≤ L → L₀ ≤ L →
      ∀ G : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
        (∀ u, 0 ≤ G u ∧ G u ≤ G u * G u ∧ ‖G u‖ ≤ J ∧
          support (G u) ⊆ (torusBall u r : Set (Fin D → ZMod L))) →
        (∀ u v, Commute (G u) (G v)) →
        ∀ Lstar : ℝ, (L : ℝ) ^ α ≤ Lstar →
        IsTopologicallyOrdered r (fun u => (G u).kerᗮ.starProjection) Lstar (torusBall · r) →
        ∀ V : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
            EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d),
          (∀ u, ∀ s ∈ Finset.Icc 1 L, IsSelfAdjoint (V u s) ∧
            support (V u s) ⊆ (torusBall u s : Set (Fin D → ZMod L)) ∧
            ‖V u s‖ ≤ Real.exp (-(μ * s))) →
          ∀ ε : ℝ, |ε| < ε₀ →
            let k := finrank ℂ (localGroundSpace (torusBall · r) G Finset.univ)
            let H := (∑ u, G u) + (ε : ℂ) • ∑ u, ∑ s ∈ Finset.Icc 1 L, V u s
            k < Fintype.card ((Fin D → ZMod L) → Fin d) ∧
              ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
                (i : ℕ) + 1 = k → (j : ℕ) = k →
                1 - C * |ε| ≤ energyLevel H j - energyLevel H i ∧
                  (|ε| ≤ 1 / (2 * C) → 1 / 2 ≤ energyLevel H j - energyLevel H i) := by
  obtain ⟨ε₀, hε₀, C, hC, L₀, h⟩ := exists_uniformGap D d r hd α μ J hα hμ
  refine ⟨ε₀, hε₀, C, hC, L₀, fun L _ hL hLL G hG hGc Lstar hLs hT V hV ε hε => ?_⟩
  rw [← localGroundSpace_ker_orthogonal (torusBall · r) G Finset.univ]
  exact h L hL hLL _ G Lstar hLs hT (fun u => ⟨ker_starProjection_ker_orthogonal (G u),
    starProjection_ker_orthogonal_le (hG u).1 (hG u).2.1, (hG u).2.2⟩) hGc V hV ε hε

end LatticeDynamics
