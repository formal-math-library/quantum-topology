/-
The representations without polar endomorphisms are an open set.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Compactness
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism

/-!
# The representations without polar endomorphisms are an open set

If a flat unitary bundle has no traceless endomorphism, other than zero, with at most simple poles
at given points, then neither have the bundles near it.

## Main results

* `LaszloVacuum.eventually_hasNoPolarEndomorphism`
-/

open Complex Set Filter Topology FlatConnection UpperHalfPlane
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful QuantumRep.SUn LaszloRoute
open FurtherProofs.LaszloSection
open scoped MatrixGroups

noncomputable section

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {L : Type*} {q : L → ℍ}

/-- The endomorphisms are conjugated along the orbits. -/
theorem IsPolarEndomorphism.exists_unitary (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {ρ : Rep g N}
    {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : IsPolarEndomorphism (mirrorMarking h) ρ.value q f)
    (γ : RelatorGroup g) : ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ,
      ∀ z ∈ offOrbits (mirrorHom h) (markedPoles q),
        f (moebius (mirrorHom h γ) z) = U * f z * star U := by
  have hP := markedPoles_subset q
  have hγ : γ ∈ Subgroup.closure (range PresentedGroup.of) :=
    PresentedGroup.closure_range_of (rels := {FreeGroup.mk (surfaceWord g)}) ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨x, rfl⟩ := hs
    refine ⟨ρ.value x, (ρ.1 (some x)).2.1, fun z hz => ?_⟩
    have h1 := (mem_offOrbits_iff hg hh ⟨z, hz.1⟩).1 hz
    rw [mirrorHom_of hg hh, ← hf.map_generator x ⟨z, hz.1⟩ h1.1 h1.2, ← moebius_coe]
  | one => exact ⟨1, one_mem _, fun z hz => by simp [moebius_one hz.1]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨U, hU, ha⟩ := ha
    obtain ⟨V, hV, hb⟩ := hb
    refine ⟨U * V, mul_mem hU hV, fun z hz => ?_⟩
    rw [map_mul, moebius_mul _ _ hz.1, ha _ (moebius_mem_offOrbits hP b hz), hb z hz, star_mul]
    simp only [mul_assoc]
  | inv a _ ha =>
    obtain ⟨U, hU, ha⟩ := ha
    refine ⟨star U, Unitary.star_mem hU, fun z hz => ?_⟩
    have h1 := ha _ (moebius_mem_offOrbits hP a⁻¹ hz)
    rw [map_inv, moebius_moebius_inv _ hz.1] at h1
    rw [map_inv, h1, star_star]
    have h2 := Matrix.mem_unitaryGroup_iff'.1 hU
    simp only [← mul_assoc, h2, one_mul]
    rw [mul_assoc, h2, mul_one]

/-- The values on an orbit have bounded quotients. -/
theorem IsPolarEndomorphism.norm_le (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {ρ : Rep g N}
    {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : IsPolarEndomorphism (mirrorMarking h) ρ.value q f)
    (γ : RelatorGroup g) {z : ℂ}
    (hz : z ∈ offOrbits (mirrorHom h) (markedPoles q)) :
    ‖fun p : Fin N × Fin N => f z p.1 p.2‖ ≤
      (N * N : ℝ) * ‖fun p : Fin N × Fin N => f (moebius (mirrorHom h γ) z) p.1 p.2‖ := by
  obtain ⟨U, hU, hfU⟩ := hf.exists_unitary hg hh γ
  have h1 : f z = star U * f (moebius (mirrorHom h γ) z) * U := by
    have h2 := Matrix.mem_unitaryGroup_iff'.1 hU
    rw [hfU z hz]
    simp only [← mul_assoc, h2, one_mul]
    rw [mul_assoc, h2, mul_one]
  set B := ‖fun p : Fin N × Fin N => f (moebius (mirrorHom h γ) z) p.1 p.2‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  rw [h1, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (N * B) fun b _ => ?_).trans_eq
    (by simp [mul_assoc]))
  rw [norm_mul, Matrix.mul_apply]
  refine (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hU b p.2)).trans
    ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun a _ => ?_).trans_eq (by simp)))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (entry_norm_bound_of_unitary (Unitary.star_mem hU) p.1 a)).trans
      (norm_le_pi_norm (fun p : Fin N × Fin N => f (moebius (mirrorHom h γ) z) p.1 p.2) (a, b))

/-- **The representations without polar endomorphisms are an open set.** -/
theorem eventually_hasNoPolarEndomorphism [Finite L] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hq : ∀ l, (q l : ℂ) ≠ Complex.I) {ρ : Rep g N}
    (h0 : HasNoPolarEndomorphism (mirrorMarking h) ρ.value q) :
    ∀ᶠ ρ' : Rep g N in 𝓝 ρ, HasNoPolarEndomorphism (mirrorMarking h) ρ'.value q := by
  by_contra hcon
  let S := {ρ' : Rep g N // ¬HasNoPolarEndomorphism (mirrorMarking h) ρ'.value q}
  have : (comap (Subtype.val : S → Rep g N) (𝓝 ρ)).NeBot :=
    comap_neBot_iff_frequently.2 ((not_eventually.1 hcon).mono fun ρ' h' => ⟨⟨ρ', h'⟩, rfl⟩)
  let u := Ultrafilter.of (comap (Subtype.val : S → Rep g N) (𝓝 ρ))
  have hu : Tendsto (Subtype.val : S → Rep g N) u (𝓝 ρ) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  have hS := fun a : S => a.2
  simp only [HasNoPolarEndomorphism, not_forall] at hS
  choose f hf z hz hzq hfz using hS
  have hP := markedPoles_subset q
  have hoff := fun z : ℍ => mem_offOrbits_iff (q := q) hg hh z
  obtain ⟨n, hnI, hnq, hn⟩ := exists_poleOrder (mirrorHom h) hq
  obtain ⟨c, F, hF, ⟨y, hy, hFy⟩, hlim, -⟩ := exists_limit (isProperCocompact_mirrorHom hg hh)
    ((finite_range _).insert _) hP hn u (fun a => (hf a).isPolarTuple hg hh hnI hnq)
    (by positivity : (0 : ℝ) ≤ N * N) (fun a γ z hz => (hf a).norm_le hg hh γ hz)
    fun a => ⟨z a, (hoff _).2 ⟨hz a, hzq a⟩, fun e => hfz a <| Matrix.ext fun i j =>
      congrFun e (i, j)⟩
  have hlim' : ∀ z ∈ offOrbits (mirrorHom h) (markedPoles q), Tendsto (fun a => c a • f a z) u
      (𝓝 (Matrix.of fun i j => F z (i, j))) := fun z hz =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 (hlim z hz) (i, j)
  have hG : IsPolarEndomorphism (mirrorMarking h) ρ.value q
      fun z => Matrix.of fun i j => F z (i, j) := by
    refine ⟨fun z hz hzq i j => hF.differentiableAt z ((hoff z).2 ⟨hz, hzq⟩) (i, j),
      fun x z hz hzq => ?_, fun z hz hzq => ?_, fun i j => ?_, fun l i j => ?_⟩
    · have h1 := (hoff z).2 ⟨hz, hzq⟩
      have h2 := moebius_mem_offOrbits hP (PresentedGroup.of x) h1
      rw [mirrorHom_of hg hh, moebius_coe] at h2
      have h3 : Tendsto (fun a : S => Rep.value a.1 x) u (𝓝 (Rep.value ρ x)) :=
        (Continuous.tendsto (continuous_subtype_val.comp ((continuous_apply (some x)).comp
          continuous_subtype_val) : Continuous fun ρ : Rep g N => ρ.value x) ρ).comp hu
      refine tendsto_nhds_unique (hlim' _ h2)
        (((h3.mul (hlim' _ h1)).mul h3.star).congr fun a => ?_)
      rw [(hf a).map_generator x z hz hzq, mul_smul_comm, smul_mul_assoc]
    · refine tendsto_nhds_unique ((Continuous.matrix_trace continuous_id).continuousAt.tendsto.comp
        (hlim' _ ((hoff z).2 ⟨hz, hzq⟩))) (tendsto_const_nhds.congr fun a => ?_)
      exact ((Matrix.trace_smul _ _).trans (by rw [(hf a).trace_eq_zero z hz hzq, smul_zero])).symm
    · obtain ⟨b, hb, hFb⟩ := hF.exists_analyticAt Complex.I (Or.inl rfl) (i, j)
      refine ⟨fun s => b (Complex.I + s), hb.comp_of_eq (by fun_prop) (add_zero _), ?_⟩
      rw [← map_I_add_nhdsNE, eventually_map] at hFb
      exact hFb.mono fun s hs => by simpa only [hnI, pow_zero, one_mul, Matrix.of_apply] using hs
    · obtain ⟨b, hb, hFb⟩ := hF.exists_analyticAt (q l) (Or.inr ⟨l, rfl⟩) (i, j)
      exact ⟨b, hb, hFb.mono fun z hz => by
        simpa only [hnq, pow_one, Matrix.of_apply] using hz⟩
  have h1 := (hoff ⟨y, hy.1⟩).1 hy
  exact hFy (funext fun p => congrFun (congrFun (h0 _ hG ⟨y, hy.1⟩ h1.1 h1.2) p.1) p.2)

end LaszloVacuum

end
