/-
Solutions of quadratic systems of Dirac type in dimension four gain derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Derivative
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.LocalClass

/-!
# The gain of derivatives in dimension four

Let `v` be a function such that locally square integrable weak solutions of the linear system
`∑ k, γ k (e k f) + B v f = k` are locally of class `L²_1`.  Then weak solutions are as regular as
`v` and the right side allow, and if `v` itself solves a quadratic system with derivative `B v`, it
is smooth.

## Main results

* `FurtherProofs.PropertyP.exists_isWeakSolution_smul`: cutting weak solutions off.
* `FurtherProofs.PropertyP.memLocFrameL2Sobolev_one_of_forall`: the assumption follows from its
  form for functions on the whole manifold.
* `FurtherProofs.PropertyP.memLocFrameL2Sobolev_succ_of_isWeakSolution`: linear systems.
* `FurtherProofs.PropertyP.memLocFrameL2Sobolev_succ_of_quadratic`,
  `FurtherProofs.PropertyP.memLocFrameL2Sobolev_of_quadratic`: quadratic systems.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {Z : M → V →L[ℝ] W} {B : V →L[ℝ] V →L[ℝ] W} {v : M → V}

/-- The commutator of a system of first order with a field of the frame. -/
private theorem memLocFrameL2Sobolev_commutator (γ : ι → V →L[ℝ] W) {k : ℕ} {g : ι → M → V}
    (hg : ∀ l, MemLocFrameL2Sobolev he k (g l)) (j : ι) :
    MemLocFrameL2Sobolev he k
      fun x => ∑ k, γ k (∑ l, structureFunction he k j l x • g l x) := by
  have := FiniteDimensional.complete ℝ E
  refine memLocFrameL2Sobolev_sum _ fun i _ => (memLocFrameL2Sobolev_sum _ fun l _ => ?_).clm_comp _
  exact (hg l).clm_field (A := fun x => structureFunction he i j l x • ContinuousLinearMap.id ℝ V)
    ((contMDiff_structureFunction he i j l).smul contMDiff_const)

/-- **Cutting weak solutions off.** -/
theorem exists_isWeakSolution_smul (hv : MemLocFrameL2Sobolev he 0 v) {f : M → V} {κ : M → W}
    (hf : MemLocFrameL2Sobolev he 0 f) (hκ : MemLocFrameL2Sobolev he 0 κ)
    (h : IsWeakSolution he γ f fun x => κ x - B (v x) (f x)) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ k : M → W, MemLp k 2 (frameVolume e) ∧ (∀ x ∉ tsupport θ, k x = 0) ∧
      IsWeakSolution he γ (fun x => θ x • f x) fun x => k x - B (v x) (θ x • f x) := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  refine ⟨fun x => θ x • κ x + ∑ k, frameDeriv e k θ x • γ k (f x), (hκ θ hθ hθc).memLp.add
    (memLp_finsetSum _ fun k _ => (hf.clm_comp (γ k) _ (contMDiff_frameDeriv (hei k) hθ)
      (hasCompactSupport_frameDeriv e k hθc)).memLp), fun x hx => ?_,
    (h.smul hf.locallyIntegrable (hκ.locallyIntegrable.sub (locallyIntegrable_bilin B hv hf))
      hθ).congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)⟩
  · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
  · simp only [smul_sub, map_smul]
    abel

/-- If square integrable weak solutions on the whole manifold are of class `L²_1`, this is true
locally. -/
theorem memLocFrameL2Sobolev_one_of_forall
    (hreg : ∀ (f : M → V) (k : M → W), MemLp f 2 (frameVolume e) → MemLp k 2 (frameVolume e) →
      IsWeakSolution he γ f (fun x => k x - B (v x) (f x)) → MemFrameL2Sobolev he 1 f)
    (hv : MemLocFrameL2Sobolev he 0 v) (f : M → V) (κ : M → W) (hf : MemLocFrameL2Sobolev he 0 f)
    (hκ : MemLocFrameL2Sobolev he 0 κ)
    (h : IsWeakSolution he γ f fun x => κ x - B (v x) (f x)) : MemLocFrameL2Sobolev he 1 f :=
  fun _ hθ hθc =>
    have ⟨_, hk, _, hk'⟩ := exists_isWeakSolution_smul hv hf hκ h hθ hθc
    hreg _ _ (hf _ hθ hθc).memLp hk hk'

variable (hE : finrank ℝ E = 4) (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
  (hreg : ∀ (f : M → V) (κ : M → W), MemLocFrameL2Sobolev he 0 f → MemLocFrameL2Sobolev he 0 κ →
    IsWeakSolution he γ f (fun x => κ x - B (v x) (f x)) → MemLocFrameL2Sobolev he 1 f)

include hE hZ hreg

/-- **The gain for linear systems.**  If `v` is locally of class `L²_{k+1}` and the right side of
class `L²_k`, locally square integrable weak solutions are locally of class `L²_{k+1}`. -/
theorem memLocFrameL2Sobolev_succ_of_isWeakSolution {k : ℕ}
    (hv : MemLocFrameL2Sobolev he (k + 1) v) {f : M → V} {κ : M → W}
    (hf : MemLocFrameL2Sobolev he 0 f) (hκ : MemLocFrameL2Sobolev he k κ)
    (h : IsWeakSolution he γ f fun x => κ x - (Z x (f x) + B (v x) (f x))) :
    MemLocFrameL2Sobolev he (k + 1) f := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hv0 : MemLocFrameL2Sobolev he 0 v := memLocFrameL2Sobolev_of_le hv (Nat.zero_le _)
  induction k generalizing f κ with
  | zero =>
    refine hreg _ _ hf (hκ.sub (hf.clm_field hZ)) (h.congr (ae_eq_refl _) (ae_of_all _ fun x => ?_))
    exact (sub_sub _ _ _).symm
  | succ k ih =>
    have hfi := hf.locallyIntegrable
    have hRi := hκ.locallyIntegrable.sub ((hf.clm_field hZ).locallyIntegrable.add
      (locallyIntegrable_bilin B hv0 hf))
    have hfk := ih hv.of_succ hf hκ.of_succ h
    obtain ⟨g, hg⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le hfk (by omega))
    obtain ⟨v', hv'⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le hv (by omega))
    obtain ⟨κ', hκ'⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le hκ (by omega))
    have hgk : ∀ l, MemLocFrameL2Sobolev he k (g l) := fun l =>
      hfk.of_isWeakFrameDeriv (hg.isWeakFrameDeriv l)
    refine MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv hf hfi hg.isWeakFrameDeriv fun j => ?_
    have hR := (isWeakSolution_of_isWeakFrameDeriv γ hfi hg.isWeakFrameDeriv).ae_eq h
      (memLocFrameL2Sobolev_sum _ fun l _ => (hgk l).clm_comp (γ l)).locallyIntegrable hRi
    have hR' : IsWeakFrameDeriv he j (fun x => κ x - (Z x (f x) + B (v x) (f x))) fun x => κ' j x -
        ((Z x (g j x) + frameDeriv e j Z x (f x)) + (B (v' j x) (f x) + B (v x) (g j x))) := by
      simpa only [neg_one_smul, ← sub_eq_add_neg] using (hκ'.isWeakFrameDeriv j).add
        ((((hg.isWeakFrameDeriv j).clm_field hZ hfi).add
          (hv'.isWeakFrameDeriv_bilin B hg j)).const_smul (-1))
    refine ih hv.of_succ (κ := fun x => κ' j x - (frameDeriv e j Z x (f x) + B (v' j x) (f x)) +
        ∑ k, γ k (∑ l, structureFunction he k j l x • g l x))
      (memLocFrameL2Sobolev_of_le (hgk j) (Nat.zero_le k)) ?_
      ((hg.isWeakSolution_deriv hR hR').congr (ae_eq_refl _) (ae_of_all _ fun x => ?_))
    · exact ((hκ.of_isWeakFrameDeriv (hκ'.isWeakFrameDeriv j)).sub
        ((hfk.of_succ.clm_field (contMDiff_frameDeriv (hei j) hZ)).add
          (memLocFrameL2Sobolev_bilin hE B (hv.of_isWeakFrameDeriv (hv'.isWeakFrameDeriv j))
            hfk))).add
            (memLocFrameL2Sobolev_commutator γ hgk j)
    · abel_nf

/-- **The gain for quadratic systems.**  A solution of class `L²_{k+1}` of
`∑ k, γ k (e k v) + Z v + q v v = κ` is of class `L²_{k+2}`, if `κ` is of class `L²_{k+1}`. -/
theorem memLocFrameL2Sobolev_succ_of_quadratic {q : V →L[ℝ] V →L[ℝ] W}
    (hq : ∀ x y, B x y = q x y + q y x) {v' : ι → M → V} (hv : IsLocalJet he v v') {κ : M → W}
    (heq : (fun x => ∑ k, γ k (v' k x)) =ᵐ[frameVolume e]
      fun x => κ x - (Z x (v x) + q (v x) (v x))) {k : ℕ}
    (hvk : MemLocFrameL2Sobolev he (k + 1) v) (hκ : MemLocFrameL2Sobolev he (k + 1) κ) :
    MemLocFrameL2Sobolev he (k + 2) v := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  obtain ⟨κ', hκ'⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le hκ (by omega))
  have hv' : ∀ l, MemLocFrameL2Sobolev he k (v' l) := fun l =>
    hvk.of_isWeakFrameDeriv (hv.isWeakFrameDeriv l)
  have hvi := hvk.locallyIntegrable
  refine MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv
    (memLocFrameL2Sobolev_of_le hvk (Nat.zero_le _)) hvi hv.isWeakFrameDeriv fun j => ?_
  have hR' : IsWeakFrameDeriv he j (fun x => κ x - (Z x (v x) + q (v x) (v x))) fun x => κ' j x -
      ((Z x (v' j x) + frameDeriv e j Z x (v x)) + (q (v' j x) (v x) + q (v x) (v' j x))) := by
    simpa only [neg_one_smul, ← sub_eq_add_neg] using (hκ'.isWeakFrameDeriv j).add
      ((((hv.isWeakFrameDeriv j).clm_field hZ hvi).add
        (hv.isWeakFrameDeriv_bilin q hv j)).const_smul (-1))
  refine memLocFrameL2Sobolev_succ_of_isWeakSolution hE hZ hreg hvk
    (κ := fun x => κ' j x - frameDeriv e j Z x (v x) +
      ∑ k, γ k (∑ l, structureFunction he k j l x • v' l x))
    (memLocFrameL2Sobolev_of_le (hv' j) (Nat.zero_le k))
    (((hκ.of_isWeakFrameDeriv (hκ'.isWeakFrameDeriv j)).sub
      (hvk.of_succ.clm_field (contMDiff_frameDeriv (hei j) hZ))).add
        (memLocFrameL2Sobolev_commutator γ hv' j))
    ((hv.isWeakSolution_deriv heq hR').congr (ae_eq_refl _) (ae_of_all _ fun x => ?_))
  simp only [hq]
  abel

/-- A solution of class `L²_1` of a quadratic system is of every class, if the right side is as
regular as the solution. -/
theorem memLocFrameL2Sobolev_of_quadratic {q : V →L[ℝ] V →L[ℝ] W}
    (hq : ∀ x y, B x y = q x y + q y x) {v' : ι → M → V} (hv : IsLocalJet he v v') {κ : M → W}
    (hκ : ∀ k, MemLocFrameL2Sobolev he (k + 1) v → MemLocFrameL2Sobolev he (k + 1) κ)
    (heq : (fun x => ∑ k, γ k (v' k x)) =ᵐ[frameVolume e]
      fun x => κ x - (Z x (v x) + q (v x) (v x))) (k : ℕ) :
    MemLocFrameL2Sobolev he (k + 1) v := by
  induction k with
  | zero => exact fun θ hθ hθc =>
      have h := hv.cut hθ hθc
      ⟨h.1, _, fun i => ⟨h.2.2 i, h.2.1 i⟩⟩
  | succ k ih => exact memLocFrameL2Sobolev_succ_of_quadratic hE hZ hreg hq hv heq ih (hκ k ih)

end FurtherProofs.PropertyP
