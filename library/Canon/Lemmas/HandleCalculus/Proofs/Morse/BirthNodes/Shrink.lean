/-
Shrinking the boxes and tubes of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shrinking the tubes of a node

Replacing the second coordinate `y` of the boxes of a node by `l • y`, `0 < l ≤ 1`, gives a node of
the same field whose tubes are the old ones in the coordinate `shrinkDisc l w`; it is a tube
isotopy.  For `l < 1` the closure of a new tube lies in a compact part of an old one.

## Main definitions

* `HandleCalculus.Cerf.shrinkDisc l`: scaling by `l` read through `squash`.
* `HandleCalculus.Cerf.Node.shrink N l`: the node with the shrunk tubes.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.shrink`: it is a node of the same field.
* `HandleCalculus.Cerf.Node.isMove_shrink`: it is one move away.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- Scaling the open unit disc by `l`, read in the plane which `squash` maps onto the disc. -/
def shrinkDisc (l : ℝ) (w : ℂ) : ℂ := (l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2)) • w

variable {l : ℝ} {w : ℂ}

/-- The root in `shrinkDisc` is of a positive number. -/
theorem shrink_denominator_pos (h : l ^ 2 ≤ 1) (w : ℂ) : 0 < 1 + (1 - l ^ 2) * ‖w‖ ^ 2 := by
  have := mul_nonneg (sub_nonneg.2 h) (sq_nonneg ‖w‖)
  linarith

/-- Shrinking is scaling of the squashed disc. -/
theorem squash_shrinkDisc (h : l ^ 2 ≤ 1) (w : ℂ) : squash (shrinkDisc l w) = l • squash w := by
  have hD := shrink_denominator_pos h w
  have h1 : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have e : 1 + ‖shrinkDisc l w‖ ^ 2 = (1 + ‖w‖ ^ 2) / (1 + (1 - l ^ 2) * ‖w‖ ^ 2) := by
    rw [shrinkDisc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hD.le]
    field_simp
    ring
  rw [squash, e, shrinkDisc, squash, smul_smul, smul_smul, Real.sqrt_div h1.le, inv_div]
  congr 1
  have := (Real.sqrt_pos.2 hD).ne'
  have := (Real.sqrt_pos.2 h1).ne'
  field_simp

/-- A smooth left inverse of `shrinkDisc`. -/
theorem shrinkDisc_leftInverse (hl : 0 < l) (h : l ≤ 1) (w : ℂ) :
    0 < l ^ 2 - (1 - l ^ 2) * ‖shrinkDisc l w‖ ^ 2 ∧
      (Real.sqrt (l ^ 2 - (1 - l ^ 2) * ‖shrinkDisc l w‖ ^ 2))⁻¹ • shrinkDisc l w = w := by
  have h2 : l ^ 2 ≤ 1 := pow_le_one₀ hl.le h
  have hD := shrink_denominator_pos h2 w
  have hr := Real.sqrt_pos.2 hD
  have e : l ^ 2 - (1 - l ^ 2) * ‖shrinkDisc l w‖ ^ 2 =
      (l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2)) ^ 2 := by
    rw [shrinkDisc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hD.le]
    field_simp
    ring
  refine ⟨e ▸ pow_pos (div_pos hl hr) 2, ?_⟩
  rw [e, Real.sqrt_sq (div_pos hl hr).le, shrinkDisc, smul_smul, inv_mul_cancel₀, one_smul]
  exact (div_pos hl hr).ne'

/-- Shrinking is injective. -/
theorem shrinkDisc_injective (hl : 0 < l) (h : l ≤ 1) : Injective (shrinkDisc l) := fun w w' e => by
  rw [← (shrinkDisc_leftInverse hl h w).2, ← (shrinkDisc_leftInverse hl h w').2, e]

/-- Shrinking is smooth in the factor and the point together. -/
theorem contDiffAt_shrinkDisc {q : ℝ × ℂ} (h : q.1 ^ 2 ≤ 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => shrinkDisc p.1 p.2) q := by
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => 1 + (1 - p.1 ^ 2) * ‖p.2‖ ^ 2) q :=
    contDiffAt_const.add ((contDiffAt_const.sub (contDiffAt_fst.pow 2)).mul
      (contDiffAt_snd.norm_sq ℝ))
  exact (contDiffAt_fst.div (hd.sqrt (shrink_denominator_pos h q.2).ne')
    (Real.sqrt_pos.2 (shrink_denominator_pos h q.2)).ne').smul contDiffAt_snd

/-- Shrinking is smooth. -/
theorem contDiff_shrinkDisc (hl : 0 ≤ l) (h : l ≤ 1) : ContDiff ℝ ∞ (shrinkDisc l) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    (contDiffAt_shrinkDisc (q := (l, _)) (pow_le_one₀ hl h)).comp _
      (contDiffAt_const.prodMk contDiffAt_id)

/-- The shrinking has the factor as derivative at zero. -/
theorem hasFDerivAt_shrinkDisc_zero (l : ℝ) :
    HasFDerivAt (shrinkDisc l) (l • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2)) 0 := by
    have h : ContDiffAt ℝ 1 (fun w : ℂ => 1 + (1 - l ^ 2) * ‖w‖ ^ 2) 0 :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ))
    exact ((contDiffAt_const.div (h.sqrt (by simp)) (by simp))).differentiableAt one_ne_zero
  refine (hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
  ext v
  simp

/-- Shrinking is immersed. -/
theorem fderiv_shrinkDisc_injective (hl : 0 < l) (h : l ≤ 1) (w : ℂ) :
    Injective (fderiv ℝ (shrinkDisc l) w) := by
  set g : ℂ → ℂ := fun v => (Real.sqrt (l ^ 2 - (1 - l ^ 2) * ‖v‖ ^ 2))⁻¹ • v
  have hpos := (shrinkDisc_leftInverse hl h w).1
  have hg : DifferentiableAt ℝ g (shrinkDisc l w) := by
    have hq : ContDiffAt ℝ 1 (fun v : ℂ => l ^ 2 - (1 - l ^ 2) * ‖v‖ ^ 2) (shrinkDisc l w) :=
      contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_id).norm_sq ℝ))
    exact (((hq.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_id).differentiableAt
      one_ne_zero
  have e := ((hg.hasFDerivAt.comp w
    ((contDiff_shrinkDisc hl.le h).differentiable (by simp) w).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ((shrinkDisc_leftInverse hl h v).2).symm)).unique
      (hasFDerivAt_id w)
  exact fun u v huv => by
    have := congrArg (fderiv ℝ g (shrinkDisc l w)) huv
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, e] at this

/-- Shrinking keeps the unit factor fixed. -/
theorem shrinkDisc_one (w : ℂ) : shrinkDisc 1 w = w := by simp [shrinkDisc]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube system read in another immersed, injective normal coordinate which does not depend on
the angle is one. -/
theorem IsTubeSystem.comp_normal (hT : IsTubeSystem S T) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hinj : Injective g) (hd : ∀ w, Injective (fderiv ℝ g w)) :
    IsTubeSystem S fun i p => T i (p.1, g p.2) where
  contMDiff i := (hT.contMDiff i).comp
    (contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd))
  periodic i t w := hT.periodic i t (g w)
  mfderiv_injective i p := by
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun q : ℝ × ℂ => (q.1, g q.2)) p :=
      (contMDiff_fst.prodMk (hg.contMDiff.comp contMDiff_snd)).mdifferentiableAt
        (n := ∞) (by simp)
    have e : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun q => T i (q.1, g q.2)) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (p.1, g p.2)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
            (fun q : ℝ × ℂ => (q.1, g q.2)) p) :=
      mfderiv_comp p ((hT.contMDiff i).mdifferentiableAt (by simp)) h1
    rw [e, ContinuousLinearMap.coe_comp]
    refine (hT.mfderiv_injective i (p.1, g p.2)).comp ?_
    have h2 := mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun q : ℝ × ℂ => (q.1, g q.2)) (x := p)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, g q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g p.2)) p :=
      (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap p (hg.differentiable (by simp) p.2).hasFDerivAt
    rw [h3.fderiv] at h2
    rw [h2]
    exact (injective_id (α := ℝ)).prodMap (hd p.2)
  injective i j s t w w' h := by
    obtain ⟨rfl, hw, hk⟩ := hT.injective i j s t (g w) (g w') h
    exact ⟨rfl, hinj hw, hk⟩
  mem i p := hT.mem i _

/-- The node with the tubes shrunk by `l`. -/
def Node.shrink (N : Node M) (l : ℝ) : Node M where
  cut := N.cut
  count := N.count
  tube i p := N.tube i (p.1, shrinkDisc l p.2)

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N : Node M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A box with the second coordinate scaled down is a box. -/
theorem isFlowBox_scale {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) (hl : 0 < l) (h : l ≤ 1) :
    IsFlowBox φ fun p => c (p.1, l • p.2) := by
  let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne'))
  have hm : ∀ p ∈ boxDomain, L p ∈ (boxDomain : Set (ℂ × ℂ)) := fun p hp => ⟨hp.1, by
    show ‖l • p.2‖ < 2
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt hp.2⟩
  refine ⟨fun p hp => ?_, hc.injOn.comp L.injective.injOn fun p hp => hm p hp, fun p hp t ht => ?_⟩
  · exact (L.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 4) (P := M) (g := c)
      (hg := hc.isLocalDiffeomorphAt _ (hm p hp))
  · have e : boxFlow t (L p) = L (boxFlow t p) :=
      Prod.ext rfl (smul_comm (Real.exp t) l p.2)
    show φ t (c (L p)) = c (L (boxFlow t p))
    rw [hc.flow_eq _ (hm p hp) t (e ▸ hm _ ht), e]

/-- The shrunk node is a node of the same field. -/
theorem IsFieldNode.shrink (hN : IsFieldNode X φ N) (hl : 0 < l) (h : l ≤ 1) :
    IsFieldNode X φ (N.shrink l) := by
  obtain ⟨c, hc, hdis, hcen, hside⟩ := hN.exists_boxes
  refine ⟨hN.contMDiff_field, hN.isFlow, hN.isLinearZero, hN.isFlowCut, hN.neg_iff,
    hN.noConnection, hN.isTubeSystem.comp_normal (contDiff_shrinkDisc hl.le h)
      (shrinkDisc_injective hl h) (fderiv_shrinkDisc_injective hl h),
    fun i p => c i (p.1, l • p.2), fun i => isFlowBox_scale (hc i) hl h, fun i j hij => ?_,
    fun p => (hcen p).trans (exists_congr fun i => by
      simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero]), fun i s w => ?_⟩
  · have : ∀ k, (fun p => c k (p.1, l • p.2)) '' boxDomain ⊆ c k '' boxDomain := fun k => by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1, l • p.2), ⟨hp.1, ?_⟩, rfl⟩
      show ‖l • p.2‖ < 2
      rw [norm_smul, Real.norm_of_nonneg hl.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt hp.2
    exact (hdis hij).mono (this i) (this j)
  · obtain ⟨t, ht⟩ := hside i s (shrinkDisc l w)
    rw [squash_shrinkDisc (pow_le_one₀ hl.le h)] at ht
    exact ⟨t, ht⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Shrinking the tubes of a regular node is an isotopy. -/
theorem Node.isTubeIsotopy_shrink (hN : N.IsRegular) (hl : 0 < l) (h : l ≤ 1) :
    N.IsTubeIsotopy (N.shrink l) := by
  set ρ : ℝ → ℝ := fun u => 1 - (1 - l) * Real.smoothTransition u
  have hρ : ∀ u, 0 < ρ u ∧ ρ u ≤ 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [ρ] <;> nlinarith
  have hρs : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hT : ∀ u, IsTubeSystem N.level fun i p => N.tube i (p.1, shrinkDisc (ρ u) p.2) := fun u =>
    hN.isTubeSystem.comp_normal (contDiff_shrinkDisc (hρ u).1.le (hρ u).2)
      (shrinkDisc_injective (hρ u).1 (hρ u).2) (fderiv_shrinkDisc_injective (hρ u).1 (hρ u).2)
  refine ⟨rfl, rfl, Equiv.refl _, fun u i p => N.tube i (p.1, shrinkDisc (ρ u) p.2),
    fun i => ?_, hT, ?_, fun i => ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℝ × ℂ => shrinkDisc (ρ q.1) q.2.2 := fun q =>
      (contDiffAt_shrinkDisc (q := (ρ q.1, q.2.2))
        (pow_le_one₀ (hρ q.1).1.le (hρ q.1).2)).contMDiffAt.comp q
          ((hρs.contMDiff.comp contMDiff_fst).prodMk_space
            (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
    exact (hN.isTubeSystem.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk h2)
  · funext i p
    simp [ρ, shrinkDisc_one]
  · funext p
    simp [ρ, Node.shrink]; rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- Shrinking the tubes of a regular node is one move which is no birth. -/
theorem Node.isKeptMove_shrink (hN : N.IsRegular) (hl : 0 < l) (h : l ≤ 1) :
    N.IsKeptMove (N.shrink l) :=
  ⟨hN, ⟨hN.contMDiff_cut, hN.mfderiv_ne_zero, hN.isTubeSystem.comp_normal
    (contDiff_shrinkDisc hl.le h) (shrinkDisc_injective hl h) (fderiv_shrinkDisc_injective hl h)⟩,
    .inr (.inl (Node.isTubeIsotopy_shrink hN hl h))⟩

/-- Shrinking the tubes of a regular node is one move. -/
theorem Node.isMove_shrink (hN : N.IsRegular) (hl : 0 < l) (h : l ≤ 1) :
    N.IsMove (N.shrink l) :=
  (Node.isKeptMove_shrink hN hl h).isMove

end HandleCalculus.Cerf

end
