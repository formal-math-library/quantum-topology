import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Submanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterMatrices
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreMap

/-!
# The tangent spaces of the sphere bundles for three close points

The bundles of spheres over the two segments between the points `-η`, `0` and `η` meet in the core.

## Main definitions

* `SeidelSmith.upperBlock`, `SeidelSmith.lowerBlock`: the mixed blocks of the matrix coordinate.

## Main results

* `SeidelSmith.IsClusterRegion.fderiv_of_mem_tangent`: the tangent vectors at the core.
* `SeidelSmith.IsClusterRegion.tangent_inf_tangent`: the two bundles are transverse.
* `SeidelSmith.IsClusterRegion.I_smul_mem_tangent`: the spheres of one of them at the core are
  carried to those of the other by multiplication with `√-1`.
-/

open EmbeddedKahler Function Matrix FurtherProofs.SeidelSmith Set SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov (fderiv_apply_eq_of_eqOn fderiv_mem_tangent)
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {A B : Set (Slice n)} {O : Set (Slice (n + 1))}
  {G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ} {Q : Slice n} {ε η : ℝ}

/-- The upper mixed block of the matrix coordinate. -/
def upperBlock (i : Fin n) (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ)
    (y : Slice (n + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  coreProjection i (G y).1 * (G y).2 * (1 - coreProjection i (G y).1)

/-- The lower mixed block of the matrix coordinate. -/
def lowerBlock (i : Fin n) (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ)
    (y : Slice (n + 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - coreProjection i (G y).1) * (G y).2 * coreProjection i (G y).1

/-- Maps that agree on a set have the same derivatives along it. -/
theorem lineDeriv_eq_of_eqOn {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set E} {f g : E → V} {y w : E} {f' g' : V}
    (hw : w ∈ tangent S y) (hy : y ∈ S) (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (h : EqOn f g S) (hf' : HasDerivAt (fun t : ℝ => f (y + t • w)) f' 0)
    (hg' : HasDerivAt (fun t : ℝ => g (y + t • w)) g' 0) : f' = g' := by
  rw [← (hf.hasFDerivAt.hasLineDerivAt w).unique hf',
    ← (hg.hasFDerivAt.hasLineDerivAt w).unique hg']
  exact fderiv_apply_eq_of_eqOn hf hg h hy hw

/-- A vector from its coordinates. -/
theorem IsClusterRegion.fderiv_coreChart (h : IsClusterRegion i O G) {y : Slice (n + 1)}
    (hO : y ∈ O) (w : Slice (n + 1)) : fderiv ℝ (coreChart i) (G y)
      (fderiv ℝ (fun y => (G y).1) y w, fderiv ℝ (fun y => (G y).2) y w) = w := by
  have h1 := h.isOpen.mem_nhds hO
  have hG : DifferentiableAt ℝ G y := (h.contDiffOn.contDiffAt h1).differentiableAt (by simp)
  have h2 : HasFDerivAt (coreChart i ∘ G) ((fderiv ℝ (coreChart i) (G y)).comp (fderiv ℝ G y)) y :=
    ((((contDiff_coreChart i).differentiable (by simp)).restrictScalars ℝ _).hasFDerivAt).comp y
      hG.hasFDerivAt
  have h3 := h2.unique ((hasFDerivAt_id y).congr_of_eventuallyEq
    (Filter.mem_of_superset h1 fun z hz => h.coreChart_apply z hz))
  have h4 : fderiv ℝ G y w = (fderiv ℝ (fun y => (G y).1) y w, fderiv ℝ (fun y => (G y).2) y w) :=
    congrArg (· w) (hG.fst.fderiv_prodMk hG.snd)
  rw [← h4]
  exact congrArg (· w) h3

/-- **The tangent spaces of the sphere bundles** at the core: the mixed blocks are adjoint to each
other, up to the sign `ε`, and with the point of the smaller slice they determine the vector. -/
theorem IsClusterRegion.fderiv_of_mem_tangent (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η)
    (hA : A ⊆ fibre n (withPoint i 0)) (hK : LiesInRegion i O G ε η A) (hQ : Q ∈ A)
    {w : Slice (n + 1)} (hw : w ∈ tangent (clusterSphere i ε η A) (clusterCore i η Q)) :
    fderiv ℝ (fun y => (G y).1) (clusterCore i η Q) w ∈ tangent A Q ∧
      fderiv ℝ (lowerBlock i G) (clusterCore i η Q) w =
        ε • blockAdjoint (coreProjection i Q) (fderiv ℝ (upperBlock i G) (clusterCore i η Q) w) ∧
      coreProjection i Q * fderiv ℝ (upperBlock i G) (clusterCore i η Q) w *
        (1 - coreProjection i Q) = fderiv ℝ (upperBlock i G) (clusterCore i η Q) w ∧
      (fderiv ℝ (fun y => (G y).1) (clusterCore i η Q) w = 0 →
        fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q)
          (0, fderiv ℝ (upperBlock i G) (clusterCore i η Q) w +
            fderiv ℝ (lowerBlock i G) (clusterCore i η Q) w) = w) := by
  have hS : clusterCore i η Q ∈ clusterSphere i ε η A :=
    clusterCore_mem ε hη.le hQ
  have hO := (hK _ hS).1
  have h0 := h.apply_clusterCore hi hη.ne' hη' (hA hQ) hO
  obtain ⟨y, hy⟩ : ∃ y, y = clusterCore i η Q := ⟨_, rfl⟩
  rw [← hy] at hw hS hO h0 ⊢
  have hG : DifferentiableAt ℝ G y :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hO)).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun y => (G y).1) y := hG.fst
  have hm : DifferentiableAt ℝ (fun y => (G y).2) y := hG.snd
  have hp' : DifferentiableAt ℝ (coreProjection i) (G y).1 :=
    ((contDiff_coreProjection i).differentiable (by simp)).restrictScalars ℝ _
  have hp : DifferentiableAt ℝ (fun y => coreProjection i (G y).1) y :=
    DifferentiableAt.comp (g := coreProjection i) y hp' h1
  have hu : DifferentiableAt ℝ (upperBlock i G) y := (hp.mul hm).mul (hp.const_sub 1)
  have hl : DifferentiableAt ℝ (lowerBlock i G) y := ((hp.const_sub 1).mul hm).mul hp
  have hs : DifferentiableAt ℝ (fun y => splitMetric 1 (coreProjection i (G y).1)) y :=
    ((contDiff_splitMetric.comp (contDiff_prodMk_right 1)).differentiable (by simp) _).comp y hp
  let τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := (traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  obtain ⟨a, haτ⟩ : ∃ a : Slice (n + 1) → ℂ,
    a = fun y => τ ((1 - coreProjection i (G y).1) * (G y).2) := ⟨_, rfl⟩
  have ha : DifferentiableAt ℝ a y :=
    haτ ▸ τ.differentiableAt.comp y ((hp.const_sub 1).mul hm)
  have dp := hp.hasFDerivAt.hasLineDerivAt w
  have dm := hm.hasFDerivAt.hasLineDerivAt w
  have du := hu.hasFDerivAt.hasLineDerivAt w
  have dl := hl.hasFDerivAt.hasLineDerivAt w
  have ds := hs.hasFDerivAt.hasLineDerivAt w
  have da := ha.hasFDerivAt.hasLineDerivAt w
  have hP : ∀ z ∈ clusterSphere i ε η A, (coreProjection i (G z).1).trace = 1 ∧
      (coreProjection i (G z).1).det = 0 := fun z hz => coreProjection_spec hi (hA (hK z hz).2.1)
  have hP0 := mul_self_of_trace_eq_one (hP y hS).1 (hP y hS).2
  have u0 : upperBlock i G y = 0 := by
    rw [upperBlock, h0] at *
    simp [hP0, mul_one_sub_self hP0]
  have l0 : lowerBlock i G y = 0 := by
    rw [lowerBlock, h0] at *
    simp [one_sub_mul_self hP0]
  have a0 : a y = 0 := by
    rw [h0] at hP0
    simp only [haτ, h0]
    rw [Matrix.mul_smul, one_sub_mul_self hP0, smul_zero, map_zero]
  refine ⟨?_, ?_, ?_, fun hw0 => ?_⟩
  · have e1 := fderiv_mem_tangent h1 (fun z hz => (hK z hz).2.1) hw
    rwa [h0] at e1
  · have e1 : EqOn (fun z => splitMetric 1 (coreProjection i (G z).1) * lowerBlock i G z)
        (fun z => ε • ((upperBlock i G z)ᴴ * splitMetric 1 (coreProjection i (G z).1)))
        (clusterSphere i ε η A) := fun z hz => by
      obtain ⟨a, -, -, -, e1, -⟩ := (hK z hz).2.2.blocks (hP z hz).1 (hP z hz).2
      change _ * ((1 - coreProjection i (G z).1) * (G z).2 * coreProjection i (G z).1) = _
      rw [e1, blockAdjoint_eq, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        splitMetric_mul_inv, Matrix.one_mul]
      rfl
    have e2 := lineDeriv_eq_of_eqOn hw hS (hs.mul hl) ((hu.star.mul hs).const_smul ε) e1
      (HasDerivAt.mul ds dl) ((HasDerivAt.mul (HasDerivAt.star du) ds).const_smul ε)
    simp only [zero_smul, add_zero, u0, l0, mul_zero, zero_mul, star_zero, zero_add, h0] at e2
    have e3 : IsUnit (splitMetric 1 (coreProjection i Q)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (posDef_splitMetric one_pos _).isUnit
    refine (Matrix.nonsing_inv_mul_cancel_left _ _ e3).symm.trans ((congrArg _ e2).trans
      ((Matrix.mul_smul _ _ _).trans ?_))
    rw [blockAdjoint_eq, Matrix.mul_assoc]
    rfl
  · have e1 : EqOn (fun z => coreProjection i (G z).1 * upperBlock i G z *
        (1 - coreProjection i (G z).1)) (upperBlock i G) (clusterSphere i ε η A) := fun z hz => by
      have hPz := mul_self_of_trace_eq_one (hP z hz).1 (hP z hz).2
      simp only [upperBlock]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPz, Matrix.mul_assoc _ (1 - _),
        one_sub_mul_one_sub hPz]
    have e2 := lineDeriv_eq_of_eqOn hw hS ((hp.mul hu).mul (hp.const_sub 1)) hu e1
      (HasDerivAt.mul (HasDerivAt.mul dp du) (HasDerivAt.const_sub 1 dp)) du
    simp only [zero_smul, add_zero, u0, mul_zero, zero_mul, zero_add, Pi.mul_apply, h0] at e2
    exact e2
  · have e1 : EqOn (fun z => τ (lowerBlock i G z * upperBlock i G z))
        (fun z => a z * (a z * a z - (η : ℂ) ^ 2)) (clusterSphere i ε η A) := fun z hz => by
      obtain ⟨r, -, e1, -, -, e2⟩ := (hK z hz).2.2.blocks (hP z hz).1 (hP z hz).2
      have e3 : a z = r := haτ ▸ e1
      change Matrix.trace ((1 - coreProjection i (G z).1) * (G z).2 * coreProjection i (G z).1 *
        (coreProjection i (G z).1 * (G z).2 * (1 - coreProjection i (G z).1))) = _
      simp only [e2, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, (hP z hz).1, e3]
      simp
      ring
    have e2 := lineDeriv_eq_of_eqOn hw hS (τ.differentiableAt.comp y (hl.mul hu))
      (ha.mul ((ha.mul ha).sub_const _)) e1
      (τ.hasFDerivAt.comp_hasDerivAt 0 (HasDerivAt.mul dl du))
      (HasDerivAt.mul da ((HasDerivAt.mul da da).sub_const _))
    simp only [zero_smul, add_zero, u0, l0, mul_zero, zero_mul, Pi.mul_apply, a0, zero_sub] at e2
    have e3 : fderiv ℝ a y w = 0 := (mul_eq_zero.1 (e2.symm.trans (map_zero τ))).resolve_right
      (neg_ne_zero.2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hη.ne')))
    have e4 : EqOn (fun z => (G z).2) (fun z => a z • (1 - coreProjection i (G z).1) +
        (a z * a z - (η : ℂ) ^ 2) • coreProjection i (G z).1 +
          (upperBlock i G z + lowerBlock i G z)) (clusterSphere i ε η A) := fun z hz => by
      obtain ⟨r, -, e1, e2, -⟩ := (hK z hz).2.2.blocks (hP z hz).1 (hP z hz).2
      have e3 : a z = r := haτ ▸ e1
      refine (eq_blocks (hP z hz).1 (hP z hz).2 _).trans ?_
      simp only [e1, e2, e3, sq]
      rfl
    have e5 : fderiv ℝ (fun y => coreProjection i (G y).1) y w = 0 :=
      (congrArg (· w) (fderiv_comp (g := coreProjection i) y hp' h1)).trans
        ((congrArg (fderiv ℝ (coreProjection i) (G y).1) hw0).trans (map_zero _))
    have dp' := HasDerivAt.congr_deriv dp e5
    have e6 := lineDeriv_eq_of_eqOn hw hS hm (((ha.smul (hp.const_sub 1)).add
      (((ha.mul ha).sub_const _).smul hp)).add (hu.add hl)) e4 dm
      (HasDerivAt.add (HasDerivAt.add (HasDerivAt.smul da (HasDerivAt.const_sub 1 dp'))
        (HasDerivAt.smul (HasDerivAt.sub_const _ (HasDerivAt.mul da da)) dp'))
        (HasDerivAt.add du dl))
    simp only [e3, zero_smul, add_zero, a0, mul_zero, zero_add, smul_zero, neg_zero] at e6
    have e7 := h.fderiv_coreChart hO w
    rw [hw0, h0] at e7
    exact (congrArg (fun m => fderiv ℝ (coreChart i) (Q, -η ^ 2 • coreProjection i Q) (0, m))
      e6).symm.trans e7

/-- **The sphere bundles meet in the core.** -/
theorem IsClusterRegion.exists_eq_clusterCore (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hA : A ⊆ fibre n (withPoint i 0))
    (hK : LiesInRegion i O G 1 η A) (hK' : LiesInRegion i O G (-1) η B) {y : Slice (n + 1)}
    (hy : y ∈ clusterSphere i 1 η A ∩ clusterSphere i (-1) η B) :
    ∃ Q ∈ A ∩ B, y = clusterCore i η Q := by
  obtain ⟨h1, h2, h3⟩ := hK y hy.1
  obtain ⟨-, h4, h5⟩ := hK' y hy.2
  obtain ⟨htr, hdet⟩ := coreProjection_spec hi (hA h2)
  obtain ⟨a, ha, e1, e2, e3, -⟩ := h3.blocks htr hdet
  obtain ⟨a', ha', e1', -, e3', -⟩ := h5.blocks htr hdet
  have h6 : a = a' := by exact_mod_cast e1.symm.trans e1'
  have h7 : a = 0 := by
    have h7 := ha.2
    have h8 := ha'.2
    linarith
  rw [one_smul] at e3
  rw [e3, neg_smul, one_smul] at e3'
  refine ⟨(G y).1, ⟨h2, h4⟩, ?_⟩
  have h9 := eq_blocks htr hdet (G y).2
  rw [e1, e2, e3, eq_zero_of_blockAdjoint e3', h7, blockAdjoint_zero] at h9
  have h10 : (G y).2 = -η ^ 2 • coreProjection i (G y).1 := by
    refine h9.trans ?_
    rw [← Complex.coe_smul]
    simp
  rw [clusterCore, ← h10]
  exact (h.coreChart_apply y h1).symm

/-- **The sphere bundles are transverse** where the submanifolds beneath them are. -/
theorem IsClusterRegion.tangent_inf_tangent (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η)
    (hA : A ⊆ fibre n (withPoint i 0)) (hB : B ⊆ fibre n (withPoint i 0))
    (hK : LiesInRegion i O G 1 η A) (hK' : LiesInRegion i O G (-1) η B)
    (ht : ∀ Q ∈ A ∩ B, tangent A Q ⊓ tangent B Q = ⊥) :
    ∀ y ∈ clusterSphere i 1 η A ∩ clusterSphere i (-1) η B,
      tangent (clusterSphere i 1 η A) y ⊓ tangent (clusterSphere i (-1) η B) y = ⊥ := by
  intro y hy
  obtain ⟨Q, hQ, rfl⟩ := h.exists_eq_clusterCore hi hA hK hK' hy
  refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
  obtain ⟨e1, e2, -, e3⟩ := h.fderiv_of_mem_tangent hi hη hη' hA hK hQ.1 hw.1
  obtain ⟨e1', e2', -⟩ := h.fderiv_of_mem_tangent hi hη hη' hB hK' hQ.2 hw.2
  have e4 : fderiv ℝ (fun y => (G y).1) (clusterCore i η Q) w = 0 :=
    (Submodule.mem_bot ℝ).1 (ht Q hQ ▸ ⟨e1, e1'⟩)
  rw [one_smul] at e2
  rw [e2, neg_smul, one_smul] at e2'
  rw [← e3 e4, e2, eq_zero_of_blockAdjoint e2', blockAdjoint_zero, add_zero]
  exact map_zero _

/-- **The fibres of the sphere bundles** at the core are carried to each other by `√-1`. -/
theorem IsClusterRegion.I_smul_mem_tangent (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η)
    (hA : A ⊆ fibre n (withPoint i 0)) (hε : ε = 1 ∨ ε = -1) (hK : LiesInRegion i O G ε η A)
    (hQ : Q ∈ A ∩ B) {w : Slice (n + 1)}
    (hw : w ∈ tangent (clusterSphere i ε η A) (clusterCore i η Q))
    (h0 : fderiv ℝ (fun y => (G y).1) (clusterCore i η Q) w = 0) :
    Complex.I • w ∈ tangent (clusterSphere i (-ε) η B) (clusterCore i η Q) := by
  obtain ⟨-, e1, e2, e3⟩ := h.fderiv_of_mem_tangent hi hη hη' hA hK hQ.1 hw
  obtain ⟨htr, hdet⟩ := coreProjection_spec hi (hA hQ.1)
  replace e3 := e3 h0
  rw [e1] at e3
  generalize fderiv ℝ (upperBlock i G) (clusterCore i η Q) w = b at e2 e3
  obtain ⟨m, -, m0, hm, hm'⟩ := exists_isClusterMatrix_curve (b := Complex.I • b) htr hdet hη
    (ε := -ε) (by rcases hε with rfl | rfl <;> simp) (by rw [Matrix.mul_smul, Matrix.smul_mul, e2])
  have h1 : DifferentiableAt ℂ (coreChart i) (Q, -η ^ 2 • coreProjection i Q) :=
    (contDiff_coreChart i).differentiable (by simp) _
  have h2 : Complex.I • b + -ε • blockAdjoint (coreProjection i Q) (Complex.I • b) =
      Complex.I • (b + ε • blockAdjoint (coreProjection i Q) b) := by
    rw [blockAdjoint, blockAdjoint, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_comm Complex.I ε]
    simp
  have h3 : HasDerivAt (fun t => coreChart i (Q, m t)) (Complex.I • w) 0 := by
    have h3 := h1.hasFDerivAt.restrictScalars ℝ
    replace e3 := (congrArg (· (0, b + ε • blockAdjoint (coreProjection i Q) b))
      h3.fderiv).symm.trans e3
    rw [← m0] at h3
    refine (h3.comp_hasDerivAt 0 ((hasDerivAt_const 0 Q).prodMk hm')).congr_deriv ?_
    rw [← e3, m0, h2]
    refine Eq.trans ?_ (map_smul (fderiv ℂ (coreChart i) (Q, -η ^ 2 • coreProjection i Q))
      Complex.I (0, b + ε • blockAdjoint (coreProjection i Q) b))
    rw [Prod.smul_mk, smul_zero]
    rfl
  have h4 := mem_tangentConeAt_of_hasDerivAt h3 (L := clusterSphere i (-ε) η B)
    (.of_forall fun t => mem_clusterSphere_iff.2 ⟨Q, hQ.2, m t, hm t, rfl⟩)
  rw [m0] at h4
  exact Submodule.subset_span h4

end SeidelSmith
