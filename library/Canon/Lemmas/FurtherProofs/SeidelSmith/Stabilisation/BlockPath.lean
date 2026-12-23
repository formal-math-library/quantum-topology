import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.BlockSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SpherePath

/-!
# Spheres of matrices in blocks

A projection of rank one that depends on a point divides the self-adjoint matrices into blocks.
Multiplying the blocks with functions of one of the entries gives spheres of matrices that are
self-adjoint for other metrics.

## Main definitions

* `SeidelSmith.entryMetric`, `SeidelSmith.entrySphere`

## Main results

* `SeidelSmith.isMetricFamily_entryMetric`
* `SeidelSmith.isSpherePath_entrySphere`
-/

open Matrix Metric FurtherProofs.SeidelSmith Set
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

section Smooth

theorem contDiff_splitMetric : ContDiff ℝ ∞ fun x : ℝ × Matrix (Fin 2) (Fin 2) ℂ =>
    splitMetric x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun P : Matrix (Fin 2) (Fin 2) ℂ => Pᴴ := (starL' ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun x : ℝ × Matrix (Fin 2) (Fin 2) ℂ => 1 - x.2 :=
    contDiff_const.sub contDiff_snd
  exact ((h1.comp h2).mul h2).add (contDiff_fst.smul ((h1.comp contDiff_snd).mul contDiff_snd))

theorem contDiff_splitPauli :
    ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      splitPauli x.1 x.2 := contDiff_iff_contDiffAt.2 fun x => by
  have h1 : ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      (splitMetric 1 x.1, x.2) :=
    (contDiff_splitMetric.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd
  exact (contDiffAt_metricPauli (posDef_splitMetric one_pos x.1) x.2).comp x h1.contDiffAt

/-- The entry of a matrix along the kernel of `P`. -/
theorem contDiff_entry_one_sub :
    ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      ((1 - x.1) * x.2).trace.re :=
  (Complex.reLm.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ)).toContinuousLinearMap.contDiff.comp
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd)

theorem contDiff_splitEntry :
    ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) =>
      splitEntry x.1 x.2 := by
  have h1 := contDiff_entry_one_sub.comp (contDiff_fst.prodMk contDiff_splitPauli)
  exact h1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P N : X → Matrix (Fin 2) (Fin 2) ℂ} {a e β γ : X → ℝ} {x : X}

theorem contDiffAt_blockMatrix (hP : ContDiffAt ℝ ∞ P x) (hN : ContDiffAt ℝ ∞ N x)
    (ha : ContDiffAt ℝ ∞ a x) (he : ContDiffAt ℝ ∞ e x) (hβ : ContDiffAt ℝ ∞ β x)
    (hγ : ContDiffAt ℝ ∞ γ x) :
    ContDiffAt ℝ ∞ (fun x => blockMatrix (P x) (N x) (a x) (e x) (β x) (γ x)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x => 1 - P x) x := contDiffAt_const.sub hP
  exact (((ha.smul h1).add (he.smul hP)).add (hβ.smul ((hP.mul hN).mul h1))).add
    (hγ.smul ((h1.mul hN).mul hP))

end Smooth

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Round spheres** for metrics that depend on a point. -/
theorem isSpherePath_metricPauli [FiniteDimensional ℂ V] {g : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ}
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ x, (g x).PosDef) {η : ℝ} (hη : η ≠ 0) (F : ℝ → Set V) :
    IsMetricFamily (fun x : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) => g (x.1, x.2.1)) ∧
      IsSpherePath F (fun x => g (x.1, x.2.1)) fun x => η • metricPauli (g (x.1, x.2.1)) x.2.2 := by
  refine ⟨⟨hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)), fun x => hg0 _⟩,
    contDiff_iff_contDiffAt.2 fun x => ?_, fun s _ => ⟨⟨1, norm_one, fun z _ => ?_⟩,
    fun x => metricCoord (g (s, x.1)) (η⁻¹ • x.2), fun z _ => ⟨?_, ?_⟩⟩⟩
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) => g (x.1, x.2.1) :=
      hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have h2 := (contDiffAt_metricPauli (hg0 (x.1, x.2.1)) x.2.2).comp x
      (h1.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
    exact h2.const_smul η
  · rw [one_smul]
    refine eq_adjoint (hg0 _) ?_
    rw [Matrix.mul_smul]
    exact (isHermitian_mul_metricPauli (hg0 _) z.2).smul (IsSelfAdjoint.all η)
  · have h1 : ContDiff ℝ ∞ fun x : V × Matrix (Fin 2) (Fin 2) ℂ => (g (s, x.1), η⁻¹ • x.2) :=
      (hg.comp (contDiff_const.prodMk contDiff_fst)).prodMk (contDiff_snd.const_smul η⁻¹)
    have h2 := (contDiffAt_metricCoord (hg0 (s, z.1)) _).comp
      (z.1, η • metricPauli (g (s, z.1)) z.2) h1.contDiffAt
    exact h2.differentiableAt (by simp)
  · simp only [smul_smul, inv_mul_cancel₀ hη, one_smul, metricCoord_metricPauli (hg0 _)]

/-- The metric in which the kernel of `P` is orthogonal to its image, with a factor that depends on
the entry of the matrix along the kernel. -/
def entryMetric (κ : ℝ × ℝ → ℝ) (P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ)
    (x : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  splitMetric (κ (x.1, ((1 - P (x.1, x.2.1)) * x.2.2).trace.re)) (P (x.1, x.2.1))

/-- The spheres of matrices whose blocks are multiplied with functions of the entry along the
kernel, so that they are self-adjoint for the metric. -/
def entrySphere (κ A E B : ℝ × ℝ → ℝ) (P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ)
    (x : ℝ × (V × EuclideanSpace ℝ (Fin 3))) : Matrix (Fin 2) (Fin 2) ℂ :=
  let α := splitEntry (P (x.1, x.2.1)) x.2.2
  blockMatrix (P (x.1, x.2.1)) (splitPauli (P (x.1, x.2.1)) x.2.2) (A (x.1, α)) (E (x.1, α))
    (B (x.1, α)) (κ (x.1, A (x.1, α)) * B (x.1, α))

variable {κ A E B : ℝ × ℝ → ℝ} {P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ} (hκ : ContDiff ℝ ∞ κ)
  (hκ0 : ∀ x, 0 < κ x) (hP : ContDiff ℝ ∞ P)
include hκ hκ0 hP

theorem isMetricFamily_entryMetric : IsMetricFamily (entryMetric κ P) := by
  refine ⟨?_, fun x => posDef_splitMetric (hκ0 _) _⟩
  have h1 : ContDiff ℝ ∞ fun x : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) => P (x.1, x.2.1) :=
    hP.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × (V × Matrix (Fin 2) (Fin 2) ℂ) =>
      ((1 - P (x.1, x.2.1)) * x.2.2).trace.re := by
    have h2 := contDiff_entry_one_sub.comp (h1.prodMk (contDiff_snd.comp contDiff_snd))
    exact h2
  have h3 := contDiff_splitMetric.comp ((hκ.comp (contDiff_fst.prodMk h2)).prodMk h1)
  exact h3

omit hκ0 in
theorem contDiff_entrySphere (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (entrySphere κ A E B P) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) => P (x.1, x.2.1) :=
    hP.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) =>
      (x.1, splitEntry (P (x.1, x.2.1)) x.2.2) := by
    have h2 := contDiff_splitEntry.comp (h1.prodMk (contDiff_snd.comp contDiff_snd))
    exact contDiff_fst.prodMk h2
  have h3 : ContDiff ℝ ∞ fun x : ℝ × (V × EuclideanSpace ℝ (Fin 3)) =>
      splitPauli (P (x.1, x.2.1)) x.2.2 := by
    have h3 := contDiff_splitPauli.comp (h1.prodMk (contDiff_snd.comp contDiff_snd))
    exact h3
  have h4 := hA.comp h2
  have h5 := hB.comp h2
  have h6 := hκ.comp (contDiff_fst.prodMk h4)
  exact contDiff_iff_contDiffAt.2 fun x => contDiffAt_blockMatrix h1.contDiffAt h3.contDiffAt
    h4.contDiffAt (hE.comp h2).contDiffAt h5.contDiffAt (h6.mul h5).contDiffAt

/-- **Spheres in blocks** are self-adjoint for the metric. -/
theorem isSpherePath_entrySphere [FiniteDimensional ℂ V] (hA : ContDiff ℝ ∞ A) (hE : ContDiff ℝ ∞ E)
    (hB : ContDiff ℝ ∞ B) {F : ℝ → Set V}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ Q ∈ F s, (P (s, Q)).trace = 1 ∧ (P (s, Q)).det = 0)
    (hA' : ∀ s ∈ Icc (0 : ℝ) 1, ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧ ∀ α, l (A (s, α)) = α)
    (hB0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ α, |α| ≤ 1 → B (s, α) ≠ 0) :
    IsSpherePath F (entryMetric κ P) (entrySphere κ A E B P) := by
  refine ⟨contDiff_entrySphere hκ hP hA hE hB, fun s hs => ?_⟩
  obtain ⟨l, hl, hlA⟩ := hA' s hs
  have hPs : ContDiff ℝ ∞ fun Q => P (s, Q) := hP.comp (contDiff_prodMk_right s)
  -- the entry of the matrices
  have h0 : ∀ z ∈ F s ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((1 - P (s, z.1)) * entrySphere κ A E B P (s, z)).trace.re =
        A (s, splitEntry (P (s, z.1)) z.2) := fun z hz => by
    obtain ⟨h1, h2⟩ := hF s hs z.1 hz.1
    have h3 := (trace_mul_blockMatrix (N := splitPauli (P (s, z.1)) z.2)
      (a := A (s, splitEntry (P (s, z.1)) z.2)) (e := E (s, splitEntry (P (s, z.1)) z.2))
      (β := B (s, splitEntry (P (s, z.1)) z.2)) (γ := κ (s, A (s, splitEntry (P (s, z.1)) z.2)) *
        B (s, splitEntry (P (s, z.1)) z.2)) h1 h2).1
    rw [entrySphere, h3, Complex.ofReal_re]
  refine ⟨⟨1, norm_one, fun z hz => ?_⟩, fun x => metricCoord (splitMetric 1 (P (s, x.1)))
    (blockMatrix (P (s, x.1)) x.2 (l ((1 - P (s, x.1)) * x.2).trace.re)
      (-l ((1 - P (s, x.1)) * x.2).trace.re) (B (s, l ((1 - P (s, x.1)) * x.2).trace.re))⁻¹
      (κ (s, ((1 - P (s, x.1)) * x.2).trace.re) * B (s, l ((1 - P (s, x.1)) * x.2).trace.re))⁻¹),
    fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hF s hs z.1 hz.1
    obtain ⟨h3, h4, h5⟩ := splitPauli_spec (P (s, z.1)) (mem_sphere_zero_iff_norm.1 hz.2)
    rw [one_smul]
    refine eq_adjoint (posDef_splitMetric (hκ0 _) _) ?_
    rw [entryMetric, h0 z hz]
    exact isHermitian_splitMetric_mul (mul_self_of_trace_eq_one h1 h2) h5
  · obtain ⟨h1, h2⟩ := hF s hs z.1 hz.1
    have hz2 := mem_sphere_zero_iff_norm.1 hz.2
    obtain ⟨h3, h4, h5⟩ := splitPauli_spec (P (s, z.1)) hz2
    obtain ⟨h6, h7⟩ := splitEntry_spec h1 h2 hz2
    have h8 := hB0 s hs _ h7
    have h9 := mul_ne_zero (hκ0 (s, A (s, splitEntry (P (s, z.1)) z.2))).ne' h8
    have h10 := h0 z hz
    constructor
    · have h12 : ContDiff ℝ ∞ fun x : V × Matrix (Fin 2) (Fin 2) ℂ => P (s, x.1) :=
        hPs.comp contDiff_fst
      have h13 : ContDiff ℝ ∞ fun x : V × Matrix (Fin 2) (Fin 2) ℂ =>
          ((1 - P (s, x.1)) * x.2).trace.re := by
        have h13 := contDiff_entry_one_sub.comp (h12.prodMk contDiff_snd)
        exact h13
      have h14 := hl.comp h13
      have h15 : ContDiff ℝ ∞ fun x : V × Matrix (Fin 2) (Fin 2) ℂ =>
          B (s, l ((1 - P (s, x.1)) * x.2).trace.re) := hB.comp (contDiff_const.prodMk h14)
      have h16 : ContDiff ℝ ∞ fun x : V × Matrix (Fin 2) (Fin 2) ℂ =>
          κ (s, ((1 - P (s, x.1)) * x.2).trace.re) := hκ.comp (contDiff_const.prodMk h13)
      have h17 := contDiff_splitMetric.comp ((contDiff_const (c := (1 : ℝ))).prodMk h12)
      have h18 := contDiffAt_blockMatrix (x := (z.1, entrySphere κ A E B P (s, z))) h12.contDiffAt
        contDiff_snd.contDiffAt h14.contDiffAt h14.neg.contDiffAt (h15.contDiffAt.inv (by
          simp only [h10, hlA]
          exact h8)) ((h16.mul h15).contDiffAt.inv (by
          simp only [h10, hlA]
          exact h9))
      have h19 := (contDiffAt_metricCoord (posDef_splitMetric one_pos (P (s, z.1))) _).comp
        (z.1, entrySphere κ A E B P (s, z)) (h17.contDiffAt.prodMk h18)
      exact h19.differentiableAt (by simp)
    · simp only [h10, hlA]
      obtain ⟨-, -, h12, h13⟩ := blockMatrix_blocks (N := splitPauli (P (s, z.1)) z.2)
        (a := A (s, splitEntry (P (s, z.1)) z.2)) (e := E (s, splitEntry (P (s, z.1)) z.2))
        (β := B (s, splitEntry (P (s, z.1)) z.2)) (γ := κ (s, A (s, splitEntry (P (s, z.1)) z.2)) *
          B (s, splitEntry (P (s, z.1)) z.2)) (mul_self_of_trace_eq_one h1 h2)
      have h14 := eq_blocks h1 h2 (splitPauli (P (s, z.1)) z.2)
      have h15 : (P (s, z.1) * splitPauli (P (s, z.1)) z.2).trace =
          ((-splitEntry (P (s, z.1)) z.2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_neg, ← h6, sub_mul, one_mul, Matrix.trace_sub, h3, zero_sub, neg_neg]
      rw [h6, h15, Complex.coe_smul, Complex.coe_smul] at h14
      refine (congrArg (metricCoord _) ?_).trans
        (metricCoord_metricPauli (posDef_splitMetric one_pos (P (s, z.1))) z.2)
      rw [blockMatrix, entrySphere, h12, h13, smul_smul, smul_smul, inv_mul_cancel₀ h8,
        inv_mul_cancel₀ h9, one_smul, one_smul, add_assoc]
      exact h14.symm

end SeidelSmith
