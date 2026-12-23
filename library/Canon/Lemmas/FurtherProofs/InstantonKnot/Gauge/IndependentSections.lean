/-
Frames and trivialisations from two sections which are linearly independent.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitSection
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion

/-!
# Independent sections

Two vector fields on an oriented Riemannian manifold of dimension three which are linearly
independent everywhere have a vector product, so the manifold has a global orthonormal frame.  In
the same way two independent imaginary sections trivialise a bundle of quaternion algebras.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isIsometry_ofFrame_of_linearIndependent`: the
  orthonormal frame.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCovered_of_linearIndependent`: the
  trivialisation.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold Module

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace MetricFrame

open MetricBundle (trivial)

/-- Smooth vector fields which are positive bases at all points form a global frame. -/
theorem IsOriented.exists_isLocalFrameOn [CompleteSpace E] {n : ℕ} {T : MetricFrame I M n}
    {o : Manifold.Orientation I M} (hT : T.IsOriented o) {B : M → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ x, 0 < (B x).det)
    (hs : ∀ i, (trivial T ℝ).forms.IsSmooth fun x => WithLp.toLp 2 (B x i)) :
    ∃ he : IsLocalFrameOn I E ∞ (fun i x => ∑ l, B x i l • T.frame l x) univ,
      (ofFrame he).IsOriented o := by
  obtain ⟨rfl, h⟩ := hT
  have h1 (x : M) : frameSign (o.toFun x) (fun i => ∑ l, B x i l • T.frame l x) = 1 :=
    frameSign_sum_smul (h x) (hB x)
  refine ⟨⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i x _ => ContMDiffAt.contMDiffWithinAt ?_⟩,
    rfl, h1⟩
  · obtain ⟨b, hb, -⟩ := exists_basis_of_frameSign_eq_one (h1 x)
    exact hb ▸ b.linearIndependent
  · obtain ⟨b, hb, -⟩ := exists_basis_of_frameSign_eq_one (h1 x)
    exact hb ▸ b.span_eq.ge
  · set k := T.index x
    have hk : x ∈ T.source k := T.mem_source_index x
    have h2 (m) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ l, T.turn k y m l * B y i l) x :=
      ((PiLp.proj 2 (fun _ : Fin (finrank ℝ E) => ℝ) m : _ →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
        ((hs i).contMDiffAt hk))
    refine (ContMDiffAt.sum_section fun m (_ : m ∈ Finset.univ) => (h2 m).smul_section
      ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk m)).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
    refine congrArg (fun v : TangentSpace I y => (⟨y, v⟩ : TangentBundle I M)) ?_
    have h3 : ∑ l, B y i l • T.frame l y =
        ∑ m, (∑ l, T.turn k y m l * B y i l) • T.gauge k m y := by
      simp only [T.frame_eq_sum_gauge k, Finset.smul_sum, Finset.sum_smul, smul_smul,
        mul_comm (B y i _)]
      exact Finset.sum_comm
    exact h3

variable {T : MetricFrame I M 3} {s t : M → PiLp 2 fun _ : Fin 3 => ℝ}

/-- The vector product of two vector fields. -/
private theorem isSmooth_cross [CompleteSpace E] (hs : (trivial T ℝ).forms.IsSmooth s)
    (ht : (trivial T ℝ).forms.IsSmooth t) :
    (trivial T ℝ).forms.IsSmooth fun x => WithLp.toLp 2 ((s x).ofLp ⨯₃ (t x).ofLp) := fun k => by
  have h1 (u : M → PiLp 2 fun _ : Fin 3 => ℝ) (x : M) :
      ((trivial T ℝ).forms.read k u x).ofLp = T.turn k x *ᵥ (u x).ofLp := rfl
  have h2 : (trivial T ℝ).forms.read k (fun x => WithLp.toLp 2 ((s x).ofLp ⨯₃ (t x).ofLp)) =
      fun x => WithLp.toLp 2 (((trivial T ℝ).forms.read k s x).ofLp ⨯₃
        ((trivial T ℝ).forms.read k t x).ofLp) := funext fun x => by
    have h := Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)
    rw [h1, h1, SeibergWitten.mulVec_cross (T.turn_mul_transpose k x) h.2]
    rfl
  let e := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
  let β := (crossProduct.compl₁₂ e e).compr₂ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  rw [h2]
  exact β.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contMDiff.comp_contMDiffOn
    ((hs k).prodMk_space (ht k))

/-- **A global orthonormal frame** from two independent vector fields. -/
theorem exists_isIsometry_ofFrame_of_linearIndependent [CompleteSpace E] (hE : finrank ℝ E = 3)
    (hs : (trivial T ℝ).forms.IsSmooth s) (ht : (trivial T ℝ).forms.IsSmooth t)
    (h : ∀ x, LinearIndependent ℝ ![s x, t x]) :
    ∃ (o : Manifold.Orientation I M) (e : Fin 3 → (x : M) → TangentSpace I x)
      (he : IsLocalFrameOn I E ∞ e univ), (ofFrame he).IsOriented o ∧
        T.IsIsometry (ofFrame he) (.refl M) := by
  obtain ⟨o, ho⟩ := T.exists_orientation hE
  let B (x : M) : Matrix (Fin 3) (Fin 3) ℝ := ![(s x).ofLp, (t x).ofLp, (s x).ofLp ⨯₃ (t x).ofLp]
  have hB (x : M) : 0 < (B x).det := by
    have h1 : LinearIndependent ℝ ![(s x).ofLp, (t x).ofLp] := by
      have h2 := (h x).map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
      rwa [← FinVec.map_eq] at h2
    have h2 := crossProduct_ne_zero_iff_linearIndependent.2 h1
    rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    simpa using Matrix.dotProduct_star_self_pos_iff.2 h2
  obtain ⟨he, he'⟩ := ho.exists_isLocalFrameOn hB fun i => by
    fin_cases i
    exacts [hs, ht, isSmooth_cross hs ht]
  exact ⟨o, ho.exists_isIsometry_ofFrame he he'⟩

end MetricFrame

/-- Imaginary quaternions which commute are linearly dependent. -/
private theorem mul_sub_mul_ne_zero {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (h : LinearIndependent ℝ ![p, q]) : p * q - q * p ≠ 0 := fun h0 => by
  have h1 : star (p * q) = p * q := by
    rw [StarMul.star_mul, Quaternion.star_eq_neg.2 hp, Quaternion.star_eq_neg.2 hq, neg_mul_neg,
      sub_eq_zero.1 h0]
  have h2 : (p * q).re • p + Quaternion.normSq p • q = 0 := by
    have h3 := Quaternion.self_mul_star p
    rw [Quaternion.star_eq_neg.2 hp] at h3
    rw [← Quaternion.mul_coe_eq_smul, ← Quaternion.star_eq_self.1 h1, ← Quaternion.coe_mul_eq_smul,
      ← h3]
    noncomm_ring
  exact h.ne_zero 0 (Quaternion.normSq_eq_zero.1 (LinearIndependent.pair_iff.1 h _ _ h2).2)

/-- **Two independent imaginary sections** trivialise a bundle. -/
theorem QuaternionBundle.exists_isCovered_of_linearIndependent {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : MetricFrame I M n} (F : QuaternionBundle T) {j : OpenPartialHomeomorph N M}
    (hj : ContMDiffOn I' I ∞ j j.source) {s t : M → ℍ[ℝ]} (hs : F.IsSmooth s) (ht : F.IsSmooth t)
    (hs' : ∀ y, (s y).re = 0) (ht' : ∀ y, (t y).re = 0)
    (h : ∀ y ∈ j.target, LinearIndependent ℝ ![s y, t y]) (T' : MetricFrame I' N n) :
    ∃ U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (QuaternionBundle.trivial T').IsCovered F.toMetricBundle j U := by
  let w (y : M) : ℍ[ℝ] := s y * t y + (-1 : ℝ) • (t y * s y)
  have hw (y : M) : F.IsSmoothAt w y :=
    (isSmoothAt_mul (hs.isSmoothAt y) (ht.isSmoothAt y)).add
      (.smul contMDiffAt_const (isSmoothAt_mul (ht.isSmoothAt y) (hs.isSmoothAt y)))
  have hw0 (y) (hy : y ∈ j.target) : w y ≠ 0 := by
    simpa [w, sub_eq_add_neg] using mul_sub_mul_ne_zero (hs' y) (ht' y) (h y hy)
  have hs0 (y) (hy : y ∈ j.target) : s y ≠ 0 := (h y hy).ne_zero 0
  refine F.exists_isCovered_of_orthonormal hj (u := fun y => ‖s y‖⁻¹ • s y)
    (v := fun y => ‖w y‖⁻¹ • w y)
    (fun y hy => ⟨((hs.isSmoothAt y).inv_norm_smul (hs0 y hy)).2,
      norm_smul_inv_norm (𝕜 := ℝ) (hs0 y hy), by simp [hs' y]⟩)
    (fun y hy => ⟨((hw y).inv_norm_smul (hw0 y hy)).2, norm_smul_inv_norm (𝕜 := ℝ) (hw0 y hy), ?_⟩)
    (fun y hy => ?_) T'
  · have h1 : (w y).re = 0 := by
      simp [w]
      ring
    simp [h1]
  · have h1 : ⟪s y, w y⟫ = 0 := by
      simp [w, Quaternion.inner_def, hs']
      ring
    simp [real_inner_smul_left, real_inner_smul_right, h1]

end FurtherProofs.InstantonKnot
