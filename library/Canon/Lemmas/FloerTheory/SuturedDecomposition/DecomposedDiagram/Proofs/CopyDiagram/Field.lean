/-
The gradient-like field of a copy of the cut model.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Copy
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Middle
import Canon.Lemmas.Sutured.DiagramModel.Proofs.LevelField

/-!
# The field of a copy of the cut model

On a copy of the region of a cut model the pulled back field leaves along `R₊` and enters along
`R₋`.  Blended near the annuli with a vertical field, and with the level pushed to `±1` on `R±`,
it is gradient-like, with the zeros and the middle level of the model.

## Main results

* `FarFloer.Sutured.CutData.IsModelCopy.exists_copyField`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured.CutData.IsModelCopy

open _root_.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The derivative of a function along a vector. -/
private abbrev rate {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    (G : N → ℝ) (q : N) (v : TangentSpace (𝓡∂ 3) q) : ℝ :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G q v

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ} {K : CutData D C S}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}
  (hK : K.IsModelCopy γN e a)

include hK

/-- The zeros of the field are not on the boundary of the copy. -/
theorem field_ne_zero_of_mem_boundary {q : MN} (hq : q ∈ (𝓡∂ 3).boundary MN) :
    D.field (e q) ≠ 0 := fun h0 =>
  (K.steepProfile_lt_of_zero h0).ne ((hK.mem_boundary_iff q).1 hq)

/-- **The pulled back field leaves along `R₊` and enters along `R₋`.** -/
theorem mpullback_apply_zero_sign (q : MN) :
    (q ∈ γN.rPlus → (show E3 from VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e D.field q) 0 < 0) ∧
      (q ∈ γN.rMinus → 0 < (show E3 from VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e D.field q) 0) := by
  set B : ℝ → ℝ := steepProfile K.width K.profile
  have hband := K.isBandProfile
  have hHs := K.isRegular.contMDiffOn_height
  have hRs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.radius K.domain :=
    K.isRegular.contMDiffOn_piece.mono fun x hx => hx.1
  set E : MN → ℝ := fun r => K.level (e r)
  set R : MN → ℝ := fun r => K.radius (e r)
  have hEd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) E q :=
    ((hHs.contMDiffAt (K.isOpen_domain.mem_nhds (hK.mem_domain q))).comp q
      (hK.contMDiff q)).mdifferentiableAt (by simp)
  have hRd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) R q :=
    ((hRs.contMDiffAt (K.isOpen_domain.mem_nhds (hK.mem_domain q))).comp q
      (hK.contMDiff q)).mdifferentiableAt (by simp)
  set v := VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e D.field q
  have hpush := hK.mfderiv_mpullback D.field q
  have key : q ∈ (𝓡∂ 3).boundary MN → ∃ k c : ℝ, 0 ≤ k ∧ 0 < c ∧
      k * (show E3 from v) 0 = -(deriv B (E q) * c) := fun hq => by
    have hB : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun r => B (E r)) q
        (deriv B (E q) • (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E q : E3 →L[ℝ] ℝ)) := by
      refine ((hband.contDiff_steepProfile.differentiable (by simp)
        (E q)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q hEd.hasMFDerivAt).congr_mfderiv ?_
      ext u
      show rate E q u * deriv B (E q) = deriv B (E q) * rate E q u
      exact mul_comm _ _
    have hh : ∀ r ∈ (𝓡∂ 3).boundary MN, R r - B (E r) = 0 := fun r hr =>
      sub_eq_zero.2 ((hK.mem_boundary_iff r).1 hr).symm
    have hd := hRd.hasMFDerivAt.sub hB
    obtain ⟨k, hk, hk0⟩ := exists_mfderiv_eq_coord (G := fun r => R r - B (E r)) hq
      hd.mdifferentiableAt (Eventually.of_forall fun r hr => (hh r hr).trans (hh q hq).symm)
    refine ⟨k, rate E q v, hk0 fun r => (hh q hq).trans_le (sub_nonneg.2 (hK.mem_region r).2),
      ?_, ?_⟩
    · refine lt_of_lt_of_eq ?_ (hK.mfderiv_comp_apply hHs q v).symm
      rw [hpush]
      exact K.isRegular.mfderiv_height_pos _ (hK.mem_domain q).1 (hK.mem_domain q).2
        (hK.field_ne_zero_of_mem_boundary hq)
    · have hR0 : rate R q v = 0 := by
        refine (hK.mfderiv_comp_apply hRs q v).trans ?_
        rw [hpush]
        exact K.isRegular.mfderiv_piece_field _ (hK.mem_domain q).1
      refine (hk v).symm.trans ((DFunLike.congr_fun hd.mfderiv v).trans ?_)
      show rate R q v - deriv B (E q) * rate E q v = _
      rw [hR0, zero_sub]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · obtain ⟨k, c, hk, hc, h⟩ := key (γN.boundary_eq.superset (Or.inl (Or.inl (Or.inl hp))))
    refine neg_of_mul_neg_right (h.trans_lt (neg_lt_zero.2 (mul_pos ?_ hc))) hk
    exact hband.deriv_steepProfile_pos (hK.width_mem.1.trans_le (hK.le_level q hp))
  · obtain ⟨k, c, hk, hc, h⟩ := key (γN.boundary_eq.superset (Or.inl (Or.inl (Or.inr hm))))
    refine pos_of_mul_pos_right ((neg_pos.2 (mul_neg_of_neg_of_pos ?_ hc)).trans_eq h.symm) hk
    exact hband.deriv_steepProfile_neg ((hK.level_le q hm).trans_lt (neg_lt_zero.2 hK.width_mem.1))

/-- **A gradient-like field over the field of the diagram.** -/
theorem exists_copyField : ∃ (w : ∀ q : MN, TangentSpace (𝓡∂ 3) q) (f : MN → ℝ)
    (aN bN : Fin D.size → MN), IsGradientLike γN w f aN bN ∧
      (∀ i, e (aN i) = D.lowerZero i) ∧ (∀ j, e (bN j) = D.upperZero j) ∧
      (∀ q, f q = 0 ↔ K.level (e q) = 0) ∧
      (∀ q, 1 / 4 ≤ K.radius (e q) →
        mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w q) = D.field (e q)) ∧
      ∀ q, K.level (e q) = 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level (e q)
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w q))) := by
  obtain ⟨hDs, -, ⟨hinjA, hinjB, hdisj⟩, hDz, hDa, hDb, -, -, -⟩ := id D.isGradientLike
  have hδ := K.isCutModel.delta_mem
  set w₀ : ∀ q : MN, TangentSpace (𝓡∂ 3) q := VectorField.mpullback (𝓡∂ 3) (𝓡∂ 3) e D.field
  set E : MN → ℝ := fun q => K.level (e q)
  set R : MN → ℝ := fun q => K.radius (e q)
  have hHs := K.isRegular.contMDiffOn_height
  have hRs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.radius K.domain :=
    K.isRegular.contMDiffOn_piece.mono fun x hx => hx.1
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun q =>
    ((hRs.contMDiffAt (K.isOpen_domain.mem_nhds (hK.mem_domain q))).comp q
      (hK.contMDiff q)).continuousAt
  have hpush : ∀ q, mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w₀ q) = D.field (e q) :=
    hK.mfderiv_mpullback D.field
  have hw₀ : ∀ q, w₀ q = 0 ↔ D.field (e q) = 0 := fun q => by
    rw [← hpush q]
    exact ⟨fun h => by rw [h]; exact map_zero (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q), fun h =>
      hK.injective_mfderiv q (h.trans (map_zero (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q)).symm)⟩
  -- the zeros
  have hlift : ∀ p, D.field p = 0 → ∃ q, (𝓡∂ 3).IsInteriorPoint q ∧ e q = p := fun p hp =>
    hK.exists_preimage (K.mem_domain_of_field_eq_zero hp).1 (K.steepProfile_lt_of_zero hp)
  choose aN haI haN using fun i => hlift _ ((hDz _).2 (Or.inl ⟨i, rfl⟩))
  choose bN hbI hbN using fun j => hlift _ ((hDz _).2 (Or.inr ⟨j, rfl⟩))
  have hzero : ∀ q, w₀ q = 0 ↔ q ∈ range aN ∪ range bN := fun q => by
    rw [hw₀, hDz]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      exacts [Or.inl ⟨i, hK.isEmbedding.injective ((haN i).trans hi)⟩,
        Or.inr ⟨j, hK.isEmbedding.injective ((hbN j).trans hj)⟩]
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      exacts [Or.inl ⟨i, (haN i).symm⟩, Or.inr ⟨j, (hbN j).symm⟩]
  have hout : ∀ q ∈ (𝓡∂ 3).boundary MN, ∀ v : TangentSpace (𝓡∂ 3) q, (show E3 from v) 0 < 0 →
      Manifold.IsOutwardPointing (𝓡∂ 3) q v := fun q hq v hv =>
    (Manifold.isOutwardPointing_iff_apply_zero_neg q v).2 ⟨hq, hv⟩
  obtain ⟨w, f, hf, hf0, hU, -, -, hEw⟩ := γN.exists_isGradientLike_of_level hK.tori_eq
    (w₀ := w₀) (ContMDiff.mpullback_vectorField (V := D.field) hDs hK.contMDiff
      hK.isInvertible_mfderiv (by simp)) (E := E)
    (fun q => (hHs.contMDiffAt (K.isOpen_domain.mem_nhds (hK.mem_domain q))).comp q
      (hK.contMDiff q))
    (fun q => (hK.abs_level_le q).trans_lt (by norm_num))
    (fun q hq => by
      refine lt_of_lt_of_eq ?_ (hK.mfderiv_comp_apply hHs q (w₀ q)).symm
      rw [hpush q]
      exact K.isRegular.mfderiv_height_pos _ (hK.mem_domain q).1 (hK.mem_domain q).2
        fun h => hq ((hw₀ q).2 h))
    (a := aN) (b := bN) (fun i i' hii => hinjA (by rw [← haN, ← haN, hii]))
    (fun j j' hjj => hinjB (by rw [← hbN, ← hbN, hjj]))
    (disjoint_left.2 fun _ ⟨i, hi⟩ ⟨j, hj⟩ => disjoint_left.1 hdisj ⟨i, (haN i).symm⟩
      ⟨j, by rw [← hbN, hj, ← hi]⟩) hzero
    (fun i => ⟨hK.hasStandardZero_pull (X := D.field) (k := 1) (haI i)
      (by rw [haN i]; exact (hDa i).1), by
        show K.level (e (aN i)) < 0
        rw [haN i]
        exact K.isRegular.lowerZero_neg i⟩)
    (fun j => ⟨hK.hasStandardZero_pull (X := D.field) (k := 2) (hbI j)
      (by rw [hbN j]; exact (hDb j).1), by
        show 0 < K.level (e (bN j))
        rw [hbN j]
        exact K.isRegular.upperZero_pos j⟩)
    (fun q hq => ⟨hK.width_mem.1.trans_le (hK.le_level q hq),
      hout q (γN.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq)))) _
        ((hK.mpullback_apply_zero_sign q).1 hq)⟩)
    (fun q hq => ⟨(hK.level_le q hq).trans_lt (neg_lt_zero.2 hK.width_mem.1),
      hout q (γN.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))) _
        (neg_lt_zero.2 ((hK.mpullback_apply_zero_sign q).2 hq))⟩)
    hK.width_mem.1 hK.level_collar (U := {q | R q < 1 / 4})
    (isOpen_lt hRc continuous_const) fun q hq => by
      obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hq
      have ha := hK.width_mem
      have hat : |a * t| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos ha.1]
        calc a * |t| ≤ 1 / 4 * 1 :=
              mul_le_mul ha.2 (abs_le.2 ht) (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := mul_one _
      have hb := (hK.mem_boundary_iff _).1 (γN.collar_subset i (mem_range_self (z, t)))
      show K.radius _ < _
      rw [← hb, hK.level_collar i z t ht,
        K.isBandProfile.steepProfile_of_abs_le (hat.trans (by norm_num))]
      have h2 : (a * t) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (a * t)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ.1.le, hδ.2]
  refine ⟨w, f, aN, bN, hf, haN, hbN, hf0, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hU q hq.not_gt]
    exact hpush q
  · exact lt_of_lt_of_eq (hEw q fun h0 => K.level_ne_zero_of_field_eq_zero ((hw₀ q).1 h0) hq)
      (hK.mfderiv_comp_apply hHs q (w q))

end FarFloer.Sutured.CutData.IsModelCopy

end
