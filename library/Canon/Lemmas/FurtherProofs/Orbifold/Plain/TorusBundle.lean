/-
The bundle over the torus which is odd at given points.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PointLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.OddTurn
import Canon.Surface.Torus
import Mathlib.Topology.Separation.Connected

/-!
# Bundles over the torus

For each finite set of points of the torus there is a bundle of quaternion algebras which is framed
by constants off these points, and the frame turns round each of them.  If their number is odd, then
the bundle is odd over the torus.

## Main result

* `FurtherProofs.Orbifold.exists_torusBundle`
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold Module

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] plainSpace

/-- A metric of the circle with its counterclockwise orientation. -/
private theorem exists_circleMetric : ∃ S : InstantonKnot.MetricFrame (𝓡 1) Circle 1, ∀ t : ℝ,
    ∃ a : ℝ, 0 < a ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) = a • S.frame 0 (Circle.exp t) := by
  obtain ⟨S, h, hS⟩ := InstantonKnot.MetricFrame.exists_isOriented Surface.circleOrientation
    finrank_euclideanSpace_fin one_pos
  refine ⟨S, fun t => ?_⟩
  have h1 : Subsingleton (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := (finCongr h).subsingleton
  obtain ⟨B, hB, h2⟩ := InstantonKnot.exists_matrix_of_frameSign
    (frameSign_basis_of_eq (b := (Surface.circleFrame (Circle.exp t)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)) rfl) (hS (Circle.exp t))
  let k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := Fin.cast h.symm 0
  rw [Matrix.det_eq_elem_of_subsingleton B k] at hB
  refine ⟨B k k, hB, ?_⟩
  have h3 := h2 k
  rw [Fintype.sum_subsingleton _ k, Basis.reindex_apply, Surface.circleFrame_apply] at h3
  refine Eq.trans ?_ h3
  exact ((Surface.circleTangent_exp t).trans (one_smul ℝ _)).symm

/-- The covering of the torus by the plane. -/
private def torusCover (z : ℝ × ℝ) : Circle × Circle := (Circle.exp z.1, Circle.exp z.2)

private theorem hasMFDerivAt_torusCover (z : ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover z
      (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp z.1).comp (.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp z.2).comp (.snd ℝ ℝ ℝ))) := by
  have h (t : ℝ) := (contMDiff_circleExp (m := 1) t).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  exact ((h z.1).comp z hasFDerivAt_fst.hasMFDerivAt).prodMk
    ((h z.2).comp z hasFDerivAt_snd.hasMFDerivAt)

/-- **The metric of the torus.** -/
private theorem exists_torusMetric :
    ∃ T : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2, ∀ z,
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover z (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
          ∑ j, A i j • T.frame j (torusCover z) := by
  obtain ⟨S, hS⟩ := exists_circleMetric
  refine ⟨S.prod S, fun z => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hS z.1
  obtain ⟨b, hb, hb'⟩ := hS z.2
  refine ⟨.diagonal ![a, b], by simpa using mul_pos ha hb, fun i => ?_⟩
  refine Eq.trans ?_ (Fintype.sum_eq_single i fun j hj => ?_).symm
  · rw [(hasMFDerivAt_torusCover z).mfderiv, Matrix.diagonal_apply_eq]
    have h0 (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (0 : ℝ) = 0 := map_zero _
    fin_cases i
    · exact Prod.ext ha' ((h0 z.2).trans (smul_zero a).symm)
    · exact Prod.ext ((h0 z.1).trans (smul_zero b).symm) hb'
  · rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]

private theorem contMDiff_torusCover :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusCover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

private theorem surjective_mfderiv_torusCover (z : ℝ × ℝ) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) torusCover z) := by
  have h (t : ℝ) := ((isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
    (by simp)).surjective
  rintro ⟨v, w⟩
  obtain ⟨s, hs⟩ := h z.1 v
  obtain ⟨t, ht⟩ := h z.2 w
  exact ⟨(s, t), (congrArg (fun L : ℝ × ℝ →L[ℝ] _ => L (s, t))
    (hasMFDerivAt_torusCover z).mfderiv).trans (Prod.ext hs ht)⟩

/-- A turn which does not begin at the point `q` of the circle meets it once. -/
private theorem exists_turn {c : ℝ} {q : Circle} (hq : q ≠ Circle.exp (2 * π * c)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * (s + c)) = q ↔ s = t := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective q
  let t := Int.fract (a / (2 * π) - c)
  have ht : Circle.exp (2 * π * (t + c)) = Circle.exp a := by
    refine Circle.exp_eq_exp.2 ⟨-⌊a / (2 * π) - c⌋, ?_⟩
    rw [show t = a / (2 * π) - c - ⌊a / (2 * π) - c⌋ from rfl]
    push_cast
    field_simp
    ring
  have ht0 : 0 < t := (Int.fract_nonneg _).lt_of_ne fun h => hq (by
    rw [← ht, show t = 0 from h.symm, zero_add])
  have ht1 : t < 1 := Int.fract_lt_one _
  refine ⟨t, ⟨ht0, ht1⟩, fun s hs => ⟨fun h => ?_, fun h => h ▸ ht⟩⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans ht.symm)
  have h1 : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)
  have h2 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith [hs.2])
  have h3 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hs.1])
  rw [h1, show m = 0 by lia, Int.cast_zero, add_zero]

private theorem apply_eq_zero {P : Set (Circle × Circle)}
    {Q : Circle × Circle → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : InstantonKnot.IsLineOf ((𝓡 1).prod (𝓡 1)) P Q) {x : Circle × Circle} (hx : x ∈ P) :
    Q x 0 1 = 0 := by
  obtain ⟨s, hs⟩ := hQ.exists_projectsOnto x
  have h := (hQ.eq_zero_iff x).2 hx
  rw [hs.apply_eq, mul_eq_zero, map_eq_zero, or_self] at h
  rw [hs.apply_eq, h, zero_mul]

/-- The bundle of a line which is dual to an odd number of points is odd over the torus. -/
private theorem isOddTorus_of_isLineOf {P : Finset (Circle × Circle)}
    {Q : Circle × Circle → Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : InstantonKnot.IsLineOf ((𝓡 1).prod (𝓡 1)) (P : Set (Circle × Circle)) Q)
    {T : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
    {G : InstantonKnot.QuaternionBundle T} (hG : G.IsOfLine Q) (hP : Odd P.card) :
    G.IsOddTorus fun z => (Circle.exp (2 * π * z.1), Circle.exp (2 * π * z.2)) := by
  classical
  have : Nontrivial Circle := ⟨1, Circle.exp π, fun h =>
    absurd (congrArg (fun w : Circle => (w : ℂ).re) h) (by norm_num)⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (P.image Prod.fst ∪ P.image Prod.snd)
  obtain ⟨c, rfl⟩ : ∃ c, Circle.exp (2 * π * c) = e := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective e
    exact ⟨a / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  choose! τ hτ hτ' using fun q hq => exists_turn (c := c) (q := q) hq
  have he' {x : Circle × Circle} (hx : x ∈ P) :
      x.1 ≠ Circle.exp (2 * π * c) ∧ x.2 ≠ Circle.exp (2 * π * c) := by
    rw [Finset.mem_union, not_or] at he
    exact ⟨fun h => he.1 (h ▸ Finset.mem_image_of_mem _ hx),
      fun h => he.2 (h ▸ Finset.mem_image_of_mem _ hx)⟩
  let ψ (z : ℝ × ℝ) : ℝ × ℝ := (2 * π) • (z + (c, c))
  have hψ (z : ℝ × ℝ) : HasFDerivAt ψ ((2 * π) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
    ((hasFDerivAt_id z).add_const (c, c)).const_smul (2 * π)
  have hψ' : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ :=
    ((contDiff_const_smul _).comp (contDiff_id.add contDiff_const)).contMDiff
  have h1 := (hQ.comp contMDiff_torusCover fun z _ => surjective_mfderiv_torusCover z).comp
    hψ' fun z _ v => ⟨(2 * π)⁻¹ • v, by
      rw [mfderiv_eq_fderiv, (hψ z).fderiv]
      exact smul_inv_smul₀ Real.two_pi_pos.ne' v⟩
  let w := ψ ⁻¹' (torusCover ⁻¹' (P : Set (Circle × Circle)))
  let σ (x : Circle × Circle) : ℝ × ℝ := (τ x.1, τ x.2)
  have hσ {x : Circle × Circle} (hx : x ∈ P) : σ x ∈ Ioo 0 1 ×ˢ Ioo 0 1 :=
    ⟨hτ _ (he' hx).1, hτ _ (he' hx).2⟩
  have hσ' {x : Circle × Circle} (hx : x ∈ P) {z : ℝ × ℝ} (hz : z ∈ Icc 0 1) :
      torusCover (ψ z) = x ↔ z = σ x := by
    rw [Prod.ext_iff, Prod.ext_iff]
    exact and_congr (hτ' _ (he' hx).1 _ ⟨hz.1.1, hz.2.1⟩) (hτ' _ (he' hx).2 _ ⟨hz.1.2, hz.2.2⟩)
  have hσ1 {x : Circle × Circle} (hx : x ∈ P) : σ x ∈ Icc 0 1 :=
    ⟨⟨(hσ hx).1.1.le, (hσ hx).2.1.le⟩, (hσ hx).1.2.le, (hσ hx).2.2.le⟩
  have h2 : w ∩ Icc 0 1 = σ '' P := by
    refine Subset.antisymm (fun z hz => ⟨_, hz.1, ((hσ' hz.1 hz.2).1 rfl).symm⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, hσ1 hx⟩
    show torusCover (ψ (σ x)) ∈ P
    rwa [(hσ' hx (hσ1 hx)).2 rfl]
  have h3 : G.IsOddTorus fun z => torusCover (ψ z) := by
    refine hG.isOddTorus (a := 0) (w := w) (contMDiff_torusCover.comp hψ') (fun z => ?_)
      (fun z => ?_) h1.eq_zero_iff (fun z hz => ⟨1, ?_⟩) ?_ ?_
    · simp [torusCover, ψ, Circle.exp_add]
    · simp [torusCover, ψ, Circle.exp_add]
    · rw [← mfderiv_eq_fderiv]
      exact h1.surjective_mfderiv z hz
    · rw [h2, ← Prod.mk_zero_zero, ← Prod.mk_one_one, ← Icc_prod_Icc, interior_prod_eq,
        interior_Icc]
      rintro _ ⟨x, hx, rfl⟩
      exact hσ hx
    · rw [h2, InjOn.ncard_image fun x hx y hy h => ?_, ncard_coe_finset]
      · exact hP
      · rw [← (hσ' hx (hσ1 hx)).2 rfl, ← (hσ' hy (hσ1 hy)).2 rfl, h]
  have h4 := h3.comp_add_const (-(c, c))
  simpa [ψ, torusCover] using h4

/-- **The bundle over the torus** which is odd at the points of `P`.  It has a smooth section which
consists of imaginary units. -/
theorem exists_torusBundle (P : Finset (Circle × Circle)) :
    ∃ (T : InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2)
      (G : InstantonKnot.QuaternionBundle T),
      (∀ z : ℝ × ℝ, ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A.det ∧ ∀ i,
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (fun z => (Circle.exp z.1, Circle.exp z.2)) z
          (![((1 : ℝ), (0 : ℝ)), (0, 1)] i) =
            ∑ j, A i j • T.frame j (Circle.exp z.1, Circle.exp z.2)) ∧
      (∀ x ∉ P, ∀ q, G.IsSmoothAt (fun _ => q) x) ∧ G.IsSmooth (fun _ => ⟨0, 1, 0, 0⟩) ∧
      (∀ x ∈ P, (plainQuaternions G).IsOddAt (fun _ : Unit => (P : Set (Circle × Circle))ᶜ)
        (fun _ _ => 1) x) ∧
      (Odd P.card →
        G.IsOddTorus fun z => (Circle.exp (2 * π * z.1), Circle.exp (2 * π * z.2))) := by
  obtain ⟨T₀, hT₀⟩ := exists_torusMetric
  let L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℂ := .ofFinrankEq (by simp)
  obtain ⟨Q, hQ⟩ := InstantonKnot.exists_isLineOf_finset (I := (𝓡 1).prod (𝓡 1)) L P
  obtain ⟨T, F, hT, hF⟩ := hQ.toIsLineField.exists_isOfLine T₀
  obtain ⟨G, hG, hG0, hG1⟩ := hF.exists_isSmoothAt_const hQ
  refine ⟨T, G, fun z => ?_, hG0, InstantonKnot.MetricBundle.isSmooth_iff.2 fun x => ?_,
    fun x hx => ?_, fun hP => ?_⟩
  · obtain ⟨A, hA, hA'⟩ := hT₀ z
    obtain ⟨B, hB, hB'⟩ := hT.isPositive.symm.exists_matrix (torusCover z) (mem_univ _)
    refine ⟨A * B, by rw [Matrix.det_mul]; exact mul_pos hA hB, fun i => ?_⟩
    rw [InstantonKnot.sum_mul_smul]
    refine (hA' i).trans (Finset.sum_congr rfl fun j _ => congrArg (A i j • ·)
      (Eq.trans ?_ (hB' j)))
    exact (congrArg (fun L => L (T₀.frame j (torusCover z))) mfderiv_id).symm
  · by_cases hx : x ∈ P
    · exact (hG1 x hx ⟨0, 1, 0, 0⟩).congr_of_eventuallyEq
        (.of_forall fun y => (InstantonKnot.lineTurn_apply _ _).trans (by ext <;> simp) |>.symm)
    · exact hG0 x hx _
  · have hx : x ∈ P := hx
    obtain ⟨z, rfl⟩ : ∃ z, torusCover z = x :=
      ⟨(_, _), Prod.ext (Circle.exp_surjective x.1).choose_spec
        (Circle.exp_surjective x.2).choose_spec⟩
    have h1 := hQ.comp contMDiff_torusCover fun z _ => surjective_mfderiv_torusCover z
    let D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun y => Q (torusCover y) 0 1) z
    have h2 : Function.Surjective (D : ℝ × ℝ →ₗ[ℝ] ℂ) := h1.surjective_mfderiv z hx
    have h3 : Function.Bijective (D : ℝ × ℝ →ₗ[ℝ] ℂ) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 h2, h2⟩
    obtain ⟨g, hg, hg', hfg⟩ := exists_contMDiffAt_rightInverse (by simp)
      (h1.contMDiff 0 1).contMDiffAt h3
    rw [apply_eq_zero hQ hx] at hg hg' hfg
    subst hg
    refine isOddAt_plainQuaternions (f := fun y => Q y 0 1) (γ := fun ζ => torusCover (g ζ))
      (hG1 _ hx) ?_
    filter_upwards [hfg, (hg'.contDiffAt.of_le (m := 1) (by simp)).eventually (by simp)]
      with ζ h3 h4
    exact ⟨contMDiff_torusCover.continuous.continuousAt.comp h4.continuousAt, h3,
      fun hζ h => hζ (h3.symm.trans (apply_eq_zero hQ h))⟩
  · exact isOddTorus_of_isLineOf hQ hG hP

end FurtherProofs.Orbifold
