/-
The bundle of a field of complex lines, as a bundle in the sense of bifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FixedSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineFrames

/-!
# The bundle of a field of lines in the charts

A smooth field of complex lines in `ℂ^2` has sections without zeros over charts on convex domains.
They are the frames of a bundle with structure group `SO(3)`, and the bundle of quaternion algebras
of this one is that of the lines.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.onPair`: a matrix as a map of pairs of complex numbers.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_lineFrames_of_isLineField`: the sections.
* `FurtherProofs.InstantonKnot.Official.LineFrames.isOfLine`: the bundle is that of the lines.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- A matrix as a map of pairs of complex numbers. -/
def onPair (P : Matrix (Fin 2) (Fin 2) ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  P 0 0 • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
    P 0 1 • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ) +
      P 1 0 • (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
        P 1 1 • (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ)

theorem onPair_apply (P : Matrix (Fin 2) (Fin 2) ℂ) (v : ℂ × ℂ) :
    onPair P v = (P 0 0 * v.1 + P 0 1 * v.2, P 1 0 * v.1 + P 1 1 * v.2) := by
  ext <;> simp [onPair]

variable {P : Matrix (Fin 2) (Fin 2) ℂ} {u : Fin 2 → ℂ} {v w : ℂ × ℂ}

/-- The vectors which a projection onto a line keeps are the multiples of a unit vector. -/
theorem onPair_eq_iff (h : ProjectsOnto P u) :
    onPair P v = v ↔ ∃ c : ℂ, v = (c * u 0, c * u 1) := by
  have h1 := h.sum_eq
  rw [Fin.sum_univ_two] at h1
  rw [onPair_apply]
  constructor
  · intro hv
    refine ⟨conj (u 0) * v.1 + conj (u 1) * v.2, ?_⟩
    conv_lhs => rw [← hv]
    simp only [h.apply_eq]
    ext1 <;> ring
  · rintro ⟨c, rfl⟩
    simp only [h.apply_eq]
    ext1
    · linear_combination c * u 0 * h1
    · linear_combination c * u 1 * h1

/-- The unit vector in the direction of a pair. -/
def unitPair (v : ℂ × ℂ) : Fin 2 → ℂ := ![(√(lengthSq v))⁻¹ • v.1, (√(lengthSq v))⁻¹ • v.2]

/-- It depends smoothly on the pair. -/
theorem contDiffAt_unitPair (hv : v ≠ 0) (a : Fin 2) :
    ContDiffAt ℝ ∞ (fun v => unitPair v a) v := by
  have h1 : ContDiff ℝ ∞ lengthSq := by
    have h (L : ℂ × ℂ →L[ℝ] ℂ) : ContDiff ℝ ∞ fun v => Complex.normSq (L v) := by
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.comp L).contDiff.mul (Complex.reCLM.comp L).contDiff).add
        ((Complex.imCLM.comp L).contDiff.mul (Complex.imCLM.comp L).contDiff)
    exact (h (.fst ℝ ℂ ℂ)).add (h (.snd ℝ ℂ ℂ))
  have h2 : ContDiffAt ℝ ∞ (fun v => (√(lengthSq v))⁻¹) v :=
    (h1.contDiffAt.sqrt (lengthSq_pos hv).ne').inv (Real.sqrt_pos.2 (lengthSq_pos hv)).ne'
  fin_cases a
  exacts [h2.smul contDiffAt_fst, h2.smul contDiffAt_snd]

/-- It has length one. -/
theorem sum_unitPair (hv : v ≠ 0) : ∑ a, unitPair v a * conj (unitPair v a) = 1 := by
  have h1 := lengthSq_pos hv
  have h2 : (√(lengthSq v))⁻¹ * (√(lengthSq v))⁻¹ * lengthSq v = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  rw [Fin.sum_univ_two, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add,
    ← Complex.ofReal_one, ← h2]
  simp only [unitPair, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul,
    Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add]
  rfl

/-- The projection onto a line in terms of a vector of the line. -/
theorem projectsOnto_unitPair (h : ProjectsOnto P u) (hv : onPair P v = v) (h0 : v ≠ 0) :
    ProjectsOnto P (unitPair v) := by
  obtain ⟨c, hc⟩ := (onPair_eq_iff h).1 hv
  have h1 := h.sum_eq
  have h2 := sum_unitPair h0
  rw [Fin.sum_univ_two] at h1 h2
  obtain ⟨d, hd⟩ : ∃ d : ℂ, ∀ a, unitPair v a = d * u a :=
    ⟨((√(lengthSq v) : ℝ) : ℂ)⁻¹ * c, fun a => by
      fin_cases a <;> simp [unitPair, hc, Complex.real_smul, mul_assoc]⟩
  refine ⟨sum_unitPair h0, fun a b => ?_⟩
  simp only [hd, map_mul] at h2 ⊢
  rw [h.apply_eq]
  linear_combination u a * conj (u b) * (d * conj d * h1 - h2)

/-- The automorphism over a rotation about the first axis. -/
theorem quaternionTurn_turn (z : Circle) (p : ℍ[ℝ]) : quaternionTurn (turn z) p = lineTurn z p := by
  obtain ⟨c, rfl⟩ : ∃ c : Circle, c * c = z := ⟨GaugeAnalysis.SphereMarking.root true z,
    GaugeAnalysis.SphereMarking.root_mul_self true z⟩
  rw [quaternionTurn_of_lifts (isRotation_turn _) (liftsRotation_axisSpin c), lineTurn_apply]
  have h := normSq_circle c
  obtain ⟨a0, a1, a2, a3⟩ := axisSpin_components c
  ext <;> simp [a0, a1, a2, a3, Circle.coe_mul]
  · linear_combination p.re * h
  · linear_combination p.imI * h
  · ring
  · ring

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {P : M → Matrix (Fin 2) (Fin 2) ℂ}

/-- **Sections of a field of lines** in charts on convex domains. -/
theorem exists_lineFrames_of_isLineField (hP : IsLineField I P)
    (hA : ∀ i, Convex ℝ (A.domain i)) : ∃ s : LineFrames A, ∀ i, ∀ x ∈ A.domain i,
      onPair (P (A.chart i x)) (s.toFun i x) = s.toFun i x := by
  have hsm (i : A.Index) (a b : Fin 2) :
      ContDiffOn ℝ ∞ (fun x => P (A.chart i x) a b) (A.domain i) := fun x hx =>
    (((hP.contMDiff a b).contMDiffAt.comp x
      (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx))).contDiffAt).contDiffWithinAt
  have key (i : A.Index) : ∃ s : Coord n → ℂ × ℂ, ContDiffOn ℝ ∞ s (A.domain i) ∧
      ∀ x ∈ A.domain i, s x ≠ 0 ∧
        ((2 : ℝ) • onPair (P (A.chart i x)) - .id ℝ (ℂ × ℂ)) (s x) = s x := by
    refine exists_fixed_section (A.isOpen_domain i) (hA i) ?_ (fun x hx v => ?_) fun x hx => ?_
    · exact (((((hsm i 0 0).smul contDiffOn_const).add ((hsm i 0 1).smul contDiffOn_const)).add
        ((hsm i 1 0).smul contDiffOn_const)).add ((hsm i 1 1).smul contDiffOn_const)).const_smul
          (2 : ℝ) |>.sub contDiffOn_const
    · obtain ⟨u, hu⟩ := hP.exists_projectsOnto (A.chart i x)
      have h1 : onPair (P (A.chart i x)) (onPair (P (A.chart i x)) v) =
          onPair (P (A.chart i x)) v := (onPair_eq_iff hu).2
        ⟨conj (u 0) * v.1 + conj (u 1) * v.2, by
          rw [onPair_apply]
          simp only [hu.apply_eq]
          ext1 <;> ring⟩
      simp only [sub_apply, smul_apply, map_sub, map_smul,
        h1, ContinuousLinearMap.id_apply]
      module
    · obtain ⟨u, hu⟩ := hP.exists_projectsOnto (A.chart i x)
      have h1 : onPair (P (A.chart i x)) (u 0, u 1) = (u 0, u 1) :=
        (onPair_eq_iff hu).2 ⟨1, by simp⟩
      refine ⟨(u 0, u 1), fun h0 => ?_, ?_⟩
      · have h2 := hu.sum_eq
        rw [Fin.sum_univ_two, show u 0 = 0 from congrArg Prod.fst h0,
          show u 1 = 0 from congrArg Prod.snd h0] at h2
        simp at h2
      · rw [sub_apply, smul_apply, h1,
          ContinuousLinearMap.id_apply]
        module
  choose s hs hs' using key
  have hfix (i : A.Index) (x : Coord n) (hx : x ∈ A.domain i) :
      onPair (P (A.chart i x)) (s i x) = s i x := by
    have h1 := (hs' i x hx).2
    rw [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, sub_eq_iff_eq_add, ← two_smul ℝ (s i x)] at h1
    exact smul_right_injective _ two_ne_zero h1
  refine ⟨⟨s, hs, fun i x hx => (hs' i x hx).1, fun i j x hx y hy h => ?_⟩, hfix⟩
  obtain ⟨u, hu⟩ := hP.exists_projectsOnto (A.chart i x)
  obtain ⟨c, hc⟩ := (onPair_eq_iff hu).1 (hfix i x hx)
  obtain ⟨d, hd⟩ := (onPair_eq_iff (h ▸ hu)).1 (hfix j y hy)
  rw [hc, hd]
  ring

/-- Unit vectors of a line in two charts differ by the change of frames. -/
theorem LineFrames.unitPair_eq (s : LineFrames A) {i j : A.Index} {x y : Coord n}
    (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) (a : Fin 2) :
    unitPair (s.toFun i x) a = s.change i j x y * unitPair (s.toFun j y) a := by
  have h1 := s.smul_eq hx hy h
  have hp := s.product_ne_zero hx hy h
  have hi := s.size_pos hx
  have hj := s.size_pos hy
  have hn : ‖s.product i j x y‖ = √(lengthSq (s.toFun i x)) * √(lengthSq (s.toFun j y)) := by
    rw [← Real.sqrt_mul hi.le, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      LineFrames.product, normSq_spinorInner (s.proportional i j x hx y hy h)]
  have e (v : ℂ × ℂ) : unitPair v a = ((√(lengthSq v) : ℝ) : ℂ)⁻¹ * ![v.1, v.2] a := by
    fin_cases a <;> simp [unitPair, Complex.real_smul]
  have h2 : s.product i j x y * ![(s.toFun j y).1, (s.toFun j y).2] a =
      ((√(lengthSq (s.toFun j y)) : ℝ) : ℂ) * (√(lengthSq (s.toFun j y)) : ℝ) *
        ![(s.toFun i x).1, (s.toFun i x).2] a := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hj.le]
    fin_cases a
    exacts [congrArg Prod.fst h1, congrArg Prod.snd h1]
  have h3 : ((√(lengthSq (s.toFun i x)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hi).ne'
  have h4 : ((√(lengthSq (s.toFun j y)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hj).ne'
  rw [e, e, LineFrames.change, coe_phase hp, hn, Complex.ofReal_mul]
  field_simp
  linear_combination -h2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **The bundle of sections of a line in the charts** is that of the line. -/
theorem LineFrames.isOfLine (s : LineFrames A) (hP : ∀ x, ∃ u, ProjectsOnto (P x) u)
    (hs : ∀ i, ∀ x ∈ A.domain i, onPair (P (A.chart i x)) (s.toFun i x) = s.toFun i x) :
    (quaternionBundle (I := I) g ho hA s.isConnection_form).IsOfLine P := by
  set C := frameCover (I := I) g ho hA
  let F := bundleCover (I := I) g ho hA s.isConnection_form
  have hc (k l : C.Index) (x : M) (p : ℍ[ℝ]) :
      F.change k l x p = lineTurn (s.change l.1 k.1 (inv A l.1 x) (inv A k.1 x)) p :=
    quaternionTurn_turn _ p
  refine ⟨fun _ => .refl ℝ ℍ[ℝ], fun x => unitPair (s.toFun (C.first x).1 (inv A (C.first x).1 x)),
    fun _ _ _ => rfl, fun x => ?_, ?_, fun a => ?_⟩
  · obtain ⟨u, hu⟩ := hP x
    have hx := inv_spec (C.mem_source_first x)
    have h1 := hs _ _ hx.1
    rw [hx.2] at h1
    exact projectsOnto_unitPair hu h1 (s.ne_zero _ _ hx.1)
  · refine F.isSmooth_glue (s := fun _ _ => ofPair Complex.I 0) (fun k l x _ _ => ?_)
      fun _ => contMDiffOn_const
    rw [hc]
    exact (lineTurn_ofPair _ _ _).trans (by rw [mul_zero])
  · refine F.isSmooth_glue
      (s := fun k x => ofPair 0 (conj (unitPair (s.toFun k.1 (inv A k.1 x)) a)))
      (fun k l x hk hl => ?_) fun k x hx => ?_
    · have hk := inv_spec hk
      have hl := inv_spec hl
      rw [hc]
      refine (lineTurn_ofPair _ _ _).trans (congrArg (ofPair 0) ?_)
      rw [s.unitPair_eq hl.1 hk.1 (hl.2.trans hk.2.symm), map_mul]
      linear_combination conj (unitPair (s.toFun k.1 (inv A k.1 x)) a) * conj_mul_circle _
    · have hd := (A.isOpen_domain k.1).mem_nhds (inv_spec hx).1
      exact ((contDiff_ofPair.comp (contDiff_const.prodMk
        Complex.conjCLE.contDiff)).contMDiff.contMDiffAt.comp x
          (((contDiffAt_unitPair (s.ne_zero k.1 _ (inv_spec hx).1) a).comp _
            ((s.contDiffOn k.1).contDiffAt hd)).contMDiffAt.comp x
            ((wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
              ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hx)))).contMDiffWithinAt

end FurtherProofs.InstantonKnot.Official
