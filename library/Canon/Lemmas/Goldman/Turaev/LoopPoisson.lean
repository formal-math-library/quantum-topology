/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Goldman.LoopValue
import Canon.Lemmas.Goldman.Loops.TransversePairs
import Canon.Lemmas.Poisson.PolynomialBracket
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Poisson bracket on the polynomials in loops

Goldman's bracket of classes gives the Poisson bracket on the polynomial algebra on nontrivial
classes.  A trivial class has zero bracket with every class, as a constant loop off the range of a
curve has no crossing with it.

## Main results

* `Goldman.exists_meetsInGeneralPosition`: every two classes have representatives in general
  position.
* `Goldman.exists_poissonAlgebra`, `Goldman.poissonAlgebra_unique`: the bracket.
-/

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

/-- Near every interior point there is an interior point off a given closed curve. -/
theorem exists_isInteriorPoint_notMem_range (β : C^∞⟮𝓡 1, Circle; J, S⟯) {x : S}
    (hx : J.IsInteriorPoint x) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, J.IsInteriorPoint y ∧ y ∉ range β := by
  borelize (EuclideanSpace ℝ (Fin 2))
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.addHaar
  set e := extChartAt J x with he
  have hint : IsOpen (J.interior S) := J.isOpen_interior (n := ∞) (by simp)
  have hW : interior e.target ∩ e.symm ⁻¹' (U ∩ J.interior S) ∈ 𝓝 (e x) :=
    Filter.inter_mem (isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact Filter.inter_mem hU (hint.mem_nhds hx)))
  set f : ℝ → S := circleCurve β with hf
  have hfs : ContMDiff 𝓘(ℝ, ℝ) J ∞ f := contMDiff_circleCurve β
  have hopen : IsOpen (f ⁻¹' e.source) := (isOpen_extChartAt_source x).preimage hfs.continuous
  have hd : DifferentiableOn ℝ (e ∘ f) (f ⁻¹' e.source) := by
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (e ∘ f)
        (f ⁻¹' e.source) :=
      (contMDiffOn_extChartAt (I := J) (n := ∞) (x := x)).comp hfs.contMDiffOn fun q hq => by
        rw [← extChartAt_source J]
        exact hq
    exact (contMDiffOn_iff_contDiffOn.1 hsm).differentiableOn (by simp)
  -- the line, thought of as an axis of the plane
  set L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  have hL : L ≠ ⊤ := fun h => by
    have : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ L := h ▸ Submodule.mem_top
    simp [L] at this
  set A : Set (EuclideanSpace ℝ (Fin 2)) :=
    (L : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (fun v => v (0 : Fin 2)) ⁻¹' (f ⁻¹' e.source)
  have hA : μ A = 0 := measure_mono_null inter_subset_left (Measure.addHaar_submodule μ L hL)
  have hgd : DifferentiableOn ℝ (fun v : EuclideanSpace ℝ (Fin 2) => e (f (v 0))) A :=
    hd.comp ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiable
      |>.differentiableOn) fun v hv => hv.2
  have hzero : μ (e '' (range β ∩ e.source)) = 0 := by
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      hgd hA)
    rintro _ ⟨_, ⟨⟨z, rfl⟩, hz⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨EuclideanSpace.single (0 : Fin 2) s, ⟨by simp [L], by simpa [hf, circleCurve] using hz⟩,
      by simp [hf, circleCurve]⟩
  obtain ⟨w, hwW, hwZ⟩ := not_subset.1 fun hcon => by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
    exact (Metric.measure_ball_pos μ (e x) hr).ne'
      (measure_mono_null (hball.trans hcon) hzero)
  refine ⟨e.symm w, hwW.2.1, hwW.2.2, fun hy => hwZ ?_⟩
  exact ⟨e.symm w, ⟨hy, e.map_target (interior_subset hwW.1)⟩,
    e.right_inv (interior_subset hwW.1)⟩

variable [T2Space S] (o : Manifold.Orientation J S)

include o in
/-- **Representatives in general position.** -/
theorem exists_meetsInGeneralPosition (a b : FreeLoopClass S) :
    ∃ α β : C^∞⟮𝓡 1, Circle; J, S⟯, MeetsInGeneralPosition α β ∧ curveClass α = a ∧
      curveClass β = b := by
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![a, b]
  refine ⟨c 0, c 1, ⟨hc.circleVelocity_ne_zero 0, hc.circleVelocity_ne_zero 1, ?_,
    fun s t h => ⟨hc.linearIndependent_circleVelocity h (Or.inl Fin.zero_ne_one),
      fun s' h' => ?_, fun t' h' => ?_⟩⟩, hcls 0, hcls 1⟩
  · refine ((hc.finite_meetings 0 1 0 1).image
      fun q : ℝ × ℝ => (Circle.exp (2 * Real.pi * q.1), Circle.exp (2 * Real.pi * q.2))).subset ?_
    rintro ⟨z, w⟩ h
    have key : ∀ z : Circle, ∃ u ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * u) = z := fun z => by
      obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩,
        exp_two_pi_mul_eq_iff.2 ⟨⌊u⌋, (Int.fract_add_floor u).symm⟩⟩
    obtain ⟨u, hu, rfl⟩ := key z
    obtain ⟨v, hv, rfl⟩ := key w
    exact ⟨(u, v), ⟨⟨hu, hv⟩, h, fun hs => absurd hs.1 Fin.zero_ne_one⟩, rfl⟩
  · rcases hc.eq_or_eq_circle (i := 0) (j := 1) (l := 0) h h'.symm with h1 | h1 | h1
    exacts [absurd h1.1 Fin.zero_ne_one, h1.2.symm, absurd h1.1 Fin.zero_ne_one.symm]
  · rcases hc.eq_or_eq_circle (i := 0) (j := 1) (l := 1) h (h.trans h'.symm) with h1 | h1 | h1
    exacts [absurd h1.1 Fin.zero_ne_one, absurd h1.1 Fin.zero_ne_one, h1.2.symm]

/-- **A trivial class has zero bracket with every class.** -/
theorem classPairing_eq_zero_of_isTrivial {a : FreeLoopClass S} (ha : a.IsTrivial)
    (b : FreeLoopClass S) :
    classPairing o (Finsupp.single a 1) (Finsupp.single b 1) = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 hne
  have hcomp := (component_of_classPairing_ne_zero o hx).1
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨c, hc, hcls⟩ := exists_isDiagram_curveClass o ![b]
  have hint : J.IsInteriorPoint (c 0 1) := by
    obtain ⟨t, ht⟩ := Circle.exists_exp_two_pi_mul (1 : Circle)
    rw [← ht]
    exact hc.isInteriorPoint 0 t
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J S
  obtain ⟨y, hy, -, hyn⟩ := exists_isInteriorPoint_notMem_range (c 0) hint
    ((IsOpen.pathComponent (c 0 1)).mem_nhds (mem_pathComponent_self _))
  have hj : Joined p y := by
    have h1 : Joined p (c 0 1) := Quotient.exact
      (hcomp.trans ((congrArg FreeLoopClass.component (hcls 0).symm).trans
        (component_curveClass (c 0) 1)))
    exact h1.trans hy
  have hα : curveClass (ContMDiffMap.const y : C^∞⟮𝓡 1, Circle; J, S⟯) =
      FreeLoopClass.mk (ContinuousMap.const Circle p) := by
    obtain ⟨γ⟩ := hj.symm
    exact Quotient.sound ⟨⟨⟨fun q => γ q.1, by fun_prop⟩, fun z => γ.source, fun z => γ.target⟩⟩
  have hno : ∀ s t, (ContMDiffMap.const y : C^∞⟮𝓡 1, Circle; J, S⟯) s ≠ c 0 t := fun s t h =>
    hyn ⟨t, h.symm⟩
  have h2 := loopBracket_eq_classPairing o (α := ContMDiffMap.const y)
    (hc.circleVelocity_ne_zero 0) fun s t h => absurd h (hno s t)
  rw [hα, hcls 0] at h2
  refine hne (h2.symm.trans ?_)
  have : IsEmpty {st : Circle × Circle //
      (ContMDiffMap.const y : C^∞⟮𝓡 1, Circle; J, S⟯) st.1 = c 0 st.2} :=
    ⟨fun st => hno _ _ st.2⟩
  exact finsum_of_isEmpty _

variable (S) in
/-- The linear extension of the value of a class to combinations of classes. -/
def combinationValue (N : ℕ) : (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] LoopAlgebra S :=
  Finsupp.linearCombination ℤ (loopValue N)

omit [T2Space S] in
/-- The value of Goldman's sum over the crossings of curves with finitely many crossings. -/
theorem combinationValue_loopBracket (N : ℕ) {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    (h : {st : Circle × Circle | α st.1 = β st.2}.Finite) :
    combinationValue S N (loopBracket o α β) =
      ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
        intersectionSign o α β st.1.1 st.1.2 •
          loopValue N (FreeLoopClass.mk (productLoop α β st.1.1 st.1.2 st.2)) := by
  have : Finite {st : Circle × Circle // α st.1 = β st.2} := h.to_subtype
  rw [loopBracket, ← LinearMap.toAddMonoidHom_coe, AddMonoidHom.map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun st => Finsupp.linearCombination_single ℤ _ _

/-- The bracket of two classes in general position. -/
theorem combinationValue_classPairing (N : ℕ) {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    (h : MeetsInGeneralPosition α β) :
    combinationValue S N
        (classPairing o (Finsupp.single (curveClass α) 1) (Finsupp.single (curveClass β) 1)) =
      ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
        intersectionSign o α β st.1.1 st.1.2 •
          loopValue N (FreeLoopClass.mk (productLoop α β st.1.1 st.1.2 st.2)) := by
  rw [← loopBracket_eq_classPairing o h.2.1 fun s t e => (h.2.2.2 s t e).1]
  exact combinationValue_loopBracket o N h.2.2.1

open PoissonAlgebra in
/-- **The Poisson bracket on the polynomials in loops.** -/
theorem exists_poissonAlgebra (N : ℕ) :
    ∃ P : PoissonAlgebra ℚ (LoopAlgebra S), ∀ a b : FreeLoopClass S,
      P.bracket (loopValue N a) (loopValue N b) =
        combinationValue S N (classPairing o (Finsupp.single a 1) (Finsupp.single b 1)) := by
  have hself := (hasWellDefinedBracket o).classPairing_self
  have hswap : ∀ u v, classPairing o u v = -classPairing o v u := fun u v => by
    have h1 := hself (u + v)
    simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  set c : {a : FreeLoopClass S // ¬ a.IsTrivial} → {a : FreeLoopClass S // ¬ a.IsTrivial} →
      LoopAlgebra S := fun a b =>
    combinationValue S N (classPairing o (Finsupp.single a.1 1) (Finsupp.single b.1 1)) with hcdef
  have hc : ∀ a b, c a b = -c b a := fun a b => by
    simp only [hcdef]
    rw [hswap, map_neg]
  have hval : ∀ a b, polyBracket c (loopValue N a) (loopValue N b) =
      combinationValue S N (classPairing o (Finsupp.single a 1) (Finsupp.single b 1)) := by
    intro a b
    by_cases ha : a.IsTrivial
    · rw [loopValue, dif_pos ha, polyBracket_C_left, classPairing_eq_zero_of_isTrivial o ha,
        map_zero]
    by_cases hb : b.IsTrivial
    · rw [show loopValue N b = _ from dif_pos hb, polyBracket_C_right, hswap,
        classPairing_eq_zero_of_isTrivial o hb, neg_zero, map_zero]
    rw [show loopValue N a = _ from dif_neg ha, show loopValue N b = _ from dif_neg hb,
      polyBracket_X_X hc]
  have hcomb : ∀ u v, polyBracket c (combinationValue S N u) (combinationValue S N v) =
      combinationValue S N (classPairing o u v) := by
    intro u v
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
    | single a i =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | single b j =>
      rw [← Finsupp.smul_single_one a i, ← Finsupp.smul_single_one b j]
      simp only [map_smul, LinearMap.smul_apply, map_zsmul]
      simp only [combinationValue, Finsupp.linearCombination_single, one_smul]
      exact congrArg (j • ·) (congrArg (i • ·) (hval a b))
  have hX : ∀ a : {a : FreeLoopClass S // ¬ a.IsTrivial},
      (MvPolynomial.X a : LoopAlgebra S) = combinationValue S N (Finsupp.single a.1 1) :=
    fun a => by
      rw [combinationValue, Finsupp.linearCombination_single, one_smul, loopValue, dif_neg a.2]
  obtain ⟨P, hP, -⟩ := exists_bracket_X_X c (fun a => by simp only [hcdef]; rw [hself, map_zero])
    hc fun i j k => by
      rw [hX i, hX j, hX k]
      simp only [hcdef] at hcomb ⊢
      simp only [hcomb]
      rw [← map_add]
      congr 1
      have hJ := classPairing_jacobi o (Finsupp.single i.1 1) (Finsupp.single j.1 1)
        (Finsupp.single k.1 1)
      rw [hswap (Finsupp.single k.1 1) (classPairing o (Finsupp.single i.1 1) _),
        hswap (Finsupp.single k.1 1) (Finsupp.single i.1 1), map_neg] at hJ
      have h2 := hJ
      rw [add_assoc, ← neg_add, ← sub_eq_add_neg, sub_eq_zero] at h2
      rw [h2, add_comm]
  exact ⟨P, fun a b => by rw [hP, hval]⟩

include o in
/-- **The bracket is unique.** -/
theorem poissonAlgebra_unique (N : ℕ) {P P' : PoissonAlgebra ℚ (LoopAlgebra S)}
    (h : ∀ α β : C^∞⟮𝓡 1, Circle; J, S⟯, MeetsInGeneralPosition α β →
      ¬ (curveClass α).IsTrivial → ¬ (curveClass β).IsTrivial →
      P.bracket (loopValue N (curveClass α)) (loopValue N (curveClass β)) =
        P'.bracket (loopValue N (curveClass α)) (loopValue N (curveClass β))) :
    P = P' := by
  refine PoissonAlgebra.eq_of_bracket_X_X fun a b => ?_
  obtain ⟨α, β, hαβ, ha, hb⟩ := exists_meetsInGeneralPosition o a.1 b.1
  have := h α β hαβ (ha ▸ a.2) (hb ▸ b.2)
  rwa [ha, hb, loopValue, dif_neg a.2, loopValue, dif_neg b.2] at this

end Goldman
