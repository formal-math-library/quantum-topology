/-
The bundle of a closed curve as the bundle of a complex line.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BundleIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineOf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique
import Mathlib.Analysis.Calculus.Implicit

/-!
# The line of a closed curve

A field of complex lines in `ℂ^2` whose first projection vanishes transversely, exactly along a
closed curve, has a bundle which is marked by the curve.  So the bundle of quaternion algebras of
each bundle which is marked by a homologous curve is that of the lines.

## Main results

* `FurtherProofs.InstantonKnot.IsLineOf.isOfLine`: the marked bundle is that of the line.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Filter Function Module Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {w w' : Set M}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ}

namespace IsLineOf

variable (h : IsLineOf I w P)
include h

theorem isClosed : IsClosed w := by
  rw [show w = {x | P x 0 0 = 0} from Set.ext fun x => (h.eq_zero_iff x).symm]
  exact isClosed_eq (h.contMDiff 0 0).continuous continuous_const

/-- At the points of the set the lines are the second axis. -/
theorem apply_eq {x : M} (hx : x ∈ w) : P x 0 1 = 0 ∧ P x 1 1 = 1 := by
  obtain ⟨u, hu⟩ := h.exists_projectsOnto x
  have h0 : u 0 = 0 := by
    have h1 := (h.eq_zero_iff x).2 hx
    rwa [hu.apply_eq, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at h1
  have h2 := hu.sum_eq
  rw [Fin.sum_univ_two, h0, zero_mul, zero_add] at h2
  exact ⟨by rw [hu.apply_eq, h0, zero_mul], by rw [hu.apply_eq, h2]⟩

/-- Near the set it is where one coordinate of the projection is zero. -/
theorem mem_iff_apply_one {x : M} (hx : P x 1 1 ≠ 0) : x ∈ w ↔ P x 0 1 = 0 := by
  obtain ⟨u, hu⟩ := h.exists_projectsOnto x
  rw [← h.eq_zero_iff, hu.apply_eq, hu.apply_eq]
  simp [hu.ne_zero hx]

/-- The set is locally a straight line in a three-manifold. -/
theorem isLocallyStraight [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hE : finrank ℝ E = 3) : IsLocallyStraight w := by
  intro x hx
  obtain ⟨L, e, hxe, -, -, he, -⟩ :=
    Manifold.exists_submersionChart (h.contMDiff 0 1) (h.surjective_mfderiv x hx)
  let Q : EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ ℂ)) ≃L[ℝ] ℝ :=
    .ofFinrankEq (by simp [hE])
  let R : ℂ ≃L[ℝ] ℝ × ℝ := .ofFinrankEq (by simp)
  let c : LineModel := (-Q (e x).1, 0)
  refine ⟨(e.restrOpen {y | P y 1 1 ≠ 0} (isOpen_ne_fun (h.contMDiff 1 1).continuous
    continuous_const)).transHomeomorph ((Q.prodCongr R).toHomeomorph.trans (.addRight c)),
    ⟨hxe, by simp [(h.apply_eq hx).2]⟩, ?_, fun z hz => ?_⟩
  · show (Q (e x).1, R (e x).2) + c = 0
    have h1 : (e x).2 = 0 := by rw [he x hxe]; exact (h.apply_eq hx).1
    simp [c, h1]
  · show z ∈ w ↔ ((Q (e z).1, R (e z).2) + c).2 = 0
    have h1 : (e z).2 = P z 0 1 := by rw [he z hz.1]; rfl
    simp [c, h1, h.mem_iff_apply_one hz.2]

/-- **The marking**: sections of the lines in the charts have a lift off the set which changes its
sign around the set. -/
theorem exists_isMarking [FiniteDimensional ℝ E] [IsManifold I ∞ M] (s : LineFrames A)
    (hs : ∀ i, ∀ x ∈ A.domain i, onPair (P (A.chart i x)) (s.toFun i x) = s.toFun i x) :
    ∃ L : SpinLift s.bundle (univ \ (∅ ∪ w)), L.IsMarking univ w := by
  have hw (i : A.Index) (x : Coord n) (hx : x ∈ A.domain i) :
      A.chart i x ∈ w ↔ (s.toFun i x).1 = 0 := by
    obtain ⟨u, hu⟩ := h.exists_projectsOnto (A.chart i x)
    obtain ⟨c, hc⟩ := (onPair_eq_iff hu).1 (hs i x hx)
    have h0 : c ≠ 0 := fun h0 => s.ne_zero i x hx (by rw [hc, h0, zero_mul, zero_mul]; rfl)
    rw [← h.eq_zero_iff, hu.apply_eq, hc]
    simp [h0]
  refine ⟨s.rootLift hw, s.isMarking_rootLift hw fun m hm => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  have hxi := (A.isOpen_domain i).mem_nhds hx
  have hch := A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)
  have hsm (a b : Fin 2) : ContDiffAt ℝ ∞ (fun y => P (A.chart i y) a b) x :=
    ((h.contMDiff a b).contMDiffAt.comp x hch).contDiffAt
  have hfst : ContDiffAt ℝ ∞ (fun y => (s.toFun i y).1) x := (s.contDiffOn_fst i).contDiffAt hxi
  obtain ⟨h01, h11⟩ := h.apply_eq hm
  have h00 := (h.eq_zero_iff _).2 hm
  have h0 : (s.toFun i x).2 ≠ 0 := fun h0 =>
    s.ne_zero i x hx (Prod.ext ((hw i x hx).1 hm) h0)
  have hne : 1 - P (A.chart i x) 0 0 ≠ 0 := by simp [h00]
  have hβ : DifferentiableAt ℝ (fun y => (s.toFun i y).2 * (1 - P (A.chart i y) 0 0)⁻¹) x :=
    (((s.contDiffOn_snd i).contDiffAt hxi).mul
      ((contDiffAt_const.sub (hsm 0 0)).inv hne)).differentiableAt (by simp)
  have hmul : (fun y => (s.toFun i y).1) =ᶠ[𝓝 x]
      fun y => P (A.chart i y) 0 1 * ((s.toFun i y).2 * (1 - P (A.chart i y) 0 0)⁻¹) := by
    filter_upwards [hxi, (contDiffAt_const.sub (hsm 0 0)).continuousAt.eventually_ne hne]
      with y hy hy0
    have h1 := congrArg Prod.fst (hs i y hy)
    rw [onPair_apply] at h1
    field_simp
    linear_combination -h1
  have hd := (((hsm 0 1).differentiableAt (by simp)).hasFDerivAt.mul
    hβ.hasFDerivAt).congr_of_eventuallyEq hmul
  have hsurj : (fderiv ℝ (fun y => (s.toFun i y).1) x).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ?_
    have h2 := mfderiv_comp x ((h.contMDiff 0 1).mdifferentiableAt (by simp))
      (hch.mdifferentiableAt (by simp))
    obtain ⟨a, ha⟩ := h.surjective_mfderiv _ hm (v * (s.toFun i x).2⁻¹)
    obtain ⟨b, rfl⟩ := (A.bijective_mfderiv i x hx (isFree_of_mem_domain hx)).2 a
    have h3 : fderiv ℝ (fun y => P (A.chart i y) 0 1) x (b : Coord n) =
        v * (s.toFun i x).2⁻¹ := by
      rw [← ha, ← mfderiv_eq_fderiv]
      exact congrArg (fun L => L b) h2
    refine ⟨(b : Coord n), (congrArg (fun L : Coord n →L[ℝ] ℂ => L b) hd.fderiv).trans ?_⟩
    have h4 (L L' : Coord n →L[ℝ] ℂ) (y z : ℂ) : (y • L + z • L') b = y * L b + z * L' b := rfl
    rw [h4, h3, h01, h00]
    field_simp
    simp
  have hst := hfst.hasStrictFDerivAt (by simp)
  set e := hst.implicitToOpenPartialHomeomorph _ _ hsurj
  have he := hst.mem_implicitToOpenPartialHomeomorph_source hsurj
  have hex : e x = (0, 0) := by
    rw [← (hw i x hx).1 hm]
    exact hst.implicitToOpenPartialHomeomorph_self hsurj
  have hc : Continuous fun z : ℂ => (z, (0 : (fderiv ℝ (fun y => (s.toFun i y).1) x).ker)) := by
    fun_prop
  refine ⟨GaugeAnalysis.Marking.isCodimTwoAt_chart_of_submersion (by simp)
    (isRegularPoint_of_mem_domain hx) hst hsurj ?_ (by simp), i, x, hx, rfl, fun z => e.symm (z, 0),
    (congrArg e.symm hex.symm).trans (e.left_inv he), ?_⟩
  · filter_upwards [hxi] with y hy
    rw [hw i y hy, (hw i x hx).1 hm]
  filter_upwards [hc.continuousAt.eventually (e.open_target.mem_nhds
    (Eq.subst (motive := (· ∈ e.target)) hex (e.map_source he)))] with z hz
  exact ⟨(e.continuousAt_symm hz).comp (f := fun z : ℂ => (z, (0 : LinearMap.ker _)))
    hc.continuousAt, congrArg Prod.fst (e.right_inv hz)⟩

end IsLineOf

/-- The empty curve bounds. -/
theorem boundsModTwo_empty {Y : Type*} [TopologicalSpace Y] : BoundsModTwo (∅ : Set Y) :=
  ⟨1, fun _ _ => ⟨univ, univ_mem, fun _ _ _ _ _ _ => one_mul 1⟩, fun _ hz => hz.elim⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {w w' : Set M}

/-- **The bundle of a marked connection** is that of the lines of each homologous curve. -/
theorem IsLineOf.isOfLine {P : M → Matrix (Fin 2) (Fin 2) ℂ} (h : IsLineOf (𝓡 3) w P)
    {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (c : MarkedConnection A univ w') {θ : M → ℂ}
    (hw' : InstantonFloer.Admissible.IsTransverseCurve (𝓡 3) θ w')
    (hb : BoundsModTwo (symmDiff w' w)) :
    (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsOfLine P := by
  obtain ⟨s, hs⟩ := exists_lineFrames_of_isLineField h.toIsLineField hA
  obtain ⟨L, hL⟩ := h.exists_isMarking s hs
  have hs' := isLocallyStraight_of_isTransverseCurve hw'
  obtain ⟨τ, hτ⟩ := exists_isBundleIso_of_boundsModTwo finrank_euclideanSpace_fin hs'.1 h.isClosed
    hs'.2 (h.isLocallyStraight finrank_euclideanSpace_fin) c.isMarking hL hb
  obtain ⟨U, hU, hc⟩ :=
    exists_isCovered_of_isBundleIso (I := 𝓡 3) g ho hA c.isConnection s.isConnection_form hτ
  exact (s.isOfLine g ho hA h.exists_projectsOnto hs).of_isCovered hU rfl contMDiff_id hc

end FurtherProofs.InstantonKnot
