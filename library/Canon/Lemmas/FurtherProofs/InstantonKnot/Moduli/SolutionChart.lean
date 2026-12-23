/-
Parametrisations of the solutions near a connection over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceZero

/-!
# Parametrisations of the solutions near a connection

Let `A` be a connection over the cylinder of a closed three-manifold which tends to non-degenerate
connections at both ends.  If the small zeros of the equation with gauge fixing, as a map on forms
of class `L²_1`, are parametrised by a ball, then the solutions near `A` form a smooth family over
this ball, which decays exponentially with all derivatives.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionChart S A κ r w`: the parametrisations.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.HasNondegenerateEnds.exists_isSolutionChart`: the
  parametrisation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  [I.Boundaryless] [T2Space N] [CompactSpace N] {S : SliceTerm F} {A : ℝ × N → FormSpace}

variable (S) in
/-- **The forms `w s` parametrise solutions near the connection `A`** in the slice through `A`, with
parameters in the ball with the radius `r`, and they are at most `κ`. -/
structure SliceTerm.IsSolutionChart (A : ℝ × N → FormSpace) (κ : ℝ≥0) (r : ℝ) {k : ℕ}
    (w : EuclideanSpace ℝ (Fin k) → ℝ × N → FormSpace) : Prop where
  isDecayingFamily : (F.prod F.forms).IsDecayingFamily (Metric.ball 0 r)
    fun s p => (consForm 3 ℍ[ℝ]).symm (w s p)
  isNearSolution {s} : s ∈ Metric.ball 0 r → S.IsNearSolution A (w s)
  norm_le {s} : s ∈ Metric.ball 0 r → ∀ p, ‖w s p‖ ≤ κ
  exists_jet : ∃ j : EuclideanSpace ℝ (Fin k) → F.cylinder.imaginaryForms.jets,
    ContDiffOn ℝ ∞ j (Metric.ball 0 r) ∧ InjOn j (Metric.ball 0 r) ∧ ∀ s ∈ Metric.ball 0 r,
      F.cylinder.imaginaryForms.IsJet (j s).1 (fun p => imaginaryPart (w s p)) ∧ ‖j s‖ ≤ κ
  eq_zero {s v} : s ∈ Metric.ball 0 r → (∀ p, fderiv ℝ (fun s => w s p) s v = 0) → v = 0

/-- A small radius. -/
private theorem exists_radius {κ ε : ℝ≥0} (C : ℝ≥0) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ρ ≤ κ ∧ ρ ≤ 1 ∧ C * ρ ≤ ε := by
  refine ⟨min (min κ 1) (ε / (C + 1)), lt_min (lt_min hκ one_pos) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  refine (mul_le_mul' (le_self_add (b := 1)) (min_le_right _ _)).trans_eq ?_
  rw [mul_div_cancel₀]
  positivity

section Equation

variable {Q : Perturbation F.cylinder}
  (hQ : ∀ A p, Q.toFun A p = headForm 3 ℍ[ℝ] (S.toFun (timeSlice A p.1) p.2))
  (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0}
  (hC : F.cylinder.imaginaryForms.IsEmbedded C) {J : F.cylinder.imaginaryForms.jets}
  {a : ℝ × N → FormSpace}
include hQ

omit [I.Boundaryless] [T2Space N] [CompactSpace N] hQ in
/-- The trivial solution. -/
theorem SliceTerm.isNearSolution_zero : S.IsNearSolution A 0 := by
  have h1 (i : Fin 4) (p : ℝ × N) : F.cylinder.forms.deriv i 0 p = 0 :=
    congrArg (fun b : PiLp 2 fun _ : Fin 4 => FormSpace => b i)
      (MetricBundle.gradient_eq_zero_of_notMem_tsupport (w := 0) (by simp [tsupport]))
  refine ⟨QuaternionBundle.isConnection_zero, fun p => ?_⟩
  simp [QuaternionBundle.deformation_eq, h1]

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- Solutions near `A` are zeros of the equation on forms of class `L²_1`. -/
theorem SliceTerm.IsNearSolution.sliceMap_eq_zero (ha : S.IsNearSolution A a)
    (hJ : F.cylinder.imaginaryForms.IsJet J.1 fun p => imaginaryPart (a p)) :
    Q.sliceMap hA hb hC J = 0 := by
  refine Lp.ext ?_
  have h1 : (fun p => toForm (imaginaryPart (a p))) = a :=
    funext fun p => toForm_imaginaryPart (ha.isConnection.2 p)
  filter_upwards [Perturbation.toForm_sliceMap (P := Q) hA hb hC hJ,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with p h2 h3
  rw [h3, Pi.zero_apply]
  refine toForm.injective (h2.trans (Eq.trans ?_ (map_zero toForm).symm))
  rw [h1, toForm_imaginaryPart (ha.isConnection.2 p), hQ, hQ, ← map_sub]
  exact ha.equation p

/-- Zeros of the equation on forms of class `L²_1` are solutions near `A`. -/
theorem SliceTerm.exists_isNearSolution (hN : Module.finrank ℝ E = 3)
    (hJ : Q.sliceMap hA hb hC J = 0) : ∃ w : ℝ × N → ImaginaryForm 4,
      F.cylinder.imaginaryForms.IsJet J.1 w ∧ S.IsNearSolution A fun p => toForm (w p) := by
  obtain ⟨w, hw, h⟩ := Perturbation.exists_isJet_of_sliceMap (P := Q) (h := 0) (by simp [hN]) hA hb
    hC MetricBundle.isSmooth_zero (J := J) (by
      filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with p hp
      rw [hJ, hp, Pi.zero_apply, map_zero, Pi.zero_apply])
  refine ⟨w, hw, QuaternionBundle.isConnection_toForm hw.isSmooth, fun p => ?_⟩
  have h1 := h p
  rw [hQ, hQ, Pi.zero_apply, add_zero, ← sub_eq_zero, add_sub_assoc, ← map_sub] at h1
  exact h1

include hC in
omit [I.Boundaryless] [T2Space N] [CompactSpace N] hQ in
/-- The size of the form of a jet. -/
private theorem eLpNorm_toForm_le {ρ : ℝ≥0} {w : ℝ × N → ImaginaryForm 4}
    (hJ : F.cylinder.imaginaryForms.IsJet J.1 w) (hρ : ‖J‖ ≤ ρ) :
    eLpNorm (fun p => toForm (w p)) 2 T.cylinder.volume ≤ ρ ∧
      eLpNorm (fun p => toForm (w p)) 4 T.cylinder.volume ≤ (C * ρ : ℝ≥0) := by
  have h1 (q : ℝ≥0∞) : eLpNorm (fun p => toForm (w p)) q T.cylinder.volume =
      eLpNorm (F.cylinder.imaginaryForms.jetValue J) q T.cylinder.volume :=
    (eLpNorm_congr_norm_ae (ae_of_all _ fun p => toForm.norm_map _)).trans
      (eLpNorm_congr_ae hJ.fst_ae_eq.symm)
  have h2 : ‖J‖ₑ ≤ ρ := by
    rw [enorm_eq_nnnorm]
    exact_mod_cast hρ
  rw [h1, h1, ENNReal.coe_mul]
  refine ⟨?_, (hC J).trans (mul_le_mul' le_rfl h2)⟩
  rw [← Lp.enorm_def]
  exact (enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)).trans h2

include hC in
omit hQ in
/-- **Families of solutions which are smooth in `L²_1`** are parametrisations. -/
theorem SliceTerm.HasNondegenerateEnds.exists_isSolutionChart_of_jets
    (hS : S.HasNondegenerateEnds A) {κ : ℝ≥0} (hκ : 0 < κ) (k : ℕ) : ∃ ρ : ℝ≥0, 0 < ρ ∧
      ∀ (r : ℝ) (j : EuclideanSpace ℝ (Fin k) → F.cylinder.imaginaryForms.jets)
        (w : EuclideanSpace ℝ (Fin k) → ℝ × N → ImaginaryForm 4),
        ContDiffOn ℝ ∞ j (Metric.ball 0 r) → InjOn j (Metric.ball 0 r) →
          (∀ s ∈ Metric.ball 0 r, Function.Injective (fderiv ℝ j s) ∧ ‖j s‖ ≤ ρ ∧
            F.cylinder.imaginaryForms.IsJet (j s).1 (w s) ∧
              S.IsNearSolution A fun p => toForm (w s p)) →
            S.IsSolutionChart A κ r fun s p => toForm (w s p) := by
  obtain ⟨ε, hε, h1⟩ := hS.exists_isDecayingFamily (EuclideanSpace ℝ (Fin k)) hκ
  obtain ⟨ρ, hρ, hρκ, hρ1, hρε⟩ := exists_radius C hκ hε
  refine ⟨ρ, hρ, fun r j w hj hji h => ?_⟩
  have hn (s) (hs : s ∈ Metric.ball 0 r) := eLpNorm_toForm_le hC (h s hs).2.2.1 (h s hs).2.1
  have hG : ContDiffOn ℝ ∞ (fun s => (toForm (n := 4)).toContinuousLinearMap.compLpL 2
      T.cylinder.volume (F.cylinder.imaginaryForms.jetValue (j s))) (Metric.ball 0 r) :=
    ((toForm (n := 4)).toContinuousLinearMap.compLpL 2
      T.cylinder.volume ∘L F.cylinder.imaginaryForms.jetValue).contDiff.comp_contDiffOn hj
  have hfam := h1 (Metric.ball 0 r) (fun s p => toForm (w s p)) _ Metric.isOpen_ball hG
    fun s hs => ⟨?_, (h s hs).2.2.2, (hn s hs).2.trans (ENNReal.coe_le_coe.2 hρε),
      (hn s hs).1.trans (by exact_mod_cast hρ1)⟩
  · refine ⟨hfam.1, fun hs => (h _ hs).2.2.2, fun hs => hfam.2 _ hs, ⟨j, hj, hji, fun s hs => ⟨?_,
      (h s hs).2.1.trans (by exact_mod_cast hρκ)⟩⟩, fun {s v} hs hv => ?_⟩
    · simp only [imaginaryPart_toForm]
      exact (h s hs).2.2.1
    · have h2 (p : ℝ × N) : HasFDerivAt (fun s => w s p)
          (imaginaryPart ∘L fderiv ℝ (fun s => toForm (w s p)) s) s := by
        have h3 := (((hfam.1.isSmoothFamily Metric.isOpen_ball).contDiffOn p).contDiffAt
          (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by simp)
        have h4 := (imaginaryPart.hasFDerivAt.comp s
          ((consForm 3 ℍ[ℝ]).differentiableAt.comp s h3).hasFDerivAt)
        simpa [Function.comp_def] using h4
      refine (h s hs).1 ((MetricBundle.fderiv_eq_zero_of_isJet
        ((hj.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).differentiableAt (by simp)) (w := w) ?_
          (fun p => (h2 p).differentiableAt) fun p => ?_).trans (map_zero _).symm)
      · filter_upwards [Metric.isOpen_ball.mem_nhds hs] with s' hs' using (h s' hs').2.2.1
      · rw [(h2 p).fderiv]
        exact (congrArg imaginaryPart (hv p)).trans (map_zero _)
  · filter_upwards [(toForm (n := 4)).toContinuousLinearMap.coeFn_compLp
      (F.cylinder.imaginaryForms.jetValue (j s)), (h s hs).2.2.1.fst_ae_eq] with p h2 h3
    exact h2.trans (congrArg toForm h3)

/-- **Solutions near a regular one** are parametrised by a ball. -/
theorem SliceTerm.HasNondegenerateEnds.exists_isSolutionChart (hS : S.HasNondegenerateEnds A)
    (hN : Module.finrank ℝ E = 3) {k : ℕ} (h : ∀ U ∈ 𝓝 (0 : F.cylinder.imaginaryForms.jets),
      ∃ r > 0, ∃ j : EuclideanSpace ℝ (Fin k) → F.cylinder.imaginaryForms.jets,
        IsZeroChart (fun J => Q.sliceMap hA hb hC J = 0) U r j) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∃ r > 0, ∃ w : EuclideanSpace ℝ (Fin k) → ℝ × N → FormSpace, S.IsSolutionChart A κ r w ∧
      ∃ η > 0, ∀ (J : F.cylinder.imaginaryForms.jets) (a : ℝ × N → FormSpace), ‖J‖ ≤ η →
        F.cylinder.imaginaryForms.IsJet J.1 (fun p => imaginaryPart (a p)) →
          S.IsNearSolution A a → ∃ s ∈ Metric.ball 0 r, w s = a := by
  obtain ⟨ρ, hρ, h1⟩ := hS.exists_isSolutionChart_of_jets hC hκ k
  obtain ⟨r, hr, j, hj⟩ := h _ (Metric.closedBall_mem_nhds 0 hρ)
  choose! w hwJ hw using fun s (hs : s ∈ Metric.ball 0 r) =>
    S.exists_isNearSolution hQ hA hb hC hN (hj.apply hs)
  refine ⟨r, hr, fun s p => toForm (w s p), h1 r j w hj.contDiffOn hj.injOn fun s hs =>
    ⟨hj.injective_fderiv hs, mem_closedBall_zero_iff.1 (hj.mem hs), hwJ s hs, hw s hs⟩, ?_⟩
  obtain ⟨η, hη, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hj.eventually_mem_image (Metric.ball_mem_nhds 0 hr))
  refine ⟨η, hη, fun J a hJ hJa ha => ?_⟩
  obtain ⟨s, hs, rfl⟩ := h2 (mem_closedBall_zero_iff.2 hJ) (ha.sliceMap_eq_zero hQ hA hb hC hJa)
  refine ⟨s, hs, funext fun p => ?_⟩
  exact (congrArg toForm (congrFun ((hwJ s hs).section_eq hJa) p)).trans
    (toForm_imaginaryPart (ha.isConnection.2 p))

end Equation

end FurtherProofs.InstantonKnot
