/-
Regular solutions at gauge transforms and at near connections.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmOperations
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrajectoryChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Regularity is open and gauge invariant

The linearised equation at a gauge transform of a bounded connection is conjugate to the linearised
equation at the connection, and the linearised equations at two near connections are near.  So if
the linearised equation at a connection is onto, this holds at its transforms and at near
connections, and the solutions have the same dimension.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.sliceDeriv_gaugeTransform`: the linearised equation at
  a gauge transform.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegularAt.gaugeTransform`: regularity is invariant.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegularAt.exists_isRegularAt`: regularity is open.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Operator

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {u : X →L[ℝ] Y} {k : ℕ}

/-- A Fredholm operator which is onto, with a kernel of dimension `k`. -/
private def IsOnto (k : ℕ) (u : X →L[ℝ] Y) : Prop :=
  u.IsFredholm ∧ Surjective u ∧ finrank ℝ u.ker = k

/-- The kernels of two operators which are onto, with the same index. -/
private theorem finrank_ker_eq {v : X →L[ℝ] Y} (hu : Surjective u) (hv : Surjective v)
    (h : v.toLinearMap.index = u.toLinearMap.index) (hk : finrank ℝ u.ker = k) :
    finrank ℝ v.ker = k := by
  have h1 := (LinearMap.index_of_surjective hv).symm.trans (h.trans
    (LinearMap.index_of_surjective hu))
  exact (Int.natCast_inj.1 h1).trans hk

/-- Conjugates of Fredholm operators which are onto. -/
private theorem IsOnto.of_conj {v : X →L[ℝ] Y} (hu : IsOnto k u) (e : X ≃L[ℝ] X) (f : Y ≃L[ℝ] Y)
    (h : ∀ x, v (e x) = f (u x)) : IsOnto k v := by
  obtain rfl : v = f.toContinuousLinearMap ∘L u ∘L e.symm.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => by
      rw [← e.apply_symm_apply x, h, e.apply_symm_apply]
      rfl
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hu.1 e.symm f
  have h3 : Surjective (f.toContinuousLinearMap ∘L u ∘L e.symm.toContinuousLinearMap) :=
    f.surjective.comp (hu.2.1.comp e.symm.surjective)
  exact ⟨h1, h3, finrank_ker_eq hu.2.1 h3 h2 hu.2.2⟩

/-- Operators near a Fredholm operator which is onto. -/
private theorem IsOnto.exists_of_norm_sub_lt [CompleteSpace X] [CompleteSpace Y]
    (hu : IsOnto k u) : ∃ ε > 0, ∀ v : X →L[ℝ] Y, ‖v - u‖ < ε → IsOnto k v := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    ((FloerAnalysis.eventually_isFredholm_index_eq hu.1).and
      (FloerAnalysis.eventually_surjective_of_closedComplemented hu.2.1
        hu.1.closedComplemented_ker))
  refine ⟨ε, hε, fun v hv => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h ((dist_eq_norm v u).trans_lt hv)
  exact ⟨h1, h3, finrank_ker_eq hu.2.1 h3 h2 hu.2.2⟩

end Operator

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {C : ℝ≥0}

open QuaternionBundle

/-- **The linearised equation at a gauge transform.** -/
theorem sliceDeriv_gaugeTransform (g : F.boundedGaugeGroup) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hB : F.IsConnection (F.gaugeTransform g.1.1 A))
    (hb' : ∃ K, ∀ x, ‖F.gaugeTransform g.1.1 A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (J : F.imaginaryForms.jets) : P.sliceDeriv hB hb' hC 0 (conjugateJets g⁻¹ J) =
      conjugateLp (g⁻¹).1 (P.sliceDeriv hA hb hC 0 J) := by
  refine MetricBundle.jets_induction (P := fun J => P.sliceDeriv hB hb' hC 0 (conjugateJets g⁻¹ J) =
    conjugateLp (g⁻¹).1 (P.sliceDeriv hA hb hC 0 J)) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun J w _ hJ => Lp.ext ?_) J
  have ha := isConnection_toForm hJ.isSmooth
  have hg (b : M → FormSpace) (x : M) :
      PropertyP.twistForm (g⁻¹).1.1 x (b x) = conjForm g.1.1 b x := PiLp.ext fun i => by
    rw [PropertyP.twistForm_apply]
    show (g.1.1 x)⁻¹ * b x i * (g.1.1 x)⁻¹⁻¹ = (g.1.1 x)⁻¹ * b x i * g.1.1 x
    rw [inv_inv]
  have h0 : (fun y => toForm (conjugate (g⁻¹).1.1 y (w y))) =
      conjForm g.1.1 fun y => toForm (w y) := funext fun y =>
        (toForm_conjugate _ _ _).trans (hg (fun y => toForm (w y)) y)
  filter_upwards [P.toForm_sliceDeriv hA hb hC hJ,
    P.toForm_sliceDeriv hB hb' hC (isJet_conjugateJets g⁻¹ hJ), P.ae_majorant_toForm_ne_top hJ,
    coeFn_conjugateLp (g⁻¹).1 (P.sliceDeriv hA hb hC 0 J)] with x h1 h2 h3 h4
  refine toForm.injective ?_
  rw [h2, h4, toForm_conjugate, h1, h0, deformation_gaugeTransform (g.1.2.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup g.1.2 x) (ha.1.isDiffAt x), deriv_gaugeTransform hA ha g.1.2 h3,
    map_add, hg, hg]

/-- The linearised equation does not depend on the constant of the embedding. -/
theorem sliceDeriv_eq (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C C' : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hC' : F.imaginaryForms.IsEmbedded C') :
    P.sliceDeriv hA hb hC 0 = P.sliceDeriv hA hb hC' 0 := by
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction
    (P := fun J => P.sliceDeriv hA hb hC 0 J = P.sliceDeriv hA hb hC' 0 J)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [P.toForm_sliceDeriv hA hb hC hJ, P.toForm_sliceDeriv hA hb hC' hJ] with x h1 h2
  exact toForm.injective (h1.trans h2.symm)

/-- The linearised equation at a connection changed by a small form of class `L²_1`. -/
private theorem exists_surjective_add (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {k : ℕ} (h : IsOnto k (P.sliceDeriv hA hb hC 0)) :
    ∃ η > 0, ∀ (J : F.imaginaryForms.jets) (a : M → FormSpace), ‖J‖ ≤ η → F.IsConnection a →
      F.imaginaryForms.IsJet J.1 (fun x => imaginaryPart (a x)) →
        ∀ (hB : F.IsConnection (A + a)) (hb' : ∃ K, ∀ x, ‖(A + a) x‖ ≤ K) (C' : ℝ≥0)
          (hC' : F.imaginaryForms.IsEmbedded C'), IsOnto k (P.sliceDeriv hB hb' hC' 0) := by
  obtain ⟨ε, hε, h1⟩ := h.exists_of_norm_sub_lt
  set c : ℝ := P.linearBound C * C
  have hc : 0 ≤ c := by positivity
  refine ⟨ε / (c + 1) / 2, by positivity, fun J a hJ ha hJa hB hb' C' hC' => ?_⟩
  rw [sliceDeriv_eq hB hb' hC' hC]
  have h2 : eLpNorm (fun x => (A + a) x - A x) 4 T.volume ≤ (C * ‖J‖₊ : ℝ≥0) := by
    refine (eLpNorm_congr_norm_ae ?_).trans_le (hC J)
    filter_upwards [hJa.fst_ae_eq] with x hx
    refine Eq.trans ?_ (congrArg norm hx).symm
    rw [Pi.add_apply, add_sub_cancel_left, ← toForm.norm_map, toForm_imaginaryPart (ha.2 x)]
  refine h1 _ ((norm_sliceDeriv_sub_le_of_near hA hB hb hb' hC h2).trans_lt ?_)
  calc (P.linearBound C : ℝ) * (C * ‖J‖₊ : ℝ≥0) = c * ‖J‖ := by simp [c, mul_assoc]
    _ ≤ (c + 1) * (ε / (c + 1) / 2) := by gcongr; linarith
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end Perturbation

namespace SliceTerm.IsRegularAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {A : ℝ × N → FormSpace}
  {k : ℕ}

/-- **Regularity is invariant** under gauge transformations. -/
theorem gaugeTransform (h : S.IsRegularAt A k) (hA : F.cylinder.IsConnection A)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {u : ℝ × N → ℍ[ℝ]} (hu : u ∈ F.cylinder.gaugeGroup) :
    S.IsRegularAt (F.cylinder.gaugeTransform u A) k := by
  intro hB hb' C hC
  obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup ⟨hA, hb⟩ ⟨hB, hb'⟩ ⟨u, hu, rfl⟩
  revert hB hb'
  rw [← hg]
  intro hB hb'
  exact IsOnto.of_conj (h hA hb C hC) (QuaternionBundle.conjugateJets g⁻¹)
    (QuaternionBundle.conjugateLp (g⁻¹).1).toContinuousLinearEquiv
      (Perturbation.sliceDeriv_gaugeTransform g hA hb hB hb' hC)

/-- **Regularity is open** in `L²_1`. -/
theorem exists_isRegularAt (h : S.IsRegularAt A k) (hA : F.cylinder.IsConnection A)
    (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) : ∃ η > 0,
      ∀ (J : F.cylinder.imaginaryForms.jets) (a : ℝ × N → FormSpace), ‖J‖ ≤ η →
        F.cylinder.IsConnection a → (∃ K, ∀ p, ‖a p‖ ≤ K) →
          F.cylinder.imaginaryForms.IsJet J.1 (fun p => imaginaryPart (a p)) →
            S.IsRegularAt (A + a) k := by
  obtain ⟨C₀, hC₀⟩ := T.exists_isSobolevPiece_cylinder
  have hC := F.cylinder.imaginaryForms.isEmbedded hC₀
  obtain ⟨η, hη, h1⟩ := Perturbation.exists_surjective_add hA hb hC (h hA hb _ hC)
  exact ⟨η, hη, fun J a hJ ha _ hJa => h1 J a hJ ha hJa⟩

end SliceTerm.IsRegularAt

end FurtherProofs.InstantonKnot
