/-
Perturbations whose critical connections are twisted along a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Isolated
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Nondegenerate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Append
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Critical
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Support
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Perturbations with twisted critical connections

Let no flat marked connection have parallel sections.  For each solid torus off the curve there is a
perturbation of the Chern-Simons function whose loops avoid a thinner solid torus, for which all
critical connections are non-degenerate and their parallel sections over the thinner solid torus
commute.

## Main result

* `FurtherProofs.InstantonKnot.exists_isNondegenerate_hasTwist`: the perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.ConvexCharts
open InstantonFloer.Admissible (IsTransverseCurve IsPositiveAtlas)
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {θ : M → ℂ} {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}
  (g : BifoldMetric A) {τ : Circle × ℂ → M} {r : ℝ}

section Detect

variable [MeasurableSpace M] [BorelSpace M] (hA : IsPositiveAtlas o A) (ho : A.IsOriented)

/-- The terms of loops off a thin solid torus see all forms which are not exact on a shell about it,
at a connection without parallel sections. -/
private theorem exists_forall_exists_isTermOf (hwθ : IsTransverseCurve (𝓡 3) θ w) (hτ : IsTube τ)
    (hr : 0 < r) (hτw : ∀ p, ‖p.2‖ ≤ r → τ p ∉ w) (c : MarkedConnection A univ w)
    {X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B : FrameOneForm A} (hB : c.bundle.IsConnection B)
    (hX : Official.toForm (I := 𝓡 3) g ho (fun i => (hA i).1) (B - c.form) = X)
    (hpar : HasNoParallel c.bundle B) :
    let F := quaternionBundle (I := 𝓡 3) g ho (fun i => (hA i).1) c.isConnection
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ u, F.IsConnection u →
      (∀ ζ, F.IsSmooth ζ → ∃ p : Circle × ℂ, 2 * r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3 * r ∧
        F.covForm X ζ (τ p) ≠ u (τ p)) →
      ∃ R : SliceTerm F, (∃ D : CylinderDatum A univ w, Avoids D (τ '' {p | ‖p.2‖ ≤ r}) ∧
        IsTermOf g ho (fun i => (hA i).1) [(1, D)] c.spin c.isConnection R) ∧
          ∫ y, ⟪R.toFun X y, u y⟫ ∂(frameCover (I := 𝓡 3) g ho
            fun i => (hA i).1).toMetricFrame.volume ≠ 0 := by
  intro F
  have hA' i := (hA i).1
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨r₀, hr₀, h⟩ := exists_avoids_tube_deriv_eval_ne_zero e hwθ hτ hr hτw c.spin hB hpar
  refine ⟨r₀, hr₀, fun r hr hrr u hu hne => ?_⟩
  have hu' := isOneForm_ofForm (I := 𝓡 3) g ho hA' c.isConnection hu.1
  have htu := toForm_ofForm (I := 𝓡 3) g ho hA' c.bundle hu.2
  set b := ofForm (I := 𝓡 3) g ho hA' c.bundle u
  obtain ⟨D, hD, hDb⟩ := h r hr hrr b hu' fun γ hγ => by
    obtain ⟨p, hp, hp', hpu⟩ := hne _ (isSmooth_toSection (I := 𝓡 3) g ho hA' c.isConnection hγ)
    have hx := inv_spec (mem_baseChart (I := 𝓡 3) g ho hA' (τ p))
    refine ⟨_, _, hx.1, p, hp, hp', hx.2.symm, fun h0 => hpu ?_⟩
    rw [← hX, covForm_toSection g ho hA' c.isConnection hB hγ, ← htu]
    refine PiLp.ext fun j => congrArg spinValue ?_
    rw [formValue_apply, formValue_apply, h0]
  obtain ⟨R, hR⟩ := exists_isTermOf (I := 𝓡 3) g ho hA' [(1, D)] c.spin c.isConnection
  refine ⟨R, ⟨D, hD, hR⟩, fun h0 => hDb ?_⟩
  have h1 := hasDerivAt_eval_line (I := 𝓡 3) g ho hA' [(1, D)] c.spin c.isConnection hB hu'
  rw [← hR _ hB, hX, htu, h0, mul_zero] at h1
  simpa only [eval_singleton] using h1.deriv

end Detect

/-- **Perturbations with twisted critical connections.**  For each solid torus off the curve there
is a perturbation with loops off a thinner one whose critical connections are non-degenerate and
twisted there. -/
theorem exists_isNondegenerate_hasTwist (hA : IsPositiveAtlas o A) (ho : A.IsOriented)
    (hwθ : IsTransverseCurve (𝓡 3) θ w) (hodd : ∀ c : MarkedConnection A univ w,
      c.form ∈ criticalForms g [] c.spin → HasNoParallel c.bundle c.form) (hτ : IsTube τ)
    (hr : 0 < r) (hτw : ∀ p, ‖p.2‖ ≤ r → τ p ∉ w) (c : MarkedConnection A univ w) :
    ∃ π : InstantonWeb.Perturbation A univ w, ∃ b > 0, AllAvoid π (τ '' {p | ‖p.2‖ ≤ b}) ∧
      (∀ c : MarkedConnection A univ w, c.form ∈ criticalForms g π c.spin →
        IsNondegenerate g π c.spin c.form) ∧
      ∀ B ∈ criticalForms g π c.spin,
        (quaternionBundle (I := 𝓡 3) g ho (fun i => (hA i).1) c.isConnection).HasTwist
          (τ '' {p | ‖p.2‖ < b})
          (Official.toForm (I := 𝓡 3) g ho (fun i => (hA i).1) (B - c.form)) := by
  borelize M
  have hA' i := (hA i).1
  -- a regular perturbation off the core
  have hC := isTransverseCurve_union (isTransverseCurve_neg_one hwθ) hτ.isTransverseCurve_core
    (disjoint_left.2 fun x hx ⟨a, ha⟩ => hτw (a, 0) (by simpa using hr.le) (by
      rw [show τ (a, 0) = x from ha]
      exact hx))
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨π, hπ, hnd⟩ := exists_allAvoid_isNondegenerate e g hA ho hwθ hC hodd
  obtain ⟨r₁, hr₁, hπ⟩ := hτ.exists_allAvoid hπ
  obtain ⟨S, ⟨-, hSK⟩, hS⟩ := exists_isSmoothTerm (I := 𝓡 3) g ho hA' π c.spin c.isConnection
  have hreg : S.IsRegular := (isRegular_iff g ho hA' c.isConnection hS).2 fun B hB =>
    hnd ⟨c.bundle, B, hB.1, c.spin, c.isMarking⟩ hB
  -- one connection in each class
  have := S.finite_criticalClass hreg
  let X (k : S.CriticalClass) : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := k.out.1
  have hX k : S.IsCritical (X k) := k.out.2
  have hX' A (hA : S.IsCritical A) : ∃ k, (quaternionBundle (I := 𝓡 3) g ho hA'
      c.isConnection).IsGaugeEquivalent A (X k) :=
    ⟨_, Quotient.exact (Quotient.out_eq (⟦⟨A, hA⟩⟧ : S.CriticalClass)).symm⟩
  have h1 k := by
    have hB := isConnection_add c.isConnection (isOneForm_ofForm (I := 𝓡 3) g ho hA' c.isConnection
      (hX k).1.1)
    have hBX : Official.toForm (I := 𝓡 3) g ho hA'
        (c.form + ofForm (I := 𝓡 3) g ho hA' c.bundle (X k) - c.form) = X k := by
      rw [add_sub_cancel_left, toForm_ofForm g ho hA' c.bundle (hX k).1.2]
    have hc : c.form + ofForm (I := 𝓡 3) g ho hA' c.bundle (X k) ∈ criticalForms g π c.spin := by
      rw [← isCritical_toForm_iff g ho hA' c.isConnection hS hB, hBX]
      exact hX k
    exact exists_forall_exists_isTermOf g hA ho hwθ hτ hr hτw c hB hBX
      (Detects.hasNoParallel (T := ∅) fun u hu h _ =>
        hnd ⟨c.bundle, _, hB, c.spin, c.isMarking⟩ hc u hu.1 hu.2 h)
  choose r₂ hr₂ h2 using h1
  obtain ⟨b, ⟨hb, hb'⟩, hb0⟩ : ∃ b, (4 * b ≤ r₁ ∧ ∀ k, b ≤ r₂ k) ∧ 0 < b := by
    have h3 : Tendsto (fun b : ℝ => 4 * b) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul (4 : ℝ)).tendsto 0)
    exact ((h3.eventually_le_const hr₁).and (eventually_all.2 fun k =>
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_le_const (hr₂ k))).and
        self_mem_nhdsWithin |>.exists
  have h3 : τ '' {p | ‖p.2‖ < 4 * b} ⊆ interior (τ '' {p | ‖p.2‖ ≤ r₁}) := interior_maximal
    (image_mono fun p hp => (show ‖p.2‖ < 4 * b from hp).le.trans hb) (hτ.isOpen_image _)
  obtain ⟨n, R, hR, a, hreg', htw⟩ := hreg.exists_combination_hasTwist hτ hb0
    (fun A hA p hp => S.toFun_eq_zero_of_dependsOn (hSK _ hπ) hA (h3 ⟨p, hp, rfl⟩)) hX hX'
    fun k => h2 k b hb0 (hb' k)
  choose D hD hDR using hR
  have hT := isTermOf_append g ho hA' c.isConnection hS
    (isTermOf_combination g ho hA' c.spin D a c.isConnection hDR)
  refine ⟨_, b, hb0, ?_, fun c' hc' => ?_, fun B hB =>
    htw _ ((isCritical_toForm_iff g ho hA' c.isConnection hT hB.1).2 hB)⟩
  · refine List.forall_append.2 ⟨hπ.mono (image_mono fun p hp =>
      (show ‖p.2‖ ≤ b from hp).trans (by linarith)), ?_⟩
    exact List.forall_iff_forall_mem.2 (List.forall_mem_ofFn_iff.2 hD)
  · obtain ⟨κ, hκ, hκL⟩ := exists_isBundleIso_of_isTransverseCurve hwθ c'.isMarking c.isMarking
    have hB := mem_criticalSet_carriedForm hc' hκ hκL
    exact isNondegenerate_of_carries g _ hκ (Marking.carries_carriedForm hκ) c'.isConnection hB.1
      hκL ((isRegular_iff g ho hA' c.isConnection hT).1 hreg' _ hB)

end FurtherProofs.InstantonKnot
