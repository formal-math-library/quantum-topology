/-
Detection of obstructions off a compact set of slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.Direction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism

/-!
# Detection off a compact set of slices

Let a set of connections on the slices be compact up to gauge transformations, and let no slice of
an instanton be in a class of the set.  Then the obstructions at the instanton are seen by cylinder
functions which vanish near the set.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCompactUpToGauge`: compactness.

## Main result

* `FurtherProofs.InstantonKnot.Official.isRegularWith_of_isCompactUpToGauge`: the detection.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer.Admissible (IsTransverseCurve)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A set of connections is compact up to gauge transformations, in the uniform norm. -/
def QuaternionBundle.IsCompactUpToGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T)
    (Γ : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])) : Prop :=
  ∀ l : Ultrafilter (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]), Γ ∈ l → ∃ X ∈ Γ, ∀ ε > 0,
    ∀ᶠ Y in (l : Filter (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])), ∃ u ∈ F.gaugeGroup,
      ∀ p, ‖F.gaugeTransform u Y p - X p‖ ≤ ε

namespace Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {θ θ' : M → ℂ} {w K : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {Γ : Set (M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

/-- Compact sets of forms on the slices are compact sets of connections of the marked bundle. -/
theorem isCompactUpToIso_image (hw : IsTransverseCurve (𝓡 3) θ' w)
    (c : MarkedConnection A univ w)
    (hΓ : (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsCompactUpToGauge Γ)
    (hΓ' : ∀ X ∈ Γ, (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsConnection X) :
    IsCompactUpToIso g c.spin
      ((fun X => c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X) '' Γ) := by
  intro l hl
  set F := quaternionBundle (I := 𝓡 3) g ho hA c.isConnection
  let f (X : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : FrameOneForm A :=
    c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X
  have hf {X} (hX : F.IsConnection X) : c.bundle.IsConnection (f X) :=
    isConnection_add c.isConnection (isOneForm_ofForm g ho hA c.isConnection hX.1)
  have hfX {X} (hX : F.IsConnection X) : toForm (I := 𝓡 3) g ho hA (f X - c.form) = X := by
    rw [add_sub_cancel_left, toForm_ofForm g ho hA c.bundle hX.2]
  have hl' : Γ ∈ l.map fun B => toForm (I := 𝓡 3) g ho hA (B - c.form) := by
    refine Ultrafilter.mem_map.2 (mem_of_superset hl ?_)
    rintro _ ⟨X, hX, rfl⟩
    change toForm (I := 𝓡 3) g ho hA (f X - c.form) ∈ Γ
    rwa [hfX (hΓ' X hX)]
  obtain ⟨X, hX, h⟩ := hΓ _ hl'
  have hC : 0 < 3 * ‖skewOf‖ + 1 := by positivity
  refine ⟨_, mem_image_of_mem _ hX, fun ε hε => ?_⟩
  filter_upwards [hl, h (ε / (3 * ‖skewOf‖ + 1)) (by positivity)]
  rintro _ ⟨Y, hY, rfl⟩ ⟨u, hu, hYX⟩
  change ∀ p, ‖F.gaugeTransform u (toForm (I := 𝓡 3) g ho hA (f Y - c.form)) p - X p‖ ≤ _ at hYX
  rw [hfX (hΓ' Y hY)] at hYX
  have hZ := (hΓ' Y hY).gaugeTransform hu
  obtain ⟨τ, hτ, hc, hL⟩ := (isGaugeEquivalent_iff (J := 𝓡 3) g ho hA hw c (hf (hΓ' Y hY))
    (hf hZ)).1 <| by
      rw [hfX hZ, hfX (hΓ' Y hY)]
      exact QuaternionBundle.IsGaugeEquivalent.symm ⟨u, hu, rfl⟩
  refine ⟨τ, hτ, hL, fun i x hx b hb => ?_⟩
  rw [← eq_carriedForm_of_carries hτ.2.1 (hf hZ).2.1 hc]
  refine (norm_sum_smul_le (I := 𝓡 3) g ho hA c.isConnection
    (isOneForm_sub (hf hZ) (hf (hΓ' X hX))) hx hb).trans ?_
  rw [toForm_ofForm_sub g ho hA c.bundle c.form hZ.2 (hΓ' X hX).2]
  refine (mul_le_mul_of_nonneg_left (hYX _) (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ hC]
  push_cast
  nlinarith

variable [ConnectedSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {π : InstantonWeb.Perturbation A univ w}

/-- **Detection off a compact set of slices.**  At an instanton with energy, none of whose slices is
gauge equivalent to a member of a compact set, the linearised equation is onto together with the
cylinder functions whose loops avoid a given knot and which vanish near the set. -/
theorem isRegularWith_of_isCompactUpToGauge (e : OrientedFrame o)
    (hw : IsTransverseCurve (𝓡 3) θ' w) (hK : IsTransverseCurve (𝓡 3) θ (w ∪ K))
    (hπ : AllAvoid π K) (c : MarkedConnection A univ w)
    {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection)}
    (hS : IsTermOf g ho hA π c.spin c.isConnection S) (hr : S.IsRegular)
    (hΓ : (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsCompactUpToGauge Γ)
    (hΓ' : ∀ X ∈ Γ, (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsConnection X)
    {A' : ℝ × M → FurtherProofs.PropertyP.FormSpace} (hA' : S.IsInstanton A')
    (h0 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).sliceEnergy A' t ≠ 0)
    (hΓA : ∀ t, ∀ X ∈ Γ, ¬ (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsGaugeEquivalent
      (timeSlice A' t) X) :
    S.IsRegularWith {R | R.IsSmoothTerm ∧ (∃ r > 0, ∀ X ∈ Γ, ∀ Y,
        (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsConnection Y →
          (∀ p, ‖Y p - X p‖ ≤ r) → R.toFun Y = 0) ∧
      ∃ D : CylinderDatum A univ w, Avoids D K ∧ VanishesNear g c.spin
        ((fun X => c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X) '' Γ) D ∧
          IsTermOf g ho hA [(1, D)] c.spin c.isConnection R} A' := by
  obtain ⟨X₀, Y₀, a, ha, u, hu, h1⟩ := hA'.exists_isTrajectory finrank_euclideanSpace_fin hr
  have h2 : ∫ t, (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).sliceEnergy
      (pathForm a) t ≠ 0 := by
    simpa only [← h1, hA'.sliceEnergy_gaugeTransform hu (mem_univ _)] using h0
  have hf {X} (hX : (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsConnection X) :
      c.bundle.IsConnection (c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X) :=
    isConnection_add c.isConnection (isOneForm_ofForm g ho hA c.isConnection hX.1)
  have hfX {X} (hX : (quaternionBundle (I := 𝓡 3) g ho hA c.isConnection).IsConnection X) :
      toForm (I := 𝓡 3) g ho hA (c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X - c.form) = X := by
    rw [add_sub_cancel_left, toForm_ofForm g ho hA c.bundle hX.2]
  have h3 := isCompactUpToIso_image hw c hΓ hΓ'
  have h4 : ∀ γ ∈ (fun X => c.form + ofForm (I := 𝓡 3) g ho hA c.bundle X) '' Γ,
      c.bundle.IsConnection γ := forall_mem_image.2 fun X hX => hf (hΓ' X hX)
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hA'.isConnection hu, h1]
  refine fun ψ hψ hψR => isRegularWith_of_isTrajectory e hK hπ hS hr ha h2 h3 h4 ?_ ψ hψ
    fun R hR => hψR R ?_
  · rintro t _ ⟨X, hX, rfl⟩ τ hτ hL hc
    have hat := ha.isFlowLine.isConnectionPath.isConnection t
    have h5 := (isGaugeEquivalent_iff (J := 𝓡 3) g ho hA hw c (hf hat) (hf (hΓ' X hX))).2
      ⟨τ, hτ, hc, hL⟩
    rw [hfX hat, hfX (hΓ' X hX)] at h5
    refine hΓA t X hX (QuaternionBundle.IsGaugeEquivalent.trans ⟨_,
      QuaternionBundle.slice_mem_gaugeGroup hu t, ?_⟩ h5.symm)
    rw [← timeSlice_gaugeTransform hu.1, h1]
    rfl
  · obtain ⟨hR, D, hDK, hD, hRD⟩ := hR
    obtain ⟨r, hr, h⟩ := exists_toFun_eq_zero_of_vanishesNear ho hA c.isConnection h3 h4 hD hRD
    exact ⟨hR, ⟨r, hr, fun X hX Y hY hle => h _ (hf (hΓ' X hX)) ⟨_, mem_image_of_mem _ hX, _,
      BifoldConnection.isBundleIso_refl _, BifoldConnection.isCompatible_refl _,
        BifoldConnection.carries_refl _⟩ Y hY <| by rwa [hfX (hΓ' X hX)]⟩, D, hDK, hD, hRD⟩

end Official

end FurtherProofs.InstantonKnot
