/-
Terms which agree near the slices of a connection on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.CriticalSet
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Terms which agree near a connection

If two terms agree near all slices of a connection on the cylinder, then this connection is an
instanton for both of them or for neither, and the linearised equations are the same.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.near`: the connections near a given one, in the
  maximum norm.
* `FurtherProofs.InstantonKnot.SliceTerm.smallInstantons`: the instantons of small index.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_forall_near`: terms which vanish near a connection
  vanish near those which are close to it up to a gauge transformation.
* `FurtherProofs.InstantonKnot.SliceTerm.IsInstanton.congr_near`,
  `FurtherProofs.InstantonKnot.SliceTerm.sliceDeriv_congr`,
  `FurtherProofs.InstantonKnot.SliceTerm.isRegularWith_empty_congr`: terms which agree near the
  slices.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {X a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

variable (F X) in
/-- The connections near `X` in the maximum norm. -/
def near : Filter (N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :=
  ⨅ (r : ℝ) (_ : 0 < r), 𝓟 {A | F.IsConnection A ∧ ∀ x, ‖A x - X x‖ ≤ r}

theorem hasBasis_near : (F.near X).HasBasis (fun r : ℝ => 0 < r)
    fun r => {A | F.IsConnection A ∧ ∀ x, ‖A x - X x‖ ≤ r} :=
  hasBasis_biInf_principal' (fun r hr s hs => ⟨min r s, lt_min hr hs,
    fun _ hA => ⟨hA.1, fun x => (hA.2 x).trans (min_le_left _ _)⟩,
    fun _ hA => ⟨hA.1, fun x => (hA.2 x).trans (min_le_right _ _)⟩⟩) ⟨1, one_pos⟩

/-- The line through a connection. -/
theorem IsConnection.tendsto_near [CompactSpace N] (hX : F.IsConnection X) (ha : F.IsConnection a) :
    Tendsto (fun s : ℝ => X + s • a) (𝓝 0) (F.near X) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  simp only [norm_norm] at hK
  have hc : Continuous fun s : ℝ => |s| * K := by fun_prop
  refine hasBasis_near.tendsto_right_iff.2 fun r hr => ?_
  filter_upwards [(hc.tendsto 0).eventually_le_const (by simpa using hr)] with s hs
  refine ⟨hX.add (ha.const_smul s), fun x => ?_⟩
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hK x (mem_univ x)) (norm_nonneg s)).trans hs

theorem IsConnection.self_of_near {p : (N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) → Prop}
    (hX : F.IsConnection X) (h : ∀ᶠ A in F.near X, p A) : p X := by
  obtain ⟨r, hr, h⟩ := hasBasis_near.eventually_iff.1 h
  exact h ⟨hX, fun x => by simp [hr.le]⟩

end QuaternionBundle

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S S' R : SliceTerm F} {X a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A ψ : ℝ × N → FormSpace}

omit [CompactSpace N] in
/-- Terms which vanish near a connection vanish near those which are close to it up to a gauge
transformation. -/
theorem exists_forall_near (h : ∀ᶠ B in F.near X, R.toFun B = 0) : ∃ r > 0, ∀ A, ∀ u ∈ F.gaugeGroup,
    (∀ x, ‖F.gaugeTransform u A x - X x‖ ≤ r) → ∀ᶠ B in F.near A, R.toFun B = 0 := by
  obtain ⟨r, hr, h⟩ := QuaternionBundle.hasBasis_near.eventually_iff.1 h
  refine ⟨r / 2, half_pos hr, fun A u hu hA => QuaternionBundle.hasBasis_near.eventually_iff.2
    ⟨r / 2, half_pos hr, fun B hB => toFun_eq_zero_of_gaugeTransform hB.1 hu
      (h ⟨hB.1.gaugeTransform hu, fun x => ?_⟩)⟩⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F.gaugeTransform u A x) _).trans ?_
  rw [QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu.2 x)]
  linarith [hB.2 x, hA x]

omit [I.Boundaryless] [T2Space N] in
/-- The derivative is determined by the field near a connection. -/
theorem deriv_congr_near (hX : F.IsConnection X) (h : ∀ᶠ B in F.near X, S'.toFun B = S.toFun B)
    (ha : F.IsConnection a) : S'.deriv X a = S.deriv X a := by
  funext x
  refine (S'.hasDerivAt_line hX ha x).unique ((S.hasDerivAt_line hX ha x).congr_of_eventuallyEq ?_)
  filter_upwards [(hX.tendsto_near ha).eventually h] with s hs
  rw [hs]

variable (h : ∀ t, ∀ᶠ B in F.near (timeSlice A t), S'.toFun B = S.toFun B)
include h

omit [T2Space N] [CompactSpace N] in
/-- **Instantons** for terms which agree near the slices. -/
theorem IsInstanton.congr_near (hA : S.IsInstanton A) : S'.IsInstanton A where
  isConnection := hA.isConnection
  selfDualCurvature_add t ht y i := by
    have h1 : S'.toFun (timeSlice A t) = S.toFun (timeSlice A t) :=
      (hA.isConnection.isConnectionPath_timeSlice.isConnection t).self_of_near (h t)
    rw [h1]
    exact hA.selfDualCurvature_add t ht y i
  integrable := hA.integrable

variable [SecondCountableTopology N] (hA : F.cylinder.IsConnection A)
include hA

omit [T2Space N] in
/-- The derivatives of terms which agree near the slices. -/
private theorem line_deriv_congr {a : ℝ × N → FormSpace} (ha : F.cylinder.IsConnection a) :
    S'.line.deriv A a = S.line.deriv A a := funext fun p => by
  rw [line_deriv, line_deriv, deriv_congr_near (hA.isConnectionPath_timeSlice.isConnection _) (h _)
    (ha.isConnectionPath_timeSlice.isConnection _)]

/-- **The linearised equation** for terms which agree near the slices. -/
theorem sliceDeriv_congr (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    S'.line.sliceDeriv hA hb hC 0 = S.line.sliceDeriv hA hb hC 0 := by
  have h1 : S'.line.jetDeriv hA hC 0 = S.line.jetDeriv hA hC 0 := by
    refine ContinuousLinearMap.ext fun K => ?_
    refine MetricBundle.jets_induction (P := fun K => S'.line.jetDeriv hA hC 0 K =
      S.line.jetDeriv hA hC 0 K) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K v _ hK => Lp.ext ?_) K
    simp only [← Perturbation.valueDeriv_jetValue]
    filter_upwards [Perturbation.toForm_valueDeriv (P := S.line) hA hC hK,
      Perturbation.toForm_valueDeriv (P := S'.line) hA hC hK] with x h1 h2
    have h3 : F.cylinder.IsConnection fun y => toForm (v y) :=
      QuaternionBundle.isConnection_toForm (F := F.cylinder) hK.isSmooth
    exact toForm.injective (h2.trans ((congrFun (line_deriv_congr h hA h3) x).trans h1.symm))
  exact congrArg (_ + ·) h1

omit [T2Space N] in
/-- **Regular instantons** for terms which agree near the slices. -/
theorem isRegularWith_empty_congr (hS : S.IsRegularWith ∅ A) : S'.IsRegularWith ∅ A :=
  fun ψ hψ _ => hS ψ ⟨hψ.1, hψ.2, hψ.3, fun ha h0 => by
    rw [← line_deriv_congr h hA ha]
    exact hψ.4 ha h0⟩ (by simp)

omit hA h

variable (S) in
/-- The bounded instantons of index at most `k`. -/
def smallInstantons {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C) (k : ℤ) :
    Set (ℝ × N → FormSpace) :=
  {A | ∃ (hA : S.IsInstanton A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K),
    (S.line.sliceDeriv hA.isConnection hb hC 0).toLinearMap.index ≤ k}

omit [T2Space N] in
theorem smallInstantons_mono {C : ℝ≥0} {hC : F.cylinder.imaginaryForms.IsEmbedded C} {k m : ℤ}
    (h : k ≤ m) : S.smallInstantons hC k ⊆ S.smallInstantons hC m :=
  fun _ hA => hA.imp fun _ hb => hb.imp fun _ hi => hi.trans h

include h in
/-- **Instantons of small index** for terms which agree near the slices. -/
theorem mem_smallInstantons_congr {C : ℝ≥0} {hC : F.cylinder.imaginaryForms.IsEmbedded C} {k : ℤ}
    (hA : A ∈ S.smallInstantons hC k) : A ∈ S'.smallInstantons hC k := by
  obtain ⟨hA, hb, hi⟩ := hA
  exact ⟨hA.congr_near h, hb, by rwa [sliceDeriv_congr h]⟩

end SliceTerm

end FurtherProofs.InstantonKnot
