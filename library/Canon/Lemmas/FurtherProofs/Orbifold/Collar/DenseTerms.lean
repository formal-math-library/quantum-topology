/-
Sequences of slice terms which are dense among the cylinder functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Clocks
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderTerms

/-!
# Dense sequences of slice terms

The gradients of the cylinder functions over a part of a closed three-orbifold are limits of those
in one sequence, for the pointwise convergence with a common bound.  So one sequence of slice terms
sees whatever the cylinder functions see.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.AreDense`: dense sequences.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_areDense`: they exist.
* `FurtherProofs.Orbifold.SliceTerm.AreDense.detects`: they detect the coclosed one-forms.
-/

open scoped Manifold NNReal Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form nonempty_cylinderData)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}
  {R R' : ℕ → SliceTerm F}

variable (e A₀ R) in
/-- **The slice terms `R i` are dense** among those of the cylinder functions over the part `U`:
some of them converge pointwise to each of these, with a common bound. -/
def SliceTerm.AreDense : Prop :=
  ∀ (D : CylinderData U) (S : SliceTerm F),
    (∀ a, F.IsConnection a → S.function a = D.eval e (A₀ + onPart U a)) →
      ∃ (u : ℕ → ℕ) (m : ℝ≥0), ∀ a x, F.IsConnection a → (∀ n, ‖(R (u n)).toFun a x‖ ≤ m) ∧
        Tendsto (fun n => (R (u n)).toFun a x) atTop (𝓝 (S.toFun a x))

variable [CompactSpace X]

/-- The functions determine the gradients. -/
private theorem toFun_eq_of_function {S S' : SliceTerm F}
    (h : ∀ a, F.IsConnection a → S.function a = S'.function a)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) : S.toFun a = S'.toFun a := by
  simpa using SliceTerm.toFun_eq_add_sum (c := 0) (R := fun _ : Fin 0 => S')
    (fun a ha => by simp [h a ha]) ha

/-- The density only depends on the functions. -/
theorem SliceTerm.AreDense.of_function (h : AreDense e A₀ R)
    (hR : ∀ i, ∃ j, ∀ a, F.IsConnection a → (R' j).function a = (R i).function a) :
    AreDense e A₀ R' := fun D S hS => by
  choose v hv using hR
  obtain ⟨u, m, hu⟩ := h D S hS
  exact ⟨fun n => v (u n), m, fun a x ha => by
    simpa only [toFun_eq_of_function (hv _) ha] using hu a x ha⟩

variable [T2Space X]

/-- **Dense sequences exist.** -/
theorem QuaternionBundle.IsPart.exists_areDense (h : F.IsPart e A₀) :
    ∃ (D : ℕ → CylinderData U) (R : ℕ → SliceTerm F), (∀ i, (R i).IsSmoothTerm ∧
      ∀ a, F.IsConnection a → (R i).function a = (D i).eval e (A₀ + onPart U a)) ∧
        SliceTerm.AreDense e A₀ R := by
  obtain ⟨𝓣, hs, h𝓣, h1⟩ := SliceTerm.exists_countable_tendsto {S : SliceTerm F | S.IsSmoothTerm ∧
    ∃ D : CylinderData U, ∀ a, F.IsConnection a → S.function a = D.eval e (A₀ + onPart U a)}
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := U)
  obtain ⟨R₀, ⟨hR₀, -⟩, hD₀⟩ := h.exists_sliceTerm D₀
  obtain ⟨R, hR⟩ := (h𝓣.insert R₀).exists_eq_range (insert_nonempty _ _)
  have h2 (i : ℕ) : (R i).IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
      (R i).function a = D.eval e (A₀ + onPart U a) := by
    rcases mem_insert_iff.1 (hR.symm.subset (mem_range_self i)) with h | h
    exacts [h ▸ ⟨hR₀, D₀, hD₀⟩, hs h]
  choose h2 D hD using h2
  refine ⟨D, R, fun i => ⟨h2 i, hD i⟩, fun D' S hS => ?_⟩
  obtain ⟨S', ⟨hS's, -⟩, hS'⟩ := h.exists_sliceTerm D'
  obtain ⟨m, v, hv, hlim⟩ := h1 S' ⟨hS's, D', hS'⟩
  choose u hu using fun n => (hR ▸ mem_insert_of_mem _ (hv n).1 : v n ∈ range R)
  refine ⟨u, m, fun a x ha => ?_⟩
  simp only [hu, toFun_eq_of_function (fun a ha => (hS a ha).trans (hS' a ha).symm) ha]
  exact ⟨fun n => NNReal.coe_le_coe.2 ((enorm_le_coe.1 ((v n).enorm_le x ha)).trans (hv n).2),
    hlim a x ha⟩

/-- **Dense sequences detect** the coclosed one-forms at the connections without parallel
sections. -/
theorem SliceTerm.AreDense.detects [ConnectedSpace X] (h : AreDense e A₀ R) (hU : F.IsPart e A₀) :
    Detects (range R) := fun a ha hirr b hb hco hR => by
  by_contra h0
  obtain ⟨S, ⟨-, D, hD⟩, hS⟩ := hU.exists_integral_inner_ne_zero ha
    (fun f hf hr h1 => hirr f ⟨hf, .of_compactSpace _, hr⟩ h1) hb (funext hco) h0
  obtain ⟨u, m, hu⟩ := h D S hD
  refine hS (tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun x => m * ‖b x‖)
    (fun n => ?_) ?_ (fun n => .of_forall fun x => ?_) (.of_forall fun x =>
      ((hu a x ha).2.inner tendsto_const_nhds))) ?_)
  · exact (((R (u n)).isConnection ha).1.contMDiff_inner hb.1).continuous.aestronglyMeasurable
  · exact (continuous_const.mul hb.1.continuous_norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hu a x ha).1 n) (norm_nonneg _))
  · simp only [hR _ (mem_range_self _)]
    exact tendsto_const_nhds

end FurtherProofs.Orbifold
