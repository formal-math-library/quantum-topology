/-
Perturbations of the Chern-Simons function whose loops avoid a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian

/-!
# Perturbations off a knot

If the loops of a perturbation of the Chern-Simons function avoid a knot, then they avoid a thin
solid torus about it.  The slice term of a perturbation is regular if and only if the critical
connections are non-degenerate.

## Main results

* `FurtherProofs.InstantonKnot.IsTube.exists_allAvoid`: loops off a knot.
* `FurtherProofs.InstantonKnot.Official.isRegular_iff`: regular slice terms.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot

section Avoid

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {U w K K' : Set M} {τ : Circle × ℂ → M}

theorem Avoids.mono {D : CylinderDatum A U w} (h : Avoids D K') (hK : K ⊆ K') : Avoids D K :=
  fun k t y hy h' => h k t y hy (hK h')

theorem AllAvoid.mono {π : InstantonWeb.Perturbation A U w} (h : AllAvoid π K') (hK : K ⊆ K') :
    AllAvoid π K :=
  h.imp fun _ h => h.mono hK

variable [T2Space M]

/-- Loops off the core of a tube avoid a thin solid torus. -/
private theorem exists_avoids (hτ : IsTube τ) {D : CylinderDatum A U w}
    (hD : Avoids D (range fun a : Circle => τ (a, 0))) :
    ∃ r > 0, Avoids D (τ '' {p | ‖p.2‖ ≤ r}) := by
  have hτc : Continuous τ := hτ.isLocalDiffeomorph.contMDiff.continuous
  set S : Set M := ⋃ k, (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => D.q k p.1 p.2) ''
    (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_iUnion fun k =>
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).image (D.contMDiff_q k).continuous
  have h0 : ∀ᶠ z : ℂ in 𝓝 0, ∀ a ∈ (univ : Set Circle), τ (a, z) ∉ S :=
    isCompact_univ.eventually_forall_of_forall_eventually fun a _ => by
      have h1 : Continuous fun p : ℂ × Circle => τ (p.2, p.1) := by fun_prop
      refine h1.continuousAt.eventually (hS.isClosed.isOpen_compl.mem_nhds fun h => ?_)
      obtain ⟨k, ⟨t, y⟩, ⟨-, hy⟩, h⟩ := mem_iUnion.1 h
      exact hD k t y (mem_closedBall_zero_iff.1 hy) ⟨a, h.symm⟩
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 h0
  refine ⟨r / 2, by positivity, fun k t y hy => ?_⟩
  rintro ⟨⟨a, z⟩, hz, h1⟩
  obtain ⟨s, hs, hst⟩ := (D.periodic_q k y).exists_mem_Ico₀ (by positivity) t
  refine h (y := z) (by
    rw [dist_zero_right]
    exact lt_of_le_of_lt hz (half_lt_self hr)) a trivial (mem_iUnion.2 ⟨k, (s, y), ⟨⟨hs.1, hs.2.le⟩,
      mem_closedBall_zero_iff.2 hy⟩, hst.symm.trans h1.symm⟩)

/-- **Loops off the core of a tube** avoid a thin solid torus. -/
theorem IsTube.exists_allAvoid (hτ : IsTube τ) {π : InstantonWeb.Perturbation A U w}
    (hπ : AllAvoid π (range fun a : Circle => τ (a, 0))) :
    ∃ r > 0, AllAvoid π (τ '' {p | ‖p.2‖ ≤ r}) := by
  induction π with
  | nil => exact ⟨1, one_pos, trivial⟩
  | cons t π ih =>
    have h := List.forall_cons _ _ _ |>.1 hπ
    obtain ⟨r, hr, h1⟩ := exists_avoids hτ h.1
    obtain ⟨r', hr', h2⟩ := ih h.2
    exact ⟨min r r', lt_min hr hr', List.forall_cons _ _ _ |>.2
      ⟨h1.mono (image_mono fun p (hp : _ ≤ _) => hp.trans (min_le_left r r')),
        h2.mono (image_mono fun p (hp : _ ≤ _) => hp.trans (min_le_right r r'))⟩⟩

end Avoid

namespace Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (∅ ∪ w))}

/-- **The slice term of a perturbation** is regular if and only if the critical connections are
non-degenerate. -/
theorem isRegular_iff (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S) :
    S.IsRegular ↔ ∀ B' ∈ criticalForms g π L, IsNondegenerate g π L B' := by
  refine ⟨fun h B' hB' => (isNondegenerate_iff g ho hA hB hS hB'.1).2 fun v hv =>
    h _ ((isCritical_toForm_iff g ho hA hB hS hB'.1).2 hB') v
      (DFunLike.ext _ _ fun p => Subtype.ext (hv p)), fun h X hX u hu => ?_⟩
  obtain ⟨B', hB', rfl⟩ : ∃ B', P.IsConnection B' ∧ toForm (I := I) g ho hA (B' - B) = X :=
    ⟨_, isConnection_add hB (isOneForm_ofForm g ho hA hB hX.1.1), by
      rw [add_sub_cancel_left, toForm_ofForm g ho hA P hX.1.2]⟩
  exact (isNondegenerate_iff g ho hA hB hS hB').1 (h B' ((isCritical_toForm_iff g ho hA hB hS
    hB').1 hX)) u fun p => congrArg (fun v => (v p).1) hu

end Official

end FurtherProofs.InstantonKnot
