/-
Slices with odd tori in frames that need not be parallel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reframe
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.IsomorphicSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.RegularSlice

/-!
# Slices with odd tori in other frames

A flat three-manifold is given with frames that need not be parallel.  If a bundle is odd over the
orbits of a flow along two parallel fields, then its flat connections are non-degenerate.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsTorusFlow.isRegular`: the theorem.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

/-- Smaller gauges of a parallel frame. -/
theorem MetricFrame.IsParallel.refine [CompleteSpace E] (hT : T.IsParallel) {ι : Type} [Countable ι]
    {s : ι → Set M} (hs : ∀ a, IsOpen (s a)) (h : ∀ x, ∃ a, x ∈ s a) :
    (T.refine hs h).IsParallel where
  turn hk := hT.turn hk.1
  connection {k x} hk i := by
    have h1 : (T.refine hs h).IsIdentification T (.refl M) := isIdentification_refl_iff.2 rfl
    rw [h1.connection_eq (mem_univ x) (k := k.1) (l := k) (iff_of_true hk hk.1) fun _ _ => rfl]
    exact hT.connection hk.1 i

/-- Odd tori of bundles which agree. -/
theorem QuaternionBundle.IsOddTorus.of_agreesAlong {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} (h : F'.AgreesAlong F.toMetricBundle j) {φ : ℝ × ℝ → N}
    (hφ : F.IsOddTorus fun z => j (φ z)) (hs : ∀ z, φ z ∈ j.source) : F'.IsOddTorus φ := by
  obtain ⟨V, p, q, hV, hp, hq, hpq⟩ := hφ.exists_frame
  have h1 (z : ℝ × ℝ) : j.symm (j (φ z)) = φ z := j.left_inv (hs z)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I' ∞ φ := fun z =>
    ((h.isPositive.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (j.map_source
      (hs z)))).comp z (hφ.contMDiff z)).congr_of_eventuallyEq (.of_forall fun y => (h1 y).symm)
  refine ⟨h2, fun z => j.injOn (hs _) (hs _) (hφ.apply_add_left z),
    fun z => j.injOn (hs _) (hs _) (hφ.apply_add_right z), V, p, q,
    ⟨hV.map_mul, fun {z l} u hl => ?_⟩, hp, hq, hpq⟩
  have hk := T.mem_source_index (j (φ z))
  have h3 := h.symm.isCovered l (T.index (j (φ z))) (j (φ z)) (j.map_source (hs z))
    (by rwa [h1]) hk
  refine ((h3.comp z (hφ.contMDiff z)).contDiffAt.clm_apply
    (hV.contDiffAt u hk)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  show F'.turn l (φ y) (V y u) = F'.turn l (j.symm (j (φ y))) ((F.turn _ (j (φ y))).symm
    (F.turn _ (j (φ y)) (V y u)))
  rw [h1, LinearIsometryEquiv.symm_apply_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space N]
  [CompactSpace M] [CompactSpace N] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N]
  [BorelSpace N]

/-- **Flat connections are non-degenerate** if the bundle is odd over the orbits of a flow along two
parallel fields. -/
theorem MetricFrame.IsTorusFlow.isRegular {T : MetricFrame I M 3} {T' : MetricFrame I' N 3}
    {i k : Fin 3} {ℓ ℓ' : ℝ} {θ : ℝ × ℝ → N → N} (hθ : T'.IsTorusFlow i k ℓ ℓ' θ)
    (hT' : T'.IsParallel) (hj : T'.IsIsometry T j) (hs : j.source = univ) (ht : j.target = univ)
    {F : QuaternionBundle T} (hF : ∀ x, F.IsOddTorus fun z => j (θ z x)) :
    (0 : SliceTerm F).IsRegular := by
  obtain ⟨ι, _, s, ho, hc, F', hF'⟩ := F.exists_refine hj.isPositive hs
  have h1 : (T'.refine ho hc).IsIsometry T j :=
    ⟨hj.contMDiffOn, hj.contMDiffOn_symm, hj.exists_turn⟩
  obtain ⟨B, b, h2⟩ := QuaternionBundle.exists_isBundleMap h1.isPositive
    (U := fun _ => .refl ℝ ℍ[ℝ]) (fun _ _ _ => rfl) hF'.isCovered
  refine h2.isRegular h1 hs ht (QuaternionBundle.HasOddOrbits.isRegular (i := i) (j := k) (ℓ := ℓ)
    (ℓ' := ℓ') (θ := θ) ⟨hT'.refine ho hc, ⟨hθ.continuous, hθ.measurePreserving, hθ.mfderiv_apply⟩,
      fun x => (hF x).of_agreesAlong hF' fun z => hs ▸ mem_univ _⟩)

end FurtherProofs.InstantonKnot
