/-
The determinant lines of the operators over the cylinder on a closed 3-manifold have two
orientations.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Solutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators

/-!
# Determinant lines over the cylinder on a closed manifold

The relative signs of framings of the orientation operators do not depend on the small weight.  So
the determinant line of each of these operators has two orientations.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.exists_hasRelSign`: relative signs.
* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.card_detOrientation`: two orientations.
* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.isGivenByKernel_iff_det_pos`: bases of the
  kernel.
* `FurtherProofs.InstantonKnot.Official.card_detOrientation_endOperator`: the operators of
  connections.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]
  [Nonempty M] {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}

namespace IsSlidingFamily

variable {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  (h : IsSlidingFamily (I := I) g ho hA hB K D) (p q : EReal)
  {b c : Border (FramePairPath A) (FramePairPath A)}

include h

/-- **Relative signs** of framings are the same for all small weights. -/
theorem exists_hasRelSign (hb : IsFraming P (D p q) b) (hc : IsFraming P (D p q) c) :
    ∃ s : ℤ, IsUnit s ∧ HasRelSign P (D p q) b c s := by
  have h1 := h.eventually_relSign_eq.mono fun δ h2 => h2 p q hb.1 hc.1
  obtain ⟨δ, h2, h3, h4, h5⟩ := (h1.and (h.eventually_realises.and (hb.2.and hc.2))).exists
  exact ⟨_, h2 ▸ SingularInstanton.isUnit_relSign (U0 := sobolevSubmodule P δ 1)
    (T0 := sobolevSubmodule P δ 0) (h3 p q).2.isLinearMap h4 h5, h1⟩

/-- Smooth solutions are solutions on the Sobolev spaces of all small weights. -/
theorem eventually_extend_eq_zero {u : FramePairPath A} (hu : u ∈ weightedSections P)
    (h0 : D p q u = 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        InstantonFloer.Admissible.extend P ε (D p q) (Submodule.Quotient.mk u) = 0 := by
  obtain ⟨hT, -⟩ := id h
  have hΦ := isSlowSpace_sectionPath (I := I) (g := g) (ho := ho) (hA := hA) (hB := hB) hT
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces hΦ, h.eventually_realises,
    hΦ.eventually_mem_fasterPart hu] with δ hδ h1 h2 h3
  obtain ⟨x, hx, hx'⟩ := (h1 hδ p q).2.exists_weak ⟨u, h3⟩ 0 h0
  have h4 := (exists_realisation (I := I) (P := P) g ho hA hB δ).choose_spec
  obtain ⟨y, hy⟩ : ∃ y, (sobolevRealisation (I := I) g ho hA hB δ).emb y = x := h4.1 x
  subst hy
  have h5 := mk_mem_sobolevSubmodule hΦ hδ ⟨u, h3⟩
  have h6 : (sobolevRealisation (I := I) g ho hA hB δ).tgt ⟨_, h5⟩ =
      (hΦ.fasterSpaces hδ).value ⟨u, h3⟩ :=
    Lp.ext ((h4.2.2.1 u h5).trans (coeFn_fasterSpaces_value hΦ hδ ⟨u, h3⟩).symm)
  have h7 : y.1 = Submodule.Quotient.mk u := congrArg Subtype.val
    ((sobolevRealisation (I := I) g ho hA hB δ).tgt_injective
      ((h4.2.2.2.1 y).symm.trans (hx.trans h6.symm)))
  rw [← h7]
  refine ⟨y.2, congrArg Subtype.val ((sobolevRealisation (I := I) g ho hA hB δ).tgt_injective
    (((h2 p q).2.comm y).symm.trans (hx'.trans ?_)) : (⟨_, (h2 p q).2.mapsTo y⟩ :
      sobolevSubmodule P δ 0) = 0)⟩
  rw [map_zero, map_zero]

/-- **The determinant line** of each operator has two orientations. -/
theorem card_detOrientation : Nat.card (DetOrientation P (D p q)) = 2 := by
  obtain ⟨b, hb⟩ := h.exists_isFraming p q
  refine DetOrientation.card_eq_two (h.eventually_isLinearOn p q) hb fun c hc => ?_
  obtain ⟨s, hs, h1⟩ := h.exists_hasRelSign p q hb hc
  obtain rfl | rfl := Int.isUnit_iff.1 hs
  exacts [.inl h1, .inr h1]

/-- **Another basis of the kernel** gives the same orientation if and only if the change of bases
has positive determinant. -/
theorem isGivenByKernel_iff_det_pos {o : DetOrientation P (D p q)} {k : ℕ}
    {v v' : Fin k → FramePairPath A} {L : Matrix (Fin k) (Fin k) ℝ} (hv : o.IsGivenByKernel v)
    (hv' : ∀ j, v' j = ∑ i, L i j • v i)
    (h0 : ∀ j, v' j ∈ cylinderSections P ∧ D p q (v' j) = 0) : o.IsGivenByKernel v' ↔ 0 < L.det :=
  hv.iff_det_pos (h.eventually_isLinearOn p q) (eventually_all.2 fun j => (hv.1 j).2.2) hv' h0

end IsSlidingFamily

variable (ho hA)

include ho hA

variable (ξ : UnitField g) {w : Set M} (π : InstantonWeb.Perturbation A univ w)
  (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm A} (hα : P.IsConnection α)

include hα

/-- **The determinant line** of the operator of a connection has two orientations. -/
theorem card_detOrientation_endOperator :
    Nat.card (DetOrientation P (endOperator ξ π L α)) = 2 := by
  rw [← switchedOperator_zero_zero]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.card_detOrientation 0 0

/-- **Bases of the kernel** of the operator of a connection give the same orientation if and only if
the change of bases has positive determinant. -/
theorem isGivenByKernel_endOperator_iff_det_pos {o : DetOrientation P (endOperator ξ π L α)} {k : ℕ}
    {v v' : Fin k → FramePairPath A} {C : Matrix (Fin k) (Fin k) ℝ} (hv : o.IsGivenByKernel v)
    (hv' : ∀ j, v' j = ∑ i, C i j • v i)
    (h0 : ∀ j, v' j ∈ cylinderSections P ∧ endOperator ξ π L α (v' j) = 0) :
    o.IsGivenByKernel v' ↔ 0 < C.det := by
  have h := (exists_isSlidingFamily ho hA ξ π L hα).choose_spec
  revert o
  rw [← switchedOperator_zero_zero] at h0 ⊢
  exact fun hv => h.isGivenByKernel_iff_det_pos 0 0 hv hv' h0

end FurtherProofs.InstantonKnot.Official
