/-
Perturbations with one gradient near the trajectories of one marked bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Isomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.NearPerturbation

/-!
# One marked bundle suffices

Marked bundles with the same transverse curve are isomorphic, and isomorphisms carry the gradients
of perturbations.  So to compare the counts and integrals of two perturbations it is enough to
compare their gradients on one marked bundle.

## Main results

* `AgreeNear.of_carries`: isomorphisms keep the agreement of gradients.
* `exists_orientationData_of_marked`: counts and integrals for the second perturbation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.Marking (carriedForm carries_carriedForm isConnection_carriedForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {w : Set M}

/-- Isomorphisms of marked bundles keep the agreement of gradients. -/
theorem AgreeNear.of_carries {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}
    {π π' : Perturbation A univ w} {P Q : BifoldBundle A} {L : SpinLift P (univ \ (∅ ∪ w))}
    {L' : SpinLift Q (univ \ (∅ ∪ w))} {τ : FrameZeroForm A} {B B' : FrameOneForm A}
    (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B') (hB : P.IsConnection B)
    (hB' : Q.IsConnection B') (hL : L.IsCompatible L' (univ \ (∅ ∪ w)) τ)
    (h : AgreeNear g π π' L B) : AgreeNear g π π' L' B' := by
  intro b hb
  have h1 := isOneForm_conjForm (isBundleIso_star hτ) hb
  have h2 : conjForm τ (conjForm (fun i x => star (τ i x)) b) = b := conjForm_conjForm hτ.2.1 hb.2.1
  filter_upwards [h _ h1] with s hs
  have h3 := carries_add_smul hτ.2.1 hc (conjForm (fun i x => star (τ i x)) b) s
  rw [h2] at h3
  have h4 := isConnection_add hB (isOneForm_smul s h1)
  have h5 := isConnection_add hB' (isOneForm_smul s hb)
  rw [gradient_eq_conjForm π g hτ h3 h4 h5 hL, gradient_eq_conjForm π' g hτ h3 h4 h5 hL, hs]

/-- An isomorphism carries critical connections to critical connections. -/
private theorem mem_criticalSet_carriedForm {A : BifoldAtlas 3 I M (∅ : Set M)}
    {g : BifoldMetric A} {π : Perturbation A univ w} {c c' : MarkedConnection A univ w}
    {τ : FrameZeroForm A} (hτ : c'.bundle.IsBundleIso c.bundle τ)
    (hL : c'.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ) {α : FrameOneForm A}
    (hα : c'.bundle.IsConnection α) :
    carriedForm τ α ∈ criticalForms g π c.spin ↔ α ∈ criticalForms g π c'.spin :=
  have h : MarkedConnection.IsIso ⟨c'.bundle, α, hα, c'.spin, c'.isMarking⟩
      ⟨c.bundle, carriedForm τ α, isConnection_carriedForm hτ hα, c.spin, c.isMarking⟩ τ :=
    ⟨hτ, carries_carriedForm hτ, hL⟩
  ⟨mem_criticalSet_of_isIso _ _ (isIso_symm h), mem_criticalSet_of_isIso _ _ h⟩

variable [CompactSpace M] [BoundarylessManifold I M] {o : Manifold.Orientation I M}
  {a : InstantonFloer.Admissible.FloerData o w} {π' : Perturbation a.atlas univ w} {θ : M → ℂ}

/-- **One marked bundle suffices** to compare the counts and integrals of two perturbations. -/
theorem exists_orientationData_of_marked (hw : IsTransverseCurve I θ w) (d : OrientationData a)
    (hg : IsGoodUpTo a.metric π' 5) (c : MarkedConnection a.atlas univ w)
    (hc : criticalForms a.metric π' c.spin = criticalForms a.metric a.perturbation c.spin)
    (hn : ∀ α ∈ criticalForms a.metric a.perturbation c.spin,
      AgreeNear a.metric a.perturbation π' c.spin α)
    (hB : ∀ α ∈ criticalForms a.metric a.perturbation c.spin,
      ∀ β ∈ criticalForms a.metric a.perturbation c.spin, ∀ C, ∀ k ≤ 4,
        IsFlowLine a.metric a.perturbation c.spin α β C ∧
            HasIndex a.metric a.perturbation c.spin C k ∨
          IsFlowLine a.metric π' c.spin α β C ∧ HasIndex a.metric π' c.spin C k →
        ∀ t, AgreeNear a.metric a.perturbation π' c.spin (C t)) :
    ∃ (d' : OrientationData (changedData a π' hg))
      (e : a.CriticalClass ≃ (changedData a π' hg).CriticalClass),
      (∀ x, d'.rep (e x) = d.rep x) ∧ (∀ x y, d'.count (e x) (e y) = d.count x y) ∧
        ∀ x y, ∀ k : ℕ, k ≤ 4 → ∀ (Ω : TrajectoryForm a.atlas k) (r : ℝ),
          d'.IsModuliIntegral (e x) (e y) Ω r ↔ d.IsModuliIntegral x y Ω r := by
  refine exists_orientationData_of_agreeNear (fun c' => ?_) (fun c' β B hα hβ k hk h t => ?_) hg
    (fun c' hc' => ?_) d <;>
  obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw c'.isMarking c.isMarking
  · rw [← mem_criticalSet_carriedForm hτ hL c'.isConnection, hc,
      mem_criticalSet_carriedForm hτ hL c'.isConnection]
  · have h1 := (mem_criticalSet_carriedForm hτ hL hα.1).2 hα
    have h2 := (mem_criticalSet_carriedForm hτ hL hβ.1).2 hβ
    rw [hc] at h1 h2
    have h3 (t : ℝ) : c'.bundle.IsConnection (B t) := h.elim (fun h => h.1.1 t) fun h => h.1.1 t
    have h4 := hB _ h1 _ h2 (fun t => carriedForm τ (B t)) k hk (h.imp
      (fun h => have h5 := isFlowLine_carriedForm _ hτ hL hα.1 hβ.1 h.1; ⟨h5.1, h5.2 k h.2⟩)
      fun h => have h5 := isFlowLine_carriedForm _ hτ hL hα.1 hβ.1 h.1; ⟨h5.1, h5.2 k h.2⟩)
    exact AgreeNear.of_carries (isBundleIso_star hτ) (carries_symm hτ.1 hτ.2.1
      (carries_carriedForm hτ)) (isConnection_carriedForm hτ (h3 t)) (h3 t)
      (isCompatible_symm hτ hL) (h4 t)
  · have h1 := (mem_criticalSet_carriedForm hτ hL hc'.1).2 hc'
    rw [hc] at h1
    exact AgreeNear.of_carries (isBundleIso_star hτ) (carries_symm hτ.1 hτ.2.1
      (carries_carriedForm hτ)) h1.1 hc'.1 (isCompatible_symm hτ hL) (hn _ h1)

end FurtherProofs.InstantonKnot.Official
