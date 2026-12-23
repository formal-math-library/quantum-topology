/-
Automorphisms of the generators of instanton homology.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.GaugeAnalysis.CritFinite.Isolation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Isomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StaticAction

/-!
# Generators are irreducible

The data of instanton homology are good, so a critical connection has no parallel section and the
only gauge transformations of determinant one that fix it are `1` and `-1`.  These act trivially on
the frames.  So a trajectory between two connections of given classes is gauge equivalent to exactly
one trajectory that starts at the representative.

## Main results

* `InstantonFloer.Admissible.eq_one_of_isIso_self`: automorphisms are trivial.
* `InstantonFloer.Admissible.eq_of_isIso`: isomorphisms are unique.
* `InstantonFloer.Admissible.existsUnique_mem_trajectories`: one trajectory for each gauge class.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {o : Manifold.Orientation I M} {w : Set M} (a : FloerData o w)
  {θ : M → ℂ}

/-- **Generators are irreducible**: an automorphism of determinant one of a critical connection is
trivial. -/
theorem eq_one_of_isIso_self (hw : IsTransverseCurve I θ w) {c : MarkedConnection a.atlas univ w}
    (hc : c.form ∈ criticalForms a.metric a.perturbation c.spin) {τ : FrameZeroForm a.atlas}
    (hτ : c.IsIso c τ) {i : a.atlas.Index} {x : Coord 3} (hx : x ∈ a.atlas.domain i) :
    τ i x = 1 := by
  borelize M
  have hA i := (a.isPositive i).1
  obtain ⟨S, -, hS, hT⟩ := exists_isRegular a.toWebData hA c
  obtain ⟨u, hu, hl⟩ := (isCompatible_iff_exists_isSmooth a.metric a.isOriented hA hw c hτ.1).1
    hτ.2.2
  have hn (m : M) : ‖u m‖ = 1 :=
    (((quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).turn
      ((frameCover (I := I) a.metric a.isOriented hA).first m) m).norm_map _).symm.trans
        (hl _ m (mem_baseChart a.metric a.isOriented hA m)).1
  have h1 := gaugeTransform_toForm a.metric a.isOriented hA c.isConnection c.isConnection
    c.isConnection hτ.2.1 hu hl
  have h2 := hS.eq_one_or_of_gaugeTransform_eq ((isCritical_toForm_iff a.metric a.isOriented hA
    c.isConnection hT c.isConnection).2 hc) ⟨hu, hn⟩ h1
  set k := (frameCover (I := I) a.metric a.isOriented hA).first (a.atlas.chart i x)
  have hk : a.atlas.chart i x ∈ a.atlas.chart k.1 '' a.atlas.domain k.1 :=
    mem_baseChart a.metric a.isOriented hA _
  obtain ⟨hy, hyx⟩ := inv_spec hk
  have h3 := hl k _ hk
  have h4 : τ k.1 (inv a.atlas k.1 (a.atlas.chart i x)) = 1 := by
    have h5 := (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).turn_one
      (k := k) (a.atlas.chart i x)
    refine FarTopology.Excision.ParallelFrame.eq_of_lifts h3 ?_
    change LiftsRotation ((quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection).turn k
      (a.atlas.chart i x) (u (a.atlas.chart i x))) 1
    rcases h2 (a.atlas.chart i x) with h | h
    · exact (congrArg _ h).trans h5 ▸ FlatModel.liftsRotation_one
    · exact ((congrArg _ h).trans (map_neg _ _)).trans (congrArg _ h5) ▸
        FlatModel.liftsRotation_neg_one
  have h5 := hτ.1.2.2 k.1 i _ x (isRegularPoint_of_mem hy) (isRegularPoint_of_mem hx) hyx
  have h6 := isRotation_iff_isRot.1 (c.bundle.isRotation k.1 i _ x (isRegularPoint_of_mem hy)
    (isRegularPoint_of_mem hx) hyx)
  rw [h4, mul_one] at h5
  generalize c.bundle.transition k.1 i (inv a.atlas k.1 (a.atlas.chart i x)) x = R at h5 h6
  calc τ i x = τ i x * R * star R := by rw [mul_assoc, h6.self_mul_star, mul_one]
    _ = 1 := by rw [← h5, h6.self_mul_star]

/-- **Isomorphisms of generators** are unique. -/
theorem eq_of_isIso (hw : IsTransverseCurve I θ w) {c c' : MarkedConnection a.atlas univ w}
    (hc : c.form ∈ criticalForms a.metric a.perturbation c.spin) {σ τ : FrameZeroForm a.atlas}
    (hσ : c.IsIso c' σ) (hτ : c.IsIso c' τ) {i : a.atlas.Index} {x : Coord 3}
    (hx : x ∈ a.atlas.domain i) : τ i x = σ i x := by
  have h1 := eq_one_of_isIso_self a hw hc
    (BifoldConnection.isIso_trans hσ (BifoldConnection.isIso_symm hτ)) hx
  have h2 := isRotation_iff_isRot.1 (hτ.1.2.1 i x hx)
  rw [← mul_one (τ i x), ← h1, ← mul_assoc, h2.self_mul_star, one_mul]

/-- **The moduli spaces**: a trajectory of index `k` between connections of the classes `x` and `y`
is gauge equivalent to exactly one element of `trajectories x y k`. -/
theorem existsUnique_mem_trajectories {a : FloerData o w} (hw : IsTransverseCurve I θ w)
    (d : OrientationData a) {x y : a.CriticalClass} {c : MarkedConnection a.atlas univ w}
    (hx : ∃ σ, c.IsIso (d.rep x) σ) {β : FrameOneForm a.atlas} (hβ : c.bundle.IsConnection β)
    (hy : ∃ τ, (d.rep y).IsIso ⟨c.bundle, β, hβ, c.spin, c.isMarking⟩ τ)
    {B : ℝ → FrameOneForm a.atlas} (hB : IsFlowLine a.metric a.perturbation c.spin c.form β B)
    {k : ℤ} (hk : HasIndex a.metric a.perturbation c.spin B k) :
    ∃! B', B' ∈ d.trajectories x y k ∧ ∃ σ, c.IsIso (d.rep x) σ ∧ ∀ t, Carries σ (B t) (B' t) := by
  obtain ⟨σ, hσ⟩ := hx
  obtain ⟨τ, hτ⟩ := hy
  have hA := a.isOriented
  obtain ⟨h1, h2⟩ := isFlowLine_carriedForm _ hσ.1 hσ.2.2 c.isConnection hβ hB
  have h3 : carriedForm σ c.form = (d.rep x).form :=
    (eq_carriedForm_of_carries hσ.1.2.1 (d.rep x).isConnection.2.1 hσ.2.1).symm
  have h4 : MarkedConnection.IsIso { c with form := β, isConnection := hβ }
      { d.rep x with form := _, isConnection := isConnection_carriedForm hσ.1 hβ } σ :=
    ⟨hσ.1, carries_carriedForm hσ.1, hσ.2.2⟩
  obtain ⟨h5, h6, h7⟩ := BifoldConnection.isIso_trans hτ h4
  refine ⟨fun t => carriedForm σ (B t), ⟨⟨_, _, ⟨isConnection_carriedForm hσ.1 hβ, h5, h6, h7⟩,
    h3 ▸ h1, h2 k hk⟩, σ, hσ, fun t => carries_carriedForm hσ.1⟩, ?_⟩
  rintro B' ⟨⟨_, _, -, hB', -⟩, σ', hσ', hc⟩
  have h8 : ∀ i, ∀ z ∈ a.atlas.domain i, σ' i z = σ i z := fun i z hz =>
    star_injective (eq_of_isIso a hw (d.representative x).1.2 (BifoldConnection.isIso_symm hσ)
      (BifoldConnection.isIso_symm hσ') hz)
  funext t
  refine (eq_carriedForm_of_carries hσ.1.2.1 (hB'.1 t).2.1 fun i z hz μ => ?_)
  have h9 : σ' i =ᶠ[nhds z] σ i :=
    Filter.eventually_of_mem ((a.atlas.isOpen_domain i).mem_nhds hz) (h8 i)
  rw [← h8 i z hz, hc t i z hz μ, pderiv, pderiv, h9.fderiv_eq]

end InstantonFloer.Admissible
