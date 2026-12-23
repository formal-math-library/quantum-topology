/-
Bundles of surfaces along diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Isomorphism

/-!
# Surfaces and diffeomorphisms

A diffeomorphism which carries a surface in the product of the line with a 3-manifold to another one
and which changes only the time near the core gives an isomorphism of the bundles.

## Main definition

* `FurtherProofs.Orbifold.Ground.KeepsCore`: the condition near the core.

## Main result

* `FurtherProofs.Orbifold.Ground.IsTotal.exists_isCovered`: the isomorphism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A smooth function with positive derivative is a change of the time near each point. -/
private theorem exists_time {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ t, 0 < deriv τ t) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ, t ∈ e.source ∧ ⇑e = τ ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have h1 : HasStrictDerivAt τ (deriv τ t) t :=
    (hτ.contDiffAt.hasStrictDerivAt (by simp))
  let e := (h1.hasStrictFDerivAt_equiv (h0 t).ne').toOpenPartialHomeomorph τ
  refine ⟨e, (h1.hasStrictFDerivAt_equiv (h0 t).ne').mem_toOpenPartialHomeomorph_source, rfl,
    fun s hs => ContDiffAt.contDiffWithinAt ?_⟩
  exact e.contDiffAt_symm_deriv (h0 _).ne' hs ((hτ.differentiable (by simp)) _).hasDerivAt
    hτ.contDiffAt

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {D D' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- The map `j` between products with surfaces changes only the time near the core. -/
structure Ground.KeepsCore (G : Ground Y)
    (j : OpenPartialHomeomorph (ConeManifold D') (ConeManifold D)) : Prop where
  mem_core {x : ℝ × Y} : x ∈ j.source → Prod.snd (α := ℝ) (β := Y) (j x) ∈ G.core → x.2 ∈ G.core
  exists_eventually_eq {x : ℝ × Y} : x ∈ j.source → x.2 ∈ G.core → ∃ τ : ℝ → ℝ,
    ContDiff ℝ ∞ τ ∧ (∀ t, 0 < deriv τ t) ∧ ∀ᶠ y : ℝ × Y in 𝓝 x, j y = (τ y.1, y.2)

namespace Ground.IsTotal

variable {G : Ground Y} {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D') 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ConeManifold D') (ConeManifold D)}

/-- Near the core the bundles are the same. -/
private theorem exists_agreesAlong (hF' : G.IsTotal F') (hF : G.IsTotal F)
    (hj : T'.IsPositive T j) (hjG : G.KeepsCore j) {x : ConeManifold D'} (hx : x ∈ j.source)
    (hxG : x ∈ (univ ×ˢ G.core : Set (ℝ × Y))) :
    ∃ i : OpenPartialHomeomorph (ConeManifold D') (ConeManifold D),
      F'.AgreesAlong F.toMetricBundle i ∧ x ∈ i.source ∧ i =ᶠ[𝓝 x] j ∧
        ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
          (ConeManifold D'))) → ∃ e, OrbifoldSpace.IsLift j y e ∧
            (T'.cover.derivMatrix T.cover e (lift y)).PosDef := by
  obtain ⟨τ, hτ, h0, h1⟩ := hjG.exists_eventually_eq hx hxG.2
  obtain ⟨e, he, rfl, he'⟩ := exists_time hτ h0 (Prod.fst (α := ℝ) (β := Y) x)
  have h2 : G.bundle.cylinder.AgreesAlong G.bundle.cylinder.toMetricBundle
      (e.prod (.refl G.Space)) :=
    (MetricBundle.AgreesAlong.refl G.bundle.toMetricBundle).prod hτ.contDiffOn he' fun t _ => h0 t
  let i := (G.still D').symm.trans ((e.prod (.refl G.Space)).trans (G.still D))
  have hi {y : ℝ × Y} (hy : y.1 ∈ e.source) (hy' : y.2 ∈ G.region) : y ∈ i.source := by
    refine ⟨⟨⟨trivial, hy'⟩, trivial⟩, ⟨hy, trivial⟩, trivial, trivial, ?_⟩
    show G.point (G.point.symm y.2) ∈ G.region
    rwa [G.point.apply_symm_apply]
  have hi' (y : ℝ × Y) : i y = (e y.1, y.2) :=
    Prod.ext rfl (G.point.apply_symm_apply y.2)
  refine ⟨i, hF'.agreesAlong_still.symm.trans (h2.trans hF.agreesAlong_still),
    hi he (G.core_subset hxG.2), h1.mono fun y hy => (hi' y).trans hy.symm, ?_⟩
  have hso : IsOpen {y : ℝ × Y | y.1 ∈ e.source ∧ y.2 ∈ G.region} :=
    (e.open_source.preimage continuous_fst).inter (G.isOpen_region.preimage continuous_snd)
  filter_upwards [h1.eventually_nhds, hso.mem_nhds ⟨he, G.core_subset hxG.2⟩,
    j.open_source.mem_nhds hx] with y hy hys hyj hr
  obtain ⟨d, hd, -⟩ := hj y hyj
  refine ⟨d, hd, ?_⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (G.still D').source, G.still D' z = y :=
    have h3 : y ∈ (G.still D').target := ⟨⟨trivial, hys.2⟩, trivial⟩
    ⟨_, (G.still D').map_target h3, (G.still D').right_inv h3⟩
  have h3 := (isLift_refl (I := 𝓡 3) z.2).prod hτ.contDiffOn he' (t := z.1) hys.1
  have h4 := hF'.isIdentification.derivMatrix_eq hF.isIdentification h3 hd hz
    ⟨trivial, trivial, hys.2⟩ ?_
    ((MetricFrame.IsPositive.lift_mem_regular_iff hF'.isIdentification.isPositive hz).1 hr)
  · rw [h4]
    refine (congrArg Matrix.PosDef (InstantonKnot.MetricFrame.derivMatrix_time G.frame.cover
      (hτ.differentiable (by simp) _))).mpr (Matrix.PosDef.diagonal (Fin.cases (h0 _) fun _ => ?_))
    exact one_pos
  · have h5 : Filter.Tendsto (G.still D') (𝓝 z) (𝓝 (G.still D' z)) := (G.still D').continuousAt hz
    filter_upwards [h5.eventually hy] with w hw
    exact hw

/-- **A diffeomorphism between surfaces** which keeps the core gives an isomorphism of the bundles.
Along necks which are carried to necks, and where the diffeomorphism is an isometry, it may be taken
to be the identity. -/
theorem exists_isCovered (hF' : G.IsTotal F') (hF : G.IsTotal F) (hj : T'.IsPositive T j)
    (hjG : G.KeepsCore j) {Q : Type} [Finite Q] {N : Q → SliceDatum (𝓡 3)}
    {c : ∀ q, OpenPartialHomeomorph (ℝ × (N q).Slice) (ConeManifold D')}
    {d : ∀ q, OpenPartialHomeomorph (ℝ × (N q).Slice) (ConeManifold D)}
    (hc : ∀ q, F'.IsTiltedNeck (N q).bundle (c q)) (hd : ∀ q, F.IsTiltedNeck (N q).bundle (d q))
    (hdisj : Pairwise (onFun Disjoint fun q => (c q).target))
    (hcd : ∀ q, ∀ p ∈ (c q).source, c q p ∈ j.source → j (c q p) = d q p)
    {O : Set (ConeManifold D')} (hO : ∀ x ∈ O, x ∈ j.source → ∃ e, OrbifoldSpace.IsLift j x e ∧
      (T'.cover.derivMatrix T.cover e (lift x)).PosDef) (hOc : ∀ q, Disjoint O (c q).target) :
    ∃ V : ConeManifold D' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F'.IsCovered F.toMetricBundle j V ∧ (∀ q, ∀ p ∈ (c q).source, |p.1| ≤ 1 / 2 →
        c q p ∈ j.source → V (c q p) = .refl ℝ ℍ[ℝ]) ∧
          ∀ x ∈ O, x ∈ j.source → V x = .refl ℝ ℍ[ℝ] :=
  exists_isCovered_of_isTiltedNeck hj (isClosed_univ.prod G.isClosed_core)
    (isClosed_univ.prod G.isClosed_core) hF'.agreesAlong hF.agreesAlong
    (fun _ hx hjx => ⟨trivial, hjG.mem_core hx hjx.2⟩)
    (fun _ hx hxG => exists_agreesAlong hF' hF hj hjG hx hxG) hc hd hdisj hcd hO hOc

end Ground.IsTotal

end FurtherProofs.Orbifold
