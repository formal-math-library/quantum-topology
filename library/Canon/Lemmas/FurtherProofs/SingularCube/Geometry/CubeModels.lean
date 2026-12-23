/-
Flat model connections on the links and surfaces of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeData
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneMap
import Canon.Lemmas.FurtherProofs.SingularModel.PathModel

/-!
# The model connections of a cube of resolutions

The links and the surfaces of a cube of resolutions, with the arc of the Hopf link, have flat model
connections.  They are pullbacks of one connection on the complement of the Hopf link.

## Main definitions and results

* `CubeGeometry.isSheet`: the cylinder over the arc is a sheet for the surfaces.
* `CubeGeometry.exists_models`: the model connections.
* `CubeGeometry.cobordismData`: the data on the surfaces with given secondary perturbations.
-/

open Set Filter Topology SingularInstanton FurtherProofs.SingularModel Metric Diagram
open scoped Quaternion ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube.CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)

/-- The balls of the crossings are closed. -/
theorem isClosed_crossingBalls (s : Set P.Crossing) : IsClosed (crossingBalls G.chart s) :=
  (toFinite s).isClosed_biUnion fun i _ => ((isCompact_closedBall 0 1).image
    (continuous_toQuaternion.comp (continuous_subtype_val.comp (Knot.continuous_stereoInv.comp
      (G.isColouredSystem.isChartSystem.isCrossingChart i).isOrientedBall.1.continuous)))).isClosed

/-- The cylinder over the arc of the Hopf link. -/
def sheet : Set (ℝ × ℍ[ℝ]) :=
  {p | ∃ s ∈ Icc (0 : ℝ) 1, p.2 = toQuaternion (hopfChart G.centre (ballDisk s))}

/-- The arc does not meet the balls of the crossings. -/
theorem notMem_crossingBalls {p : ℝ × ℍ[ℝ]} (hp : p ∈ G.sheet) :
    p.2 ∉ crossingBalls G.chart univ := by
  obtain ⟨s, hs, e⟩ := hp
  intro h
  obtain ⟨i, -, q, hq, e'⟩ := mem_iUnion₂.1 h
  have h1 : ‖(s : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2
  refine disjoint_left.1 (G.disjoint_ball (vertexIndex_ne_two 0) i)
    ⟨_, mem_closedBall_zero_iff.2 (norm_ballDisk h1), rfl⟩ ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  exact Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective (e'.trans e))

/-- Off the balls of the crossings the surfaces are the cylinders over the links. -/
theorem mem_pairSurface_iff {v u : P.Crossing → Fin 2} (h : u ≤ v) {q : ℝ × ℍ[ℝ]}
    (hq : q.2 ∉ crossingBalls G.chart univ) :
    q ∈ G.pairSurface v u ↔ q ∈ (G.vertexBall u).arcLink.linkCylinder := by
  rw [G.pairSurface_eq h, ArcLink.linkCylinder, G.setOf_exists_link_eq (vertexIndex_ne_two u)]
  exact and_congr_right fun hx => exists_congr fun j => (G.agreeAt hx fun i hi =>
    (hq (biUnion_subset_biUnion_left (subset_univ _) hi)).elim).zeta_eq_zero_iff j

/-- **The cylinder over the arc is a sheet** for the surfaces. -/
theorem isSheet {v u : P.Crossing → Fin 2} (h : u ≤ v) : IsSheet (G.pairSurface v u) G.sheet :=
  ArcLink.isSheet_arcCylinder_of_eventually (Γ := (G.vertexBall u).arcLink) fun _ hp =>
    (continuousAt_snd.eventually ((G.isClosed_crossingBalls univ).isOpen_compl.mem_nhds
      (G.notMem_crossingBalls hp))).mono fun _ hq => G.mem_pairSurface_iff h hq

omit G in
/-- At a time at which the map does not move, the pullback has no electric part. -/
private theorem pathModel_fst_eq_zero {Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {t : ℝ}
    (ht : ∀ᶠ s in 𝓝 t, ∀ x, Ψ (s, x) = Ψ (t, x)) (x : ℍ[ℝ]) : (pathModel Ψ t).1 x = 0 := by
  have h1 : HasDerivAt (fun s => Ψ (s, x)) (fderiv ℝ Ψ (t, x) (1, 0)) t :=
    (hΨ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2 : HasDerivAt (fun s => Ψ (s, x)) 0 t :=
    (hasDerivAt_const t (Ψ (t, x))).congr_of_eventuallyEq (ht.mono fun s hs => hs x)
  rw [pathModel_fst, pullForm, ContinuousLinearMap.comp_apply, h1.unique h2, map_zero]

/-- **Flat model connections** on the links and the surfaces of the cube. -/
theorem exists_models : ∃ (M : (P.Crossing → Fin 2) → Form)
    (A : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairPath),
    (∀ v, IsSingularModel (G.vertexBall v).arcLink (M v)) ∧ ∀ v u, u ≤ v →
      IsSingularModelAlong (G.pairSurface v u) G.sheet (A v u) ∧
      HoldsAtEnds (A v u) (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M v k x)
        (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M u k x) ∧
      ∀ t, ∀ x ∈ sliceComplement (G.pairSurface v u) G.sheet t, ∀ k,
        curvatureElectric (A v u) t k x = 0 ∧ curvatureForm (A v u t).2 k x = 0 := by
  obtain ⟨R, e, he, h1, h2⟩ := G.exists_far
  obtain ⟨Ψ, hΨ, hc, hp⟩ := G.isPlaneModel.exists_isHopfMapAlong he h1 h2
  have hc' {τ τ' : P.Crossing → ℝ} (h : ∀ i, clampTime (τ i) = clampTime (τ' i)) : Ψ τ = Ψ τ' := by
    rw [← hc τ, ← hc τ']
    exact congrArg Ψ (funext h)
  refine ⟨fun v => pullModel (Ψ (edgeTime (vertexIndex v) (vertexIndex v) 0)), fun v u =>
    pathModel fun p => Ψ (edgeTime (vertexIndex v) (vertexIndex u) p.1) p.2, fun v => ?_,
    fun v u h => ?_⟩
  · have h3 := hp _ _ (vertexIndex_of_le (le_refl v))
    obtain ⟨h4, h5⟩ := h3.isModelMap (Γ := (G.vertexBall v).arcLink) (t := 0)
      (.of_forall fun s x => by simp only [edgeTime_self _ s])
      (fun x => Set.ext_iff.1 ((G.pairSurface_ends (le_refl v)).1 0 le_rfl) x) fun x => Iff.rfl
    exact h4.isSingularModel h5
  · have h3 := hp _ _ (vertexIndex_of_le h)
    refine ⟨h3.isSingularModelAlong (G.isSurface_pairSurface h).1 (G.isSheet h), ⟨fun t ht x => ?_,
      fun t ht x => ?_⟩, fun t x hx k => curvature_pathModel h3.contDiff (h3.mem_twoCone hx) k⟩
    · have h4 (s : ℝ) (hs : s ≤ 1 / 8) : Ψ (edgeTime (vertexIndex v) (vertexIndex u) s) =
          Ψ (edgeTime (vertexIndex v) (vertexIndex v) 0) :=
        hc' (clampTime_of_le (vertexIndex_of_le h) hs)
      refine ⟨pathModel_fst_eq_zero h3.contDiff ?_ x, fun k =>
        congrArg (fun f => pullModel f k x) (h4 t (by linarith))⟩
      filter_upwards [Iic_mem_nhds (show t < 1 / 8 by linarith)] with s hs y
      rw [h4 s hs, h4 t (by linarith)]
    · have h4 (s : ℝ) (hs : 7 / 8 ≤ s) : Ψ (edgeTime (vertexIndex v) (vertexIndex u) s) =
          Ψ (edgeTime (vertexIndex u) (vertexIndex u) 0) :=
        hc' (clampTime_of_ge (vertexIndex_of_le h) hs)
      refine ⟨pathModel_fst_eq_zero h3.contDiff ?_ x, fun k =>
        congrArg (fun f => pullModel f k x) (h4 t (by linarith))⟩
      filter_upwards [Ici_mem_nhds (show 7 / 8 < t by linarith)] with s hs y
      rw [h4 s hs, h4 t (by linarith)]

/-- **The data on the surface between two vertices** with given model connection and secondary
perturbations. -/
def cobordismData {v u : P.Crossing → Fin 2} (h : u ≤ v) {M₁ M₀ : Form}
    {a₁ : AuxData (G.vertexBall v).arcLink M₁} {a₀ : AuxData (G.vertexBall u).arcLink M₀}
    (h₁ : a₁.metric = G.metric (vertexIndex v)) (h₀ : a₀.metric = G.metric (vertexIndex u))
    {A : PairPath} (hA : IsSingularModelAlong (G.pairSurface v u) G.sheet A)
    (hM : HoldsAtEnds A (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M₁ k x)
      (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M₀ k x)) {f₁ f₀ : Form → ℝ}
    (hf₁ : IsHolonomyPerturbation (G.vertexBall v).arcLink.complement a₁.metric M₁ f₁)
    (hf₀ : IsHolonomyPerturbation (G.vertexBall u).arcLink.complement a₀.metric M₀ f₀) :
    CobordismData (G.pairSurface v u) a₁ a₀ where
  sheet := G.sheet
  metric := G.pairMetric (vertexIndex v) (vertexIndex u)
  model := A
  secondary₁ := f₁
  secondary₀ := f₀
  isSurface := G.isSurface_pairSurface h
  surface_ends := G.pairSurface_ends h
  isSheet := G.isSheet h
  sheet_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  isOrbifoldMetricAlong := G.isOrbifoldMetricAlong_pairMetric h
  metric_ends := ⟨fun t ht x _ _ => by rw [h₁, (G.pairMetric_ends h).1 t ht],
    fun t ht x _ _ => by rw [h₀, (G.pairMetric_ends h).2 t ht]⟩
  isSingularModelAlong := hA
  model_ends := ⟨fun t ht x _ => hM.1 t ht x, fun t ht x _ => hM.2 t ht x⟩
  isHolonomyPerturbation₁ := hf₁
  isHolonomyPerturbation₀ := hf₀

end FurtherProofs.SingularCube.CubeGeometry
