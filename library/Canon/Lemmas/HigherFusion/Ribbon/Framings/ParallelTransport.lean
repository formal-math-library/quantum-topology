import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumTangents
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Lifts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Projection
import Canon.Lemmas.Topology.PathProducts
import Mathlib.Analysis.Complex.Tietze

/-!
# Parallel transport in manifolds with walls

The tangent spaces of the strata of a family of manifolds with walls are transported along the exit
paths, which are only continuous: a path is cut into short steps, and close points have close
tangent spaces. The transport depends continuously on the path.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_transport`
-/

open Set Topology TopologicalSpace
open scoped NNReal Matrix

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q : ParameterSpace} {W : WalledFamily Q} {B : Set Q.Point}

/-- The walls of a family of manifolds with walls are a family of manifolds. -/
theorem IsManifold.walls (hW : W.IsManifold B) :
    WalledFamily.IsManifold ⟨W.dim, W.wall, W.wall⟩ B :=
  ⟨fun w hw => by
    obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w (hW.subset hw)
    exact ⟨_, φ, κ, h.walls hw⟩, subset_rfl⟩

/-- The stratum of a point of a wall is the wall. -/
theorem IsManifold.tangent_of_mem (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.wall) :
    W.tangent w = tangentConeAt ℝ {y | (y, w.2) ∈ W.wall} w.1 :=
  congrArg (tangentConeAt ℝ · w.1) (Set.ext fun _ =>
    ⟨fun h => h.2.2 hw, fun h => ⟨hW.subset h, iff_of_true h hw⟩⟩)

/-- Off the walls the tangent space of the stratum is the one of the manifold. -/
theorem IsManifold.tangent_of_notMem (hW : W.IsManifold B) {w : Q.Points W.dim} (hw : w ∈ W.space)
    (hw' : w ∉ W.wall) : W.tangent w = tangentConeAt ℝ {y | (y, w.2) ∈ W.space} w.1 := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  exact h.tangent_shape hw hw'

/-- Every point has a frame that spans the tangent space of its stratum. -/
theorem IsManifold.exists_tangentFrame (hW : W.IsManifold B) {w : Q.Points W.dim}
    (hw : w ∈ W.space) :
    ∃ m, ∃ x : W.TangentFrame m, x.1.1 = w ∧ ∀ v ∈ W.tangent w, v ∈ range x.1.2 := by
  have key : ∃ n, ∃ K : Matrix (Fin W.dim) (Fin n) ℝ, Function.Injective (K *ᵥ ·) ∧
      range (K *ᵥ ·) = W.tangent w := by
    by_cases hw' : w ∈ W.wall
    · obtain ⟨n, -, K, -, hK⟩ := hW.walls.exists_tangentMatrix hw'
      exact ⟨n, K w, hW.tangent_of_mem hw' ▸ hK.self_of_nhdsWithin hw'⟩
    · obtain ⟨n, -, K, -, hK⟩ := hW.exists_tangentMatrix hw
      exact ⟨n, K w, hW.tangent_of_notMem hw hw' ▸ hK.self_of_nhdsWithin hw⟩
  obtain ⟨n, K, hK, hT⟩ := key
  refine ⟨n, ⟨(w, (Matrix.toLin' K).toContinuousLinearMap ∘L
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap), hw,
      hK.comp (EuclideanSpace.equiv (Fin n) ℝ).injective, fun v => hT.le ⟨_, rfl⟩⟩, rfl,
        fun v hv => ?_⟩
  obtain ⟨u, rfl⟩ := hT.ge hv
  exact ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm u, rfl⟩

/-- Between the tangent spaces of the strata at two points there are linear maps that depend
continuously on the points. They are the identity if the points agree, and injective if the points
are close, which the function `g` measures. The maps take the tangent space of a stratum to the one
of a stratum into which an exit path may lead. -/
theorem IsManifold.exists_kernel (hW : W.IsManifold B) (hB : IsClosed B) :
    ∃ (a : C(W.space × W.space, (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ)))
      (g : C(W.space × W.space, ℝ≥0)), (∀ x y, a (y, y) * a (x, y) = a (x, y)) ∧
        (∀ y, g (y, y) ≠ 0) ∧ (∀ y : W.space, ∀ v ∈ W.tangent y, a (y, y) v = v) ∧
          ∀ x y : W.space, (x.1 ∉ W.wall → y.1 ∉ W.wall) →
            (∀ v ∈ W.tangent x, a (x, y) v ∈ W.tangent y) ∧
              (g (x, y) ≠ 0 → InjOn (a (x, y)) (W.tangent x)) := by
  have : MetrizableSpace Q.Point := (Function.LeftInverse.isEmbedding Q.retract_vec
    Q.continuous_retract Q.continuous_vec).metrizableSpace
  have := TietzeExtension.of_tvs ℝ (E := Matrix (Fin W.dim) (Fin W.dim) ℝ)
  obtain ⟨p, hp, hpT⟩ := hW.exists_projection
  obtain ⟨q, hq, hqT⟩ := hW.walls.exists_projection
  obtain ⟨q', hq'⟩ := ContinuousMap.exists_restrict_eq (hW.isClosed_wall hB)
    ⟨fun w => q w.1.1, hq.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun w => w.2⟩
  have hm {M : W.space × W.space → Matrix (Fin W.dim) (Fin W.dim) ℝ} (hM : Continuous M) :
      Continuous fun z => (Matrix.toLin' (M z)).toContinuousLinearMap :=
    continuous_clm_apply.2 fun v => hM.matrix_mulVec continuous_const
  have hp' : Continuous fun y : W.space => p y := continuousOn_iff_continuous_domRestrict.1 hp
  -- projections to the tangent spaces of the manifold, corrected near the walls by those to the
  -- tangent spaces of the walls
  let a : W.space × W.space → Matrix (Fin W.dim) (Fin W.dim) ℝ := fun z =>
    p z.2 * (1 + (q' z.2 - 1) * (q' z.1 - q' z.2))
  have ha : Continuous a := by
    have h1 := q'.continuous.comp (continuous_fst (X := W.space) (Y := W.space))
    have h2 := q'.continuous.comp (continuous_snd (X := W.space) (Y := W.space))
    exact (hp'.comp continuous_snd).matrix_mul
      (continuous_const.add ((h2.sub continuous_const).matrix_mul (h1.sub h2)))
  let b : W.space × W.space → Matrix (Fin W.dim) (Fin W.dim) ℝ := fun z =>
    a z * p z.1 + (1 - p z.1)
  have hb : Continuous b := by
    have h1 := hp'.comp (continuous_fst (X := W.space) (Y := W.space))
    exact (ha.matrix_mul h1).add (continuous_const.sub h1)
  have hle (y : W.space) {v : Fin W.dim → ℝ} (hv : v ∈ W.tangent y) : p y *ᵥ v = v :=
    (hpT y y.2).2.1 v (tangentConeAt_mono (fun _ h => h.1) hv)
  have hpp (y : W.space) : p y * p y = p y := Matrix.toLin'.injective (LinearMap.ext fun u => by
    simpa using (hpT y y.2).2.1 _ ((hpT y y.2).2.2 u))
  have ha1 (y : W.space) : a (y, y) = p y := by
    change p y * (1 + (q' y - 1) * (q' y - q' y)) = p y
    rw [sub_self, mul_zero, add_zero, mul_one]
  refine ⟨⟨_, hm ha⟩, ⟨fun z => ‖(b z).det‖₊, hb.matrix_det.nnnorm⟩, fun x y => ?_, fun y => ?_,
    fun y v hv => ?_, fun x y hxy => ⟨fun v hv => ?_, fun h v hv v' hv' e => ?_⟩⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    change a (y, y) *ᵥ (a (x, y) *ᵥ v) = a (x, y) *ᵥ v
    rw [Matrix.mulVec_mulVec, ha1, ← mul_assoc, hpp]
  · change ‖(a (y, y) * p y + (1 - p y)).det‖₊ ≠ 0
    rw [ha1, hpp, add_sub_cancel, Matrix.det_one, nnnorm_one]
    exact one_ne_zero
  · change a (y, y) *ᵥ v = v
    rw [ha1, hle y hv]
  · by_cases hy : y.1 ∈ W.wall
    · have hx : x.1 ∈ W.wall := by_contra fun hx => hxy hx hy
      have hq'' {z : W.space} (hz : z.1 ∈ W.wall) : q' z = q z := DFunLike.congr_fun hq' ⟨z, hz⟩
      have h1 : q x *ᵥ v = v := (hqT x hx).2.1 v ((hW.tangent_of_mem hx).le hv)
      have h2 : q y *ᵥ v ∈ W.tangent y := (hW.tangent_of_mem hy).ge ((hqT y hy).2.2 v)
      have h3 : q y *ᵥ (q y *ᵥ v) = q y *ᵥ v := (hqT y hy).2.1 _ ((hW.tangent_of_mem hy).le h2)
      have h4 : a (x, y) *ᵥ v = q y *ᵥ v := by
        change (p y * (1 + (q' y - 1) * (q' x - q' y))) *ᵥ v = q y *ᵥ v
        rw [hq'' hx, hq'' hy, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.sub_mulVec (q x), h1, Matrix.sub_mulVec, Matrix.mulVec_sub, h3, Matrix.one_mulVec,
          Matrix.one_mulVec, sub_self, zero_sub, neg_sub, add_sub_cancel, hle y h2]
      exact (congrArg (· ∈ W.tangent y) h4).mpr h2
    · refine (hW.tangent_of_notMem y.2 hy).ge ?_
      change (p y * (1 + (q' y - 1) * (q' x - q' y))) *ᵥ v ∈ _
      rw [← Matrix.mulVec_mulVec]
      exact (hpT y y.2).2.2 _
  · have hbv {v : Fin W.dim → ℝ} (hv : v ∈ W.tangent x) : b (x, y) *ᵥ v = a (x, y) *ᵥ v := by
      change (a (x, y) * p x + (1 - p x)) *ᵥ v = _
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hle x hv, Matrix.one_mulVec,
        sub_self, add_zero]
    refine sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero (nnnorm_ne_zero_iff.1 h) ?_)
    rw [Matrix.mulVec_sub, hbv hv, hbv hv']
    exact sub_eq_zero.2 e

/-- **Parallel transport along exit paths**: the linear maps `τ (γ, t)` inject the tangent space of
the stratum at the start of an exit path `γ` into the one at the time `t`, and depend continuously
on the path and the time. -/
theorem IsManifold.exists_transport (hW : W.IsManifold B) (hB : IsClosed B) :
    ∃ τ : C(MoorePath W.space × ℝ≥0, (Fin W.dim → ℝ) →L[ℝ] (Fin W.dim → ℝ)),
      ∀ γ : MoorePath W.space, (∀ v ∈ W.tangent (γ.1.2 0), τ (γ, 0) v = v) ∧
        ((∀ s t, s ≤ t → (γ.1.2 s).1 ∉ W.wall → (γ.1.2 t).1 ∉ W.wall) → ∀ t,
          (∀ v ∈ W.tangent (γ.1.2 0), τ (γ, t) v ∈ W.tangent (γ.1.2 t)) ∧
            InjOn (τ (γ, t)) (W.tangent (γ.1.2 0))) := by
  obtain ⟨a, g, ha, hg, h1, h⟩ := hW.exists_kernel hB
  refine ⟨⟨_, MoorePath.continuous_product hg ha⟩, fun γ => ⟨fun v hv => ?_, fun hγ t => ?_⟩⟩
  · change MoorePath.product a g γ 0 v = v
    rw [MoorePath.product_zero]
    exact h1 _ v hv
  · refine MoorePath.product_induction hg (γ := γ) (a := a)
      (P := fun t b => (∀ v ∈ W.tangent (γ.1.2 0), b v ∈ W.tangent (γ.1.2 t)) ∧
        InjOn b (W.tangent (γ.1.2 0))) ⟨fun v hv => hv, injOn_id _⟩ ?_ t
    intro s t b hst hgst hb
    obtain ⟨h2, h3⟩ := h _ _ (hγ s t hst)
    exact ⟨fun v hv => h2 _ (hb.1 v hv), (h3 hgst).comp hb.2 hb.1⟩

end HigherFusion.WalledFamily
