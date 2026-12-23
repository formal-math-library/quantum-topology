/-
The side of the projective plane in a sum along a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedPositive
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.MotionBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.PlaneMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Shrink

/-!
# The side of the projective plane

In a sum of a cylinder and the projective plane along a circle of latitude the bundle and one metric
of the plane are those of the sum, and the metrics which belong to the other circles of latitude
differ from it only off the tube.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.exists_isLatitude`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {v : ℝ × EuclideanSpace ℝ (Fin 3)} {w : ℝ} {G₀ : latitudeFrame.Stretch}

/-- In the tube the coordinates give the frame of the gauge. -/
private theorem IsFrozen.gauge_eq (hG₀ : IsFrozen (1 / 2) w G₀) (hw : w < 1 / 32)
    (h0 : 0 < w) (hv : ‖v.2‖ ≤ 2 * w) (i : Fin 4) :
    (latitudeFrame.stretch G₀).gauge (none : latitudeCover.Index) i (latitudeMap (1 / 2) v) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) (latitudeMap (1 / 2)) v (tubeVec i) := by
  have hv8 : ‖v.2‖ < 1 / 8 := by linarith
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have h1 := latitudeMap_mem_source ht hv8 v.1
  have h2 : latitudeCoord (1 / 2) (latitudeMap (1 / 2) v) = v.2 :=
    latitudeCoord_latitudeMap ht hv8 v.1
  have h3 := hG₀.turned_eq (x := latitudeMap (1 / 2) v) ⟨h1, (congrArg norm h2).trans_le
    (by linarith)⟩
  rw [h2, frozenMatrix_eq_latitudeMatrix _ hv] at h3
  refine Eq.trans ?_ (mfderiv_latitudeMap ht hv8 v.1 i).symm
  rw [show latitudeScale (1 / 2) = 1 by norm_num [latitudeScale], Real.sqrt_one, one_smul, ← h3]
  exact G₀.gaugeFrame_stretch none i ⟨latitudeMap (1 / 2) v, h1⟩

variable {ψ : ℝ → ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- **The side of the projective plane.** -/
theorem CircleSum.exists_isLatitude
    (S : CircleSum Y ProjectivePlane M (latitudeMap (1 / 2)) Real.pi)
    (hS : latitudeFrame.IsPositive T S.inner) {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : latitudeBundle.IsCovered F.toMetricBundle S.inner V) (hψ : IsLatitudeMotion ψ (4 * w))
    (h0 : 0 < w) (hw : w < 1 / 32) (hF : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ G, IsFrozen t w G) {r : ℝ}
    (hr : S.radius 0 < r) (hrw : r < 2 * w) :
    ∃ (T₁ : MetricFrame (𝓡 4) ProjectivePlane 4) (F₁ : QuaternionBundle T₁) (g : T₁.Index)
      (G : ℝ → T₁.Stretch) (U : ∀ s, FlatTube (T₁.stretch (G s)) Real.pi 1 (-1) (2 * w))
      (hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r})),
      MetricFrame.IsSmoothFamily G ∧ (∀ s x, ((G s).toFun x).PosDef) ∧
        (∀ s, IsLatitude (F₁.stretch (G s)) g (ψ s.sigmoid) s.sigmoid w) ∧
        (∀ s, (U s).map = latitudeMap (1 / 2) ∧ (U s).gauge = g) ∧
        (∀ s s' v, ‖v.2‖ ≤ 2 * w →
          (G s).toFun (latitudeMap (1 / 2) v) = (G s').toFun (latitudeMap (1 / 2) v)) ∧
        (∀ x ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r}, ∀ p,
          F₁.turn g x (V x p) = latitudeBundle.turn (none : latitudeCover.Index) x p) ∧
        F₁.IsIdentification F.toMetricBundle (S.inner.restrOpen _ hu.isOpen_compl) := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨G₀, hG₀⟩ := hF (1 / 2) ht
  obtain ⟨U₀, -, hU₀⟩ := hG₀.exists_flatTube ht hw
  have hu : IsClosed (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ r}) :=
    hU₀ ▸ (U₀.isCompact_core Real.pi_pos (by norm_num) hrw).isClosed
  have hu' : IsOpen (latitudeMap (1 / 2) '' {v | ‖v.2‖ < r}) := by
    rw [← hU₀]
    exact U₀.isOpen_image (by norm_num [latitudeScale]) (isOpen_lt continuous_snd.norm
      continuous_const) fun v hv => ⟨neg_one_lt_zero.trans_le (norm_nonneg _), lt_trans hv hrw⟩
  have hS' := (latitudeFrame.isPositive_stretch G₀).trans hS
  rw [OpenPartialHomeomorph.refl_trans] at hS'
  obtain ⟨T₁, F₁, U, G, g, hG, hg, ⟨h1, h2, h3⟩, hUV, h4⟩ := S.exists_isIdentification_inner
    (F' := latitudeBundle.stretch G₀) hS' hmul hV hr hu' hu
  let n : latitudeCover.Index := none
  have hT₁ : T₁.IsOriented (-Kirby.ProjectivePlane.orientation) :=
    (isOriented_latitudeFrame.of_isPositive
      (latitudeFrame.isPositive_stretch G₀).symm).of_isPositive h1
  have hv8 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ ≤ 2 * w) : ‖v.2‖ < 1 / 8 := by linarith
  obtain ⟨hgs, hgg, hgt⟩ := hg n
  have hP (x : ProjectivePlane) : (G.turned n x).PosDef := by
    have h5 : IsUnit ((latitudeFrame.stretch G₀).turn n x) := (Matrix.isUnit_iff_isUnit_det _).2
      ((Matrix.mem_specialOrthogonalGroup_iff.1 (latitudeFrame.turn_mem n x)).2 ▸ isUnit_one)
    have h6 := (Matrix.IsUnit.posDef_star_right_conjugate_iff h5).2 (hG x)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h6
  have hx {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ ≤ 2 * w) :
      latitudeMap (1 / 2) v ∈ (latitudeFrame.stretch G₀).source n :=
    latitudeMap_mem_source ht (hv8 hv) v.1
  obtain ⟨G', h5, h6, h7, h8⟩ := exists_planeMetric hT₁ (g := g n) hψ h0 hw hF fun v hv =>
    ⟨G.turned n (latitudeMap (1 / 2) v), hP _, fun i => ((congrFun (congrFun hgg i) _).trans
      (G.gaugeFrame_stretch n i ⟨latitudeMap (1 / 2) v, hx hv⟩)).trans (Finset.sum_congr rfl
        fun j _ => congrArg (G.turned n _ i j • ·) (hG₀.gauge_eq hw h0 hv j))⟩
  refine ⟨T₁, F₁, g n, G', fun s => ⟨g n, latitudeMap (1 / 2), (contMDiffOn_latitudeMap ht).mono
    fun v hv => hv8 hv.2.le, fun {v} hv => hgs ▸ hx hv.2.le, fun hv hw => latitudeMap_eq_iff ht
      (hv8 hv.2.le) (hv8 hw.2.le), fun {v} i hv => ?_⟩, hu, h5, h6, fun s => ⟨h7 s, ?_⟩,
    fun s => ⟨rfl, rfl⟩, fun s s' v hv => ?_, fun x hx p => hUV x hx ▸ hgt x p, h4⟩
  · rw [one_smul]
    exact (h8 s i v hv.2.le).symm
  · have hs : s.sigmoid ∈ Ioo 0 1 := ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
    obtain ⟨κ, h9, -, -, ρ, -, h10⟩ := hψ.exists_eq_monomial
    obtain ⟨V', h11, h12, h13⟩ := exists_isCovered_latitudeBundle (f := ψ s.sigmoid) fun p =>
      ⟨_, by rw [h9, h10, Circuit.monomial_monomial]; rfl⟩
    have h14 := (MetricBundle.IsCovered.symm h2 h1.contMDiffOn_symm).trans h12 h1.contMDiffOn_symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h14
    refine ⟨fun x => (U x).symm.trans (V' x), fun x p q => ?_, h14, fun x p hx => ?_⟩
    · refine (congrArg (V' x) ((U x).injective ?_)).trans (h11 x _ _)
      simp [h3]
    · have hx' := (hψ.apply_mem_latitudeTube_iff hs (by linarith) (by linarith)).1 hx
      refine (h13 x _ hx'.1 hx.1).trans ((hgt x _).symm.trans ?_)
      exact congrArg (F₁.turn (g n) x) ((U x).apply_symm_apply p)
  · have h9 : T₁.turn (g n) (latitudeMap (1 / 2) v) * (G' s).toFun (latitudeMap (1 / 2) v) =
        T₁.turn (g n) (latitudeMap (1 / 2) v) * (G' s').toFun (latitudeMap (1 / 2) v) :=
      T₁.eq_of_sum_smul_frame_eq (x := latitudeMap (1 / 2) v) fun i => by
        rw [sum_mul_smul, sum_mul_smul]
        exact (h8 s i v hv).trans (h8 s' i v hv).symm
    have h10 := T₁.transpose_mul_turn (g n) (latitudeMap (1 / 2) v)
    rw [← one_mul ((G' s).toFun _), ← h10, Matrix.mul_assoc, h9, ← Matrix.mul_assoc, h10, one_mul]

end FurtherProofs.InstantonKnot
