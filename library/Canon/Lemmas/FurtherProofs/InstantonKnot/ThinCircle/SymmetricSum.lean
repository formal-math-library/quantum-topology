/-
Sums along the circles of latitude with an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RotationPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Reflected
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TurnedTube

/-!
# Symmetric sums along the circles of latitude

An involution of a sum of a cylinder and the projective plane which is complex conjugation on the
side of the plane keeps the metrics for all circles of latitude, and it carries the terms with the
connections, if the terms of the cylinder vanish.

## Main definition

* `FurtherProofs.InstantonKnot.IsConjugationAlong F j e`: such involutions.

## Main results

* `FurtherProofs.InstantonKnot.LatitudeSum.IsJoined.metric_apply_of_mem`: the metrics.
* `FurtherProofs.InstantonKnot.LatitudeSum.IsJoined.term_apply_of_mem`: the terms.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

/-- The involution `e` of a part of a manifold with a bundle is complex conjugation on the part `j`
of the projective plane.  It is given at all points of this part which it moves. -/
structure IsConjugationAlong (F : QuaternionBundle T) (j : OpenPartialHomeomorph ProjectivePlane M)
    (e : OpenPartialHomeomorph M M) : Prop where
  isIdentification : F.IsIdentification F.toMetricBundle e
  apply_mem {x : M} : x ∈ e.source → e x ∈ e.source
  apply_apply {x : M} : x ∈ e.source → e (e x) = x
  conjugate_mem {p : ProjectivePlane} : p ∈ j.source → conjugate p ∈ j.source
  apply_eq {p : ProjectivePlane} : p ∈ j.source → j p ∈ e.source → e (j p) = j (conjugate p)
  mem_source {p : ProjectivePlane} : p ∈ j.source → conjugate p ≠ p → j p ∈ e.source

/-- Complex conjugation is an isometry for the metrics which belong to circles of latitude. -/
private theorem IsLatitude.exists_turn_conjugate {T : MetricFrame (𝓡 4) ProjectivePlane 4}
    {F : QuaternionBundle T} {k : T.Index} {ψ : ProjectivePlane ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ ProjectivePlane}
    {t R : ℝ} (h : IsLatitude F k ψ t R) (hψ : ∀ p, ψ (conjugate p) = conjugate (ψ p))
    (p : ProjectivePlane) : ∃ S ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) conjugate p (T.frame i p) = ∑ l, S i l • T.frame l (conjugate p) := by
  obtain ⟨G₀, G, hG₀, hG, hψG⟩ := h.exists_isIsometry
  have h1 : (latitudeFrame.stretch G).IsIsometry (latitudeFrame.stretch G) conjugateHomeomorph :=
    { contMDiffOn := contMDiff_conjugate.contMDiffOn
      contMDiffOn_symm := contMDiff_conjugate.contMDiffOn
      exists_turn := fun x hx => by
        obtain ⟨S, hS, h2⟩ := hG₀.isIsometry_conjugate.exists_mul_derivMatrix_eq hx
        refine ⟨S, hS, MetricFrame.mfderiv_stretch_eq_iff.2 ?_⟩
        rw [hG, hG, Matrix.smul_mul, h2, Matrix.mul_smul] }
  have h2 := ((hψG.trans h1).trans hψG.symm).exists_turn p
    ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _⟩
  have h3 : ⇑((ψ.toHomeomorph.toOpenPartialHomeomorph.trans conjugateHomeomorph).trans
      ψ.toHomeomorph.toOpenPartialHomeomorph.symm) = conjugate := funext fun q => by
    show ψ.symm (conjugate (ψ q)) = conjugate q
    rw [← hψ, ψ.symm_apply_apply]
  rwa [h3] at h2

/-- The circles contain few points which conjugation keeps. -/
private theorem dense_conjugate_ne {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ < 1 / 8) :
    Dense {t | conjugate (latitudeMap (1 / 2) (t, y)) ≠ latitudeMap (1 / 2) (t, y)} := by
  refine ((countable_range fun n : ℤ => (n * Real.pi / 2 : ℝ)).dense_compl ℝ).mono ?_
  intro t ht h
  have h1 : ‖(!₂[y 0, -y 1, y 2] : EuclideanSpace ℝ (Fin 3))‖ < 1 / 8 := by
    rwa [← reflectSlice_apply, LinearIsometryEquiv.norm_map]
  have h2 := latitudeMap_eq_iff (t := 1 / 2) (v := (-t, !₂[y 0, -y 1, y 2])) (w := (t, y))
    (by norm_num) h1 hy
  obtain ⟨-, n, hn⟩ := h2.1 ((conjugate_latitudeMap (1 / 2) (t, y)).symm.trans h)
  refine ht ⟨n, ?_⟩
  show n * Real.pi / 2 = t
  linarith

namespace LatitudeSum

/-- The terms vanish off the tube if those of the slices do. -/
private theorem term_eq_zero_of_notMem [T2Space M] (D : LatitudeSum W)
    (hN : ∀ B, N.bundle.IsConnection B → N.term.toFun B = 0) {r : ℝ} (hr : 0 < r)
    (s : ℝ) {A : M → FormSpace} (hA : F.IsConnection A) {x : M}
    (hx : x ∉ D.sum.inner '' (latitudeMap (1 / 2) ''
      {v | D.width / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ D.width})) : (D.family r).term s A x = 0 := by
  by_cases h : x ∈ D.sum.cylinderPart
  · obtain ⟨q, hq, rfl⟩ := h
    have h1 := D.isSplit hr s
    obtain ⟨B, hB, hAB⟩ := D.sum.exists_isConnection_outer h1.isIdentification_outer
      (D.sum.strictMono_size (by decide : (0 : Fin 3) < 2)) hA
    rw [h1.term_outer hA hB hAB hq, hN _ (hB.isConnectionPath_timeSlice.isConnection q.1)]
    exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  · exact D.term_eq_zero hr s hA h hx

/-- The perturbation which does not change vanishes if the terms of the slices do. -/
theorem fixedTerm_eq_zero [T2Space M] (D : LatitudeSum W)
    (hN : ∀ B, N.bundle.IsConnection B → N.term.toFun B = 0) (r : ℝ) {A : M → FormSpace}
    (hA : F.IsConnection A) : (D.family r).fixedTerm.toFun A = 0 := by
  rw [(D.isOver r).fixedTerm_eq]
  have h1 := D.isSplit_fixedTerm 0
  have h2 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h3 := D.radius_lt
  have h4 := D.sum.radius_pos
  funext x
  by_cases h : x ∈ D.sum.inner.target
  · obtain ⟨B, hB, hBA⟩ := h1.exists_inner (D.map_tube 0) one_ne_zero h2 (by linarith) hA
    rw [← D.sum.inner.right_inv h]
    refine h1.term_inner hA hB (fun p hp => ((hBA p ?_).eq_of_nhds).symm) (D.sum.inner.map_target h)
    rwa [FlatTube.core, D.map_tube]
  by_cases h' : x ∈ D.sum.cylinderPart
  · obtain ⟨q, hq, rfl⟩ := h'
    obtain ⟨B, hB, hAB⟩ := D.sum.exists_isConnection_outer h1.isIdentification_outer
      (D.sum.strictMono_size (by decide : (0 : Fin 3) < 2)) hA
    rw [h1.term_outer hA hB hAB hq, hN _ (hB.isConnectionPath_timeSlice.isConnection q.1)]
    exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
  · exact h1.term_eq_zero hA (fun q hq hqx => h' ⟨q, hq, hqx⟩) h

variable {D : LatitudeSum W} {j : OpenPartialHomeomorph ProjectivePlane M}
  {V : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {φ : ProjectivePlane → ℝ}
  {e : OpenPartialHomeomorph M M} (hD : D.IsJoined j V φ) (he : IsConjugationAlong F j e)
include hD he

/-- The involution on the plane. -/
private theorem IsJoined.exists_isIdentification :
    ∃ e' : OpenPartialHomeomorph ProjectivePlane ProjectivePlane,
      D.bundle.IsIdentification D.bundle.toMetricBundle e' ∧
        (∀ p, p ∈ e'.source ↔ p ∈ j.source ∧ j p ∈ e.source) ∧
          ∀ p ∈ e'.source, e' p = conjugate p := by
  have h1 (p) : p ∈ ((j.trans e).trans j.symm).source ↔ p ∈ j.source ∧ j p ∈ e.source := by
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    show e (j p) ∈ j.target
    rw [he.apply_eq h.1 h.2]
    exact j.map_source (he.conjugate_mem h.1)
  refine ⟨(j.trans e).trans j.symm, (hD.isIdentification.trans he.isIdentification).trans
    hD.isIdentification.symm, h1, fun p hp => ?_⟩
  obtain ⟨h2, h3⟩ := (h1 p).1 hp
  show j.symm (e (j p)) = conjugate p
  rw [he.apply_eq h2 h3, j.left_inv (he.conjugate_mem h2)]

/-- The metrics of the plane are invariant. -/
private theorem IsJoined.planeMetric_conjugate (s : ℝ) {p : ProjectivePlane} (hp : p ∈ j.source)
    (hp' : j p ∈ e.source) :
    (D.planeMetric s).toFun (conjugate p) = (D.planeMetric s).toFun p := by
  obtain ⟨e', h1, h2, h3⟩ := hD.exists_isIdentification he
  obtain ⟨S, hS, h4⟩ := (D.isLatitude s).exists_turn_conjugate
    (D.isLatitudeMotion.apply_conjugate s.sigmoid) p
  have hpe := (h2 p).2 ⟨hp, hp'⟩
  have h5 : D.frame.derivMatrix D.frame conjugate p = 1 := by
    have h6 : e' =ᶠ[𝓝 p] conjugate := by
      filter_upwards [e'.open_source.mem_nhds hpe] with q hq using h3 q hq
    rw [← MetricFrame.derivMatrix_congr h6]
    refine D.frame.eq_of_sum_smul_frame_eq (x := e' p) fun i => ?_
    refine (MetricFrame.mfderiv_frame_eq_sum _ _ e' p i).symm.trans
      ((h1.mfderiv_frame i p hpe).trans ?_)
    simp [Matrix.one_apply]
  have h6 := MetricFrame.mfderiv_stretch_eq_iff.1 h4
  rw [h5, mul_one] at h6
  have h7 : S = 1 := by
    rw [← rotationPart_eq_one (hD.posDef s p)]
    refine (rotationPart_eq hS ?_).symm
    rw [h6, ← Matrix.mul_assoc, transpose_mul_of_mem hS, one_mul]
    exact hD.posDef s _
  rw [h6, h7, one_mul]

/-- **The metrics are invariant.** -/
theorem IsJoined.metric_apply_of_mem (hφ : ∀ p, φ (conjugate p) = φ p) (s : ℝ) {x : M}
    (hx : x ∈ e.source) : (D.metric s).toFun (e x) = (D.metric s).toFun x := by
  by_cases h : x ∈ j.target
  · obtain ⟨p, hp, rfl⟩ : ∃ p ∈ j.source, j p = x := ⟨_, j.map_target h, j.right_inv h⟩
    rw [he.apply_eq hp hx, hD.metric_apply s hp, hD.metric_apply s (he.conjugate_mem hp), hφ,
      hD.planeMetric_conjugate he s hp hx]
  · rw [hD.metric_eq_one s h, hD.metric_eq_one s fun h1 => h ?_]
    obtain ⟨p, hp, hpx⟩ : ∃ p ∈ j.source, j p = e x := ⟨_, j.map_target h1, j.right_inv h1⟩
    rw [← he.apply_apply hx, ← hpx, he.apply_eq hp (hpx ▸ he.apply_mem hx)]
    exact j.map_source (he.conjugate_mem hp)

/-- **The terms are carried** with the connections. -/
theorem IsJoined.term_apply_of_mem [T2Space M]
    (hN : ∀ B, N.bundle.IsConnection B → N.term.toFun B = 0)
    (hj : ∀ p ∈ D.sum.inner.source, p ∈ j.source ∧ j p = D.sum.inner p)
    (hφ : ∀ p, φ (conjugate p) = φ p)
    (hV : ∀ p ∈ j.source, p ∈ latitudeCover.source none → ∀ v w,
      latitudeBundle.turn (none : latitudeCover.Index) (conjugate p) w =
        jTurn (latitudeBundle.turn (none : latitudeCover.Index) p v) →
      j p ∈ e.source → V (conjugate p) w = V p v)
    {r : ℝ} (hr : 0 < r) (s : ℝ) {A A' : M → FormSpace} (hA : F.IsConnection A)
    (hA' : F.IsConnection A') (hAA' : ∀ x ∈ e.source, A (e x) = A' x) {x : M} (hx : x ∈ e.source) :
    (D.family r).term s A (e x) = (D.family r).term s A' x := by
  have hw := D.width_lt
  have hρ := D.radius_lt
  have h02 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h0 := D.sum.radius_pos
  set c := latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 2} with hc
  have hcs (p) (hp : p ∉ c) : p ∈ D.sum.inner.source := by
    rw [D.sum.source_inner]
    exact fun h => hp (image_mono (fun v hv => le_trans hv h02.le) h)
  have hcc (p) (hp : p ∉ c) : conjugate p ∉ c := by
    rw [hc, latitudeMap_image_eq (by linarith) (by linarith)] at hp ⊢
    simpa only [mem_ofPred_eq, share_conjugate] using hp
  have hct := D.map_tube 0
  have hco : IsOpen cᶜ := by
    have h1 := ((D.tube 0).isCompact_core (r := D.sum.radius 2) Real.pi_pos neg_one_lt_zero
      (by linarith)).isClosed.isOpen_compl
    rwa [FlatTube.core, hct] at h1
  have hvc {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : D.width / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ D.width) :
      latitudeMap (1 / 2) v ∉ c := by
    have h1 := (D.tube 0).map_mem_core_iff neg_one_lt_zero (r := D.sum.radius 2) (by linarith)
      (v := v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [FlatTube.core, hct] at h1
    exact fun h => by linarith [h1.1 h, hv.1]
  have h1 {p} (hp : p ∉ c) (hpe : D.sum.inner p ∈ e.source) :
      e (D.sum.inner p) = D.sum.inner (conjugate p) := by
    obtain ⟨h2, h3⟩ := hj p (hcs p hp)
    rw [← h3] at hpe ⊢
    rw [he.apply_eq h2 hpe, (hj _ (hcs _ (hcc p hp))).2]
  have h2 (v : ℝ × EuclideanSpace ℝ (Fin 3)) : conjugate (latitudeMap (1 / 2) v) =
      latitudeMap (1 / 2) (-v.1, reflectSlice v.2) := by
    rw [conjugate_latitudeMap, reflectSlice_apply]
  by_cases h : x ∈ D.sum.inner '' (latitudeMap (1 / 2) ''
      {v | D.width / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ D.width})
  · obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := h
    have hp := hcs _ (hvc hv)
    obtain ⟨B, hB, hBA, hBt⟩ := D.exists_term_inner_eq hr s hA
    obtain ⟨B', hB', hBA', hBt'⟩ := D.exists_term_inner_eq hr s hA'
    rw [h1 (hvc hv) hx, hBt' _ hp, hBt _ (hcs _ (hcc _ (hvc hv))), sideTerm, sideTerm]
    refine congrArg (latitudeScale s.sigmoid • ·) ?_
    obtain ⟨e', h3, h4, h5⟩ := hD.exists_isIdentification he
    have h6 := (MetricBundle.IsIdentification.stretch (G := D.planeMetric s)
      (G' := D.planeMetric s) h3 fun p hp => by
        rw [h5 p hp, hD.planeMetric_conjugate he s ((h4 p).1 hp).1 ((h4 p).1 hp).2]).restrOpen hco
    have h7 {p} (hp : p ∉ c) (hpe : j p ∈ e.source) : p ∈ (e'.restrOpen _ hco).source :=
      ⟨(h4 p).2 ⟨(hj _ (hcs p hp)).1, hpe⟩, hp⟩
    have hve : latitudeMap (1 / 2) v ∈ (e'.restrOpen _ hco).source :=
      h7 (hvc hv) ((hj _ hp).2 ▸ hx)
    have h8 := (D.tube s).circleTerm_turned (F := D.side s) (e := e'.restrOpen _ hco) (R := D.width)
      (r := r) (s := D.sum.radius 2) (A := B) (v := v) (by linarith) (fun v hv hve => by
        rw [D.map_tube] at hve ⊢
        exact (h5 _ hve.1).trans (h2 v)) h6 one_ne_zero (fun v hv hve q => by
        rw [D.map_tube, D.gauge_tube] at *
        obtain ⟨h8, h9⟩ := (h4 _).1 hve.1
        obtain ⟨a, rfl⟩ := (V (latitudeMap (1 / 2) v)).surjective q
        have h10 := hV _ h8 (latitudeMap_mem_source (by norm_num) (by linarith [hv.2]) v.1) a _
          (LinearIsometryEquiv.apply_symm_apply _ _) h9
        refine (congrArg (fun p => D.bundle.turn D.gauge p _) (h5 _ hve.1)).trans ?_
        exact (congrArg _ h10.symm).trans ((hD.turn_gauge _ (he.conjugate_mem h8)).trans
          ((LinearIsometryEquiv.apply_symm_apply _ _).trans
            (congrArg jTurn (hD.turn_gauge a h8).symm)))) (by linarith) (by linarith)
      (by linarith) hr hB hB' (fun p hp => by
        have h9 : e' p = conjugate p := h5 p hp.1
        have h10 : D.sum.inner p ∈ e.source := (hj _ (hcs p hp.2)).2 ▸ ((h4 p).1 hp.1).2
        show B (e' p) = B' p
        rw [h9, hBA' _ hp.2, hBA _ (hcc p hp.2), ← h1 hp.2 h10]
        simp only [MetricFrame.Stretch.components, hD.metric_apply_of_mem he hφ s h10, hAA' _ h10])
      ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rwa [D.map_tube]) (by
        rw [D.map_tube]
        refine (dense_conjugate_ne (y := v.2) (by linarith [hv.2])).mono fun t ht => ?_
        have h9 : latitudeMap (1 / 2) (t, v.2) ∉ c := hvc hv
        exact h7 h9 (he.mem_source (hj _ (hcs _ h9)).1 ht))
    rw [D.map_tube] at h8
    exact (congrArg _ (h5 _ hve.1).symm).trans h8
  · rw [D.term_eq_zero_of_notMem hN hr s hA' h, D.term_eq_zero_of_notMem hN hr s hA]
    rintro ⟨_, ⟨v, hv, rfl⟩, hvx⟩
    refine h ⟨_, ⟨(-v.1, reflectSlice v.2), ?_, (h2 v).symm⟩, ?_⟩
    · simpa using hv
    · rw [← h1 (hvc hv) (hvx ▸ he.apply_mem hx), hvx, he.apply_apply hx]

end LatitudeSum

end FurtherProofs.InstantonKnot
