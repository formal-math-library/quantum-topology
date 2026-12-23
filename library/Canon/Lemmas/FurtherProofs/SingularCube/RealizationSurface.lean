/-
The parts of the surface of all changes of a cube between two links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExactPart
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationEdges
import Canon.Lemmas.FurtherProofs.SingularCube.Strata

/-!
# The parts between the links of a cube

The part of the surface of all changes between the graphs of two links is a bordism.  If the graphs
are walls of a bundle, then this is the part between the walls.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isSurface`: the part between two
  links.
* `FurtherProofs.SingularCube.SaddleCube.Realization.isEdge_of_walls`: the part between two walls.
-/

open Metric Set Manifold
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot.Join Orbifold OrbifoldSpace

variable {N m : ℕ} {X : SaddleCube N}

namespace SaddleCube.Realization

/-- The neck along the graph of a link. -/
theorem isTiltedNeck (R : X.Realization m) (v : Fin N → Fin (m + 1)) :
    R.bundle.IsTiltedNeck (R.slice (pictures v)).bundle (R.neck v) where
  source_eq := univ_inter _
  exists_graph := by
    refine ⟨_, (R.graph v : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ)).comp
      ⟨R.homeo _, (R.homeo _).continuous⟩, _, one_half_pos, (R.isStill v).toIsIdentification,
      ⟨(R.isStill v).toIsIdentification.isPositive, (R.isStill v).isCovered⟩,
      R.isSmoothFunction_comp _ (R.graph v).contMDiff,
      fun p hp => ⟨⟨trivial, R.mem_stillRegion v _ ?_⟩, rfl⟩⟩
    have h1 : p.1 ∈ Ioo (-1 : ℝ) 1 := hp.2.1
    show |R.graph v (R.homeo _ p.2) + 1 / 2 * p.1 - R.graph v (R.homeo _ p.2)| ≤ 3
    rw [add_sub_cancel_left, abs_le]
    constructor <;> linarith [h1.1, h1.2]

/-- **The part between two links** with the metric and the bundle of the cube. -/
theorem exists_isSurface (R : X.Realization m) {v w : Fin N → Fin (m + 1)} (hvw : w < v) :
    ∃ (Z : Bordism (fun _ : Unit => R.slice (pictures v)) fun _ : Unit => R.slice (pictures w))
      (a : OpenPartialHomeomorph Z.Space (ConeManifold (R.equations.surface X.isSaddleCube m))),
      Z.IsSurface R.ground (between (M := ConeManifold (R.equations.surface X.isSaddleCube m))
        (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.graph v) (R.graph w))
        (fun _ => R.neck v) (fun _ => R.neck w) ∧
      Z.IsEmbedded R.bundle (between (M := ConeManifold (R.equations.surface X.isSaddleCube m))
        (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.graph v) (R.graph w))
        (fun _ => earlyEnd (R.neck v)) (fun _ => lateEnd (R.neck w)) a := by
  have hn (v) := isGraphNeck_graphNeck (M := ConeManifold (R.equations.surface X.isSaddleCube m))
    (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.homeo (pictures v))
    (R.graph v : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ)) one_half_pos
  have h1 := isRegion_between (R.graph v).contMDiff.continuous
    (R.graph w).contMDiff.continuous one_half_pos one_half_pos (hn v) (hn w) fun y => by
      linarith [R.graph_add_two_le v w hvw y]
  have h2 : IsFragment R.bundle (between (M := ConeManifold (R.equations.surface X.isSaddleCube m))
        (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.graph v) (R.graph w))
        (N := fun _ : Unit => R.slice (pictures v)) (N' := fun _ : Unit => R.slice (pictures w))
        (fun _ => earlyEnd (R.neck v)) (fun _ => lateEnd (R.neck w)) := by
    refine {
      toIsRegion := h1
      exists_mem_target := fun V hV ⟨x, hxV, hx⟩ => ?_
      agreesAlong_incoming := fun i => (agreesAlong_earlyTime (R.slice (pictures v))).trans
        (R.isTiltedNeck v).agreesAlong
      agreesAlong_outgoing := fun i => (agreesAlong_lateTime (R.slice (pictures w))).trans
        (R.isTiltedNeck w).agreesAlong }
    have hV' (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hp : R.graph v p.2 + 0 < p.1)
        (hp' : p.1 < R.graph w p.2 + 0) :
        IsClopenOnStratumAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) V p :=
      hV p ⟨(add_zero _).symm.trans_lt hp, hp'.trans_eq (add_zero _)⟩
    obtain ⟨q, hqV, h3, h4, -⟩ := R.exists_mem_of_isClopenOnStratumAt hvw (by simp) (by simp)
      one_half_pos hV' hxV ((add_zero _).trans_lt hx.1) (hx.2.trans_eq (add_zero _).symm)
    exact ⟨q, hqV, .inl ⟨(), ((hn v).mem_target_earlyEnd one_half_pos).2
      ⟨(add_zero _).symm.trans_lt h3, h4⟩⟩⟩
  obtain ⟨Z, a, ha⟩ := h2.exists_isEmbedded_self
    (ConeManifold.isLocallyDouble.hasIndexStep.of_dvd dvd_rfl) (by
      obtain ⟨y, hy⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4))).2
        zero_le_one
      lift y to sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 using hy
      have h3 := R.graph_add_two_le v w hvw y
      exact ⟨(R.graph v y + 1, y), (by linarith : R.graph v y < R.graph v y + 1),
        (by linarith : R.graph v y + 1 < R.graph w y)⟩)
  refine ⟨Z, a, ⟨?_, R.frame, R.bundle, a, R.isTotal, fun _ => R.isTiltedNeck v,
    fun _ => R.isTiltedNeck w, ha⟩, ha⟩
  have h3 {v} {x : ConeManifold (R.equations.surface X.isSaddleCube m)}
      (hx : x ∈ (R.neck v).target) : R.graph v x.2 - 1 < x.1 ∧ x.1 < R.graph v x.2 + 1 := by
    have h3 := (R.neck v).map_target hx
    obtain ⟨h4, h5⟩ : R.graph v x.2 + 1 / 2 * -1 < x.1 ∧ x.1 < R.graph v x.2 + 1 / 2 * 1 :=
      ((hn v).exists_apply_eq_iff one_half_pos le_rfl le_rfl).1
        ⟨_, _, h3.2.1.1, h3.2.1.2, (R.neck v).right_inv hx⟩
    constructor <;> linarith
  have h4 : Disjoint (R.neck v).target (R.neck w).target := disjoint_left.2 fun x hx hx' => by
    linarith [(h3 hx).2, (h3 hx').1, R.graph_add_two_le v w hvw x.2]
  rintro (i | i) (k | k) hik
  exacts [(hik rfl).elim, h4, h4.symm, (hik rfl).elim]

variable {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}

/-- **The part between two walls** which run along the graphs of two links.  The bundle with the
walls is isomorphic to that of the cube, by isomorphisms of the fibres which are the identity near
the walls. -/
theorem isEdge_of_walls (R : X.Realization m) {v w : Fin N → Fin (m + 1)} (hvw : w < v)
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube m))) 4} {F : QuaternionBundle T}
    {U : Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube m)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) U) {r : ℝ} (hr : 0 ≤ r)
    {K : ∀ v : Fin N → Fin (m + 1), Wall F (R.slice (pictures v)).datum r}
    (hUK : ∀ v, ∀ x ∈ (K v).core, U x = .refl ℝ ℍ[ℝ])
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ v (p : ℝ × (R.slice (pictures v)).Space), (K v).map p =
      (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {g : (R.slice (pictures v)).homology →+ (R.slice (pictures w)).homology}
    (hg : ∀ {δ δ' : ℝ}, 0 < δ → 0 < δ' → ∀ {B : Bordism (fun _ : Unit => R.slice (pictures v))
      fun _ : Unit => R.slice (pictures w)} {a S}, B.IsPart F
        {x | 0 < (K v).place x ∧ (K w).place x < 0} (fun _ q => (K v).map (δ * (1 - q.1)⁻¹, q.2))
          (fun _ q => (K w).map (-(δ' * (1 + q.1)⁻¹), q.2)) (fun _ _ => .refl ℝ ℍ[ℝ])
          (fun _ _ => .refl ℝ ℍ[ℝ]) a S → B.IsMap g) : R.IsEdge v w g := by
  obtain ⟨Z, a, hZ, ha⟩ := R.exists_isSurface hvw
  have hr' : 0 < r + 4 := by linarith
  have h1 := R.bundle.isIdentification_remodel c₀
  have h2 (t : ℝ) : 1 / (4 * (r + 4)) * (2 * (r + 4) * t) = 1 / 2 * t := by
    field_simp
    norm_num
  have h3 (v) (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      0 < (K v).place p ↔ R.graph v p.2 < p.1 := by
    rw [hK, mul_pos_iff_of_pos_left (by linarith), sub_pos]
  have h4 (v) (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (K v).place p < 0 ↔ p.1 < R.graph v p.2 := by
    rw [hK, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (by linarith), neg_sub, sub_pos]
  have h5 {v} (t : ℝ) (y : (R.slice (pictures v)).Space) :
      (K v).map (2 * (r + 4) * t, y) = R.neck v (t, y) := by
    refine (hK' v _).trans ?_
    rw [h2]
    rfl
  -- the fibres near the walls
  have hU' {v} {t : ℝ} (ht : |t| < 1 / 2) (y : (R.slice (pictures v)).Space) :
      ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans (.refl ℝ ℍ[ℝ])).trans (U (R.neck v (t, y))) =
        .refl ℝ ℍ[ℝ] := by
    have h6 : U (R.neck v (t, y)) = .refl ℝ ℍ[ℝ] := by
      refine (congrArg U (h5 t y).symm).trans
        (hUK v _ ((K v).target_subset ((K v).map.map_source ?_)))
      rw [(K v).source_eq]
      obtain ⟨h6, h7⟩ := abs_lt.1 ht
      exact ⟨⟨by nlinarith, by nlinarith⟩, trivial⟩
    rw [h6]
    rfl
  have h6 {t : ℝ} (ht : 2 < t) : |t⁻¹| < 1 / 2 := by
    rw [abs_of_pos (inv_pos.2 (by linarith)), one_div]
    exact inv_strictAnti₀ two_pos ht
  have h7 := (ha.isPart_refl.trans h1.toIsIdentification.isPositive (fun _ _ _ => rfl) h1.isCovered
    (subset_univ _)).trans hT hU hF (subset_univ _)
  refine ⟨Z, hZ, hg (δ := 2 * (r + 4)) (δ' := 2 * (r + 4)) (by linarith) (by linarith)
    { h7.of_eqOn (fun _ q _ => ?_) (fun _ q _ => ?_) (fun _ z _ hz => ?_) fun _ z _ hz => ?_ with
      target_eq := h7.target_eq.trans ?_ }⟩
  · exact (h5 _ _).symm
  · rw [← mul_neg]
    exact (h5 _ _).symm
  · have hz : (proj z).1 < -1 := hz
    exact hU' (h6 (by linarith)) _
  · have hz : 1 < (proj z).1 := hz
    exact hU' ((abs_neg _).trans_lt (h6 (by linarith))) _
  · exact ((congrArg _ (image_id _)).trans (image_id _)).trans
      (Set.ext fun p => (and_congr (h3 v p) (h4 w p)).symm)

end SaddleCube.Realization

end FurtherProofs.SingularCube
