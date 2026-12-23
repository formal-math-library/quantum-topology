/-
The smoothings of a link at crossings in charts, as sets and as links.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueEnd
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.BallSystem
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CrossingChart
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.PreservesLocalDiffeo

/-!
# The smoothings of a link at its crossings

In a chart at a crossing a link is the picture of a crossing, continued by rays.  Inside the unit
ball of the chart the picture can be turned to one of the two smoothings, with the same rays
outside.  Doing this at several crossings gives a new set of curves, and this set is a link.  The
same holds for disjoint balls in each of which the link is one of the three pictures.

## Main definitions and results

* `FurtherProofs.SingularCube.IsChartSystem`: charts at several crossings, over disjoint parts
  of the plane.
* `FurtherProofs.SingularCube.exists_isChartSystem`: there are such charts, as small as one likes.
* `FurtherProofs.SingularCube.smoothing`: the new set of curves.
* `FurtherProofs.SingularCube.IsBallSystem.mem_smoothing_iff`: in every ball it is the turned
  picture.
* `FurtherProofs.SingularCube.IsBallSystem.exists_link`: it is a link.
-/

open Set Filter Topology Diagram Metric
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ} {ι : Type*}

/-- The maps `φ i` are charts of space at crossings of the link `K`, over disjoint parts of the
plane. -/
structure IsChartSystem
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isCrossingChart : ∀ i, IsCrossingChart K (φ i)
  eq_of_vertProj : ∀ i j p q, vertProj (φ i p) = vertProj (φ j q) → i = j

/-- The link `K` with the picture in the ball of the chart `φ i` turned to the picture `v i`. -/
def smoothing (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (v : ι → ZMod 3) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (K.carrier \ ⋃ i, φ i '' ball 0 1) ∪ ⋃ i, φ i '' (Knot.saddleTurn (v i) '' innerArcs)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Small charts at crossings** of a link, over disjoint parts of the plane. -/
theorem exists_isChartSystem [Finite ι] {D : PlaneDiagram n} (hK : D.IsProjectionOf K)
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : ∀ i, x i ∈ D.crossings) (hinj : Function.Injective x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsChartSystem K φ ∧
      (∀ i, vertProj (φ i 0) = x i) ∧ ∀ i q, dist (vertProj (φ i q)) (x i) < ε := by
  obtain ⟨ρ, ⟨hsep, hρε⟩, hρ⟩ : ∃ ρ : ℝ, ((∀ i j, i ≠ j → 2 * ρ < dist (x i) (x j)) ∧ ρ < ε) ∧
      0 < ρ := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * ρ < dist (x i) (x j) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have h : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ < dist (x i) (x j) / 2 :=
          eventually_lt_nhds (half_pos (dist_pos.2 (hinj.ne hij)))
        exact nhdsWithin_le_nhds (h.mono fun ρ h _ => by linarith)
    exact ((h.and (nhdsWithin_le_nhds (eventually_lt_nhds hε))).and self_mem_nhdsWithin).exists
  choose φ hφ h0 hd using fun i => exists_isCrossingChart hK (hx i) hρ
  refine ⟨φ, ⟨hφ, fun i j p q h => ?_⟩, h0, fun i q => (hd i q).trans hρε⟩
  by_contra hne
  have h1 := hd i p
  rw [h, dist_comm] at h1
  linarith [hsep i j hne, hd j q, dist_triangle (x i) (vertProj (φ j q)) (x j)]

/-- A chart at a crossing is an open map. -/
theorem IsCrossingChart.isOpenMap {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsCrossingChart K φ) : IsOpenMap φ :=
  (Skein.isLocalDiffeomorph_of_preserves hφ.isOrientedBall.1 hφ.isOrientedBall.2.1).isOpenMap

/-- Outside the ball the turned pictures are the same rays. -/
theorem saddleTurn_symm_mem_longArcs (j : ZMod 3) {q : EuclideanSpace ℝ (Fin 3)} (hq : 1 ≤ ‖q‖) :
    (Knot.saddleTurn j).symm q ∈ longArcs ↔ q ∈ longArcs := by
  have h : (7 : ℝ) / 8 ≤ ‖q‖ ^ 2 := by nlinarith
  exact (ballEquation_eq_zero_iff_ray (by rwa [LinearIsometryEquiv.norm_map])).trans
    ((isRayPoint_saddleTurn j _).symm.trans (by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (ballEquation_eq_zero_iff_ray h).symm))

/-- Outside the balls the smoothing is the link. -/
theorem mem_smoothing_iff_of_notMem (v : ι → ZMod 3) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ ⋃ i, φ i '' closedBall 0 1) : p ∈ smoothing K φ v ↔ p ∈ K.carrier := by
  have h1 : p ∉ ⋃ i, φ i '' ball 0 1 := fun h =>
    hp (iUnion_mono (fun i => image_mono ball_subset_closedBall) h)
  have h2 : p ∉ ⋃ i, φ i '' (Knot.saddleTurn (v i) '' innerArcs) := fun h => by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
    exact hp (mem_iUnion.2 ⟨i, mem_image_of_mem _
      (mem_closedBall_zero_iff.2 ((mem_image_innerArcs _ _).1 hq).1)⟩)
  exact ⟨fun h => h.elim And.left fun h => absurd h h2, fun h => Or.inl ⟨h, h1⟩⟩

namespace IsBallSystem

variable {s : ι → ZMod 3} (h : IsBallSystem K φ s)
include h

/-- The parametrisations of the balls are open maps. -/
theorem isOpenMap (i : ι) : IsOpenMap (φ i) :=
  (Skein.isLocalDiffeomorph_of_preserves (h.isOrientedBall i).1 (h.isOrientedBall i).2.1).isOpenMap

/-- **The smoothing in a ball** is the turned picture. -/
theorem mem_smoothing_iff (v : ι → ZMod 3) (i : ι) (q : EuclideanSpace ℝ (Fin 3)) :
    φ i q ∈ smoothing K φ v ↔ (Knot.saddleTurn (v i)).symm q ∈ longArcs := by
  have hK : 1 ≤ ‖q‖ → (φ i q ∈ K.carrier ↔ (Knot.saddleTurn (v i)).symm q ∈ longArcs) := fun hq =>
    (h.mem_iff i q).trans ((saddleTurn_symm_mem_longArcs _ hq).trans
      (saddleTurn_symm_mem_longArcs _ hq).symm)
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · refine (hK ?_).1 h1
      by_contra h
      exact h2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 (not_le.1 h))⟩)
    · obtain ⟨j, p, hp, hpq⟩ := mem_iUnion.1 h1
      obtain ⟨rfl, rfl⟩ := h.eq_of_apply_eq _ _ _ _ hpq
      exact ((mem_image_innerArcs _ _).1 hp).2
  · intro h1
    rcases le_or_gt ‖q‖ 1 with hq | hq
    · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ((mem_image_innerArcs _ _).2 ⟨hq, h1⟩)⟩)
    · refine Or.inl ⟨(hK hq.le).2 h1, fun h2 => ?_⟩
      obtain ⟨j, p, hp, hpq⟩ := mem_iUnion.1 h2
      obtain ⟨rfl, rfl⟩ := h.eq_of_apply_eq _ _ _ _ hpq
      exact hq.not_gt (mem_ball_zero_iff.1 hp)

/-- The balls in which the picture is not changed do not count. -/
theorem smoothing_comp {κ : Type*} {e : κ → ι} (he : Function.Injective e) {v : ι → ZMod 3}
    (hv : ∀ i ∉ range e, v i = s i) : smoothing K (φ ∘ e) (v ∘ e) = smoothing K φ v := by
  have h' : IsBallSystem K (φ ∘ e) (s ∘ e) := ⟨fun j => h.isOrientedBall (e j), fun i j p q hpq =>
    (h.eq_of_apply_eq _ _ _ _ hpq).imp_left fun hij => he hij, fun j => h.mem_iff (e j)⟩
  ext x
  by_cases hx : x ∈ ⋃ i, φ i '' closedBall 0 1
  · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hx
    rw [h.mem_smoothing_iff]
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      exact h'.mem_smoothing_iff (v ∘ e) j q
    · rw [hv i hi, ← h.mem_iff]
      refine SingularCube.mem_smoothing_iff_of_notMem _ fun h1 => hi ?_
      obtain ⟨j, p, -, hpq⟩ := mem_iUnion.1 h1
      exact ⟨j, (h.eq_of_apply_eq _ _ _ _ hpq).1⟩
  · rw [SingularCube.mem_smoothing_iff_of_notMem v hx]
    exact SingularCube.mem_smoothing_iff_of_notMem _ fun h1 =>
      hx (iUnion_subset (fun j => subset_iUnion (fun i => φ i '' closedBall 0 1) (e j)) h1)

/-- With the pictures that are there the smoothing is the link. -/
theorem smoothing_self : smoothing K φ s = K.carrier := by
  rw [← h.smoothing_comp (e := Empty.elim) (fun i => i.elim) fun _ _ => rfl]
  simp [smoothing]

/-- The smoothing is compact. -/
private theorem isCompact_smoothing [Finite ι] (v : ι → ZMod 3) : IsCompact (smoothing K φ v) := by
  refine IsCompact.union (K.isCompact_carrier.diff
    (isOpen_iUnion fun i => h.isOpenMap i _ isOpen_ball)) ?_
  refine isCompact_iUnion fun i => IsCompact.image ?_ (h.isOrientedBall i).1.continuous
  refine (Metric.isCompact_of_isClosed_isBounded ?_ ?_).image (Knot.saddleTurn (v i)).continuous
  · exact (isClosed_le continuous_norm continuous_const).inter (isClosed_eq
      (contDiff_ballEquation.continuous.comp (by fun_prop)) continuous_const)
  · exact (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1)).subset
      fun p hp => mem_closedBall_zero_iff.2 hp.1

end IsBallSystem

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- The charts do not overlap. -/
theorem eq_of_apply_eq {i j : ι} {p q : EuclideanSpace ℝ (Fin 3)} (h : φ i p = φ j q) :
    i = j ∧ p = q := by
  obtain rfl := hφ.eq_of_vertProj i j p q (congrArg vertProj h)
  exact ⟨rfl, (hφ.isCrossingChart i).injective h⟩

/-- The charts are balls in which the link is the picture of a crossing. -/
theorem isBallSystem : IsBallSystem K φ fun _ => 2 :=
  ⟨fun i => (hφ.isCrossingChart i).isOrientedBall, fun _ _ _ _ => hφ.eq_of_apply_eq,
    fun i => (hφ.isCrossingChart i).mem_iff⟩

/-- The smoothing in a chart. -/
theorem mem_smoothing_iff (v : ι → ZMod 3) (i : ι) (q : EuclideanSpace ℝ (Fin 3)) :
    φ i q ∈ smoothing K φ v ↔ (Knot.saddleTurn (v i)).symm q ∈ longArcs :=
  hφ.isBallSystem.mem_smoothing_iff v i q

end IsChartSystem

/-- **Arcs of a link.**  Near each of its points, in any neighbourhood, a link is an embedded
arc. -/
theorem exists_arc {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ K.carrier)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hyV : y ∈ V) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ y ∈ U ∧
      U ⊆ V ∧ ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
        γ '' Ioo (-1) 1 = K.carrier ∩ U := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (hV.preimage (K.contDiff i).continuous) s hyV
  set ε := min δ 1 with hε
  have hε0 : 0 < ε := lt_min hδ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => K i (s + ε * t) with hγ
  have hγV : ∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∈ V := fun t ht => hδV <| by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hε0]
    calc ε * |t| < ε * 1 := mul_lt_mul_of_pos_left (abs_lt.2 ht) hε0
      _ ≤ δ := by rw [mul_one]; exact min_le_left _ _
  have hU : ∀ t ∈ Ioo (-1 : ℝ) 1, γ t ∈ ⋃₀ {U | IsOpen U ∧ K.carrier ∩ U ⊆ γ '' Ioo (-1) 1} := by
    intro t ht
    have ht' : 0 < 1 - |t| := sub_pos.2 (abs_lt.2 ht)
    obtain ⟨U, hU, htU, hsub⟩ := K.exists_isOpen_inter_carrier_subset i (s + ε * t)
      (mul_pos hε0 ht')
    refine mem_sUnion.2 ⟨U, ⟨hU, hsub.trans ?_⟩, htU⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 : |(u - s) / ε - t| < 1 - |t| := by
      have e : (u - s) / ε - t = (u - (s + ε * t)) / ε := by field_simp; ring
      rw [e, abs_div, abs_of_pos hε0, div_lt_iff₀ hε0, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    refine ⟨(u - s) / ε, abs_lt.1 ?_, ?_⟩
    · linarith [abs_sub_abs_le_abs_sub ((u - s) / ε) t]
    · simp only [hγ]
      congr 1
      field_simp
      ring
  refine ⟨V ∩ ⋃₀ {U | IsOpen U ∧ K.carrier ∩ U ⊆ γ '' Ioo (-1) 1}, γ,
    hV.inter (isOpen_sUnion fun U hU => hU.1), ⟨hyV, ?_⟩, inter_subset_left,
    (K.contDiff i).comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun t => ?_,
    fun t ht u hu htu => ?_, Subset.antisymm ?_ ?_⟩
  · simpa [hγ] using hU 0 (by simp)
  · have h1 : HasDerivAt (fun t : ℝ => s + ε * t) ε t := by
      simpa using ((hasDerivAt_id t).const_mul ε).const_add s
    have h2 : deriv γ t = ε • deriv (K i) (s + ε * t) :=
      (((K.contDiff i).differentiable (by simp) _).hasDerivAt.scomp t h1).deriv
    rw [h2]
    exact smul_ne_zero hε0.ne' (K.deriv_ne_zero i _)
  · obtain ⟨-, k, hk⟩ := K.injective htu
    have h1 : |(k : ℝ)| * (2 * Real.pi) ≤ 2 := by
      have e : (k : ℝ) * (2 * Real.pi) = ε * (t - u) := by linarith
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, e, abs_mul, abs_of_pos hε0]
      have h2 : |t - u| ≤ 2 := abs_le.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩
      nlinarith [abs_nonneg (t - u)]
    have h2 : |(k : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    have h3 : ε * (t - u) = 0 := by
      push_cast at hk
      linarith
    linarith [(mul_eq_zero.1 h3).resolve_left hε0.ne']
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_iUnion.2 ⟨i, mem_range_self _⟩, hγV t ht, hU t ht⟩
  · rintro x ⟨hx, -, hxU⟩
    obtain ⟨U, ⟨-, hsub⟩, hxU⟩ := mem_sUnion.1 hxU
    exact hsub ⟨hx, hxU⟩

/-- The arc of the picture over the line `y = e z`. -/
def pictureArc (e u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[e * pictureHeight u, e * u, u]

/-- The arcs of the picture, one on each side of the first coordinate. -/
theorem pictureArc_mem {e : ℝ} (he : e ^ 2 = 1) (u : ℝ) :
    pictureArc e u ∈ longArcs ∧ 0 < e * pictureArc e u 0 := by
  have h := pictureHeight_pos u
  refine ⟨(mem_longArcs_iff _).2 ?_, ?_⟩
  · rcases sq_eq_one_iff.1 he with rfl | rfl
    · exact Or.inl ⟨one_mul u, one_mul _⟩
    · exact Or.inr ⟨neg_one_mul u, neg_one_mul _⟩
  · show 0 < e * (e * pictureHeight u)
    rwa [← mul_assoc, ← sq, he, one_mul]

/-- The points of the picture lie on its two arcs. -/
theorem exists_eq_pictureArc {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ p = pictureArc e (p 2) := by
  rcases (mem_longArcs_iff _).1 hp with ⟨h1, h0⟩ | ⟨h1, h0⟩
  · refine ⟨1, one_pow 2, ?_⟩
    ext k
    fin_cases k
    · simpa [pictureArc] using h0
    · simpa [pictureArc] using h1
    · rfl
  · refine ⟨-1, by norm_num, ?_⟩
    ext k
    fin_cases k
    · simpa [pictureArc] using h0
    · simpa [pictureArc] using h1
    · rfl

/-- The side of the first coordinate tells the arc. -/
theorem eq_pictureArc {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ longArcs) {e : ℝ} (he : e ^ 2 = 1)
    (h : 0 < e * p 0) : p = pictureArc e (p 2) := by
  obtain ⟨d, hd, hpd⟩ := exists_eq_pictureArc hp
  have h1 := (pictureArc_mem hd (p 2)).2
  rw [← hpd] at h1
  rcases sq_eq_one_iff.1 he with rfl | rfl <;> rcases sq_eq_one_iff.1 hd with rfl | rfl
  · exact hpd
  · linarith
  · linarith
  · exact hpd

/-- The arcs of the picture are smooth. -/
theorem contDiff_pictureArc (e : ℝ) : ContDiff ℝ ∞ (pictureArc e) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact contDiff_const.mul contDiff_pictureHeight
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_id

/-- Near each of its points in a ball the smoothing is an embedded arc. -/
private theorem IsBallSystem.exists_arc_ball {s : ι → ZMod 3} (h : IsBallSystem K φ s)
    (v : ι → ZMod 3) {i : ι}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : φ i q ∈ smoothing K φ v) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧
      φ i q ∈ U ∧ ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
        γ '' Ioo (-1) 1 = smoothing K φ v ∩ U := by
  have hc : ContDiff ℝ ∞ (φ i) := contMDiff_iff_contDiff.1 (h.isOrientedBall i).1
  set R := Knot.saddleTurn (v i)
  have key : ∀ e u₀ : ℝ, e ^ 2 = 1 → R.symm q = pictureArc e u₀ →
      ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (γ : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧
      φ i q ∈ U ∧ ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
        γ '' Ioo (-1) 1 = smoothing K φ v ∩ U := by
    intro e u₀ he hqe
    have hR : ContDiff ℝ ∞ fun t : ℝ => R (pictureArc e (u₀ + t)) :=
      R.toContinuousLinearEquiv.contDiff.comp ((contDiff_pictureArc e).comp
        (contDiff_const.add contDiff_id))
    have hk : ∀ k, Continuous fun p => R.symm p k := fun k =>
      (EuclideanSpace.proj k).continuous.comp R.symm.continuous
    have hR' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => R (pictureArc e (u₀ + t)))
        (R (deriv (pictureArc e) (u₀ + t))) t := fun t =>
      R.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
        ((((contDiff_pictureArc e).differentiable (by simp) _).hasDerivAt.scomp t
          ((hasDerivAt_id t).const_add u₀)).congr_deriv (one_smul _ _))
    have he0 : e * e = 1 := by rw [← sq, he]
    refine ⟨φ i '' ({p | |R.symm p 2 - u₀| < 1} ∩ {p | 0 < e * R.symm p 0}),
      fun t => φ i (R (pictureArc e (u₀ + t))),
      h.isOpenMap i _ ((isOpen_lt ((hk 2).sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul (hk 0)))), mem_image_of_mem _ ⟨?_, ?_⟩,
      hc.comp hR, fun t => ?_, fun t _ u _ htu => ?_, ?_⟩
    · rw [mem_ofPred_eq, hqe]
      simp [pictureArc]
    · rw [mem_ofPred_eq, hqe]
      simp only [pictureArc]
      simp [← mul_assoc, he0, pictureHeight_pos]
    · have h1 := (hc.differentiable (by simp) (R (pictureArc e (u₀ + t)))).hasFDerivAt
      have h2 : deriv (fun t => φ i (R (pictureArc e (u₀ + t)))) t = _ :=
        (h1.comp_hasDerivAt t (hR' t)).deriv
      rw [h2, Ne, map_eq_zero_iff _ ((h.isOrientedBall i).injective_fderiv _),
        map_eq_zero_iff _ R.injective]
      intro h0
      have h2 : HasDerivAt (fun u => pictureArc e u 2) (deriv (pictureArc e) (u₀ + t) 2) (u₀ + t) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
          ((contDiff_pictureArc e).differentiable (by simp) _).hasDerivAt
      rw [h0] at h2
      exact zero_ne_one (h2.unique (hasDerivAt_id _))
    · have h1 := R.injective (h.eq_of_apply_eq _ _ _ _ htu).2
      simpa [pictureArc] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨h1, h2⟩ := pictureArc_mem he (u₀ + t)
        refine ⟨(h.mem_smoothing_iff v i _).2 (by rwa [R.symm_apply_apply]),
          mem_image_of_mem _ ⟨?_, by rwa [mem_ofPred_eq, R.symm_apply_apply]⟩⟩
        rw [mem_ofPred_eq, R.symm_apply_apply]
        simpa [pictureArc] using abs_lt.2 ht
      · rintro ⟨hx, p, ⟨h1, h2⟩, rfl⟩
        have h3 := eq_pictureArc ((h.mem_smoothing_iff v i p).1 hx) he h2
        refine ⟨R.symm p 2 - u₀, abs_lt.1 h1, ?_⟩
        simp only [add_sub_cancel]
        rw [← h3, R.apply_symm_apply]
  obtain ⟨e, he, hqe⟩ := exists_eq_pictureArc ((h.mem_smoothing_iff v i q).1 hq)
  exact key e _ he hqe

/-- **The smoothing is a link.** -/
theorem IsBallSystem.exists_link [Finite ι] {s : ι → ZMod 3} (h : IsBallSystem K φ s)
    (v : ι → ZMod 3) :
    ∃ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      L.carrier = smoothing K φ v := by
  refine BranchedCover.exists_link_of_immersion (ρ := fun x : EuclideanSpace ℝ (Fin 3) => x)
    ⟨h.isCompact_smoothing v, fun y hy => ?_⟩ contMDiff_id fun x => ?_
  · have key : ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsOpen U ∧ y ∈ U ∧ ContDiff ℝ ∞ γ ∧ (∀ t, deriv γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧
          γ '' Ioo (-1) 1 = smoothing K φ v ∩ U := by
      by_cases hy' : y ∈ ⋃ i, φ i '' closedBall 0 1
      · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hy'
        exact h.exists_arc_ball v hy
      · have hV : IsOpen (⋃ i, φ i '' closedBall 0 1)ᶜ :=
          (isClosed_iUnion_of_finite fun i => ((isCompact_closedBall _ _).image
            (h.isOrientedBall i).1.continuous).isClosed).isOpen_compl
        obtain ⟨U, γ, hU, hyU, hUV, hγ, hγ', hinj, him⟩ :=
          exists_arc ((mem_smoothing_iff_of_notMem v hy').1 hy) hV hy'
        refine ⟨U, γ, hU, hyU, hγ, hγ', hinj, him.trans ?_⟩
        ext x
        exact and_congr_left fun hx => (mem_smoothing_iff_of_notMem v (hUV hx)).symm
    obtain ⟨U, γ, hU, hyU, hγ, hγ', hinj, him⟩ := key
    refine ⟨U, γ, hU, hyU, contMDiff_iff_contDiff.2 hγ, fun t _ h0 => hγ' t ?_, hinj, him⟩
    rw [mfderiv_eq_fderiv] at h0
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  · rw [mfderiv_eq_fderiv, fderiv_fun_id]
    exact Function.injective_id

end FurtherProofs.SingularCube
