/-
Off few squares a solution of a long neck has one point inside the neck and no point in it.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LogBump
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.FurtherProofs.NeckTriangles.NearTimes

/-!
# The squares of a neck

Let a closed surface be homeomorphic to the model of a neck of size `l`, holomorphically on the old
piece, and let a strip solve an equation of structures that are `i` on the tuples with a point in
the band `b < ‖ζ‖ < 1`, where `l ≤ b`.  If the solution meets every divisor of the band at most `k`
times, then, for `b` small against `k` and `δ`, off `k` squares of half side `δ` no point of it lies
in the annulus `√b / 4 ≤ ‖ζ‖ ≤ 4 √b` and just one lies inside it.

## Main definitions

* `FurtherProofs.FloerNaturality.neckOuter`, `FurtherProofs.FloerNaturality.neckInner`: the two
  sides of a circle of the neck on the surface.
* `FurtherProofs.FloerNaturality.IsNeckEdge`: a tuple with one point on the torus and the others
  off the coordinate disc.

## Main results

* `FurtherProofs.FloerNaturality.exists_neck_squares`: the squares.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Annulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ}

/-- The closed annulus `a ≤ ‖ζ‖ ≤ b` of the neck. -/
def neckAnnulus (c c₀ : BoundaryCoordinates X 1) (a b : ℝ) : Set (ModelSurface c) :=
  (fun w => oldMap c ((c₀.coord 0).symm w)) '' {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b}

/-- The closed annuli of the neck are connected. -/
theorem isPreconnected_neckAnnulus (hc : IsShrunkCoordinate c c₀ l) {a b : ℝ} (ha : l < a)
    (hb : b < 4) : IsPreconnected (neckAnnulus c c₀ a b) := by
  have hpos := hc.pos
  refine IsPreconnected.image ?_ _ ?_
  · have heq : {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} =
        (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Icc a b ×ˢ univ) := by
      ext w
      constructor
      · exact fun hw => ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
      · rintro ⟨q, ⟨hq, -⟩, rfl⟩
        rw [mem_ofPred_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg ((hpos.le.trans ha.le).trans hq.1)]
        exact hq
    rw [heq]
    exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)
  · exact (oldMap c).continuousOn.comp
      ((c₀.coord 0).continuousOn_symm.mono fun w hw => by
        rw [hc.target₀, mem_ball_zero_iff]; exact hw.2.trans_lt hb)
      fun w hw => (hc.mem_oldMap_source fun h => by
        rw [(c₀.coord 0).right_inv (by rw [hc.target₀, mem_ball_zero_iff]; exact hw.2.trans_lt hb)]
            at h
        exact h.2.not_gt (((div_le_self hpos.le (by norm_num)).trans_lt ha).trans_le hw.1))

/-- The points of an annulus. -/
theorem oldMap_mem_neckAnnulus (hc : IsShrunkCoordinate c c₀ l) {a b : ℝ} (ha : l < a)
    (hb : b < 4) {x : X} (hx : x ∈ (oldMap c).source) :
    oldMap c x ∈ neckAnnulus c c₀ a b ↔
      x ∈ (c₀.coord 0).source ∧ a ≤ ‖c₀.coord 0 x‖ ∧ ‖c₀.coord 0 x‖ ≤ b := by
  have hpos := hc.pos
  constructor
  · rintro ⟨w, hw, he⟩
    have hwt : w ∈ (c₀.coord 0).target := by
      rw [hc.target₀, mem_ball_zero_iff]; linarith [hw.2]
    have hws : (c₀.coord 0).symm w ∈ (oldMap c).source := hc.mem_oldMap_source fun h => by
      rw [(c₀.coord 0).right_inv hwt] at h
      exact h.2.not_gt (((div_le_self hpos.le (by norm_num)).trans_lt ha).trans_le hw.1)
    obtain rfl := (oldMap c).injOn hws hx he
    exact ⟨(c₀.coord 0).map_target hwt, by rwa [(c₀.coord 0).right_inv hwt]⟩
  · exact fun h => ⟨c₀.coord 0 x, h.2, by simp only [(c₀.coord 0).left_inv h.1]⟩

end Annulus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ} {R : Type*} [TopologicalSpace R]

/-- The part of the surface outside the circle `‖ζ‖ = ρ` on a surface homeomorphic to the model. -/
def neckOuter (c₀ : BoundaryCoordinates X 1) (h : ModelSurface c ≃ₜ R) (ρ : ℝ) :
    OpenPartialHomeomorph X R :=
  outerPiece c c₀ ρ ≫ₕ h.toOpenPartialHomeomorph

/-- The side of the torus of the circle `‖ζ‖ = ρ` on a surface homeomorphic to the model. -/
def neckInner (c₀ : BoundaryCoordinates X 1) (h : ModelSurface c ≃ₜ R) (ρ : ℝ) : Set R :=
  h '' innerSide c c₀ ρ

/-- The side of the torus is open. -/
theorem isOpen_neckInner (h : ModelSurface c ≃ₜ R) (ρ : ℝ) : IsOpen (neckInner c₀ h ρ) :=
  h.isOpenMap _ (isOpen_innerSide c c₀ ρ)

/-- The sides grow with the radius. -/
theorem innerSide_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : innerSide c c₀ ρ ⊆ innerSide c c₀ ρ' :=
  union_subset_union_right _ (image_mono (inter_subset_inter_right _
    (inter_subset_inter_right _ (preimage_mono (ball_subset_ball h)))))

/-- The part outside a circle misses the side of the torus of a smaller one. -/
theorem disjoint_neckOuter_neckInner (h : ModelSurface c ≃ₜ R) {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    Disjoint (neckOuter c₀ h ρ).target (neckInner c₀ h ρ') := by
  refine disjoint_left.2 ?_
  rintro _ hz ⟨y, hy, rfl⟩
  rw [neckOuter, OpenPartialHomeomorph.trans_target] at hz
  have hz2 := hz.2
  simp only [mem_preimage, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    Homeomorph.symm_apply_apply] at hz2
  exact disjoint_left.1 (disjoint_outerPiece_innerSide c c₀ ρ) hz2 (innerSide_mono hρ hy)

/-- A tuple with one point on the torus and old points off the coordinate disc. -/
def IsNeckEdge (c₀ : BoundaryCoordinates X 1) (h : ModelSurface c ≃ₜ R) {d : ℕ}
    (y : SymmetricProductSpace R d) : Prop :=
  ∃ e ∉ (torusCoordinates.coord 0).source, ∃ s : Multiset X,
    (∀ a ∈ s, a ∈ (oldMap c).source ∧ a ∉ (c₀.coord 0).source) ∧
    points y = h (newMap c e) ::ₘ s.map fun a => h (oldMap c a)

/-- **The bump of the neck.**  With `C` the constant of the bumps of annuli, a smooth `ψ ≥ 0` is at
least one on the annulus `√b / 4 ≤ ‖ζ‖ ≤ 4 √b`, is supported in the band `b < ‖ζ‖ < 1` and has
Dirichlet integral at most `2 C / log (1 / (4 √b))`. -/
theorem exists_neck_annulus_bump : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      {c c₀ : BoundaryCoordinates X 1} {l b : ℝ}, IsShrunkCoordinate c c₀ l → l ≤ b → 256 * b < 1 →
    ∀ {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
      (h : ModelSurface c ≃ₜ R),
      (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0 ∈
        IsManifold.maximalAtlas 𝓘(ℂ) ω R →
      ∃ ψ : R → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
        tsupport ψ ⊆ h '' neckBand c c₀ b 1 ∧
        (∀ p ∈ h '' neckAnnulus c c₀ (√b / 4) (4 * √b), 1 ≤ ψ p) ∧
        ∫⁻ y in ((oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0) ''
            (h '' neckBand c c₀ b 1),
          ENNReal.ofReal (sqGrad (ψ ∘
            ((oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0).symm) y) ≤
            ENNReal.ofReal (2 * C / Real.log (1 / (4 * √b))) := by
  obtain ⟨C, hC, hann⟩ := exists_annulus_logBump
  refine ⟨C, hC, fun {X _ _ _ c c₀ l b} hc hlb hb {R _ _ _} h hφ => ?_⟩
  set φ := (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0 with hφdef
  have hb0 : 0 < b := hc.pos.trans_le hlb
  set s := √b with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hb0
  have hls : b = s ^ 2 := (Real.sq_sqrt hb0.le).symm
  have hs1 : 16 * s < 1 := by nlinarith
  obtain ⟨g, hg, hg01, hg1, hgK, hgc, hgI⟩ := hann 0 b (s / 4) (4 * s) 1 hb0
    (by rw [hls]; nlinarith) (by linarith) (by linarith)
  set U := neckBand c c₀ b 1 with hU
  have hmem : ∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source →
      h (oldMap c x) ∈ φ.source ∧ φ (h (oldMap c x)) = c₀.coord 0 x := fun x hx hx₀ => by
    have hv : (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm (h (oldMap c x)) = x := by
      show (oldMap c).symm (h.symm (h (oldMap c x))) = x
      rw [h.symm_apply_apply, (oldMap c).left_inv hx]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show h (oldMap c x) ∈ (oldMap c ≫ₕ h.toOpenPartialHomeomorph).target
      exact (oldMap c ≫ₕ h.toOpenPartialHomeomorph).map_source (x := x) ⟨hx, mem_univ _⟩
    · show (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm (h (oldMap c x)) ∈ (c₀.coord 0).source
      rwa [hv]
    · exact congrArg (c₀.coord 0) hv
  have hband : ∀ w : ℂ, b < ‖w‖ → ‖w‖ < 1 → (c₀.coord 0).symm w ∈ (oldMap c).source ∧
      (c₀.coord 0).symm w ∈ (c₀.coord 0).source ∧ c₀.coord 0 ((c₀.coord 0).symm w) = w :=
    fun w h1 h2 => by
      have hwt : w ∈ (c₀.coord 0).target := by rw [hc.target₀, mem_ball_zero_iff]; linarith
      have hv := (c₀.coord 0).right_inv hwt
      exact ⟨hc.mem_oldMap_source fun h => by rw [hv] at h; linarith [h.2, hc.pos],
        (c₀.coord 0).map_target hwt, hv⟩
  have hsub : tsupport g ⊆ φ '' (h '' U) := fun w hw => by
    have hw' := hgK hw
    rw [mem_ofPred_eq, sub_zero] at hw'
    obtain ⟨hx, hx₀, hv⟩ := hband w
      (lt_of_lt_of_le (by rw [Real.lt_sqrt hb0.le, hls]; nlinarith [pow_pos hs0 3]) hw'.1)
      (hw'.2.trans_lt (by rw [Real.sqrt_lt' one_pos]; linarith))
    refine ⟨_, ⟨_, (oldMap_mem_neckBand_iff hx).2 ⟨hx₀, ?_⟩, rfl⟩, (hmem _ hx hx₀).2.trans hv⟩
    rw [hv]
    exact ⟨lt_of_lt_of_le (by rw [Real.lt_sqrt hb0.le, hls]; nlinarith [pow_pos hs0 3]) hw'.1,
      hw'.2.trans_lt (by rw [Real.sqrt_lt' one_pos]; linarith)⟩
  have hUo : IsOpen (h '' U) := h.isOpenMap _ (isOpen_neckBand b 1)
  have hUc : h '' U ⊆ φ.source := by
    rintro _ ⟨_, ⟨x, ⟨hx, hx₀, -⟩, rfl⟩, rfl⟩
    exact (hmem x hx hx₀).1
  obtain ⟨ψ, hψs, hψ0, hψU, hψv, hψI⟩ := exists_bump_of_chart hφ hUo hUc hg
    (fun ζ => (hg01 ζ).1) hgc hsub
  refine ⟨ψ, hψs, hψ0, hψU, ?_, hψI.trans (hgI.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))⟩
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨hx, hx₀, hv⟩ := hband w (lt_of_lt_of_le (by rw [hls]; nlinarith) hw.1)
      (hw.2.trans_lt (by linarith))
    rw [hψv _ (hmem _ hx hx₀).1, (hmem _ hx hx₀).2, hv]
    exact (hg1 w (by simpa using hw.1) (by simpa using hw.2)).ge
  · have h1 : s / 4 / b = 1 / (4 * s) := by rw [hls]; field_simp
    rw [h1]
    ring

section Edge

variable {h : ModelSurface c ≃ₜ R} {d : ℕ} {y : SymmetricProductSpace R d}

/-- No point of a tuple on an edge is in the neck. -/
theorem IsNeckEdge.notMem_neckBand (hy : IsNeckEdge c₀ h y) (hc : IsShrunkCoordinate c c₀ l)
    {a b : ℝ} {p : R} (hp : p ∈ points y) : p ∉ h '' neckBand c c₀ a b := by
  obtain ⟨e, he, s, hs, hy⟩ := hy
  rintro ⟨_, ⟨x, ⟨hx, hx₀, -⟩, rfl⟩, rfl⟩
  rw [hy, Multiset.mem_cons, Multiset.mem_map] at hp
  rcases hp with hp | ⟨q, hq, hqx⟩
  · exact oldMap_notMem_newMap_image c hx (T := {e}) (disjoint_singleton_right.2 he) hc.target
      ⟨e, rfl, (h.injective hp).symm⟩
  · exact (hs q hq).2 ((oldMap c).injOn (hs q hq).1 hx (h.injective hqx) ▸ hx₀)

open Classical in
/-- One point of a tuple on an edge is inside every circle of the neck. -/
theorem IsNeckEdge.countP_neckInner (hy : IsNeckEdge c₀ h y) (hc : IsShrunkCoordinate c c₀ l)
    {ρ : ℝ} (hρ : 4 * l ≤ ρ) : (points y).countP (· ∈ neckInner c₀ h ρ) = 1 := by
  obtain ⟨e, he, s, hs, hy⟩ := hy
  have hes : e ∈ (newMap c).source := by
    rw [newMap_source c hc.target]
    exact notMem_small_disc torusCoordinates he
  have hin : h (newMap c e) ∈ neckInner c₀ h ρ := ⟨_, Or.inl ((newMap c).map_source hes), rfl⟩
  rw [hy, Multiset.countP_cons_of_pos _ hin, Nat.add_eq_right, Multiset.countP_eq_zero]
  intro p hp hpi
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨z, hz, hzx⟩ := hpi
  obtain rfl := h.injective hzx
  exact (hs x hx).2 ((hc.oldMap_mem_innerSide_iff hρ (hs x hx).1).1 hz).1

end Edge

/-- **The squares of a neck.** -/
theorem exists_neck_squares (m k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ b₀ : ℝ, 0 < b₀ ∧
    ∀ {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
      {c c₀ : BoundaryCoordinates X 1} {l b : ℝ}, IsShrunkCoordinate c c₀ l → l ≤ b → b < b₀ →
    ∀ {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] [Nonempty R]
      [CompactSpace R] (h : ModelSurface c ≃ₜ R),
      (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0 ∈
        IsManifold.maximalAtlas 𝓘(ℂ) ω R →
    ∀ {J : ℝ × ℝ → ∀ x : SymmetricProductSpace R (m + 1),
        TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
      {v : ℝ × ℝ → SymmetricProductSpace R (m + 1)}, ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ) →
      IsStripSolution univ univ J Pinch.openStrip v →
      {z ∈ Pinch.openStrip | ¬ (points (v z)).Nodup}.Countable →
      (∀ z ∈ Pinch.openStrip, ∀ x : SymmetricProductSpace R (m + 1),
        (∃ p ∈ points x, p ∈ h '' neckBand c c₀ b 1) →
          ∀ ξ : Fin (m + 1) → ℂ, J z x ξ = Complex.I • ξ) →
      (∀ t : ℝ, IsNeckEdge c₀ h (v (0, t)) ∧ IsNeckEdge c₀ h (v (1, t))) →
      (∀ p ∈ h '' neckBand c c₀ b 1, {z ∈ Pinch.openStrip | p ∈ points (v z)}.Finite ∧
        {z ∈ Pinch.openStrip | p ∈ points (v z)}.ncard ≤ k) →
      ∃ Z : Fin k → ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (Z i)) →
        ∀ ρ' ρ : ℝ, √b / 4 ≤ ρ' → ∀ hρ : ρ' ≤ ρ, ρ ≤ 4 * √b →
          v z ∈ (splitChart (d := m) (neckOuter c₀ h ρ) (isOpen_neckInner h ρ')
            (disjoint_neckOuter_neckInner h hρ)).target := by
  classical
  obtain ⟨C, hC, hbump⟩ := exists_neck_annulus_bump
  set δ₁ : ℝ := min δ 1 / (4 * k + 5) with hδ₁
  have hN : (0 : ℝ) < 4 * k + 5 := by positivity
  have hδ₁0 : 0 < δ₁ := div_pos (lt_min hδ one_pos) hN
  have hδ₁1 : δ₁ ≤ 1 := by
    rw [hδ₁, div_le_one hN]
    exact (min_le_right _ _).trans (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hδ₁δ : (4 * k + 5) * δ₁ ≤ δ := by
    rw [hδ₁, mul_div_cancel₀ _ hN.ne']
    exact min_le_left _ _
  set L : ℝ := 16 * ((m + 1 : ℕ) * k * (2 * C)) / δ₁ + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min (1 / 256) ((Real.exp (-L) / 4) ^ 2), lt_min (by norm_num) (by positivity),
    fun {X _ _ _ _ c c₀ l b} hc hlb hb {R _ _ _ _ _} h hφ {J v} hvc hv hdiag hJ hedge hcount => ?_⟩
  have hb1 : 256 * b < 1 := by linarith [hb.trans_le (min_le_left _ _)]
  have hb0 : 0 < b := hc.pos.trans_le hlb
  set s := √b with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hb0
  have hls : b = s ^ 2 := (Real.sq_sqrt hb0.le).symm
  have hs1 : 16 * s < 1 := by nlinarith
  have hsL : 4 * s < Real.exp (-L) := by
    have h1 := hb.trans_le (min_le_right _ _)
    rw [hls] at h1
    linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) h1]
  have hlog : L < Real.log (1 / (4 * s)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
    calc Real.exp L * (4 * s) < Real.exp L * Real.exp (-L) :=
          mul_lt_mul_of_pos_left hsL (Real.exp_pos L)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hIδ : 16 * ((m + 1 : ℕ) * k * (2 * C / Real.log (1 / (4 * s)))) < δ₁ := by
    rw [show 16 * ((m + 1 : ℕ) * k * (2 * C / Real.log (1 / (4 * s)))) =
      16 * ((m + 1 : ℕ) * k * (2 * C)) / Real.log (1 / (4 * s)) by ring,
      div_lt_iff₀ (hL0.trans hlog)]
    refine lt_trans ?_ (mul_lt_mul_of_pos_left hlog hδ₁0)
    rw [hL, mul_add, mul_div_cancel₀ _ hδ₁0.ne']
    exact lt_add_of_pos_right _ (mul_pos hδ₁0 zero_lt_one)
  obtain ⟨ψ, hψ, hψ0, hψU, hψ1, hψI⟩ := hbump hc hlb hb1 h hφ
  have hls4 : l < s / 4 := hlb.trans_lt (by rw [hls]; nlinarith)
  have hA := (isPreconnected_neckAnnulus hc hls4 (show 4 * s < 4 by linarith)).image h
    h.continuous.continuousOn
  set A := h '' neckAnnulus c c₀ (s / 4) (4 * s) with hAdef
  have hUc : h '' neckBand c c₀ b 1 ⊆
      ((oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm ≫ₕ c₀.coord 0).source := by
    rintro _ ⟨_, ⟨x, ⟨hx, hx₀, -⟩, rfl⟩, rfl⟩
    have hv : (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm (h (oldMap c x)) = x := by
      show (oldMap c).symm (h.symm (h (oldMap c x))) = x
      rw [h.symm_apply_apply, (oldMap c).left_inv hx]
    refine ⟨(oldMap c ≫ₕ h.toOpenPartialHomeomorph).map_source (x := x) ⟨hx, mem_univ _⟩, ?_⟩
    show (oldMap c ≫ₕ h.toOpenPartialHomeomorph).symm (h (oldMap c x)) ∈ (c₀.coord 0).source
    rwa [hv]
  -- the times of one divisor
  set q : R := h (oldMap c ((c₀.coord 0).symm s)) with hq
  have hqA : q ∈ A := ⟨_, ⟨s, by
    rw [mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    constructor <;> linarith, rfl⟩, rfl⟩
  have hqU : q ∈ h '' neckBand c c₀ b 1 :=
    hψU (subset_tsupport ψ fun h0 => (hψ1 q hqA).not_gt (h0.trans_lt zero_lt_one))
  obtain ⟨hqf, hqk⟩ := hcount q hqU
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin k → ℝ × ℝ, {z ∈ Pinch.openStrip | q ∈ points (v z)} ⊆ range Z := by
    have hcard : hqf.toFinset.card ≤ Fintype.card (Fin k) := by
      rwa [Fintype.card_fin, ← ncard_eq_toFinset_card _ hqf]
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (α := hqf.toFinset) (β := Fin k) (by simpa using hcard)
    refine ⟨Function.extend f (fun z => (z : ℝ × ℝ)) 0, fun z hz =>
      ⟨f ⟨z, hqf.mem_toFinset.2 hz⟩, f.injective.extend_apply _ _ _⟩⟩
  have hfree : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ₁ < dist z (Z i)) →
      ∀ p ∈ points (v z), p ∉ A := by
    intro z hz hfar p hp hpA
    obtain ⟨w, hw, hqw, hdw⟩ := NeckTriangles.exists_near_time hvc hv hdiag hφ
      (h.isOpenMap _ (isOpen_neckBand b 1)) hUc hJ
      (fun t => ⟨fun p hp => (hedge t).1.notMem_neckBand hc hp,
        fun p hp => (hedge t).2.notMem_neckBand hc hp⟩) hcount hψ hψ0 hψU
      (div_nonneg (mul_nonneg zero_le_two hC) (hL0.trans hlog).le) hψI hδ₁0 hδ₁1 hIδ hA hψ1 hqA hz
          ⟨p, hp, hpA⟩
    obtain ⟨i, hi⟩ := hZ ⟨hw, hqw⟩
    exact (hfar i).not_ge (hi ▸ hdw)
  refine ⟨Z, fun z hz hfar ρ' ρ hρ' hρρ hρ => ?_⟩
  have hfar₁ : ∀ i, (4 * k + 5) * δ₁ < dist z (Z i) := fun i => hδ₁δ.trans_lt (hfar i)
  have h4l : 4 * l ≤ s / 4 := (mul_le_mul_of_nonneg_left hlb (by norm_num)).trans
    (by rw [hls]; nlinarith)
  have hcirc : ∀ r : ℝ, s / 4 ≤ r → r ≤ 4 * s → neckCircle c c₀ r ⊆
      neckAnnulus c c₀ (s / 4) (4 * s) := by
    rintro r h1 h2 _ ⟨x, ⟨hx, hx₀, hxr⟩, rfl⟩
    rw [mem_preimage, mem_sphere_zero_iff_norm] at hxr
    exact (oldMap_mem_neckAnnulus hc hls4 (by linarith) hx).2 ⟨hx₀, by rw [hxr]; exact ⟨h1, h2⟩⟩
  have hcnt : (points (v z)).countP (· ∈ neckInner c₀ h ρ') = 1 :=
    countP_eq_of_far hvc (isOpen_neckInner h ρ')
      (fun t => (hedge t).1.countP_neckInner hc (h4l.trans hρ')) (N := k) (by simp)
      (fun w hw hwfar p hp hpf => by
        rw [neckInner, ← h.image_frontier] at hpf
        obtain ⟨y, hy, rfl⟩ := hpf
        exact hfree w hw hwfar _ hp ⟨y, hcirc ρ' hρ' (hρρ.trans hρ)
          (hc.frontier_innerSide (h4l.trans hρ') (by linarith) hy), rfl⟩) hz hfar₁
  refine (mem_splitChart_target_iff _ _ _).2 ⟨fun a ha => ?_, by convert hcnt⟩
  obtain ⟨y, rfl⟩ := h.surjective a
  rcases hc.cases_innerSide (h4l.trans hρ') y with hy | ⟨x, hx, rfl, hxn⟩
  · exact Or.inr ⟨y, hy, rfl⟩
  · refine Or.inl ((neckOuter c₀ h ρ).map_source (x := x) ⟨?_, mem_univ _⟩)
    refine (hc.mem_outerPiece_source ((h4l.trans hρ').trans hρρ) (by linarith)).2 fun hx' => ?_
    refine hfree z hz (fun i => lt_of_le_of_lt (le_mul_of_one_le_left hδ₁0.le ?_) (hfar₁ i)) _ ha
      ⟨_, (oldMap_mem_neckAnnulus hc hls4 (by linarith) hx).2 ⟨hx'.1, ?_, hx'.2.trans hρ⟩, rfl⟩
    · linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · exact hρ'.trans (not_lt.1 fun hlt => hxn ⟨hx'.1, hlt⟩)

end FurtherProofs.FloerNaturality
