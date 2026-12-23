/-
Every bifold has an atlas of convex charts.
-/
import Canon.Lemmas.WebFoams.Atlas.GermNhds
import Canon.Lemmas.WebFoams.Atlas.Stabilizer
import Canon.Lemmas.WebFoams.Iso

/-!
# Convex charts of a bifold

About each point of its domain a chart of a bifold may be restricted to a small ball on which the
local group is the stabiliser of the point.  These balls are charts of the same bifold, with convex
domains.

## Main result

* `InstantonWeb.BifoldAtlas.exists_convex_domain`: an atlas of convex charts.
-/

open scoped Manifold ContDiff Topology
open Set Metric WebFoams

noncomputable section

namespace InstantonWeb.BifoldAtlas

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} (A : BifoldAtlas n I M S)

/-- A ball in a chart on which the local group is the stabiliser of the centre. -/
structure SmallBall where
  /-- The chart. -/
  index : A.Index
  /-- The centre. -/
  centre : Coord n
  /-- The radius. -/
  radius : ℝ
  /-- The ball lies in the domain. -/
  subset_domain : ball centre radius ⊆ A.domain index
  /-- A coordinate that is not zero at the centre has no zero on the ball. -/
  apply_ne_zero : ∀ x ∈ ball centre radius, ∀ k, centre k ≠ 0 → x k ≠ 0
  /-- The fibres of the chart are orbits of the stabiliser. -/
  exists_signAct : ∀ x ∈ ball centre radius, ∀ y ∈ ball centre radius,
    A.chart index x = A.chart index y →
      ∃ s ∈ signGroup ({k ∈ A.axes index | centre k = 0} : Finset (Fin n)), y = signAct s x

variable {A}

/-- There is such a ball about each point of a chart. -/
theorem exists_smallBall {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ b : A.SmallBall, b.index = i ∧ x ∈ ball b.centre b.radius := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ k, x k ≠ 0 → y k ≠ 0 := Filter.eventually_all.2 fun k => by
    by_cases hk : x k = 0
    · exact .of_forall fun _ h => absurd hk h
    · exact ((show Continuous fun y : Coord n => y k by fun_prop).continuousAt.eventually_ne
        hk).mono fun _ h _ => h
  have h2 := eventually_exists_signAct hx
  rw [nhds_prod_eq] at h2
  obtain ⟨W, hW, h2⟩ := Filter.eventually_prod_self_iff'.1 h2
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem ((A.isOpen_domain i).mem_nhds hx) h1) hW)
  exact ⟨⟨i, x, r, fun y hy => (h hy).1.1, fun y hy => (h hy).1.2,
    fun y hy z hz => h2 y (h hy).2 z (h hz).2⟩, rfl, mem_ball_self hr⟩

/-- The free points of the ball are the same for both groups. -/
theorem SmallBall.isFree_iff (b : A.SmallBall) {x : Coord n} (hx : x ∈ ball b.centre b.radius) :
    IsFree (A.axes b.index) x ↔ IsFree {k ∈ A.axes b.index | b.centre k = 0} x := by
  refine ⟨fun h s hs => h s (mem_signGroup_of_filter hs).1, fun h s hs e =>
    h s (mem_signGroup_filter hs fun k hk => ?_) e⟩
  have h1 : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun y : Coord n => y k) e
  exact Units.ext (Int.cast_injective (α := ℝ) (by
    simpa using mul_right_cancel₀ (b.apply_ne_zero x hx k hk) (h1.trans (one_mul _).symm)))

/-- Changes of charts may be restricted to open sets. -/
theorem exists_lift_mapsTo {i j : A.Index} {x y : Coord n} {U V : Set (Coord n)} (hU : IsOpen U)
    (hV : IsOpen V) (hUi : U ⊆ A.domain i) (hVj : V ⊆ A.domain j) (hx : x ∈ U) (hy : y ∈ V)
    (h : A.chart i x = A.chart j y) : ∃ (W : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen W ∧
      x ∈ W ∧ W ⊆ U ∧ ψ x = y ∧ MapsTo ψ W V ∧ ContDiffOn ℝ ∞ ψ W ∧
        ∀ r ∈ W, A.chart j (ψ r) = A.chart i r := by
  obtain ⟨W, ψ, hW, hxW, -, rfl, -, hψ, hc⟩ := A.exists_lift i j x (hUi hx) y (hVj hy) h
  exact ⟨(W ∩ ψ ⁻¹' V) ∩ U, ψ, (hψ.continuousOn.isOpen_inter_preimage hW hV).inter hU,
    ⟨⟨hxW, hy⟩, hx⟩, inter_subset_right, rfl, fun r hr => hr.1.2, hψ.mono fun r hr => hr.1.1,
    fun r hr => hc r hr.1.1⟩

variable (A) in
/-- The atlas of these balls. -/
def ballAtlas : BifoldAtlas n I M S where
  Index := A.SmallBall
  axes b := {k ∈ A.axes b.index | b.centre k = 0}
  card_axes b := (Finset.card_filter_le _ _).trans (A.card_axes _)
  domain b := ball b.centre b.radius
  isOpen_domain _ := isOpen_ball
  stable_domain b s hs x hx := by
    obtain ⟨v, rfl⟩ : ∃ v, x = b.centre + v := ⟨x - b.centre, (add_sub_cancel _ _).symm⟩
    rw [signAct_add_of_fixes (mem_signGroup_of_filter hs).2, mem_ball, dist_self_add_left,
      norm_signAct]
    rwa [mem_ball, dist_self_add_left] at hx
  chart b := A.chart b.index
  continuousOn_chart b := (A.continuousOn_chart _).mono b.subset_domain
  isOpen_image b U hU hUb := A.isOpen_image _ U hU (hUb.trans b.subset_domain)
  chart_eq_iff b x hx y hy := ⟨b.exists_signAct x hx y hy, fun ⟨s, hs, e⟩ =>
    (A.chart_eq_iff _ x (b.subset_domain hx) y (b.subset_domain hy)).2
      ⟨s, (mem_signGroup_of_filter hs).1, e⟩⟩
  chart_mem_iff b x hx :=
    (A.chart_mem_iff _ x (b.subset_domain hx)).trans (not_congr (b.isFree_iff hx))
  exists_chart p := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
    obtain ⟨b, rfl, hb⟩ := exists_smallBall hx
    exact ⟨b, x, hb, rfl⟩
  contMDiffAt_chart b x hx hf :=
    A.contMDiffAt_chart _ x (b.subset_domain hx) ((b.isFree_iff hx).2 hf)
  bijective_mfderiv b x hx hf :=
    A.bijective_mfderiv _ x (b.subset_domain hx) ((b.isFree_iff hx).2 hf)
  exists_lift b c _ hx _ hy h :=
    exists_lift_mapsTo isOpen_ball isOpen_ball b.subset_domain c.subset_domain hx hy h

variable (A) in
/-- **Convex charts.**  Every bifold has an atlas of charts with convex domains: the identity is an
isomorphism from the bifold to the one with this atlas. -/
theorem exists_convex_domain : ∃ B : BifoldAtlas n I M S, (∀ i, Convex ℝ (B.domain i)) ∧
    IsBifoldIsoOn A B univ (Homeomorph.refl M) :=
  ⟨A.ballAtlas, fun _ => convex_ball _ _,
    fun i b _ hx _ hy _ h => exists_lift_mapsTo (A.isOpen_domain i) isOpen_ball subset_rfl
      b.subset_domain hx hy h,
    fun b j _ hx _ hy _ h => exists_lift_mapsTo isOpen_ball (A.isOpen_domain j) b.subset_domain
      subset_rfl hx hy h⟩

end InstantonWeb.BifoldAtlas

end
