/-
Bifold bundles and their lifts on a chart with a convex domain.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Charts with convex domains

The orbit space of a chart with a convex domain is contractible, so such a chart is no product
neighbourhood of a closed surface.  If the chart has no singular point, it is injective, and a
bundle has one lift to `SU(2)` over it up to isomorphism: the one trivial in the chart.

## Main results

* `GaugeAnalysis.ConvexCharts.contractibleSpace_image`: the image of the chart is contractible.
* `GaugeAnalysis.ConvexCharts.injOn_chart`: without singular points the chart is injective.
* `GaugeAnalysis.ConvexCharts.isCompatible_of_subset`: two lifts over the chart are isomorphic by an
  isomorphism over the identity of the bundle.
-/

noncomputable section

namespace GaugeAnalysis.ConvexCharts

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Metric Function
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame FarTopology.Excision.CircleModel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i : A.Index}

/-! ### The chart -/

/-- A sign change is linear. -/
theorem signAct_add_smul (s : Fin n → ℤˣ) (a b : ℝ) (x y : Coord n) :
    signAct s (a • x + b • y) = a • signAct s x + b • signAct s y :=
  coord_ext fun k => by simp; ring

/-- A sign change is an involution. -/
theorem signAct_signAct (s : Fin n → ℤˣ) (x : Coord n) : signAct s (signAct s x) = x :=
  coord_ext fun k => by rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

/-- In a convex domain without singular points only the identity changes signs. -/
theorem eq_one_of_mem_signGroup (hc : Convex ℝ (A.domain i))
    (hfree : ∀ x ∈ A.domain i, IsFree (A.axes i) x) {x : Coord n} (hx : x ∈ A.domain i)
    {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i)) : s = 1 := by
  have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • signAct s x ∈ A.domain i :=
    hc hx (A.stable_domain i s hs hx) (by norm_num) (by norm_num) (by norm_num)
  refine hfree _ hz s hs ?_
  rw [signAct_add_smul, signAct_signAct, add_comm]

/-- A chart with a convex domain without singular points is injective. -/
theorem injOn_chart (hc : Convex ℝ (A.domain i))
    (hfree : ∀ x ∈ A.domain i, IsFree (A.axes i) x) : InjOn (A.chart i) (A.domain i) := by
  intro x hx y hy e
  obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i x hx y hy).1 e
  rw [eq_one_of_mem_signGroup hc hfree hx hs, signAct_one]

/-- The image of a chart with a convex domain is contractible. -/
theorem contractibleSpace_image (hc : Convex ℝ (A.domain i)) (hne : (A.domain i).Nonempty) :
    ContractibleSpace (A.chart i '' A.domain i) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  set G : Finset (Fin n → ℤˣ) :=
    Finset.univ.filter fun s => s ∈ signGroup (A.axes i) with hG
  have hmul : ∀ {s t : Fin n → ℤˣ}, s ∈ signGroup (A.axes i) → t ∈ signGroup (A.axes i) →
      s * t ∈ signGroup (A.axes i) := fun {s t} hs ht =>
    ⟨fun k hk => by simp [hs.1 k hk, ht.1 k hk], by
      simp [Finset.prod_mul_distrib, hs.2, ht.2]⟩
  have hG0 : (0 : ℝ) < G.card := by
    exact_mod_cast Finset.card_pos.2 ⟨1, by simp [hG, one_mem_signGroup]⟩
  set c : Coord n := ∑ s ∈ G, (1 / (G.card : ℝ)) • signAct s x₀ with hc₀
  have hcd : c ∈ A.domain i := by
    refine hc.sum_mem (fun s _ => by positivity) ?_ fun s hs => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    · exact A.stable_domain i s (by simpa [hG] using hs) hx₀
  have hfix : ∀ s ∈ signGroup (A.axes i), signAct s c = c := by
    intro s hs
    refine coord_ext fun k => ?_
    simp only [hc₀, signAct_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_bij' (fun t _ => s * t) (fun t _ => s * t) (fun t ht => ?_) (fun t ht => ?_)
      (fun t _ => ?_) (fun t _ => ?_) fun t _ => ?_
    · simpa [hG] using hmul hs (by simpa [hG] using ht)
    · simpa [hG] using hmul hs (by simpa [hG] using ht)
    · funext l; simp [← mul_assoc, Int.units_mul_self]
    · funext l; simp [← mul_assoc, Int.units_mul_self]
    · simp; ring
  let π : A.domain i → A.chart i '' A.domain i :=
    fun x => ⟨A.chart i x, x, x.2, rfl⟩
  have hπ : IsOpenQuotientMap π := by
    refine ⟨?_, (A.continuousOn_chart i).domRestrict.subtype_mk _, fun U hU => ?_⟩
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · refine ⟨A.chart i '' (Subtype.val '' U),
        A.isOpen_image i _ ((A.isOpen_domain i).isOpenMap_subtype_val U hU) (by simp), ?_⟩
      ext ⟨m, hm⟩
      simp [π, Subtype.ext_iff]
  have hP : IsOpenQuotientMap
      (Prod.map id π : unitInterval × A.domain i → unitInterval × A.chart i '' A.domain i) :=
    ⟨Surjective.prodMap surjective_id hπ.surjective, continuous_id.prodMap hπ.continuous,
      IsOpenMap.id.prodMap hπ.isOpenMap⟩
  have hmem : ∀ (t : unitInterval), ∀ x ∈ A.domain i,
      (1 - (t : ℝ)) • x + (t : ℝ) • c ∈ A.domain i :=
    fun t x hx => hc hx hcd (by linarith [t.2.2]) t.2.1 (by ring)
  let K : unitInterval × A.chart i '' A.domain i → A.chart i '' A.domain i := fun q =>
    π ⟨_, hmem q.1 q.2.2.choose q.2.2.choose_spec.1⟩
  have hK : ∀ (t : unitInterval) (x : A.domain i),
      K (t, π x) = π ⟨_, hmem t x x.2⟩ := by
    intro t x
    obtain ⟨hy, he⟩ := (π x).2.choose_spec
    obtain ⟨s, hs, hxy⟩ := (A.chart_eq_iff i _ hy x.1 x.2).1 he
    refine Subtype.ext ((A.chart_eq_iff i _ (hmem t _ hy) _ (hmem t x x.2)).2 ⟨s, hs, ?_⟩)
    rw [signAct_add_smul, hfix s hs, hxy]
  refine (contractible_iff_id_nullhomotopic _).2 ⟨π ⟨c, hcd⟩, ⟨{
    toFun := K
    continuous_toFun := ?_
    map_zero_left := fun m => ?_
    map_one_left := fun m => ?_ }⟩⟩
  · refine hP.continuous_comp_iff.1 ?_
    have e : K ∘ Prod.map id π = fun q => π ⟨_, hmem q.1 q.2 q.2.2⟩ :=
      funext fun q => hK q.1 q.2
    rw [e]
    refine hπ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  · obtain ⟨x, rfl⟩ := hπ.surjective m
    rw [hK]
    simp
  · obtain ⟨x, rfl⟩ := hπ.surjective m
    rw [hK]
    simp

/-- The inverse of the chart on its image. -/
def inv (A : BifoldAtlas n I M S) (i : A.Index) : M → Coord n :=
  Function.invFunOn (A.chart i) (A.domain i)

/-- The inverse lands in the domain, over the point. -/
theorem inv_spec {m : M} (hm : m ∈ A.chart i '' A.domain i) :
    inv A i m ∈ A.domain i ∧ A.chart i (inv A i m) = m :=
  ⟨Function.invFunOn_mem hm, Function.invFunOn_eq hm⟩

/-- On an injective chart the inverse gives back the point. -/
theorem inv_chart (hinj : InjOn (A.chart i) (A.domain i)) {y : Coord n} (hy : y ∈ A.domain i) :
    inv A i (A.chart i y) = y :=
  hinj.leftInvOn_invFunOn hy

/-- On an injective chart the inverse is continuous. -/
theorem continuousAt_inv (hinj : InjOn (A.chart i) (A.domain i)) {m : M}
    (hm : m ∈ A.chart i '' A.domain i) : ContinuousAt (inv A i) m := by
  have ho := A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl
  refine ((continuousOn_open_iff ho).2 fun U hU => ?_).continuousAt (ho.mem_nhds hm)
  have e : A.chart i '' A.domain i ∩ inv A i ⁻¹' U = A.chart i '' (A.domain i ∩ U) := by
    refine Subset.antisymm (fun m hm => ⟨inv A i m, ⟨(inv_spec hm.1).1, hm.2⟩, (inv_spec hm.1).2⟩)
      ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ hx.1, by rw [mem_preimage, inv_chart hinj hx.1]; exact hx.2⟩
  rw [e]
  exact A.isOpen_image i _ ((A.isOpen_domain i).inter hU) inter_subset_left

/-- Two continuous maps into a chart over the same points of `M` agree near a point where they
agree and are free. -/
theorem eventuallyEq_of_chart_eq {X : Type*} [TopologicalSpace X] {j : A.Index}
    {f g : X → Coord n} {a : X} (hf : ContinuousAt f a) (hg : ContinuousAt g a) (ha : f a = g a)
    (hfree : IsFree (A.axes j) (f a))
    (h : ∀ᶠ t in 𝓝 a, f t ∈ A.domain j ∧ g t ∈ A.domain j ∧
      A.chart j (f t) = A.chart j (g t)) :
    ∀ᶠ t in 𝓝 a, f t = g t := by
  have hs : ∀ᶠ t in 𝓝 a, ∀ s : Fin n → ℤˣ, s ∈ signGroup (A.axes j) → s ≠ 1 →
      g t ≠ signAct s (f t) := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ signGroup (A.axes j) ∧ s ≠ 1
    · have hne : g a ≠ signAct s (f a) := fun e => hs.2 (hfree s hs.1 (by rw [← e, ha]))
      filter_upwards [hg.ne_iff_eventually_ne ((continuous_signAct s).continuousAt.comp hf)
        |>.1 hne] with t ht _ _ using ht
    · exact Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hs
  filter_upwards [h, hs] with t ht hst
  obtain ⟨s, hs', hgs⟩ := (A.chart_eq_iff j _ ht.1 _ ht.2.1).1 ht.2.2
  have hs1 : s = 1 := by_contra fun hne => hst s hs' hne hgs
  rw [hgs, hs1, signAct_one]

/-! ### Quaternions over a moving rotation -/

/-- Conjugation depends continuously on the quaternion. -/
theorem continuous_conjTurn : Continuous conjTurn := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [conjTurn_apply]
  have hv : Continuous vecPart := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k
    · exact Quaternion.continuous_imI
    · exact Quaternion.continuous_imJ
    · exact Quaternion.continuous_imK)
  exact hv.comp ((continuous_id.mul continuous_const).mul continuous_star)

/-- Quaternions over rotations near `T` are near one of the two over `T`. -/
theorem eventually_near_of_lifts {g : ℍ[ℝ]} {T : End3} (hg : LiftsRotation g T) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T' in 𝓝 T, ∀ q, LiftsRotation q T' → q ∈ ball g ε ∨ q ∈ ball (-g) ε := by
  set C : Set ℍ[ℝ] := sphere 0 1 \ (ball g ε ∪ ball (-g) ε) with hC
  have hCc : IsCompact C := (isCompact_sphere 0 1).diff (isOpen_ball.union isOpen_ball)
  have hT : T ∉ conjTurn '' C := by
    rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
    rcases eq_or_neg_of_lifts (liftsRotation_conjTurn (mem_sphere_zero_iff_norm.1 hq)) hg
      with rfl | rfl
    · exact hq' (Or.inl (mem_ball_self hε))
    · exact hq' (Or.inr (mem_ball_self hε))
  filter_upwards [(hCc.image continuous_conjTurn).isClosed.isOpen_compl.mem_nhds hT]
    with T' hT' q hq
  by_contra h
  exact hT' ⟨q, ⟨mem_sphere_zero_iff_norm.2 hq.1, h⟩,
    eq_of_lifts (liftsRotation_conjTurn hq.1) hq⟩

/-- A quaternion over a continuous rotation that stays on one side is continuous. -/
theorem continuousAt_of_lifts {X : Type*} [TopologicalSpace X] {q : X → ℍ[ℝ]} {T : X → End3}
    {a : X} {g : ℍ[ℝ]} (hT : ContinuousAt T a)
    (hq : ∀ᶠ t in 𝓝 a, LiftsRotation (q t) (T t) ∧ 0 ≤ ⟪q t, g⟫) (ha : 0 < ⟪q a, g⟫) :
    ContinuousAt q a := by
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  set δ : ℝ := min ε (⟪q a, g⟫ / (‖g‖ + 1)) with hδ
  have hδ0 : 0 < δ := lt_min hε (by positivity)
  filter_upwards [hq, hT.eventually (eventually_near_of_lifts hq.self_of_nhds.1 hδ0)]
    with t ht hnear
  rcases hnear _ ht.1 with h | h
  · exact lt_of_lt_of_le (mem_ball.1 h) (min_le_left _ _)
  · rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
    have h1 : ⟪q t + q a, g⟫ ≤ ‖q t + q a‖ * ‖g‖ := real_inner_le_norm _ _
    have h2 : δ * (‖g‖ + 1) ≤ ⟪q a, g⟫ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [inner_add_left] at h1
    nlinarith [norm_nonneg g, ht.2]

/-- A sign times a quaternion. -/
def signed (e : ℤˣ) (q : ℍ[ℝ]) : ℍ[ℝ] := ((e : ℤ) : ℝ) • q

/-- A signed quaternion lies over the same rotation. -/
theorem lifts_signed {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) (e : ℤˣ) :
    LiftsRotation (signed e q) T := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa [signed] using h
  · simpa [signed] using lifts_mul liftsRotation_neg_one h

/-- The sign of a product. -/
theorem signed_mul (e e' : ℤˣ) (q : ℍ[ℝ]) : signed (e * e') q = signed e (signed e' q) := by
  simp [signed, smul_smul]

/-! ### A potential of a cocycle -/

/-- On a convex open set a cocycle of signs given near each point is a coboundary. -/
theorem exists_potential {D : Set (Coord n)} (ho : IsOpen D) (hc : Convex ℝ D)
    {φ : Coord n → Coord n → ℤˣ} (h1 : ∀ y ∈ D, φ y y = 1)
    (h2 : ∀ y ∈ D, ∀ᶠ z in 𝓝 y, ∀ᶠ t in 𝓝 z, φ y t = φ y z * φ z t) :
    ∃ s : Coord n → ℤˣ, ∀ y ∈ D, ∀ᶠ z in 𝓝 y, s z = s y * φ y z := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, fun y hy => absurd hy (notMem_empty y)⟩
  have : ContractibleSpace D := hc.contractibleSpace ⟨y₀, hy₀⟩
  have : LocallyPathConnectedSpace D := ho.locallyPathConnectedSpace
  let ψ : D → D → ℤˣ := fun y z => φ y z
  have hψ : IsLocalCocycle ψ := by
    refine ⟨fun y => h1 y y.2, fun y => ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h2 y y.2)] with z hz
    exact continuous_subtype_val.continuousAt.eventually hz
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := hψ.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id D) ⟨y₀, hy₀⟩ ⟨⟨y₀, hy₀⟩, 1⟩ rfl
  have hpt : ∀ y, (σ y).point = y := fun y => congrFun hσ y
  refine ⟨fun y => if h : y ∈ D then (σ ⟨y, h⟩).value else 1, fun y hy => ?_⟩
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1 (hψ.trans ⟨y, hy⟩)
  have hO : IsOpen {e : IsLocalCocycle.Total ψ |
      e.point ∈ U ∧ e.value = (σ ⟨y, hy⟩).value * ψ ⟨y, hy⟩ e.point} := fun e he => by
    filter_upwards [hUo.mem_nhds he.1, hU e.point he.1] with z hz hz'
    exact ⟨hz, by rw [he.2, hz', mul_assoc]⟩
  have hm : (σ ⟨y, hy⟩).point ∈ U ∧
      (σ ⟨y, hy⟩).value = (σ ⟨y, hy⟩).value * ψ ⟨y, hy⟩ (σ ⟨y, hy⟩).point := by
    rw [hpt, hψ.self, mul_one]
    exact ⟨hyU, rfl⟩
  rw [← map_nhds_subtype_coe_eq_nhds hy (ho.mem_nhds hy), eventually_map]
  filter_upwards [σ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hm)] with z hz
  have e := hz.2
  rw [hpt] at e
  simpa [hy, z.2] using e

/-! ### The lifts over the chart -/

variable {P : BifoldBundle A} {R R' : Set M}

/-- A chart inside the set of a lift has no singular point. -/
theorem isFree_of_subset (L : SpinLift P R) (hR : A.chart i '' A.domain i ⊆ R) :
    ∀ x ∈ A.domain i, IsFree (A.axes i) x := by
  intro x hx
  obtain ⟨p, hp, z, hz, e⟩ := L.exists_piece _ (hR ⟨x, hx, rfl⟩)
  by_contra h
  have hS := (A.chart_mem_iff i x hx).2 h
  rw [← e] at hS
  obtain ⟨⟨hzd, hzf⟩, -⟩ := (L.isOpen_piece p hp).2 z hz
  exact (A.chart_mem_iff _ z hzd).1 hS hzf

/-- A lift over a chart with a convex domain has a trivialisation: for each piece quaternions
over the changes of frames to the chart, continuous and compatible with the lift. -/
theorem exists_frames (hc : Convex ℝ (A.domain i)) (L : SpinLift P R)
    (hR : A.chart i '' A.domain i ⊆ R) :
    ∃ Z : A.Index × Set (Coord n) → Coord n → ℍ[ℝ], ∀ p ∈ L.pieces,
      (∀ x ∈ p.2, ∀ y ∈ A.domain i, A.chart p.1 x = A.chart i y →
        LiftsRotation (Z p x) (P.transition p.1 i x y) ∧
          ∀ p' ∈ L.pieces, ∀ x' ∈ p'.2, A.chart p.1 x = A.chart p'.1 x' →
            Z p' x' * L.lift p p' x x' = Z p x) ∧
        ContinuousOn (Z p) {x ∈ p.2 | A.chart p.1 x ∈ A.chart i '' A.domain i} := by
  classical
  have hfree := isFree_of_subset L hR
  have hinj := injOn_chart hc hfree
  have hreg : ∀ y ∈ A.domain i, A.IsRegularPoint i y := fun y hy => ⟨hy, hfree y hy⟩
  have hregp : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x :=
    fun p hp x hx => ((L.isOpen_piece p hp).2 x hx).1
  have : Nonempty (A.Index × Set (Coord n)) := ⟨(i, ∅)⟩
  -- for each point of the chart a piece, a point of it, a map to it and a quaternion
  choose! Q hQ ξ hξ hQξ using fun y (hy : y ∈ A.domain i) =>
    L.exists_piece (A.chart i y) (hR ⟨y, hy, rfl⟩)
  choose! U ψ hUo hyU hUd hψy hψd hψs hψc using fun y (hy : y ∈ A.domain i) =>
    A.exists_lift i (Q y).1 y hy (ξ y) (hregp _ (hQ y hy) _ (hξ y hy)).1 (hQξ y hy).symm
  choose! g hg using fun y (hy : y ∈ A.domain i) => exists_lifts
    (P.isRotation (Q y).1 i (ξ y) y (hregp _ (hQ y hy) _ (hξ y hy)) (hreg y hy) (hQξ y hy))
  -- sections of pieces over the chart near a point
  let IsSec : A.Index × Set (Coord n) → (Coord n → Coord n) → Coord n → Prop := fun p f y =>
    ContinuousAt f y ∧
      ∀ᶠ z in 𝓝 y, z ∈ A.domain i ∧ f z ∈ p.2 ∧ A.chart p.1 (f z) = A.chart i z
  have hW : ∀ y ∈ A.domain i, ∀ᶠ z in 𝓝 y, IsSec (Q y) (ψ y) z := by
    intro y hy
    have hWo : IsOpen (U y ∩ ψ y ⁻¹' (Q y).2) :=
      (hψs y hy).continuousOn.isOpen_inter_preimage (hUo y hy) (L.isOpen_piece _ (hQ y hy)).1
    filter_upwards [hWo.mem_nhds ⟨hyU y hy, by rw [mem_preimage, hψy y hy]; exact hξ y hy⟩]
      with z hz
    refine ⟨(hψs y hy).continuousOn.continuousAt ((hUo y hy).mem_nhds hz.1), ?_⟩
    filter_upwards [hWo.mem_nhds hz] with t ht
    exact ⟨hUd y hy ht.1, ht.2, hψc y hy t ht.1⟩
  have hψfun : ∀ y ∈ A.domain i, IsSec (Q y) (ψ y) y := fun y hy => (hW y hy).self_of_nhds
  -- the rotation and the lift along sections are continuous
  have hT : ∀ p ∈ L.pieces, ∀ f y, IsSec p f y →
      ContinuousAt (fun z => P.transition p.1 i (f z) z) y := by
    intro p hp f y hf
    obtain ⟨hy, hfy, hye⟩ := hf.2.self_of_nhds
    obtain ⟨V, χ, hVo, hyV, hVd, -, hχd, hχs, hχc⟩ :=
      A.exists_lift p.1 i (f y) (hregp p hp _ hfy).1 y hy hye
    obtain ⟨h, hh, hhT⟩ := P.exists_extension p.1 i V χ ⟨hVo, hVd, hχd, hχs, hχc⟩
    refine ((hh.continuousOn.continuousAt (hVo.mem_nhds hyV)).comp hf.1).congr ?_
    filter_upwards [hf.1.eventually (hVo.mem_nhds hyV), hf.2] with z hzV hz
    have e : χ (f z) = z := hinj (hχd hzV) hz.1 (by rw [hχc _ hzV, hz.2.2])
    rw [Function.comp_apply, hhT _ hzV (hregp p hp _ hz.2.1).2, e]
  have hM : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ f f' y, IsSec p f y → IsSec q f' y →
      ContinuousAt (fun z => L.lift p q (f z) (f' z)) y := by
    intro p hp q hq f f' y hf hf'
    obtain ⟨-, hfy, hye⟩ := hf.2.self_of_nhds
    obtain ⟨-, hfy', hye'⟩ := hf'.2.self_of_nhds
    obtain ⟨V, χ, hVo, hyV, hVd, hχy, hχd, hχs, hχc⟩ := A.exists_lift p.1 q.1 (f y)
      (hregp p hp _ hfy).1 (f' y) (hregp q hq _ hfy').1 (hye.trans hye'.symm)
    have hcont : ContinuousAt (fun r => L.lift p q r (χ r)) (f y) := by
      have ho : IsOpen ((V ∩ p.2) ∩ χ ⁻¹' q.2) :=
        (hχs.continuousOn.mono inter_subset_left).isOpen_inter_preimage
          (hVo.inter (L.isOpen_piece p hp).1) (L.isOpen_piece q hq).1
      exact ((L.continuousOn_lift p hp q hq V χ ⟨hVo, hVd, hχd, hχs, hχc⟩).mono
        fun r hr => ⟨hr.1, hr.2⟩).continuousAt
          (ho.mem_nhds ⟨⟨hyV, hfy⟩, by rw [mem_preimage, hχy]; exact hfy'⟩)
    have hχf : ContinuousAt (χ ∘ f) y :=
      (hχs.continuousOn.continuousAt (hVo.mem_nhds hyV)).comp hf.1
    refine (hcont.comp hf.1).congr ?_
    filter_upwards [eventuallyEq_of_chart_eq (A := A) (j := q.1) hχf hf'.1 hχy
      (by rw [Function.comp_apply, hχy]; exact (hregp q hq _ hfy').2) (by
        filter_upwards [hf.1.eventually (hVo.mem_nhds hyV), hf.2, hf'.2] with z hzV hz hz'
        exact ⟨hχd hzV, (hregp q hq _ hz'.2.1).1, by
          rw [Function.comp_apply, hχc _ hzV, hz.2.2, hz'.2.2]⟩)] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  let K : A.Index × Set (Coord n) → (Coord n → Coord n) → Coord n → ℍ[ℝ] := fun p f z =>
    g z * L.lift p (Q z) (f z) (ξ z)
  have hK : ∀ p ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ A.domain i, A.chart p.1 x = A.chart i y →
      LiftsRotation (g y * L.lift p (Q y) x (ξ y)) (P.transition p.1 i x y) := by
    intro p hp x hx y hy e
    have h := lifts_mul (hg y hy) (L.liftsRotation p hp (Q y) (hQ y hy) x hx (ξ y) (hξ y hy)
      (e.trans (hQξ y hy).symm))
    rwa [P.transition_comp p.1 (Q y).1 i x (ξ y) y (hregp p hp x hx)
      (hregp _ (hQ y hy) _ (hξ y hy)) (hreg y hy) (e.trans (hQξ y hy).symm) (hQξ y hy)] at h
  -- the signs between nearby choices
  let φ : Coord n → Coord n → ℤˣ := fun y z =>
    if 0 ≤ ⟪K (Q y) (ψ y) z, g y⟫ then 1 else -1
  let F : Coord n → Coord n → ℍ[ℝ] := fun y z => signed (φ y z) (K (Q y) (ψ y) z)
  have hF : ∀ y z, 0 ≤ ⟪F y z, g y⟫ := fun y z => by
    simp only [F, φ, signed]
    split_ifs with h
    · simpa using h
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
        inner_neg_left]
      linarith [not_le.1 h]
  have hKy : ∀ y ∈ A.domain i, K (Q y) (ψ y) y = g y := fun y hy => by
    simp only [K, hψy y hy, lift_self L (hQ y hy) (hξ y hy), mul_one]
  have hφy : ∀ y ∈ A.domain i, φ y y = 1 := fun y hy => by
    simp only [φ, hKy y hy]
    rw [if_pos real_inner_self_nonneg]
  have hFc : ∀ y ∈ A.domain i, ∀ z, IsSec (Q y) (ψ y) z → 0 < ⟪F y z, g y⟫ →
      ContinuousAt (F y) z := by
    intro y hy z hz hpos
    refine continuousAt_of_lifts (hT _ (hQ y hy) _ z hz) ?_ hpos
    filter_upwards [hz.2] with t ht
    exact ⟨lifts_signed (hK _ (hQ y hy) _ ht.2.1 t ht.1 ht.2.2) _, hF y t⟩
  have hpos : ∀ y ∈ A.domain i, 0 < ⟪F y y, g y⟫ := fun y hy => by
    simp only [F, signed, hφy y hy, hKy y hy, Units.val_one, Int.cast_one, one_smul,
      real_inner_self_eq_norm_sq, (hg y hy).1]
    norm_num
  have hkey : ∀ y ∈ A.domain i, ∀ p ∈ L.pieces, ∀ f, IsSec p f y →
      ContinuousAt (fun z => signed (φ y z) (K p f z)) y := by
    intro y hy p hp f hf
    refine ((hFc y hy y (hψfun y hy) (hpos y hy)).mul
      (hM p hp _ (hQ y hy) f (ψ y) y hf (hψfun y hy))).congr ?_
    filter_upwards [hf.2, (hψfun y hy).2] with z hz hz'
    simp only [Pi.mul_apply, F, K, signed, smul_mul_assoc, mul_assoc,
      L.lift_comp p hp (Q y) (hQ y hy) (Q z) (hQ z hz.1) _ hz.2.1 _ hz'.2.1 _ (hξ z hz.1)
        (hz.2.2.trans hz'.2.2.symm) (hz'.2.2.trans (hQξ z hz.1).symm)]
  have hco : ∀ y ∈ A.domain i, ∀ᶠ z in 𝓝 y, ∀ᶠ t in 𝓝 z, φ y t = φ y z * φ z t := by
    intro y hy
    filter_upwards [hW y hy,
      ((hFc y hy y (hψfun y hy) (hpos y hy)).inner continuousAt_const).eventually
        (lt_mem_nhds (hpos y hy))] with z hz hzpos
    have hzd := hz.2.self_of_nhds.1
    have hB : ContinuousAt (fun t => signed (φ y z) (signed (φ z t) (K (Q y) (ψ y) t))) z :=
      (hkey z hzd _ (hQ y hy) _ hz).const_smul ((φ y z : ℤ) : ℝ)
    have hd := ((hFc y hy z hz hzpos).sub hB).norm
    have h0 : ‖F y z - signed (φ y z) (signed (φ z z) (K (Q y) (ψ y) z))‖ < 1 := by
      simp [F, hφy z hzd, signed]
    filter_upwards [hz.2, hd.eventually (gt_mem_nhds h0)] with t ht hlt
    have hl := hK _ (hQ y hy) _ ht.2.1 t ht.1 ht.2.2
    simp only [Pi.sub_apply] at hlt
    rw [show signed (φ y z) (signed (φ z t) (K (Q y) (ψ y) t)) =
      signed (φ y z * φ z t) (K (Q y) (ψ y) t) from (signed_mul _ _ _).symm] at hlt
    rcases Int.units_eq_one_or (φ y t) with h | h <;>
      rcases Int.units_eq_one_or (φ y z * φ z t) with h' | h' <;>
      simp only [F, h, h'] at hlt ⊢
    all_goals
      norm_num [signed, sub_eq_add_neg, ← two_smul ℝ, norm_smul, norm_neg, hl.1, K] at hlt
  obtain ⟨s, hs⟩ := exists_potential (A.isOpen_domain i) hc hφy hco
  let Z : A.Index × Set (Coord n) → Coord n → ℍ[ℝ] := fun p x =>
    signed (s (inv A i (A.chart p.1 x)))
      (g (inv A i (A.chart p.1 x)) * L.lift p (Q (inv A i (A.chart p.1 x))) x
        (ξ (inv A i (A.chart p.1 x))))
  refine ⟨Z, fun p hp => ⟨fun x hx y hy e => ?_, ?_⟩⟩
  · simp only [Z, e, inv_chart hinj hy]
    refine ⟨lifts_signed (hK p hp x hx y hy e) _, fun p' hp' x' hx' e' => ?_⟩
    rw [← e', inv_chart hinj hy]
    simp only [signed, smul_mul_assoc, mul_assoc, L.lift_comp p hp p' hp' (Q y) (hQ y hy) x hx
      x' hx' (ξ y) (hξ y hy) (e.trans e') (e'.symm.trans (hQξ y hy).symm)]
  · rintro r ⟨hr, y, hy, e⟩
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨V, f, hVo, hyV, hVd, hfy, hfd, hfs, hfc⟩ :=
      A.exists_lift i p.1 y hy r (hregp p hp r hr).1 e
    have hVp : IsOpen (V ∩ f ⁻¹' p.2) :=
      hfs.continuousOn.isOpen_inter_preimage hVo (L.isOpen_piece p hp).1
    have hsec : IsSec p f y := by
      refine ⟨hfs.continuousOn.continuousAt (hVo.mem_nhds hyV), ?_⟩
      filter_upwards [hVp.mem_nhds ⟨hyV, by rw [mem_preimage, hfy]; exact hr⟩] with z hz
      exact ⟨hVd hz.1, hz.2, hfc z hz.1⟩
    let yr : Coord n → Coord n := fun x => inv A i (A.chart p.1 x)
    have hyr : yr r = y := by simp only [yr, ← e, inv_chart hinj hy]
    have hyrc : ContinuousAt yr r :=
      (continuousAt_inv hinj ⟨y, hy, e⟩).comp ((A.continuousOn_chart p.1).continuousAt
        ((A.isOpen_domain p.1).mem_nhds (hregp p hp r hr).1))
    have hback : ∀ᶠ x in 𝓝 r, f (yr x) = x := by
      refine eventuallyEq_of_chart_eq (A := A) (j := p.1) (g := id)
        (ContinuousAt.comp_of_eq hsec.1 hyrc hyr) continuousAt_id
        (by simp only [hyr, hfy, id])
        (by simp only [hyr, hfy]; exact (hregp p hp r hr).2) ?_
      filter_upwards [hyrc.eventually (hyr.symm ▸ hsec.2),
        (L.isOpen_piece p hp).1.mem_nhds hr,
        ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
          (hregp p hp r hr).1)).eventually
            ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds ⟨y, hy, e⟩)]
        with x hx hxp hxi
      exact ⟨(hregp p hp _ hx.2.1).1, (hregp p hp x hxp).1, by
        rw [hx.2.2, (inv_spec hxi).2]; rfl⟩
    refine (ContinuousAt.comp_of_eq ((hkey y hy p hp f hsec).const_smul ((s y : ℤ) : ℝ))
      hyrc hyr).congr ?_
    have hev : ∀ᶠ z in 𝓝 (yr r), s z = s y * φ y z := by rw [hyr]; exact hs y hy
    filter_upwards [hback, hyrc.eventually hev] with x hx hsx
    simp only [Z, K, Function.comp_apply, Pi.smul_apply, yr] at hx hsx ⊢
    rw [hx, hsx]
    simp [signed, smul_smul]

/-- The lift that is trivial in a chart without singular points. -/
def trivialLift (P : BifoldBundle A) (i : A.Index) (hc : Convex ℝ (A.domain i))
    (hfree : ∀ x ∈ A.domain i, IsFree (A.axes i) x) :
    SpinLift P (A.chart i '' A.domain i) where
  pieces := {(i, A.domain i)}
  isOpen_piece p hp := by
    rw [mem_singleton_iff.1 hp]
    exact ⟨A.isOpen_domain i, fun x hx => ⟨⟨hx, hfree x hx⟩, x, hx, rfl⟩⟩
  exists_piece m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨_, rfl, x, hx, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation p hp q hq x hx y hy e := by
    rw [mem_singleton_iff] at hp hq
    subst hp hq
    obtain rfl : x = y := injOn_chart hc hfree hx hy e
    rw [P.transition_self _ _ ⟨hx, hfree x hx⟩]
    exact liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- **A lift over a chart with a convex domain is trivial.**  Any two lifts of a bundle that are
defined over the chart differ there by the identity of the bundle. -/
theorem isCompatible_of_subset (hc : Convex ℝ (A.domain i)) (L : SpinLift P R)
    (L' : SpinLift P R') (hR : A.chart i '' A.domain i ⊆ R)
    (hR' : A.chart i '' A.domain i ⊆ R') :
    L.IsCompatible L' (A.chart i '' A.domain i) fun _ _ => 1 := by
  obtain ⟨Z, hZ⟩ := exists_frames hc L hR
  obtain ⟨Z', hZ'⟩ := exists_frames hc L' hR'
  refine ⟨fun p q x y => star (Z' q y) * Z p x, ?_, ?_, ?_⟩
  · rintro p hp q hq x hx y hy e ⟨z, hz, ez⟩
    have hreg : A.IsRegularPoint i z := ⟨hz, isFree_of_subset L hR z hz⟩
    have hrx := ((L.isOpen_piece p hp).2 x hx).1
    have hry := ((L'.isOpen_piece q hq).2 y hy).1
    have h1 := ((hZ p hp).1 x hx z hz ez.symm).1
    have h2 := lifts_star ((hZ' q hq).1 y hy z hz (e.symm.trans ez.symm)).1
    have h := lifts_mul h2.1 h1
    have e3 : star (P.transition q.1 i y z) * P.transition p.1 i x z =
        P.transition p.1 q.1 x y := by
      rw [← P.transition_comp p.1 q.1 i x y z hrx hry hreg e (e.symm.trans ez.symm), ← mul_assoc,
        star_mul_self_of_lifts ((hZ' q hq).1 y hy z hz (e.symm.trans ez.symm)).1, one_mul]
    rw [e3] at h
    simpa using h
  · rintro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e eq eq' ⟨z, hz, ez⟩
    have h1 := ((hZ p hp).1 x hx z hz ez.symm).2 p' hp' x' hx' e
    have hzy := eq.symm.trans ez.symm
    have h2 := ((hZ' q hq).1 y hy z hz hzy).2 q' hq' y' hy' (eq.symm.trans eq')
    have hl := (L'.liftsRotation q hq q' hq' y hy y' hy' (eq.symm.trans eq')).1
    simp only
    rw [mul_assoc, h1, ← h2, star_mul, ← mul_assoc, ← mul_assoc, (unit_mul_star hl).1, one_mul]
  · intro p hp q hq U ψ hψ
    refine ((hZ' q hq).2.comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1)
      fun r hr => ?_).star.mul ((hZ p hp).2.mono fun r hr => ⟨hr.1.2, hr.2.2⟩)
    exact ⟨hr.2.1, by rw [hψ.2.2.2.2 r hr.1.1]; exact hr.2.2⟩

/-- In particular a lift over the chart differs from the trivial one by the identity. -/
theorem isCompatible_trivialLift (hc : Convex ℝ (A.domain i)) (L : SpinLift P R)
    (hR : A.chart i '' A.domain i ⊆ R) :
    L.IsCompatible (trivialLift P i hc (isFree_of_subset L hR)) (A.chart i '' A.domain i)
      fun _ _ => 1 :=
  isCompatible_of_subset hc L _ hR Subset.rfl

end GaugeAnalysis.ConvexCharts

end
