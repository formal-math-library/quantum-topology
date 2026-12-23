/-
The meridian of the old side of a move.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.AbelianKernel
import Canon.Lemmas.LinkHomotopy.Colouring.FlatConnection
import Canon.Lemmas.LinkHomotopy.Colouring.Sweep
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The meridian of the old side of an elementary move

A flat connection on the complement of a link takes two values on short paths that cross the plane
of a tile near a point of the old side, one inside and one outside the tile.  Their quotient,
transported to the centre of the tile, does not depend on the point as long as the old side is
connected.

## Main results

* `LinkHomotopy.Sweep.Data`: the hypotheses on a move and a colouring.
* `LinkHomotopy.Sweep.Data.exists_meridian`: the transported meridian.
-/

open Set Filter Metric
open scoped Topology

namespace LinkHomotopy

namespace Sweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G Q : Type*} [Group G] [Group Q]

/-- A move from `X₀` to `X₁` along the rim of the tile, away from `Y`, with a flat connection `c`
outside `X₀` whose image in the quotient extends to the flat connection `q` outside `Y`. -/
structure Data (S : Sweep E) (π : G →* Q) (X₀ X₁ Y : Set E) (c : E → E → G) (q : E → E → Q) :
    Prop where
  isClosed₀ : IsClosed X₀
  isClosed₁ : IsClosed X₁
  subset₀ : Y ⊆ X₀
  subset₁ : Y ⊆ X₁
  disjoint_tile : Disjoint Y S.tile
  sdiff_subset : X₀ \ X₁ ⊆ S.rim
  rim_subset : S.rim ⊆ X₀ ∪ X₁
  isPreconnected : IsPreconnected (S.rim \ X₁)
  commKernel : CommKernel π
  surjective : Function.Surjective π
  flat : IsFlatOn X₀ᶜ c
  flatQuot : IsFlatOn Yᶜ q
  compat : ∀ x y, segment ℝ x y ⊆ X₀ᶜ → π (c x y) = q x y

variable (S : Sweep E) (π : G →* Q) (c : E → E → G) (q : E → E → Q)

/-- The element `a`, seen from the centre of the tile, is the quotient of the values on short
paths crossing the plane outside and inside the tile near `p`. -/
def IsMeridianAt (p : E) (a : G) : Prop :=
  ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r, ∀ zi ∈ ball p r, ∀ zo ∈ ball p r,
    S.height x < 0 → 0 < S.height y → S.height zi = 0 → S.height zo = 0 → zi ∈ S.inner →
    (∃ k, S.side k zo < 0) →
    c x zo * c zo y = kernelAct π (q x p * q p S.centre) a * (c x zi * c zi y)

variable {S π c q}

/-- Near a point of the rim there are points below and above the plane, and points on it inside
and outside the tile, the latter beyond every side through the point. -/
theorem exists_probe {p : E} (hp : p ∈ S.rim) {r : ℝ} (hr : 0 < r) :
    ∃ u ∈ ball p r, ∃ v ∈ ball p r, ∃ zi ∈ ball p r, ∃ zo ∈ ball p r,
      S.height u < 0 ∧ 0 < S.height v ∧ S.height zi = 0 ∧ S.height zo = 0 ∧ zi ∈ S.inner ∧
      ∀ k, S.side k p = 0 → S.side k zo < 0 := by
  obtain ⟨⟨hp0, hps⟩, -⟩ := hp
  obtain ⟨d, hd⟩ := S.exists_height_neg
  have hline : ∀ w : E, ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • w ∈ ball p r := fun w => by
    have : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) := by
      simpa using ((tendsto_id.smul_const w).const_add p).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)))
    exact this.eventually_mem (ball_mem_nhds p hr)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 :=
    (eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one))
  obtain ⟨t, ⟨ht0, ht1⟩, hu, hv, hi, ho⟩ := (hpos.and ((hline d).and ((hline (-d)).and
    ((hline (S.centre - p)).and (hline (p - S.centre)))))).exists
  refine ⟨_, hu, _, hv, _, hi, _, ho, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [apply_add_eq, map_smul, hp0, zero_add, smul_eq_mul]
    exact mul_neg_of_pos_of_neg ht0 hd
  · rw [apply_add_eq, map_smul, hp0, zero_add, map_neg, smul_eq_mul]
    exact mul_pos ht0 (neg_pos.2 hd)
  · rw [apply_line_eq, hp0, S.height_centre]; ring
  · rw [show p + t • (p - S.centre) = p + (-t) • (S.centre - p) by module, apply_line_eq, hp0,
      S.height_centre]
    ring
  · intro k
    rw [apply_line_eq]
    nlinarith [hps k, mul_pos ht0 (S.side_centre k)]
  · intro k hk
    rw [show p + t • (p - S.centre) = p + (-t) • (S.centre - p) by module, apply_line_eq, hk]
    nlinarith [mul_pos ht0 (S.side_centre k)]

namespace Data

variable {X₀ X₁ Y : Set E} (D : S.Data π X₀ X₁ Y c q)
include D

/-- The quotient connection is multiplicative on the tile. -/
theorem quot_tile {x y z : E} (hx : x ∈ S.tile) (hy : y ∈ S.tile) (hz : z ∈ S.tile) :
    q x y * q y z = q x z :=
  D.flatQuot.mul_eq S.convex_tile
    (fun _ hw hwY => D.disjoint_tile.le_bot ⟨hwY, hw⟩) hx hy hz

/-- The quotient connection is multiplicative in a convex set missing `X₁`. -/
theorem quot_convex {W : Set E} (hW : Convex ℝ W) (hW₁ : W ⊆ X₁ᶜ) {x y z : E} (hx : x ∈ W)
    (hy : y ∈ W) (hz : z ∈ W) : q x y * q y z = q x z :=
  D.flatQuot.mul_eq hW (hW₁.trans (compl_subset_compl.2 D.subset₁)) hx hy hz

/-- A point off `X₁` and off the rim is off `X₀`. -/
theorem notMem₀ {w : E} (h₁ : w ∉ X₁) (hr : w ∉ S.rim) : w ∉ X₀ :=
  fun h₀ => hr (D.sdiff_subset ⟨h₀, h₁⟩)

/-- Every point of the old side has a meridian. -/
theorem exists_isMeridianAt {p : E} (hp : p ∈ S.rim \ X₁) :
    ∃ a ∈ π.ker, S.IsMeridianAt π c q p a := by
  have hsigns : ∀ᶠ w in 𝓝 p, w ∉ X₁ ∧ ∀ k, 0 < S.side k p → 0 < S.side k w := by
    refine (D.isClosed₁.isOpen_compl.eventually_mem hp.2).and ?_
    refine eventually_all.2 fun k => ?_
    by_cases hk : 0 < S.side k p
    · exact ((S.side k).continuous.continuousAt.eventually_const_lt hk).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hk
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hsigns
  obtain ⟨u, hu, v, hv, zi₀, hzi₀, zo₀, hzo₀, hhu, hhv, hhi₀, hho₀, hin₀, hout₀⟩ :=
    exists_probe hp.1 hr
  let U (P : Set E) : Set E := ball p r ∩ {w | S.height w < 0 ∨ S.height w = 0 ∧ w ∈ P}
  let V (P : Set E) : Set E := ball p r ∩ {w | (-S.height) w < 0 ∨ (-S.height) w = 0 ∧ w ∈ P}
  have hU : ∀ {P : Set E}, Convex ℝ P → Convex ℝ (U P) :=
    fun hP => (convex_ball p r).inter (convex_nonpos_inter _ hP)
  have hV : ∀ {P : Set E}, Convex ℝ P → Convex ℝ (V P) :=
    fun hP => (convex_ball p r).inter (convex_nonpos_inter _ hP)
  have hsub : ∀ {P : Set E}, Disjoint P S.rim → U P ⊆ X₀ᶜ ∧ V P ⊆ X₀ᶜ := by
    intro P hP
    refine ⟨fun w hw => D.notMem₀ (hball w hw.1).1 fun hrim => ?_,
      fun w hw => D.notMem₀ (hball w hw.1).1 fun hrim => ?_⟩
    all_goals rcases hw.2 with h | ⟨-, h⟩
    all_goals first
      | exact hP.le_bot ⟨h, hrim⟩
      | (have := hrim.1.1; linarith)
      | (have := hrim.1.1; simp only [ContinuousAffineMap.neg_apply] at h; linarith)
  -- through one point of such a pair of half balls the value does not depend on the point
  have indep : ∀ {P : Set E}, Convex ℝ P → Disjoint P S.rim → ∀ {x y z z' : E}, x ∈ ball p r →
      y ∈ ball p r → z ∈ ball p r → z' ∈ ball p r → S.height x < 0 → 0 < S.height y →
      S.height z = 0 → S.height z' = 0 → z ∈ P → z' ∈ P →
      c x z * c z y = c x u * (c u z' * c z' v) * c v y := by
    intro P hPc hPd x y z z' hx hy hz hz' hhx hhy hhz hhz' hzP hzP'
    obtain ⟨sU, sV⟩ := hsub hPd
    have mU : ∀ {w}, w ∈ ball p r → S.height w < 0 → w ∈ U P := fun h h' => ⟨h, Or.inl h'⟩
    have mV : ∀ {w}, w ∈ ball p r → 0 < S.height w → w ∈ V P :=
      fun h h' => ⟨h, Or.inl (by simpa using h')⟩
    have mU' : ∀ {w}, w ∈ ball p r → S.height w = 0 → w ∈ P → w ∈ U P :=
      fun h h' hP' => ⟨h, Or.inr ⟨h', hP'⟩⟩
    have mV' : ∀ {w}, w ∈ ball p r → S.height w = 0 → w ∈ P → w ∈ V P :=
      fun h h' hP' => ⟨h, Or.inr ⟨by simpa using h', hP'⟩⟩
    rw [← D.flat.mul_eq (hU hPc) sU (mU hx hhx) (mU' hz' hhz' hzP') (mU' hz hhz hzP),
      ← D.flat.mul_eq (hU hPc) sU (mU hx hhx) (mU hu hhu) (mU' hz' hhz' hzP')]
    rw [mul_assoc (c x u * c u z'), D.flat.mul_eq (hV hPc) sV (mV' hz' hhz' hzP')
      (mV' hz hhz hzP) (mV hy hhy), ← D.flat.mul_eq (hV hPc) sV (mV' hz' hhz' hzP') (mV hv hhv)
      (mV hy hhy)]
    group
  have hin : Disjoint S.inner S.rim :=
    Set.disjoint_left.2 fun w h => S.notMem_rim_of_mem_inner h
  have hout : ∀ k, Disjoint {w | S.side k w < 0} S.rim :=
    fun k => Set.disjoint_left.2 fun w h hw => absurd (hw.1.2 k) (not_le_of_gt h)
  obtain ⟨k₀, hk₀⟩ := hp.1.2
  set ei := c u zi₀ * c zi₀ v
  set eo := c u zo₀ * c zo₀ v
  -- the quotient of the two values lies in the kernel
  have hB : ball p r ⊆ X₁ᶜ := fun w hw => (hball w hw).1
  have hπ : ∀ {P : Set E}, Convex ℝ P → Disjoint P S.rim → ∀ {z}, z ∈ ball p r →
      S.height z = 0 → z ∈ P → π (c u z * c z v) = q u v := by
    intro P hPc hPd z hz hhz hzP
    have h₁ : segment ℝ u z ⊆ X₀ᶜ :=
      ((hU hPc).segment_subset ⟨hu, Or.inl hhu⟩ ⟨hz, Or.inr ⟨hhz, hzP⟩⟩).trans (hsub hPd).1
    have h₂ : segment ℝ z v ⊆ X₀ᶜ :=
      ((hV hPc).segment_subset ⟨hz, Or.inr ⟨by simpa using hhz, hzP⟩⟩
        ⟨hv, Or.inl (by simpa using hhv)⟩).trans (hsub hPd).2
    rw [map_mul, D.compat _ _ h₁, D.compat _ _ h₂, D.quot_convex (convex_ball p r) hB hu hz hv]
  have hker : eo * ei⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv,
      hπ (convex_neg _) (hout k₀) hzo₀ hho₀ (hout₀ k₀ hk₀),
      hπ S.convex_inner hin hzi₀ hhi₀ hin₀, mul_inv_cancel]
  refine ⟨kernelAct π (q S.centre p * q p u) (eo * ei⁻¹), kernelAct_mem _ hker, r, hr, ?_⟩
  intro x hx y hy zi hzi zo hzo hhx hhy hhi hho hii ⟨k, hk⟩
  have hk0 : S.side k p = 0 := by
    rcases eq_or_lt_of_le (hp.1.1.2 k) with h | h
    · exact h.symm
    · exact absurd ((hball zo hzo).2 k h) hk.le.not_gt
  have hxu : segment ℝ x u ⊆ X₀ᶜ :=
    ((hU S.convex_inner).segment_subset ⟨hx, Or.inl hhx⟩ ⟨hu, Or.inl hhu⟩).trans (hsub hin).1
  have hp' : p ∈ ball p r := mem_ball_self hr
  rw [indep S.convex_inner hin hx hy hzi hzi₀ hhx hhy hhi hhi₀ hii hin₀,
    indep (convex_neg _) (hout k) hx hy hzo hzo₀ hhx hhy hho hho₀ hk (hout₀ k hk0),
    ← kernelAct_mul D.commKernel D.surjective _ _ hker,
    show q x p * q p S.centre * (q S.centre p * q p u) =
        q x p * (q p S.centre * q S.centre p) * q p u by group,
    D.quot_tile hp.1.1 S.centre_mem_tile hp.1.1,
    D.quot_convex (convex_ball p r) hB hx hp' hp',
    D.quot_convex (convex_ball p r) hB hx hp' hu, ← D.compat _ _ hxu,
    kernelAct_map D.commKernel hker]
  simp only [ei, eo]
  group

/-- The meridian at a point of the old side is unique. -/
theorem isMeridianAt_unique {p : E} (hp : p ∈ S.rim) {a b : G} (ha' : a ∈ π.ker) (hb' : b ∈ π.ker)
    (ha : S.IsMeridianAt π c q p a) (hb : S.IsMeridianAt π c q p b) : a = b := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨r', hr', hb⟩ := hb
  obtain ⟨x, hx, y, hy, zi, hzi, zo, hzo, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    exists_probe hp (lt_min hr hr')
  obtain ⟨k, hk⟩ := hp.2
  have hl := ball_subset_ball (x := p) (min_le_left r r')
  have hl' := ball_subset_ball (x := p) (min_le_right r r')
  have h := (ha x (hl hx) y (hl hy) zi (hl hzi) zo (hl hzo) h₁ h₂ h₃ h₄ h₅ ⟨k, h₆ k hk⟩).symm.trans
    (hb x (hl' hx) y (hl' hy) zi (hl' hzi) zo (hl' hzo) h₁ h₂ h₃ h₄ h₅ ⟨k, h₆ k hk⟩)
  have h' := congrArg (kernelAct π (q x p * q p S.centre)⁻¹) (mul_right_cancel h)
  rwa [← kernelAct_mul D.commKernel D.surjective _ _ ha',
    ← kernelAct_mul D.commKernel D.surjective _ _ hb', inv_mul_cancel,
    kernelAct_one D.commKernel ha', kernelAct_one D.commKernel hb'] at h'

/-- A meridian at a point is a meridian at the nearby points. -/
theorem eventually_isMeridianAt {p : E} (hp : p ∈ S.rim \ X₁) {a : G}
    (ha : S.IsMeridianAt π c q p a) :
    ∀ᶠ p' in 𝓝 p, p' ∈ S.rim → S.IsMeridianAt π c q p' a := by
  obtain ⟨r, hr, ha⟩ := ha
  obtain ⟨s, hs, hB⟩ := Metric.isOpen_iff.1 D.isClosed₁.isOpen_compl p hp.2
  filter_upwards [ball_mem_nhds p (half_pos (lt_min hr hs))] with p' hp' hrim
  refine ⟨min r s / 2, half_pos (lt_min hr hs), fun x hx y hy zi hzi zo hzo h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  have hmem : ∀ {w}, w ∈ ball p' (min r s / 2) → w ∈ ball p r ∧ w ∈ ball p s := by
    intro w hw
    have := dist_triangle w p' p
    rw [mem_ball] at hw hp'
    constructor <;> rw [mem_ball] <;> linarith [min_le_left r s, min_le_right r s]
  rw [ha x (hmem hx).1 y (hmem hy).1 zi (hmem hzi).1 zo (hmem hzo).1 h₁ h₂ h₃ h₄ h₅ h₆,
    ← D.quot_tile hp.1.1 hrim.1 S.centre_mem_tile, ← mul_assoc (q x p),
    D.quot_convex (convex_ball p s) hB (hmem hx).2 (mem_ball_self hs)
      (hmem (mem_ball_self (half_pos (lt_min hr hs)))).2]

/-- One element of the kernel is the meridian at all points of the old side. -/
theorem exists_meridian : ∃ a ∈ π.ker, ∀ p ∈ S.rim \ X₁, S.IsMeridianAt π c q p a := by
  classical
  rcases (S.rim \ X₁).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · exact ⟨1, one_mem _, fun p hp => absurd hp (by simp [h])⟩
  choose m hm hmer using fun p : ↥(S.rim \ X₁) => D.exists_isMeridianAt p.2
  have hlc : IsLocallyConstant m := (IsLocallyConstant.iff_eventually_eq m).2 fun p => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (D.eventually_isMeridianAt p.2 (hmer p))] with p' hp'
    exact D.isMeridianAt_unique p'.2.1 (hm p') (hm p) (hmer p') (hp' p'.2.1)
  have := isPreconnected_iff_preconnectedSpace.1 D.isPreconnected
  refine ⟨m ⟨p₀, hp₀⟩, hm _, fun p hp => ?_⟩
  rw [hlc.apply_eq_of_preconnectedSpace ⟨p₀, hp₀⟩ ⟨p, hp⟩]
  exact hmer ⟨p, hp⟩

end Data

end Sweep

end LinkHomotopy
