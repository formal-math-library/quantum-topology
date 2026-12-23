/-
Closed components that run through rings.
-/
import Canon.Lemmas.Kirby.DiskValue.ComponentRoute
import Canon.Lemmas.Kirby.DiskValue.Coupons
import Canon.Lemmas.FurtherNotions.KirbyRoute.BoxLegs

/-!
# Closed components that run through rings

In a diagram of strands with coupons in the windows of disks, a closed component is cut into
ribbons, which are run one after the other through these coupons.

## Main definitions

* `Kirby.DiskValue.IsLoop`: closed components.

## Main results

* `Kirby.DiskValue.IsLoop.isThreaded`: a closed component passes straight through the coupons.
* `Kirby.DiskValue.presentedVal_eq_recoloured`: a morphism is led along a closed component.
-/

open Set FurtherNotions.CubeReplace
open RibbonGraphB hiding strands
open CategoryTheory (Arrow Category MonoidalCategory RightRigidCategory)

universe v u

noncomputable section

namespace Kirby.DiskValue

variable {V : Type u} [Category.{v} V]

/-- **A closed component** `C` of the ribbons of the figure `T`.  It lies between the bottom and the
top of the cube. -/
structure IsLoop (T : Figure V) (C : Set (ℝ × ℝ × ℝ)) : Prop where
  isPreconnected : IsPreconnected C
  subset : C ⊆ Prod.fst '' T.1
  isClosed : IsClosed C
  isClosed_diff : IsClosed (Prod.fst '' T.1 \ C)
  height_mem : ∀ p ∈ C, p.2.2 ∈ Ioo (0 : ℝ) 1

variable {T : Figure V} {C : Set (ℝ × ℝ × ℝ)}

/-- A connected set of points of the ribbons lies in the component or misses it. -/
theorem IsLoop.subset_or_disjoint (h : IsLoop T C) {s : Set (ℝ × ℝ × ℝ)} (hs : IsPreconnected s)
    (hsT : s ⊆ Prod.fst '' T.1) : s ⊆ C ∨ Disjoint s C := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs C _ h.isClosed h.isClosed_diff
    (fun p hp => (em (p ∈ C)).imp_right fun hpC => ⟨hsT hp, hpC⟩)
    (eq_empty_of_forall_notMem fun p hp => hp.2.2.2 hp.2.1)).imp_right fun h1 =>
      disjoint_left.2 fun p hp => (h1 hp).2

/-- A closed component depends on the points of the ribbons only. -/
theorem IsLoop.of_image_eq {V' : Type*} [Category V'] {T' : Figure V'} (h : IsLoop T C)
    (e : Prod.fst '' T'.1 = Prod.fst '' T.1) : IsLoop T' C :=
  ⟨h.isPreconnected, e ▸ h.subset, h.isClosed, e ▸ h.isClosed_diff, h.height_mem⟩

variable {Δ : Set (ℝ × ℝ × ℝ)} {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V}

/-- A window stretches the heights. -/
theorem IsWindow.exists_fderiv (h : IsWindow T Δ Ω X) :
    ∃ r > 0, ∀ q v, (fderiv ℝ Ω q v).2.2 = r * v.2.2 := by
  obtain ⟨l, r, hr, hlr⟩ := h.level
  refine ⟨r, hr, fun q v => ?_⟩
  have h1 := fderiv_height (f := Ω) (g := id) (q := q) (h.contDiff.differentiable (by simp) q)
    differentiableAt_id (.of_forall fun _ => hlr _) v
  rwa [fderiv_id] at h1

/-- A point of the ribbons in a window lies on one of the vertical lines, in the direction of this
line. -/
theorem IsWindow.exists_line (h : IsWindow T Δ Ω X)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ T.1) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (e : z.1 = Ω x) :
    ∃ a ∈ X.pts, x = (1 / 2, a.1.2, x.2.2) ∧ 0 < outward a.2.2.2 * z.2.1.2.2 := by
  obtain ⟨r, hr, hv⟩ := h.exists_fderiv
  obtain ⟨y, ⟨a, ha, t, ht, c, hc, b, hb, w, rfl⟩, rfl⟩ := h.meetsIn.1.le ⟨hz, x, hx, e.symm⟩
  have h1 := X.mem_openSquare a ha
  obtain rfl := h.injOn ⟨⟨h1.1.1.le, h1.2.1.le, ht.1⟩, h1.1.2.le, h1.2.2.le, ht.2⟩ hx e
  refine ⟨a, ha, by rw [(h.isCentred a ha).1], ?_⟩
  simp only [hv]
  have h3 : outward a.2.2.2 * outward a.2.2.2 = 1 := by
    cases a.2.2.2 <;> simp [outward]
  calc 0 < r * c := mul_pos hr hc
    _ = _ := by linear_combination -(r * c) * h3

/-- The vertical lines in a window belong to the ribbons. -/
theorem IsWindow.line_mem (h : IsWindow T Δ Ω X) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ X.pts) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Ω (1 / 2, a.1.2, t) ∈ Prod.fst '' T.1 := by
  have h1 := (h.meetsIn.1.ge ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1
  rw [← (h.isCentred a ha).1]
  exact ⟨_, h1, rfl⟩

/-- A vertical line in a window lies in the component or misses it. -/
theorem IsLoop.line_mem_iff (hC : IsLoop T C) (h : IsWindow T Δ Ω X)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ X.pts) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) : Ω (1 / 2, a.1.2, t) ∈ C ↔ Ω (1 / 2, a.1.2, t') ∈ C := by
  have hc : Continuous fun t : ℝ => Ω (1 / 2, a.1.2, t) :=
    h.contDiff.continuous.comp (by fun_prop)
  obtain h1 | h1 := hC.subset_or_disjoint (isPreconnected_Icc.image _ hc.continuousOn)
    (image_subset_iff.2 fun t ht => h.line_mem ha ht)
  · exact iff_of_true (h1 ⟨t, ht, rfl⟩) (h1 ⟨t', ht', rfl⟩)
  · exact iff_of_false (disjoint_left.1 h1 ⟨t, ht, rfl⟩) (disjoint_left.1 h1 ⟨t', ht', rfl⟩)

section Threaded

variable [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V} {R : Diagram A B}
  {ι : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : ι → Boundary V} {δ : ℝ}
  {f : ι → Arrow V}

/-- The coupons of a diagram that stand in the windows `Ω i`, where `i` is in `S`. -/
def couponsIn (R : Diagram A B) (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ : ℝ) (S : Set ι) :
    Set (Fin R.graph.coupons) :=
  {d | ∃ i ∈ S, EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare}

theorem slot_mem (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    slot δ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  obtain ⟨h5, h6⟩ := hδ
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [slot, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
    Prod.snd_one] <;> nlinarith

variable (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i))
  (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
  (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
  (hR : R.figure = couponed T Ω δ f)
include h hδ hR

omit hXδ in
/-- A ribbon is attached to a coupon in a window at one of the vertical lines, and it has the
direction of this line. -/
theorem exists_line_of_isBaseAt {i : ι} {d : Fin R.graph.coupons}
    (hd : EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare) {top : Bool} {b : Fin R.graph.ribbons × Bool}
    {x : ℝ} (hb : R.IsBaseAt d top b x) : ∃ a ∈ (X i).pts, a.1.2 = δ + x * (1 - δ - δ) ∧
      0 < outward a.2.2.2 *
        (outward (R.graph.dir b.1) • deriv (R.strand b.1) (level b.2)).2.2 := by
  have h1 := Diagram.mem_unitSquare_level hb.2.1 top
  have h2 : (R.strand b.1 (level b.2), (1 * outward (R.graph.dir b.1)) •
      deriv (R.strand b.1) (level b.2), (1 : ℝ) • R.framing b.1 (level b.2) +
        (0 : ℝ) • deriv (R.strand b.1) (level b.2), R.colouring.ribbon b.1) ∈ R.figure.1 :=
    ⟨b.1, level b.2, Diagram.level_mem b.2, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [hR] at h2
  obtain ⟨a, ha, h3, h4⟩ := (h i).exists_line h2.1 (slot_mem hδ h1) (hb.2.2.trans (hd h1))
  rw [one_mul] at h4
  exact ⟨a, ha, (congrArg (·.2.1) h3).symm, h4⟩

omit hXδ in
include hdisj in
/-- At a vertical line in a window ribbons are attached to both sides of the coupon. -/
theorem exists_isBaseAt_of_line {i : ι} {d : Fin R.graph.coupons}
    (hd : EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ (X i).pts) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hax : a.1.2 = δ + x * (1 - δ - δ))
    (top : Bool) : ∃ b, R.IsBaseAt d top b x := by
  have h1 := Diagram.mem_unitSquare_level hx top
  have h2 : slot δ (x, level top) = (1 / 2, a.1.2, 1 / 3 + level top * (2 / 3 - 1 / 3)) := by
    rw [hax]
    rfl
  have h3 := slot_mem hδ h1
  obtain ⟨z, hz, hzp⟩ := (h i).line_mem ha (t := 1 / 3 + level top * (2 / 3 - 1 / 3)) (by
    cases top <;> norm_num [level])
  rw [← h2] at hzp
  have h4 : z ∈ R.figure.1 := by
    rw [hR]
    refine ⟨hz, fun h5 => ?_⟩
    obtain ⟨k, y, hy, hyz⟩ := mem_iUnion.1 h5
    rw [hzp] at hyz
    obtain rfl : k = i := by
      by_contra hk
      exact disjoint_left.1 (hdisj hk) ⟨y, hy.1, hyz⟩ ⟨_, h3, rfl⟩
    have h6 := hy.2
    rw [(h k).injOn hy.1 h3 hyz] at h6
    cases top <;> norm_num [slot, level] at h6
  obtain ⟨r, σ, hσ, _, _, _, _, _, rfl⟩ := h4
  obtain ⟨e, top', h5, rfl, h6⟩ := R.strand_plaque r d σ _ hσ h1 (hzp.trans (hd h1).symm)
  exact ⟨(r, e), R.annular_eq_false_of_mem_legs h5, hx, hzp.trans (hd h1).symm⟩

omit hXδ in
/-- The direction of a ribbon at a coupon in a window is that of the vertical line. -/
theorem snd_eq_iff_of_isBaseAt {i : ι} {d : Fin R.graph.coupons}
    (hd : EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ (X i).pts) {top : Bool} {b : Fin R.graph.ribbons × Bool} {x : ℝ}
    (hb : R.IsBaseAt d top b x) (hax : a.1.2 = δ + x * (1 - δ - δ)) :
    b.2 = xor top (R.graph.dir b.1) ↔ a.2.2.2 = true := by
  obtain ⟨a', ha', hax', h1⟩ := exists_line_of_isBaseAt h hδ hR hd hb
  obtain rfl := (X i).position_injective a ha a' ha' (Prod.ext
    (((h i).isCentred a ha).1.trans ((h i).isCentred a' ha').1.symm) (hax.trans hax'.symm))
  obtain ⟨x', hx', hleg⟩ := R.exists_isLegAt (mem_legs_of_isBaseAt hb)
  have hxx := (eq_of_isBaseAt hb ⟨hb.1, hx', hleg.1⟩).2.2
  rw [← hxx] at hleg
  rw [FurtherNotions.KirbyRoute.snd_eq_iff_of_isLegAt hb.2.1 hleg]
  · cases hdir : a.2.2.2 <;> simp only [hdir, outward, if_true, Bool.false_eq_true, if_false,
      one_mul, neg_mul, Left.neg_pos_iff] at h1 ⊢
    · exact iff_of_false h1.not_gt (by simp)
    · exact iff_of_true h1 trivial
  · have h2 : HasDerivAt (fun y : ℝ => (R.plaque d (y, level top)).2.2)
        (fderiv ℝ (R.plaque d) (x, level top) (1, 0)).2.2 x := by
      have h3 := (((R.plaque_contDiff d).differentiable (by simp)) (x, level top)).hasFDerivAt
        |>.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x (level top)))
      exact h3.snd.snd
    obtain ⟨l, r, -, hlr⟩ := (h i).level
    refine h2.unique ((hasDerivAt_const x
      (l + r * (1 / 3 + level top * (2 / 3 - 1 / 3)))).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hb.2.1] with y hy
    exact (congrArg (·.2.2) (hd (Diagram.mem_unitSquare_level hy top))).trans (hlr _)

omit hXδ in
include hdisj in
/-- The ribbons at a coupon in a window are attached at the vertical lines, from the left to the
right. -/
theorem forall₂_isLegAt {i : ι} {d : Fin R.graph.coupons}
    (hd : EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare) {xs : List ℝ} (hxs : xs.SortedLT)
    (hxs' : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ xs ↔ ∃ a ∈ (X i).pts, a.1.2 = δ + x * (1 - δ - δ)) (top : Bool) :
    List.Forall₂ (R.IsBaseAt d top) (R.graph.legs d top) xs := by
  refine R.forall₂_isBaseAt d top hxs'
    (FurtherNotions.KirbyRoute.forall₂_isLegAt hxs hxs' fun x hx => ?_)
  rw [hX x hx]
  constructor
  · intro h1
    obtain ⟨r, σ, hσ, h2⟩ := mem_iUnion.1 h1
    obtain ⟨e, top', h3, rfl, h4⟩ := R.strand_plaque r d σ _ hσ
      (Diagram.mem_unitSquare_level hx top) h2
    obtain ⟨a, ha, hax, -⟩ := exists_line_of_isBaseAt h hδ hR hd (top := top) (b := (r, e))
      ⟨R.annular_eq_false_of_mem_legs h3, hx, h2⟩
    exact ⟨a, ha, hax⟩
  · rintro ⟨a, ha, hax⟩
    obtain ⟨b, hb⟩ := exists_isBaseAt_of_line h hdisj hδ hR hd ha hx hax top
    exact mem_iUnion.2 ⟨b.1, level b.2, Diagram.level_mem b.2, hb.2.2⟩

include hdisj hXδ in
/-- **A closed component passes straight through the coupons in windows.**  It starts and ends at
the coupon in one more window. -/
theorem IsLoop.isThreaded (hC : IsLoop T C) {S : Set ι} {i₀ : ι} (hi₀ : i₀ ∉ S)
    (hCi₀ : (C ∩ Ω i₀ '' Icc 0 1).Nonempty) : IsThreaded R C (couponsIn R Ω δ S) := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  have hw : 0 < 1 - δ - δ := by linarith
  have hsupp : Prod.fst '' R.figure.1 ⊆ Prod.fst '' T.1 := by
    rw [hR]
    exact image_mono (sep_subset ..)
  -- a point of the component in a window lies in the square of the coupon, at the height `t`
  have hslot : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ω i x ∈ C → ∃ a ∈ (X i).pts, ∃ y ∈ Ioo (0 : ℝ) 1,
      a.1.2 = δ + y * (1 - δ - δ) ∧ x = (1 / 2, a.1.2, x.2.2) := fun i x hx hxC => by
    obtain ⟨z, hz, e⟩ := hC.subset hxC
    obtain ⟨a, ha, h1, -⟩ := (h i).exists_line hz hx e
    have h2 := hXδ i a ha
    refine ⟨a, ha, (a.1.2 - δ) / (1 - δ - δ), ⟨div_pos (by linarith [h2.1]) hw, ?_⟩, ?_, h1⟩
    · rw [div_lt_one hw]
      linarith [h2.2]
    · field_simp
      ring
  have hcoup : ∀ i, ∃ d, EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare := fun i => by
    have h1 : (unitSquare.domRestrict (Ω i ∘ slot δ), f i) ∈ R.figure.2 := by
      rw [hR]
      exact ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := h1
    exact ⟨d, fun q hq => congrFun (congrArg Prod.fst hd) ⟨q, hq⟩⟩
  refine ⟨hC.isPreconnected, fun p hp => ?_, hC.height_mem, fun r => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hps : p ∈ ⋃ i, Ω i '' slab
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hps
      obtain ⟨a, ha, y, hy, hay, hxa⟩ := hslot i x hx.1 hp
      obtain ⟨d, hd⟩ := hcoup i
      have hq : (y, 3 * x.2.2 - 1) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self hy, by linarith [hx.2.1], by linarith [hx.2.2]⟩
      refine Or.inr (mem_iUnion.2 ⟨d, _, hq, (hd hq).trans (congrArg (Ω i) ?_)⟩)
      rw [hxa, hay]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only [slot]
      ring
    · obtain ⟨z, hz, rfl⟩ := hC.subset hp
      rw [Diagram.support, ← Diagram.image_fst_strandFigure]
      have h1 : z ∈ R.figure.1 := by
        rw [hR]
        exact ⟨hz, hps⟩
      exact Or.inl ⟨z, h1, rfl⟩
  · refine hC.subset_or_disjoint (isPreconnected_Icc.image _
      (R.strand_contDiff r).continuous.continuousOn) (Subset.trans ?_ hsupp)
    exact (subset_iUnion (fun r => R.strand r '' Icc 0 1) r).trans
      R.image_fst_strandFigure.ge
  · obtain ⟨d, hd⟩ := hcoup i₀
    obtain ⟨_, hp, x, hx, rfl⟩ := hCi₀
    obtain ⟨a, ha, y, hy, hay, hxa⟩ := hslot i₀ x hx hp
    have hq : (y, 1 / 2) ∈ unitSquare := ⟨Ioo_subset_Icc_self hy, by norm_num, by norm_num⟩
    refine ⟨d, ?_, _, hq, ?_⟩
    · rintro ⟨i, hi, hd'⟩
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      exact disjoint_left.1 (hdisj hne) ⟨_, slot_mem ⟨hδ0, hδ1⟩ hq, (hd' hq).symm.trans (hd hq)⟩
        ⟨_, slot_mem ⟨hδ0, hδ1⟩ hq, rfl⟩
    · have e : slot δ (y, 1 / 2) = (1 / 2, δ + y * (1 - δ - δ), 1 / 2) := by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        norm_num [slot]
      rw [hxa, hC.line_mem_iff (h i₀) ha ⟨hx.1.2.2, hx.2.2.2⟩ (t' := 1 / 2) (by norm_num),
        hay] at hp
      rwa [hd hq, Function.comp_apply, e]
  · rintro d ⟨i, hi, hd⟩ top b x hb
    obtain ⟨a, ha, hax, -⟩ := exists_line_of_isBaseAt h ⟨hδ0, hδ1⟩ hR hd hb
    exact exists_isBaseAt_of_line h hdisj ⟨hδ0, hδ1⟩ hR hd ha hb.2.1 hax _
  · rintro d ⟨i, hi, hd⟩ q hq hqC
    rw [hd hq] at hqC
    obtain ⟨a, ha, y, hy, hay, hqa⟩ := hslot i _ (slot_mem ⟨hδ0, hδ1⟩ hq) hqC
    have h1 : q.1 = y := by
      have h2 := congrArg (·.2.1) hqa
      simp only [slot, hay] at h2
      exact mul_right_cancel₀ hw.ne' (add_left_cancel h2)
    rw [h1]
    exact exists_isBaseAt_of_line h hdisj ⟨hδ0, hδ1⟩ hR hd ha hy hay _
  · rintro d ⟨i, hi, hd⟩ x hx
    have key : ∀ top top', R.plaque d (x, level top) ∈ C → R.plaque d (x, level top') ∈ C := by
      intro top top' hp
      have h1 := Diagram.mem_unitSquare_level hx
      rw [hd (h1 _)] at hp ⊢
      obtain ⟨a, ha, y, hy, hay, hxa⟩ := hslot i _ (slot_mem ⟨hδ0, hδ1⟩ (h1 top)) hp
      have h2 : ∀ top, slot δ (x, level top) = (1 / 2, a.1.2, (slot δ (x, level top)).2.2) :=
        fun top => Prod.ext rfl (Prod.ext (congrArg (·.2.1) hxa) rfl)
      have h3 := fun top => slot_mem ⟨hδ0, hδ1⟩ (h1 top)
      rw [Function.comp_apply, h2] at hp ⊢
      exact (hC.line_mem_iff (h i) ha ⟨(h3 top).1.2.2, (h3 top).2.2.2⟩
        ⟨(h3 top').1.2.2, (h3 top').2.2.2⟩).1 hp
    exact ⟨key _ _, key _ _⟩
  · rintro d ⟨i, hi, hd⟩ x b b' hb hb'
    obtain ⟨a, ha, hax, -⟩ := exists_line_of_isBaseAt h ⟨hδ0, hδ1⟩ hR hd hb
    rw [← Bool.false_xor (R.graph.dir b.1), ← Bool.true_xor,
      snd_eq_iff_of_isBaseAt h ⟨hδ0, hδ1⟩ hR hd ha hb hax,
      snd_eq_iff_of_isBaseAt h ⟨hδ0, hδ1⟩ hR hd ha hb' hax]

end Threaded

section Colours

variable {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] {A B : Boundary V}
  {R : Diagram A B} {ι : Type*} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ} {g : ι → Arrow V}

/-- The colour of the coupon in a window. -/
theorem arrow_mk_coupon_eq (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : R.figure.2 = range fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), g i))
    {d : Fin R.graph.coupons} {i : ι} (hd : EqOn (R.plaque d) (Ω i ∘ slot δ) unitSquare) :
    Arrow.mk (R.colouring.coupon d) = g i := by
  obtain ⟨k, hk⟩ := hR.le ⟨d, rfl⟩
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  obtain rfl : k = i := by
    by_contra hki
    refine disjoint_left.1 (hdisj hki) ⟨_, slot_mem hδ h0, rfl⟩ ⟨_, slot_mem hδ h0, ?_⟩
    exact ((congrFun (congrArg Prod.fst hk) ⟨_, h0⟩).trans (hd h0)).symm
  exact (congrArg Prod.snd hk).symm

end Colours

section Walk

open FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyRoute

attribute [local instance] KirbyValue.rightRigidCategory

variable {M p q : ℕ} {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred) (hB : B.IsCentred)
  {E : Diagram A B} {T : Figure (KirbyFeet M)} {C : Set (ℝ × ℝ × ℝ)}
  {ι : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : ι → Boundary (KirbyFeet M)} {δ : ℝ} {g : ι → Arrow (KirbyFeet M)} {i₀ : ι}

/-- **A morphism is led along a closed component** that runs through rings.  It starts and ends at
the coupon in the window `i₀`. -/
theorem presentedVal_eq_recoloured (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hE : E.figure = couponed T Ω δ g) (hC : IsLoop T C)
    (hCi₀ : (C ∩ Ω i₀ '' Icc 0 1).Nonempty) (c : (strands p : KirbyFeet M) ⟶ strands q)
    {κ : E.graph.Colouring (KirbyFeet M)}
    (hκ : ∀ b, E.graph.IsFree b → κ.ribbon b.1 = E.colouring.ribbon b.1)
    (hpq : ∀ r, E.strand r '' Icc 0 1 ⊆ C →
      E.colouring.ribbon r = strands p ∧ κ.ribbon r = strands q)
    (h1 : ∀ r, ¬E.strand r '' Icc 0 1 ⊆ C →
      E.colouring.ribbon r = strands 1 ∧ κ.ribbon r = strands 1)
    (hg : ∀ d, ∀ i ≠ i₀, EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare →
      (∃ n, Arrow.mk (E.colouring.coupon d) =
        Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)) ∧
      ∃ n, Arrow.mk (κ.coupon d) = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (hm : ∀ d, EqOn (E.plaque d) (Ω i₀ ∘ slot δ) unitSquare → ∀ ρ : Route E.graph 0,
      ρ.arcs = {r | E.strand r '' Icc 0 1 ⊆ C} →
        ρ.IsMoved c d (Arrow.mk (E.colouring.coupon d)) (Arrow.mk (κ.coupon d))) :
    E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      (recoloured E κ hκ).presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  obtain ⟨ρ, hρ, hρ'⟩ := (hC.isThreaded h hdisj hδ hXδ hE (S := {i | i ≠ i₀}) (by simp)
    hCi₀).exists_ringRoute
  refine ρ.presentedVal_eq hA hB c hκ (fun r hr => (hpq r (hρ'.le hr)).1)
    (fun r hr => (hpq r (hρ'.le hr)).2) (fun r hr => h1 r fun h => hr (hρ'.ge h)) (fun d hd => ?_)
    fun d hd => ?_
  · obtain ⟨i, hi, hdi⟩ := hρ.le hd
    exact hg d i hi hdi
  · refine hm d ?_ _ hρ'
    obtain ⟨i, hi⟩ : (unitSquare.domRestrict (E.plaque d), Arrow.mk (E.colouring.coupon d)) ∈
        (couponed T Ω δ g).2 := by
      rw [← hE]
      exact ⟨d, rfl⟩
    have hdi : EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare := fun q hq =>
      (congrFun (congrArg Prod.fst hi) ⟨q, hq⟩).symm
    by_cases h0 : i = i₀
    · exact h0 ▸ hdi
    · exact absurd (hρ.ge ⟨i, h0, hdi⟩) hd

end Walk

end Kirby.DiskValue

end
