/-
Pictures with a box through which two strands run.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.CrossingRoute

/-!
# Pictures with a box

Let two cores of a family of bands run upwards side by side somewhere in the picture.  A box may be
put in there: a coupon with two legs below and two legs above it.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ShowsBox`: a ribbon graph shows a family of bands
  with a box put in.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.ShowsBox.exists_legs`: the legs of the box.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.ShowsBox.exists_route`: the route of the second
  strand.
-/

open Set Metric RibbonGraphB
open CategoryTheory (Category MonoidalCategory RightRigidCategory)

noncomputable section

namespace FurtherNotions

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B}

namespace KirbyRoute

/-- The legs of a base of a coupon are attached at the places where this base meets ribbons. -/
theorem forall₂_isLegAt {v : Fin D.graph.coupons} {top : Bool} {xs : List ℝ} (hxs : xs.SortedLT)
    (hxs' : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) (h : ∀ a ∈ Ioo (0 : ℝ) 1,
      D.plaque v (a, level top) ∈ ⋃ r, D.strand r '' Icc 0 1 ↔ a ∈ xs) :
    List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque v) b.2 top x)
      (D.graph.legs v top) xs := by
  obtain ⟨ys, hys, hys', hl⟩ := D.legs_attached v top
  have h1 : ys = xs := by
    refine hys.eq_of_mem_iff hxs fun a => ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨b, -, hb⟩ := Diagram.exists_mem_of_forall₂_of_mem_right hl ha
      exact (h a (hys' a ha)).1 (mem_iUnion.2 ⟨b.1, _, Diagram.level_mem b.2, hb.1⟩)
    · have ha' := hxs' a ha
      obtain ⟨r, σ, hσ, h2⟩ := mem_iUnion.1 ((h a ha').2 ha)
      obtain ⟨e, top', h3, rfl, h4⟩ := D.strand_plaque r v σ _ hσ
        (Diagram.mem_unitSquare_level ha' top) h2
      obtain rfl := Diagram.level_inj h4
      have h5 := D.forall₂_isBaseAt v top hys' hl
      exact (List.rel_mem ⟨D.leftUnique_isBaseAt v top, D.rightUnique_isBaseAt v top⟩
        ⟨D.annular_eq_false_of_mem_legs h3, ha', h2⟩ h5).1 h3
  exact h1 ▸ hl

/-- The legs of a base of a coupon that meets ribbons at two points. -/
theorem exists_legs_eq {v : Fin D.graph.coupons} {top : Bool} {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) (h : ∀ a ∈ Ioo (0 : ℝ) 1,
      D.plaque v (a, level top) ∈ ⋃ r, D.strand r '' Icc 0 1 ↔ a = x ∨ a = y) :
    ∃ b b', D.graph.legs v top = [b, b'] ∧
      IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque v) b.2 top x ∧
      IsLegAt (D.strand b'.1) (D.framing b'.1) (D.plaque v) b'.2 top y := by
  have hl := forall₂_isLegAt (v := v) (top := top) (xs := [x, y])
    (by simpa [List.sortedLT_iff_pairwise]) (by simp [hx, hxy.trans hy, hx.trans hxy, hy])
    (by simpa using h)
  match hlegs : D.graph.legs v top, hl with
  | [b, b'], .cons h2 (.cons h3 .nil) => exact ⟨b, b', rfl, h2, h3⟩

/-- A ribbon runs upwards at an upright coupon just when it ends at the bottom base or starts at the
top base. -/
theorem snd_eq_iff_of_isLegAt {v : Fin D.graph.coupons} {top : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) {b : Fin D.graph.ribbons × Bool}
    (h : IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque v) b.2 top x)
    (hv : (fderiv ℝ (D.plaque v) (x, level top) (1, 0)).2.2 = 0) :
    b.2 = xor top (D.graph.dir b.1) ↔
      0 < (outward (D.graph.dir b.1) • deriv (D.strand b.1) (level b.2)).2.2 := by
  obtain ⟨-, ⟨a, c, hc, h1⟩, -⟩ := h
  have h2 := congrArg (·.2.2) h1
  have h3 := mul_pos hc (D.plaque_upward v _ (Diagram.mem_unitSquare_level hx top))
  simp only [Prod.snd_add, Prod.smul_snd, hv, smul_eq_mul, mul_zero, zero_add] at h2 ⊢
  generalize b.2 = e at *
  generalize D.graph.dir b.1 = d at *
  cases top <;> cases e <;> cases d <;> simp [outward] at h2 ⊢ <;> linarith

end KirbyRoute

namespace RelativeHandlebody.OneHandlebody

open KirbyRoute

variable {s t n : ℕ}

/-- The ribbon graph `D` in the cube shows the family of bands `g` with the **box** `w` put in.  Two
strands run through the box.  The second one belongs to the core `i` and runs upwards. -/
structure ShowsBox (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ)
    (g : Fin n → ℝ × ℝ → V.region.Front) (i : Fin n) (w : ℝ × ℝ → ℝ × ℝ × ℝ) (D : Diagram A B) :
    Prop where
  shows : V.Shows ρ g (w '' (Icc 0 1 ×ˢ Ioo 0 1)) D
  exists_mem_cut : ∃ x, ∃ p ∈ V.cut ρ, p ∈ V.region.trace {g i (x, 0)} ∧
    toCube V.height p ∈ w '' (Icc 0 1 ×ˢ Ioo 0 1)
  height_eq : ∀ top, ∀ a ∈ Icc (0 : ℝ) 1, (w (a, level top)).2.2 = (w (0, level top)).2.2
  exists_places : ∃ x y, 0 < x ∧ x < y ∧ y < 1 ∧ ∀ top,
    (∀ a ∈ Ioo (0 : ℝ) 1, w (a, level top) ∈ Prod.fst '' D.figure.1 ↔ a = x ∨ a = y) ∧
      w (x, level top) ∉ V.coreSet g i ∧ w (y, level top) ∈ V.coreSet g i ∧
      ∀ z ∈ D.figure.1, z.1 = w (y, level top) → 0 < z.2.1.2.2

namespace ShowsBox

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {i : Fin n} {w : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Whatever the colours, ribbon graphs with the same ribbons and squares show the same picture with
a box. -/
theorem of_figure {C' : Type*} [Category C'] [MonoidalCategory C'] [RightRigidCategory C']
    {A' B' : Boundary C'} {D' : Diagram A' B'} (hD : V.ShowsBox ρ g i w D)
    (hs : shape D.figure = shape D'.figure) : V.ShowsBox ρ g i w D' where
  shows := hD.shows.of_figure hs
  exists_mem_cut := hD.exists_mem_cut
  height_eq := hD.height_eq
  exists_places := by
    obtain ⟨x, y, hx, hxy, hy, h⟩ := hD.exists_places
    refine ⟨x, y, hx, hxy, hy, fun top => ⟨fun a ha => ?_, (h top).2.1, (h top).2.2.1, ?_⟩⟩
    · rw [← (h top).1 a ha]
      have h1 := congrArg (Prod.fst '' ·) (congrArg Prod.fst hs)
      simp only [shape, image_image] at h1
      rw [h1]
    · intro z hz h1
      obtain ⟨z', hz', h2⟩ := (congrArg Prod.fst hs).ge ⟨z, hz, rfl⟩
      simp only [Prod.mk.injEq] at h2
      rw [← h2.2.1]
      exact (h top).2.2.2 z' hz' (h2.1.trans h1)

/-- The legs of the box.  The second strand ends at the box from below and starts above it. -/
theorem exists_legs (hD : V.ShowsBox ρ g i w D) (hg : V.IsStraight ρ g)
    (hup : ∀ φ ∈ V.region.feet, IsUpright φ) {d : Fin D.graph.coupons}
    (hd : EqOn (D.plaque d) w unitSquare) (top : Bool) :
    ∃ b b', D.graph.legs d top = [b, b'] ∧ ¬D.strand b.1 '' Icc 0 1 ⊆ V.coreSet g i ∧
      D.strand b'.1 '' Icc 0 1 ⊆ V.coreSet g i ∧ b'.2 = xor top (D.graph.dir b'.1) := by
  obtain ⟨x, y, hx, hxy, hy, h⟩ := hD.exists_places
  obtain ⟨hleg, hJ, hK, hdir⟩ := h top
  obtain ⟨b, b', h18, h19, h20⟩ := exists_legs_eq (v := d) (top := top) hx hxy hy fun a ha => by
    rw [hd (Diagram.mem_unitSquare_level ha top), ← Diagram.image_fst_strandFigure]
    exact hleg a ha
  have h21 := Diagram.mem_unitSquare_level (x := x) ⟨hx, hxy.trans hy⟩ top
  have h22 := Diagram.mem_unitSquare_level (x := y) ⟨hx.trans hxy, hy⟩ top
  have h23 : D.strand b'.1 (level b'.2) = w (y, level top) := h20.1.trans (hd h22)
  refine ⟨b, b', h18, fun h24 => hJ ?_, ?_, (snd_eq_iff_of_isLegAt ⟨hx.trans hxy, hy⟩ h20 ?_).2 ?_⟩
  · rw [← hd h21, ← h19.1]
    exact h24 ⟨_, Diagram.level_mem b.2, rfl⟩
  · refine (hD.shows.subset_or_disjoint hg hup i b'.1).resolve_right fun h24 => ?_
    exact disjoint_left.1 h24 ⟨_, Diagram.level_mem b'.2, rfl⟩ (h23 ▸ hK)
  · have h24 : HasDerivAt (fun a : ℝ => (D.plaque d (a, level top)).2.2)
        (fderiv ℝ (D.plaque d) (y, level top) (1, 0)).2.2 y := by
      have h25 := (((D.plaque_contDiff d).differentiable (by simp)) (y, level top)).hasFDerivAt
        |>.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y (level top)))
      exact h25.snd.snd
    refine h24.unique ((hasDerivAt_const y (w (0, level top)).2.2).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx.trans hxy, hy⟩] with a ha
    rw [hd (Diagram.mem_unitSquare_level ha top), hD.height_eq top a (Ioo_subset_Icc_self ha)]
  · simpa using hdir _
      ⟨b'.1, level b'.2, Diagram.level_mem b'.2, 1, one_pos, 1, one_pos, 0, rfl⟩ h23

/-- **The route of the second strand.**  The ribbons that show the core `i` form a curve through the
feet of the handles, from the box to the box. -/
theorem exists_route {N : ℕ} {c : AttachingMap → ℝ} (hD : V.ShowsBox (cutRadius c) g i w D)
    (hg : V.IsStraight (cutRadius c) g) (hup : ∀ φ ∈ V.region.feet, IsUpright φ)
    {ι : Fin N → AttachingMap} (hι : Function.Injective ι) (hf : ∀ j, ι j ∈ V.region.feet)
    {d : Fin D.graph.coupons} (hd : EqOn (D.plaque d) w unitSquare) :
    ∃ R : Route D.graph N, R.arcs = {r | D.strand r '' Icc 0 1 ⊆ V.coreSet g i} ∧ ∀ j e,
      EqOn (D.plaque (R.foot (j, e))) (V.footSquare (cutRadius c) (ι j) e) unitSquare := by
  have hρ := hg.isCut
  obtain ⟨x₀, p₀, hp₀, hx₀, hw⟩ := hD.exists_mem_cut
  -- the point is drawn only once outside the balls of the cut
  have key : ∀ p ∈ V.region.trace {g i (x₀, 0)},
      (∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (cutRadius c φ e)) → p₀ = p := by
    intro p hp h
    rcases Region.rel_of_mem_trace hx₀ hp with h1 | ⟨φ, hφ, e, v, hv, rfl, rfl⟩
    · exact h1
    · exact absurd ⟨_, mem_ball_zero_iff.2 (norm_invert_lt hρ hφ ((mem_cut.1 hp₀).2 φ hφ e v rfl)),
        rfl⟩ (h φ hφ !e)
  refine hD.shows.exists_route hg hup hι hf (i := i) (x₀ := x₀) ?_ ?_
  · rintro r σ hσ ⟨p, hp, h⟩
    obtain ⟨q, τ, ν, hq, h1, -⟩ := hD.shows.exists_isPicturePoint r σ hσ
    obtain rfl := V.injective_toCube (h1.trans h.symm)
    obtain rfl := key q hp (hq.isFrame hρ (V.mem_region_carrier.1 hp.1.1)).2
    obtain ⟨a, ha, h2⟩ := hw
    have ha' : a ∈ unitSquare := ⟨ha.1, Ioo_subset_Icc_self ha.2⟩
    obtain ⟨-, top, -, -, h3⟩ := D.strand_plaque r d σ a hσ ha'
      (h.symm.trans (h2.symm.trans (hd ha').symm))
    have h4 := ha.2
    rw [h3] at h4
    cases top <;> simp [level] at h4
  · rintro j e top x hx ⟨p, hp, h⟩
    obtain rfl := V.injective_toCube h
    have hx' := Diagram.mem_unitSquare_level hx top
    have hr := hρ.mem _ (hf j) e
    have h1 := (norm_couponSquare_eq_iff (by linarith [hr.1]) e hx').2 ⟨top, rfl⟩
    refine hD.shows.footSquare_notMem _ (hf j) e _ hx' ?_
    rw [footSquare, ← key _ hp ?_]
    · exact hw
    · rintro φ hφ e' ⟨v, hv, h2⟩
      rw [mem_ball_zero_iff] at hv
      obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective φ hφ _ (hf j) e' e v
        (mem_closedBall_zero_iff.2 (hv.trans (hρ.mem φ hφ e').2).le) _
        (mem_closedBall_zero_iff.2 (h1.trans_le hr.2.le)) h2
      exact hv.ne h1

end ShowsBox

end RelativeHandlebody.OneHandlebody

end FurtherNotions

end
