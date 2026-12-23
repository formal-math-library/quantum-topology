/-
How the walls of a foam are turned.
-/
import Canon.Lemmas.FloerLinks.OneLine.Twins
import Canon.Lemmas.FloerLinks.TraceFacets

/-!
# The turn of the walls

Inside a wall no three triangles share an edge, so along the wall over a segment all triangles are
turned as that of the lower collar, against the segment and the height.  An upright side of a wall
therefore rises when the wall goes on along the segment and falls when it goes against it.

* `FloerLinks.OneLine.IsOver.exists_neg_turn`: the turn of a triangle of a wall.
* `FloerLinks.OneLine.IsOver.exists_direction`: the way of a wall from an upright side.
* `FloerLinks.OneLine.false_of_opposite_sides`: two opposite sides of one thickness are all.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.Trace

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- Two points of a wall differ by a vector along the segment and one of height. -/
theorem wallPoint_sub_wallPoint (e : Fin Γ.numEdges) (q q' : ℝ × ℝ) :
    wallPoint (Γ.tail e) (Γ.head e) q - wallPoint (Γ.tail e) (Γ.head e) q' =
      (q.1 - q'.1) • ((Γ.head e - Γ.tail e, 0) : (ℝ × ℝ) × ℝ) +
        (q.2 - q'.2) • ((0, 1) : (ℝ × ℝ) × ℝ) := by
  refine Prod.ext ?_ ?_
  · simp only [wallPoint, AffineMap.lineMap_apply_module, Prod.fst_sub, Prod.fst_add,
      Prod.smul_fst, smul_zero, add_zero]
    module
  · simp [wallPoint]

/-- The vectors along a segment and of height span a plane. -/
theorem exists_det3_wall_ne_zero (e : Fin Γ.numEdges) :
    ∃ w, det3 ((Γ.head e - Γ.tail e, 0) : (ℝ × ℝ) × ℝ) (0, 1) w ≠ 0 := by
  refine ⟨((-(Γ.head e - Γ.tail e).2, (Γ.head e - Γ.tail e).1), 0), fun h => ?_⟩
  simp only [det3, Prod.fst_zero, Prod.snd_zero] at h
  have h1 : (Γ.head e - Γ.tail e).1 = 0 ∧ (Γ.head e - Γ.tail e).2 = 0 := by
    constructor <;> nlinarith [sq_nonneg (Γ.head e - Γ.tail e).1,
      sq_nonneg (Γ.head e - Γ.tail e).2]
  exact Γ.tail_ne_head e (sub_eq_zero.1 (Prod.ext h1.1 h1.2 :
    Γ.head e - Γ.tail e = 0)).symm

/-- There is no binding over an inner point of a segment off the set. -/
theorem not_isBindingPoint_wallPoint (hW : HasWalls U W) {e : Fin Γ.numEdges} {q : ℝ × ℝ}
    (hq : q.1 ∈ Ioo (0 : ℝ) 1) (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∉ U) :
    ¬ IsBindingPoint W.vertex (wallPoint (Γ.tail e) (Γ.head e) q) := by
  rintro ⟨s, θ, hθ, hx, hs⟩
  have hsp : IsSpatial W.vertex := IsSpatial.of_isEmbedded W.embedded
  have hco : ∀ {s' : W.toFoam.Side}, s' ∈ sidesAlong W.vertex s → ∀ k, ∃ q',
      W.vertex s'.1 k = wallPoint (Γ.tail e) (Γ.head e) q' := fun {s'} hs' k =>
    exists_wallPoint_eq hW hq hout (hx ▸ IsSpatial.mem_hull_of_mem_sidesAlong hs'
      ⟨hθ.1.le, hθ.2.le⟩) rfl k
  let f := (Finset.equivFinOfCardEq hs).symm
  refine no_three_pages_in_plane (u := ((Γ.head e - Γ.tail e, 0) : (ℝ × ℝ) × ℝ))
    (v := ((0, 1) : (ℝ × ℝ) × ℝ)) (hsp.edge_ne_zero s)
    (fun i => apexFrom W.vertex (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s))
      (f i).1) (fun i => ?_) ?_ fun i j hij a a' b b' hb hb' he =>
      hsp.halfPlanes_meet (f i).2 (f j).2 (fun e0 => hij (f.injective (Subtype.ext e0))) hθ hb
        hb' he
  · obtain ⟨q', hq'⟩ := hco (f i).2 ((f i).1.2 + 2)
    exact ⟨_, _, by rw [apexFrom, hx, hq', wallPoint_sub_wallPoint]⟩
  · obtain ⟨q₁, h₁⟩ := hco (mem_sidesAlong_self s) (s.2 + 1)
    obtain ⟨q₂, h₂⟩ := hco (mem_sidesAlong_self s) s.2
    exact ⟨_, _, by rw [Triangulation.head, Triangulation.tail, h₁, h₂, wallPoint_sub_wallPoint]⟩

/-- A triangle of a wall is turned as the wall or against it. -/
theorem IsOver.exists_turn (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ w, turnOf W.vertex t w = κ * det3 (Γ.head e - Γ.tail e, 0) (0, 1) w := by
  obtain ⟨q, hq, hout, -, hmem⟩ := h
  choose p hp using exists_wallPoint_eq hW hq.1 hout hmem rfl
  refine ⟨((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) - ((p 1).2 - (p 0).2) * ((p 2).1 - (p 0).1),
    fun h0 => ?_, fun w => ?_⟩
  · obtain ⟨w, hw⟩ := (IsSpatial.of_isEmbedded W.embedded).exists_turnOf_ne_zero t
    refine hw ?_
    rw [turnOf, hp 1, hp 0, hp 2, wallPoint_sub_wallPoint, wallPoint_sub_wallPoint, det3_combine,
      h0, zero_mul]
  · rw [turnOf, hp 1, hp 0, hp 2, wallPoint_sub_wallPoint, wallPoint_sub_wallPoint, det3_combine]

/-- **All triangles of a wall are turned as the lower collar there,** against the segment and the
height. -/
theorem IsOver.exists_neg_turn (hW : HasWalls U W) {t : Fin W.numTriangles} {e : Fin Γ.numEdges}
    (h : IsOver U W t e) : ∃ κ : ℝ, κ < 0 ∧
      ∀ w, turnOf W.vertex t w = κ * det3 (Γ.head e - Γ.tail e, 0) (0, 1) w := by
  obtain ⟨w₀, hw₀⟩ := exists_det3_wall_ne_zero e
  set f : Fin W.numTriangles → Prop := fun u =>
    ∃ κ : ℝ, 0 < κ ∧ ∀ w, turnOf W.vertex u w = κ * det3 (Γ.head e - Γ.tail e, 0) (0, 1) w
  obtain ⟨κ, hκ, hκt⟩ := h.exists_turn hW
  refine ⟨κ, lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hκ, hκt⟩
  obtain ⟨q, hq, hout, hv, hmem⟩ := h
  obtain ⟨z, hz, hzv, hzb⟩ := exists_point_bottomSide (W := W) e hq.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hW.2.1.isOpen_compl.preimage
    (f := fun s : ℝ => AffineMap.lineMap (Γ.tail e) (Γ.head e) s)
    AffineMap.lineMap_continuous).inter isOpen_Ioo) q.1 ⟨hout, hq.1⟩
  rw [Real.ball_eq_Ioo] at hball
  have hlt : ∀ u u', IsOver U W u e → IsOver U W u' e → ∀ x, x ∉ points W.vertex →
      ¬ IsBindingPoint W.vertex x → x ∈ convexHull ℝ (range (W.vertex u)) →
      x ∈ convexHull ℝ (range (W.vertex u')) → f u → f u' := by
    rintro u u' - hu' x hxv hxb hxu hxu' ⟨a, ha, hau⟩
    obtain ⟨b, -, hbu⟩ := hu'.exists_turn hW
    have hc := turn_pos_at (IsSpatial.of_isEmbedded W.embedded) hxv hxb hxu hxu' (c := b / a)
      fun w => by rw [hbu, hau, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    exact ⟨b, by simpa [div_mul_cancel₀ _ ha.ne'] using mul_pos hc ha, hbu⟩
  have hft : f t = f (W.bottomSide e).1 := by
    refine eq_over_interval hW (e := e) (α := q.1 - δ) (β := q.1 + δ) (by linarith) ?_ ?_
      (fun s hs => (hball hs).1) f (fun p hp hpv u u' hu hu' => ?_) (q := q) (q' := (q.1, z))
      ⟨⟨by linarith, by linarith⟩, hq.2⟩ ⟨⟨by linarith, by linarith⟩, hz⟩ hv hzv hmem hzb
    · by_contra hlt0
      exact lt_irrefl (0 : ℝ) (hball (show (0 : ℝ) ∈ Ioo (q.1 - δ) (q.1 + δ) from
        ⟨not_le.1 hlt0, by linarith [hq.1.1]⟩)).2.1
    · by_contra hlt1
      exact lt_irrefl (1 : ℝ) (hball (show (1 : ℝ) ∈ Ioo (q.1 - δ) (q.1 + δ) from
        ⟨by linarith [hq.1.2], not_le.1 hlt1⟩)).2.2
    · have ho : ∀ u, wallPoint (Γ.tail e) (Γ.head e) p ∈ convexHull ℝ (range (W.vertex u)) →
          IsOver U W u e := fun u hu => ⟨p, ⟨(hball hp.1).2, hp.2⟩, (hball hp.1).1, hpv, hu⟩
      have hxv : wallPoint (Γ.tail e) (Γ.head e) p ∉ points W.vertex := fun hm => by
        obtain ⟨⟨u₀, k⟩, -, hk⟩ := Finset.mem_image.1 hm
        exact hpv u₀ k hk.symm
      have hb := not_isBindingPoint_wallPoint hW (hball hp.1).2 (hball hp.1).1 (q := p)
      exact propext ⟨hlt u u' (ho u hu) (ho u' hu') _ hxv hb hu hu',
        hlt u' u (ho u' hu') (ho u hu) _ hxv hb hu' hu⟩
  obtain ⟨a, ha, hat⟩ : f (W.bottomSide e).1 := hft ▸ ⟨κ, hpos, hκt⟩
  obtain ⟨hA, hB, -⟩ := W.bottomSide_spec e
  obtain ⟨k, hk⟩ := (exists_height_mem (W := W) (W.bottomSide e).1).1
  have hk2 : k = (W.bottomSide e).2 + 2 := by
    rcases (show k = (W.bottomSide e).2 ∨ k = (W.bottomSide e).2 + 1 ∨
      k = (W.bottomSide e).2 + 2 by omega) with rfl | rfl | rfl
    · exact absurd (congrArg Prod.snd hA) (ne_of_gt hk)
    · exact absurd (congrArg Prod.snd hB) (ne_of_gt hk)
    · rfl
  obtain ⟨qc, hqc⟩ := exists_wallPoint_eq hW hq.1 hout hzb (x := _) rfl k
  have hz0 : 0 < qc.2 := by simpa [hqc, wallPoint] using hk
  have ew := turnOf_side (V := W.vertex) (W.bottomSide e) 0 w₀
  rw [zero_smul, add_zero, hat, apexFrom, ← hk2, hqc, hA, hB,
    show ((Γ.head e, (0 : ℝ)) : (ℝ × ℝ) × ℝ) = wallPoint (Γ.tail e) (Γ.head e) (1, 0) from
      Prod.ext (AffineMap.lineMap_apply_one _ _).symm rfl,
    show ((Γ.tail e, (0 : ℝ)) : (ℝ × ℝ) × ℝ) = wallPoint (Γ.tail e) (Γ.head e) (0, 0) from
      Prod.ext (AffineMap.lineMap_apply_zero _ _).symm rfl,
    wallPoint_sub_wallPoint, wallPoint_sub_wallPoint, det3_combine] at ew
  have := mul_right_cancel₀ hw₀ ew
  simp only at this
  linarith

/-- **The way of a wall from an upright side:** it goes on along the segment from a rising side and
against it from a falling one. -/
theorem IsOver.exists_direction (hW : HasWalls U W) {s : W.toFoam.Side} {e : Fin Γ.numEdges}
    (h : IsOver U W s.1 e) {p : ℝ × ℝ} (ha : (tail W.vertex s).1 = p)
    (hb : (head W.vertex s).1 = p) :
    ∃ c : ℝ, (W.vertex s.1 (s.2 + 2)).1 - p = c • (Γ.head e - Γ.tail e) ∧
      0 < ((head W.vertex s).2 - (tail W.vertex s).2) * c ∧
      (Γ.tail e = p → 0 < c) ∧ (Γ.head e = p → c < 0) := by
  obtain ⟨κ, hκ, hκs⟩ := h.exists_neg_turn hW
  obtain ⟨w₀, hw₀⟩ := exists_det3_wall_ne_zero e
  obtain ⟨q, hq, hout, -, hmem⟩ := h
  obtain ⟨ql, hl⟩ := exists_wallPoint_eq hW hq.1 hout hmem rfl (s.2 + 2)
  obtain ⟨qs, hs⟩ := exists_wallPoint_eq hW hq.1 hout hmem rfl s.2
  have hd : (W.vertex s.1 (s.2 + 2)).1 - p = (ql.1 - qs.1) • (Γ.head e - Γ.tail e) := by
    have := congrArg Prod.fst (wallPoint_sub_wallPoint e ql qs)
    rw [← hl, ← hs, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_zero,
      add_zero] at this
    rw [← ha]
    exact this
  have hseg := fst_mem_segment_of_upright (show s.2 ≠ s.2 + 1 by omega)
    (show s.2 ≠ s.2 + 2 by omega) (show s.2 + 1 ≠ s.2 + 2 by omega) ha hb hmem
  rw [segment_eq_image'] at hseg
  obtain ⟨ρ, hρ, hρq⟩ := hseg
  simp only [hd, wallPoint] at hρq
  refine ⟨ql.1 - qs.1, hd, ?_, fun he => ?_, fun he => ?_⟩
  · have hD : head W.vertex s - tail W.vertex s =
        (0 : ℝ) • ((Γ.head e - Γ.tail e, 0) : (ℝ × ℝ) × ℝ) +
          ((head W.vertex s).2 - (tail W.vertex s).2) • ((0, 1) : (ℝ × ℝ) × ℝ) :=
      Prod.ext (by simp [Prod.fst_sub, ha, hb]) (by simp)
    have ew := turnOf_side (V := W.vertex) s 0 w₀
    rw [zero_smul, add_zero, hκs, apexFrom, hl, hD, show tail W.vertex s = _ from hs,
      wallPoint_sub_wallPoint, det3_combine] at ew
    have := mul_right_cancel₀ hw₀ ew
    rw [show tail W.vertex s = _ from hs]
    linarith
  all_goals rw [AffineMap.lineMap_apply_module'] at hρq
  · rw [he] at hρq
    have : (ρ * (ql.1 - qs.1) - q.1) • (Γ.head e - p) = 0 := by
      linear_combination (norm := module) hρq
    have := (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun h' =>
      Γ.tail_ne_head e (he.trans h'.symm))
    by_contra hc
    nlinarith [hρ.1, hq.1.1]
  · rw [he] at hρq
    have : (ρ * (ql.1 - qs.1) - (q.1 - 1)) • (p - Γ.tail e) = 0 := by
      linear_combination (norm := module) hρq
    have := (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun h' =>
      Γ.tail_ne_head e (h'.symm.trans he.symm))
    by_contra hc
    nlinarith [hρ.1, hq.1.2]

/-- Along an edge two sides of equal thickness that go opposite ways leave no room for a third. -/
theorem false_of_opposite_sides {z₁ z₂ s : W.toFoam.Side}
    (h₂ : edge W.vertex z₂ = edge W.vertex z₁) (h₃ : edge W.vertex s = edge W.vertex z₁)
    (hne₁ : z₁ ≠ z₂) (hne₂ : z₁ ≠ s) (hne₃ : z₂ ≠ s)
    (hth : W.thickness (W.toFoam.facet z₁.1) = W.thickness (W.toFoam.facet z₂.1))
    (hopp : tail W.vertex z₂ = head W.vertex z₁) : False := by
  classical
  have hopp' : tail W.vertex z₁ ≠ tail W.vertex z₂ := by
    rw [hopp]; exact Foam.tail_ne_head z₁
  have hcard : ({z₁, z₂, s} : Finset W.toFoam.Side).card = 3 :=
    Finset.card_eq_three.2 ⟨z₁, z₂, s, hne₁, hne₂, hne₃, rfl⟩
  have hset : sidesAlong W.vertex z₁ = {z₁, z₂, s} := by
    refine (Finset.eq_of_subset_of_card_le (fun w hw => Foam.mem_sidesAlong.2 ?_)
      ((W.sides_le z₁).trans hcard.ge)).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [rfl, h₂, h₃]
  have hbind : ∀ x, edge W.vertex x = edge W.vertex z₁ → IsBinding W.vertex x := fun x hx => by
    show (sidesAlong W.vertex x).card = 3
    rw [show sidesAlong W.vertex x = sidesAlong W.vertex z₁ from
      Finset.ext fun w => by simp only [Foam.mem_sidesAlong, hx], hset, hcard]
  obtain ⟨x, hxt, hx⟩ : ∃ x, IsThick W.vertex W.prev x ∧ edge W.vertex x = edge W.vertex z₁ := by
    obtain ⟨he₁, -, -⟩ := W.prev_of_binding z₁ (hbind _ rfl)
    obtain ⟨he₂, -, -⟩ := W.prev_of_binding _ (hbind _ he₁)
    rcases W.exists_thick z₁ (hbind _ rfl) with h' | h' | h'
    exacts [⟨_, h', rfl⟩, ⟨_, h', he₁⟩, ⟨_, h', he₂.trans he₁⟩]
  obtain ⟨-, hx₁, hx₂⟩ := id hxt
  obtain ⟨he₁, hn₁, hx₃⟩ := W.prev_of_binding x (hbind x hx)
  obtain ⟨he₂, hn₂, -⟩ := W.prev_of_binding _ (hbind _ (he₁.trans hx))
  have hn₃ : W.prev (W.prev x) ≠ x := fun h' => by rw [h'] at hx₃; exact hn₁ hx₃
  have hmem : ∀ y, edge W.vertex y = edge W.vertex x → y = z₁ ∨ y = z₂ ∨ y = s := fun y hy => by
    have : y ∈ sidesAlong W.vertex z₁ := Foam.mem_sidesAlong.2 (hy.trans hx)
    rwa [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at this
  -- the thin sides start at one point, so the thick one is one of the opposite ones
  have hthin : tail W.vertex (W.prev x) = tail W.vertex (W.prev (W.prev x)) := by
    rcases Foam.ends_of_edge_eq he₁ with ⟨a, -⟩ | ⟨a, -⟩
    · exact absurd a hx₁
    rcases Foam.ends_of_edge_eq (he₂.trans he₁) with ⟨b, -⟩ | ⟨b, -⟩
    · exact absurd b hx₂
    rw [a, b]
  have hflow : W.thickness (W.toFoam.facet x.1) = W.thickness (W.toFoam.facet (W.prev x).1) +
      W.thickness (W.toFoam.facet (W.prev (W.prev x)).1) := W.flow x hxt
  have hpos := W.thickness_pos (W.toFoam.facet s.1)
  rcases hmem x rfl with rfl | rfl | rfl <;>
    rcases hmem _ he₁ with e₁ | e₁ | e₁ <;>
      rcases hmem _ (he₂.trans he₁) with e₂ | e₂ | e₂ <;>
        first
          | exact absurd e₁ hn₁
          | exact absurd e₂ hn₃
          | exact absurd (e₂.trans e₁.symm) hn₂
          | (rw [e₂, e₁] at hflow; omega)
          | (rw [e₂, e₁] at hthin; first | exact hopp' hthin | exact hopp' hthin.symm)

end FloerLinks.OneLine
