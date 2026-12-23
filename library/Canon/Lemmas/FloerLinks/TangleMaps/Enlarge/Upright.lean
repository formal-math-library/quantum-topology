/-
The walls and the piece of a foam along upright lines on the rim.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Frame
import Canon.Lemmas.FloerLinks.OneLine.Contacts
import Canon.Lemmas.FloerLinks.OneLine.Turns

/-!
# Upright lines on the rim

In a foam with walls outside a disc, over a point of the rim at which one segment leaves the disc
from one inside, each upright edge lies in one triangle of the walls, on the side of that segment,
and beside it in the piece; over other points of the walls the piece has no vertex.

* `FloerLinks.TangleMaps.WallFrame.wall_side`: an upright side of the walls.
* `FloerLinks.TangleMaps.WallFrame.exists_local_upright`: the piece reaches over the whole line.
* `FloerLinks.TangleMaps.WallFrame.existsUnique_wall`: one wall along an upright side.
* `FloerLinks.TangleMaps.WallFrame.fst_ne_of_isLocal`: the piece stays off other points.
* `FloerLinks.TangleMaps.WallFrame.wall_at`: a triangle of the walls at a point of the rim.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

namespace WallFrame

variable (h : WallFrame U W ε ε')

include h

/-- The lower web on the rim. -/
theorem isArcEnd : IsArcEnd U Γ :=
  ⟨h.rim.clear, h.rim.not_isVertex⟩

/-- A segment that leaves the set has one thickness in both webs. -/
theorem thickness_eq {e : Fin Γ.numEdges} {e' : Fin Γ'.numEdges}
    (he : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (ht : Γ'.tail e' = Γ.tail e) (hh : Γ'.head e' = Γ.head e) :
    Γ'.thickness e' = Γ.thickness e := by
  obtain ⟨t, ho, -⟩ := exists_isOver_mem h.walls h.strict h.isArcEnd he (x := (Γ.tail e, 0))
    (left_mem_segment ℝ _ _) ⟨le_rfl, zero_le_one⟩
  rw [← thickness_of_isOver h.walls ho, ho.facet_top h.walls ht hh]
  exact (W.topSide_spec e').2.2.symm

/-- Over a segment that leaves the set the walls are turned as the collar below. -/
theorem sameTurn_bottom {t : Fin W.numTriangles} {e : Fin Γ.numEdges} (ht : IsOver U W t e) :
    Trace.SameTurn W.vertex W.vertex t (W.bottomSide e).1 := by
  obtain ⟨q, hq, hout, -, -⟩ := id ht
  obtain ⟨z, hz, hzv, hzb⟩ := exists_point_bottomSide (W := W) e hq.1
  obtain ⟨a, ha, hat⟩ := ht.exists_neg_turn h.walls
  obtain ⟨b, hb, hbt⟩ :=
    (show IsOver U W (W.bottomSide e).1 e from
      ⟨(q.1, z), ⟨hq.1, hz⟩, hout, hzv, hzb⟩).exists_neg_turn h.walls
  intro w
  rw [hat w, hbt w]
  constructor <;> intro hw <;>
    exact mul_pos_of_neg_of_neg ‹_› (by rcases mul_pos_iff.1 hw with h' | h' <;> linarith [h'.1])

/-- Over the outer end of an inner segment a triangle of the walls lies over the one segment that
leaves. -/
theorem isOver_eq {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges} (hpe : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (hin : (innerAt U Γ p).Nonempty)
    {t : Fin W.numTriangles} {g : Fin Γ.numEdges} (ht : IsOver U W t g)
    (hpg : p ∈ segment ℝ (Γ.tail g) (Γ.head g)) : g = e := by
  classical
  obtain ⟨f, hf⟩ := hin
  obtain ⟨hgt, -, hall⟩ := innerAt_outer h.isArcEnd hp hf (ht.outer h.walls) hpg
  rw [hall] at hpe
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpe
  refine (hpe.resolve_right fun hef => ?_).symm
  subst hef
  exact hout.elim (· (Finset.mem_filter.1 hf).2.1) (· (Finset.mem_filter.1 hf).2.2)

/-- Along an upright side of the walls over an end in the set: it rises at a tail, falls at a
head, and its triangle is as thick as the segment. -/
theorem wall_side {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {s : W.toFoam.Side} (hs : ¬ IsLocal U W s.1)
    (ha : (tail W.vertex s).1 = p) (hb : (head W.vertex s).1 = p) :
    (Γ.tail e = p → (tail W.vertex s).2 < (head W.vertex s).2) ∧
      (Γ.head e = p → (head W.vertex s).2 < (tail W.vertex s).2) ∧
      W.thickness (W.toFoam.facet s.1) = Γ.thickness e := by
  obtain ⟨g, hg, hpg⟩ := exists_isOver_segment h.walls h.strict (exists_of_not_isLocal hs)
    (subset_convexHull ℝ _ (mem_range_self s.2))
  rw [show (W.vertex s.1 s.2).1 = p from ha] at hpg
  obtain rfl := h.isOver_eq hp he hout hin hg hpg
  obtain ⟨c, -, hc, hct, hch⟩ := hg.exists_direction h.walls ha hb
  refine ⟨fun ht => ?_, fun hh => ?_, thickness_of_isOver h.walls hg⟩
  · linarith [pos_of_mul_pos_left hc (hct ht).le]
  · by_contra hle
    nlinarith [hch hh, mul_nonpos_iff.2 (Or.inl ⟨sub_nonneg.2 (not_lt.1 hle), (hch hh).le⟩)]

/-- Over the outer end of an inner segment a triangle of the walls goes on only towards the segment
that leaves. -/
theorem exists_nonneg_combination {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {t : Fin W.numTriangles} (ht : IsOver U W t e)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range (W.vertex t))) (hx₁ : x.1 = p) (k : Fin 3) :
    ∃ c : ℝ, 0 ≤ c ∧ (W.vertex t k).1 - p = c • (Γ.segmentMiddle e - p) := by
  classical
  obtain ⟨a, hap, hseg, hends⟩ := segment_eq_from_end he
  obtain ⟨f, hf⟩ := hin
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := hseg ▸ left_mem_segment ℝ _ _
  obtain ⟨-, -, hall⟩ := innerAt_outer h.isArcEnd hp hf hout hpe
  obtain ⟨q, hq, hqout, -, hmem⟩ := id ht
  obtain ⟨qk, hk⟩ := exists_wallPoint_eq h.walls hq.1 hqout hmem rfl k
  have hmid : Γ.segmentMiddle e - p = (1 / 2 : ℝ) • (a - p) := by
    rcases Set.pair_eq_pair_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [PlaneWeb.segmentMiddle, h₁, h₂] <;> module
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (W.vertex t k).1 - p = r • (a - p) := by
    rw [hk]
    rcases Set.pair_eq_pair_iff.1 hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨qk.1, by simp only [wallPoint, AffineMap.lineMap_apply_module, h₁, h₂]; module⟩
    · exact ⟨1 - qk.1, by simp only [wallPoint, AffineMap.lineMap_apply_module, h₁, h₂]; module⟩
  refine ⟨2 * r, ?_, by rw [hr, hmid, smul_smul]; congr 1; ring⟩
  by_contra hneg
  have hr0 : r < 0 := by linarith
  set y : ℝ → ℝ × ℝ := fun δ => p + δ • ((W.vertex t k).1 - p) with hy
  have hyinj : Function.Injective y := fun u v huv =>
    smul_left_injective ℝ (show (W.vertex t k).1 - p ≠ 0 by
      rw [hr]; exact smul_ne_zero hr0.ne (sub_ne_zero.2 hap)) (add_left_cancel huv)
  have hyw : ∀ δ ∈ Icc (0 : ℝ) 1, y δ ∈ FoamCat.webSupport Γ \ interior U := fun δ hδ => by
    have := (h.walls.2.2.1 t (ht.leaves h.walls) ((convex_convexHull ℝ _).add_smul_sub_mem hx
      (subset_convexHull ℝ _ (mem_range_self k)) hδ)).1
    rwa [show (x + δ • (W.vertex t k - x)).1 = y δ by
      simp only [hy, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, hx₁]] at this
  set C := ⋃ g ∈ {g | p ∉ segment ℝ (Γ.tail g) (Γ.head g)}, segment ℝ (Γ.tail g) (Γ.head g)
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun g _ => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
  have hpC : y 0 ∉ C := by simp [C, hy]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((show Continuous y by
    simp only [hy]; fun_prop).continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hpC))
  obtain ⟨u, ⟨hu₀, huδ⟩, hugood⟩ := ((Ioo_infinite (lt_min hδ one_pos)).sdiff
    ((Set.finite_range fun x : Fin Γ.numEdges × Bool =>
      bif x.2 then Γ.tail x.1 else Γ.head x.1).preimage hyinj.injOn)).nonempty
  obtain ⟨hsupp, hint⟩ := hyw u ⟨hu₀.le, (huδ.trans_le (min_le_right _ _)).le⟩
  obtain ⟨g, hg⟩ := mem_iUnion.1 hsupp
  have hpg : p ∈ segment ℝ (Γ.tail g) (Γ.head g) := by
    by_contra hpg
    exact hball (show u ∈ Metric.ball (0 : ℝ) δ by
      simp [abs_of_pos hu₀, huδ.trans_le (min_le_left _ _)]) (mem_biUnion (x := g) hpg hg)
  have hge : g ≠ e := fun hge => by
    rw [hge, hseg, segment_eq_image'] at hg
    obtain ⟨ρ, hρ, hρe⟩ := hg
    have h0 : (ρ - u * r) • (a - p) = 0 := by
      simp only [hy, hr] at hρe
      linear_combination (norm := module) hρe
    nlinarith [(smul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hap), hρ.1, mul_neg_of_pos_of_neg
      hu₀ hr0]
  have hgt : g ∈ Γ.segmentsThrough p :=
    PlaneWeb.mem_segmentsThrough.2 ((Γ.meet g e hge ⟨hpg, hpe⟩).1.imp Eq.symm fun h' => h'.symm)
  rw [hall] at hgt
  simp only [Finset.mem_insert, Finset.mem_singleton] at hgt
  obtain rfl := hgt.resolve_left hge
  obtain ⟨-, hgin⟩ := Finset.mem_filter.1 hf
  exact hint (h.strict.openSegment_subset hgin.1 hgin.2 (Γ.tail_ne_head g)
    (mem_openSegment_of_ne_left_right (fun h' => hugood ⟨(g, true), h'⟩)
      (fun h' => hugood ⟨(g, false), h'⟩) hg))

/-- Over the outer end of an inner segment the piece has upright sides all the way. -/
theorem exists_local_upright {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ t i j, IsLocal U W t ∧ (W.vertex t i).1 = p ∧ (W.vertex t j).1 = p ∧
      (W.vertex t i).2 < (W.vertex t j).2 ∧
      z ∈ Icc (W.vertex t i).2 (W.vertex t j).2 := by
  classical
  set K := ⋃ x ∈ {x : Fin W.numTriangles × Fin 3 × Fin 3 | IsLocal U W x.1 ∧
      (W.vertex x.1 x.2.1).1 = p ∧ (W.vertex x.1 x.2.2).1 = p ∧
      (W.vertex x.1 x.2.1).2 < (W.vertex x.1 x.2.2).2},
    Icc (W.vertex x.1 x.2.1).2 (W.vertex x.1 x.2.2).2
  suffices hzK : z ∈ K by
    obtain ⟨⟨t, i, j⟩, ⟨h₁, h₂, h₃, h₄⟩, hzt⟩ := mem_iUnion₂.1 hzK
    exact ⟨t, i, j, h₁, h₂, h₃, h₄, hzt⟩
  have hK : IsClosed K := (Set.toFinite _).isClosed_biUnion fun _ _ => isClosed_Icc
  set F := Set.range fun x : Fin W.numTriangles × Fin 3 => (W.vertex x.1 x.2).2
  have hdense : z ∈ closure (Ioo (0 : ℝ) 1 \ F) := by
    rw [← closure_Ioo (zero_ne_one (α := ℝ))] at hz
    refine closure_minimal (fun u hu => mem_closure_iff_nhds.2 fun N hN => ?_) isClosed_closure hz
    have hF : F.Finite := Set.finite_range _
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨v, hv, hvF⟩ := ((Ioo_infinite (show max 0 (u - δ) < min 1 (u + δ) from
      lt_min (max_lt one_pos (by linarith [hu.2])) (max_lt (by linarith [hu.1])
        (by linarith)))).sdiff hF).nonempty
    exact ⟨v, hball (by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hv.1,
      hv.2.trans_le (min_le_right _ _)⟩), ⟨(le_max_left _ _).trans_lt hv.1,
      hv.2.trans_le (min_le_left _ _)⟩, hvF⟩
  refine closure_minimal (fun u hu => ?_) hK hdense
  obtain ⟨a, hap, hseg, -⟩ := segment_eq_from_end he
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := hseg ▸ left_mem_segment ℝ _ _
  obtain ⟨t, ht, hmem, -⟩ := exists_isOver_towards h.walls h.strict h.isArcEnd hout hpe hpe
    (z := u) (Ioo_subset_Icc_self hu.1)
  have htl : ¬ IsLocal U W t := ht.not_isLocal h.walls
  choose c hc0 hc using h.exists_nonneg_combination hp he hout hin ht hmem rfl
  obtain ⟨w, hw0, hw1, hwx⟩ := (Trace.mem_hull_iff t _).1 hmem
  simp only [Trace.comb] at hwx
  have hm : Γ.segmentMiddle e - p ≠ 0 := sub_ne_zero.2 fun h' => by
    rcases PlaneWeb.mem_segmentsThrough.1 he with h'' | h''
    exacts [(Γ.segmentMiddle_ne e).1 (h'.trans h''.symm),
      (Γ.segmentMiddle_ne e).2 (h'.trans h''.symm)]
  have hzero : ∀ k, w k = 0 ∨ (W.vertex t k).1 = p := fun k => by
    have hsum : (∑ m, w m * c m) • (Γ.segmentMiddle e - p) = 0 := by
      rw [Finset.sum_smul, Finset.sum_congr rfl fun m _ => show (w m * c m) •
        (Γ.segmentMiddle e - p) = w m • (W.vertex t m).1 - w m • p by
          rw [mul_smul, ← hc m, smul_sub]]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
      have := congrArg Prod.fst hwx
      simp only [Prod.fst_sum, Prod.smul_fst] at this
      rw [this, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (hw0 m) (hc0 m)).1
      ((smul_eq_zero.1 hsum).resolve_right hm) k (Finset.mem_univ k)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 (by rw [hc k, h0, zero_smul]))
  have hsnd : ∑ m, w m * (W.vertex t m).2 = u := by
    simpa [Prod.snd_sum] using congrArg Prod.snd hwx
  -- the triangle has two vertices over the point, one below and one above
  have hside : ∀ σ : ℝ, σ ≠ 0 →
      ∃ m, (W.vertex t m).1 = p ∧ 0 < σ * ((W.vertex t m).2 - u) := fun σ hσ => by
    by_contra hno
    push Not at hno
    have hsum : ∑ m, w m * (σ * ((W.vertex t m).2 - u)) = 0 := by
      rw [Finset.sum_congr rfl fun m _ => show w m * (σ * ((W.vertex t m).2 - u)) =
          σ * (w m * (W.vertex t m).2) - σ * u * w m by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hsnd]
      ring
    have hw : ∀ m, w m = 0 := fun m => by
      have h0 := (Finset.sum_eq_zero_iff_of_nonpos fun m _ => by
        rcases hzero m with h0 | h0
        · simp [h0]
        · exact mul_nonpos_of_nonneg_of_nonpos (hw0 m) (hno m h0)).1 hsum m (Finset.mem_univ m)
      exact (mul_eq_zero.1 h0).resolve_right
        (mul_ne_zero hσ (sub_ne_zero.2 fun h' => hu.2 ⟨(t, m), h'⟩))
    simp [hw] at hw1
  obtain ⟨i, hi, hiu⟩ := hside (-1) (by norm_num)
  obtain ⟨j, hj, huj⟩ := hside 1 one_ne_zero
  replace hiu : (W.vertex t i).2 < u := by linarith
  replace huj : u < (W.vertex t j).2 := by linarith
  obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t)
    (show i ≠ j from fun h' => by subst h'; exact lt_irrefl _ (hiu.trans huj))
  set s : W.toFoam.Side := (t, k)
  obtain ⟨hka, hkb⟩ : (tail W.vertex s).1 = p ∧ (head W.vertex s).1 = p := by
    rcases Sym2.eq_iff.1 hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact ⟨h₁ ▸ by assumption, h₂ ▸ by assumption⟩
  obtain ⟨s', hs', hne⟩ : ∃ s' ∈ sidesAlong W.vertex s, s' ≠ s := by
    by_contra hall
    push Not at hall
    have h1 : sidesAlong W.vertex s = {s} := Finset.eq_singleton_iff_unique_mem.2
      ⟨Trace.mem_sidesAlong_self s, hall⟩
    rcases W.boundary_mem_planes s (show (sidesAlong W.vertex s).card = 1 by
      rw [h1, Finset.card_singleton]) with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
      rcases Sym2.eq_iff.1 hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        linarith [show (tail W.vertex s).2 = _ from congrArg Prod.snd h₁,
          show (head W.vertex s).2 = _ from congrArg Prod.snd h₂]
  have hedge : edge W.vertex s' = edge W.vertex s := Foam.mem_sidesAlong.1 hs'
  have hloc : IsLocal U W s'.1 := by
    by_contra hl
    exact hne (wall_unique h.walls h.strict h.isArcEnd htl hl hka hkb hp hin hedge)
  rw [hk] at hedge
  have hrange : ∀ v ∈ edge W.vertex s', v ∈ range (W.vertex s'.1) := fun v hv => by
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨i', hi'⟩ := hrange (W.vertex t i) (hedge ▸ Sym2.mem_mk_left _ _)
  obtain ⟨j', hj'⟩ := hrange (W.vertex t j) (hedge ▸ Sym2.mem_mk_right _ _)
  refine mem_biUnion (x := (s'.1, i', j')) ?_ ?_
  · exact ⟨hloc, hi' ▸ hi, hj' ▸ hj, by rw [hi', hj']; exact hiu.trans huj⟩
  · simp only [hi', hj']
    exact ⟨hiu.le, huj.le⟩

/-- Along an upright side, of the piece or of the walls, over the outer end of an inner segment
there is exactly one triangle of the walls. -/
theorem existsUnique_wall {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {s : W.toFoam.Side}
    (ha : (tail W.vertex s).1 = p) (hb : (head W.vertex s).1 = p) :
    ∃! t, ¬ IsLocal U W t ∧ tail W.vertex s ∈ range (W.vertex t) ∧
      head W.vertex s ∈ range (W.vertex t) := by
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 he with h' | h' <;> rw [← h']
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  obtain ⟨t, ht, hti, htj, -⟩ := exists_wall_upright h.walls h.strict h.isArcEnd hout hpe hpe
    (t₀ := s.1) (i := s.2) (j := s.2 + 1) (by omega) ha hb
  refine ⟨t, ⟨ht.not_isLocal h.walls, hti, htj⟩, fun t' ⟨ht', ⟨i', hi'⟩, ⟨j', hj'⟩⟩ => ?_⟩
  obtain ⟨i, hi⟩ := hti
  obtain ⟨j, hj⟩ := htj
  exact (eq_of_walls_upright h.walls h.strict h.isArcEnd hp hin (ht.leaves h.walls)
    (exists_of_not_isLocal ht')
    (show i ≠ j from fun hij => Foam.tail_ne_head s (hi.symm.trans ((congrArg _ hij).trans hj)))
    (by rw [hi]; exact ha) (by rw [hj]; exact hb) (hi'.trans hi.symm) (hj'.trans hj.symm)).symm

/-- Over a point of the walls in the set that is no end of an inner segment the piece has no
vertex. -/
theorem fst_ne_of_isLocal {p : ℝ × ℝ} (hp : p ∈ U) (hsupp : p ∈ webSupport Γ)
    (hint : p ∉ interior U) (hnone : innerAt U Γ p = ∅) {t : Fin W.numTriangles}
    (ht : IsLocal U W t) (i : Fin 3) : (W.vertex t i).1 ≠ p := by
  classical
  intro hip
  have hW := h.walls
  have hsp : Trace.IsSpatial W.vertex := Trace.IsSpatial.of_isEmbedded W.embedded
  obtain ⟨g, hpg⟩ := mem_iUnion.1 hsupp
  have hg : Γ.tail g ∉ U ∨ Γ.head g ∉ U := by
    by_contra hing
    rw [not_or, not_not, not_not] at hing
    by_cases hend : g ∈ Γ.segmentsThrough p
    · have : g ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨hend, hing⟩
      rw [hnone] at this
      exact absurd this (Finset.notMem_empty g)
    · exact hint (h.strict.openSegment_subset hing.1 hing.2 (Γ.tail_ne_head g)
        (mem_openSegment_of_ne_left_right
          (fun h' => hend (PlaneWeb.mem_segmentsThrough.2 (Or.inl h')))
          (fun h' => hend (PlaneWeb.mem_segmentsThrough.2 (Or.inr h'))) hpg))
  obtain ⟨t', ho, hmem⟩ := exists_isOver_mem hW h.strict h.isArcEnd hg (x := W.vertex t i)
    (by rw [hip]; exact hpg) (W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩))
  obtain ⟨s, z, hs, hz, he, hxz⟩ := exists_mixed_sides hW h.strict ht (ho.not_isLocal hW)
    (subset_convexHull ℝ _ (mem_range_self i)) hmem
  rw [hip] at hxz
  have hzU : (tail W.vertex z).1 ∈ U ∧ (head W.vertex z).1 ∈ U := by
    rcases Foam.ends_of_edge_eq he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] <;>
      exact ⟨hs _, hs _⟩
  obtain ⟨hzb, -, -⟩ := wall_upright hW h.strict hz hzU.1 hzU.2
  obtain ⟨z₁, z₂, e₁, e₂, hne12, h₁, h₂, ho₁, ho₂, hp₁, hp₂⟩ :=
    two_walls hW h.strict h.isArcEnd hxz.symm (hzb.trans hxz.symm) hp hint hsupp hnone
  have hzp : ∀ v ∈ edge W.vertex z, v.1 = p := fun v hv => by
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [hxz.symm, hzb.trans hxz.symm]
  have hover : ∀ {x : W.toFoam.Side}, edge W.vertex x = edge W.vertex z →
      (tail W.vertex x).1 = p ∧ (head W.vertex x).1 = p := fun {x} hx =>
    ⟨hzp _ (hx ▸ Sym2.mem_mk_left _ _), hzp _ (hx ▸ Sym2.mem_mk_right _ _)⟩
  obtain ⟨ha₁, hb₁⟩ := hover h₁
  obtain ⟨ha₂, hb₂⟩ := hover h₂
  obtain ⟨c₁, hd₁, hc₁, hct₁, hch₁⟩ := ho₁.exists_direction hW ha₁ hb₁
  obtain ⟨c₂, hd₂, hc₂, hct₂, hch₂⟩ := ho₂.exists_direction hW ha₂ hb₂
  -- the two walls are as thick and go round the edge in opposite ways
  have hmain : (Γ.thickness e₂ = Γ.thickness e₁) ∧ tail W.vertex z₂ = head W.vertex z₁ := by
    have hflip : ∀ (_ : c₁ * c₂ < 0), tail W.vertex z₂ = head W.vertex z₁ := fun hc => by
      rcases Foam.ends_of_edge_eq (h₂.trans h₁.symm) with ⟨a, b⟩ | ⟨a, -⟩
      · rw [a, b] at hc₂
        nlinarith [mul_pos hc₁ hc₂, sq_nonneg ((head W.vertex z₁).2 - (tail W.vertex z₁).2),
          mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg ((head W.vertex z₁).2 - (tail W.vertex z₁).2),
            hc.le⟩)]
      · exact a
    by_cases he12 : e₁ = e₂
    · subst he12
      refine ⟨rfl, hflip (not_le.1 fun hcc => ?_)⟩
      have hn₁ : c₁ ≠ 0 := fun h' => by rw [h', mul_zero] at hc₁; exact lt_irrefl _ hc₁
      have hn₂ : c₂ ≠ 0 := fun h' => by rw [h', mul_zero] at hc₂; exact lt_irrefl _ hc₂
      have hb2 : 0 ≤ c₁ / c₂ := by
        rw [show c₁ / c₂ = c₁ * c₂ / (c₂ * c₂) by field_simp]
        exact div_nonneg hcc (mul_self_nonneg c₂)
      set x₀ := tail W.vertex z₁ + (1 / 2 : ℝ) • (head W.vertex z₁ - tail W.vertex z₁) with hx₀
      have hΔ : (head W.vertex z₁).2 - (tail W.vertex z₁).2 ≠ 0 := fun h' => by
        rw [h', zero_mul] at hc₁; exact lt_irrefl _ hc₁
      refine one_ne_zero (hsp.halfPlanes_meet (Trace.mem_sidesAlong_self z₁)
        (Foam.mem_sidesAlong.2 (h₂.trans h₁.symm)) hne12 (θ := 1 / 2) (by norm_num) (a₁ := 0)
        (a₂ := ((Trace.apexFrom W.vertex x₀ z₁).2 - c₁ / c₂ *
          (Trace.apexFrom W.vertex x₀ z₂).2) / ((head W.vertex z₁).2 - (tail W.vertex z₁).2))
        (b₁ := 1) zero_le_one hb2 ?_)
      have hx₁ : x₀.1 = p := by
        simp only [hx₀, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, ha₁, hb₁]
        module
      refine Prod.ext ?_ ?_
      · simp only [← hx₀, Trace.apexFrom, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, ha₁, hb₁, hx₁,
          hd₁, hd₂, sub_self, smul_zero, zero_add, one_smul, smul_smul, div_mul_cancel₀ _ hn₂]
      · simp only [← hx₀, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [div_mul_cancel₀ _ hΔ]
        ring
    · obtain ⟨hm₁, hm₂⟩ := Γ.meet e₁ e₂ he12 ⟨hp₁, hp₂⟩
      have ht₁ : e₁ ∈ Γ.segmentsThrough p :=
        PlaneWeb.mem_segmentsThrough.2 (hm₁.imp Eq.symm fun h' => Eq.symm h')
      have ht₂ : e₂ ∈ Γ.segmentsThrough p :=
        PlaneWeb.mem_segmentsThrough.2 (hm₂.imp Eq.symm fun h' => Eq.symm h')
      have hcard : (Γ.segmentsThrough p).card = 2 := by
        have hdeg := Γ.degree p ((PlaneWeb.mem_segmentsThrough.1 ht₁).imp (fun h' => ⟨e₁, h'⟩)
          fun h' => ⟨e₁, h'⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
        exact hdeg.resolve_right (h.isArcEnd.not_isVertex p hp hint)
      obtain ⟨e', hall, -, hways, hth⟩ := PlaneWeb.exists_opposite ht₁ hcard
      rw [hall] at ht₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht₂
      obtain rfl := ht₂.resolve_left (Ne.symm he12)
      refine ⟨hth, hflip ?_⟩
      rcases hways with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_neg_of_pos_of_neg (hct₁ a) (hch₂ b)
      · exact mul_neg_of_neg_of_pos (hch₁ a) (hct₂ b)
  obtain ⟨hth, hopp⟩ := hmain
  exact false_of_opposite_sides (h₂.trans h₁.symm) (h₁.trans he).symm hne12
    (fun h' => ho₁.not_isLocal hW (h' ▸ hs)) (fun h' => ho₂.not_isLocal hW (h' ▸ hs))
    (by rw [thickness_of_isOver hW ho₁, thickness_of_isOver hW ho₂, hth]) hopp

/-- A triangle of the walls with a vertex over a point of the set: the point is on a segment that
leaves the set, and over the outer end of an inner segment the triangle lies on the side of that
segment. -/
theorem wall_at {t : Fin W.numTriangles} (ht : ¬ IsLocal U W t) {i : Fin 3}
    (hi : (W.vertex t i).1 ∈ U) :
    ∃ e, (Γ.tail e ∉ U ∨ Γ.head e ∉ U) ∧
      (W.vertex t i).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) ∧
      ((innerAt U Γ (W.vertex t i).1).Nonempty → e ∈ Γ.segmentsThrough (W.vertex t i).1 ∧
        ∀ k, ∃ c : ℝ, 0 ≤ c ∧ (W.vertex t k).1 - (W.vertex t i).1 =
          c • (Γ.segmentMiddle e - (W.vertex t i).1)) := by
  obtain ⟨e, ho, hpe⟩ := exists_isOver_segment h.walls h.strict (exists_of_not_isLocal ht)
    (subset_convexHull ℝ _ (mem_range_self i))
  refine ⟨e, ho.outer h.walls, hpe, fun hin => ?_⟩
  obtain ⟨f, hf⟩ := id hin
  obtain ⟨het, -, -⟩ := innerAt_outer h.isArcEnd hi hf (ho.outer h.walls) hpe
  exact ⟨het, h.exists_nonneg_combination hi het (ho.outer h.walls) hin ho
    (subset_convexHull ℝ _ (mem_range_self i)) rfl⟩

end WallFrame

end FloerLinks.TangleMaps

end
