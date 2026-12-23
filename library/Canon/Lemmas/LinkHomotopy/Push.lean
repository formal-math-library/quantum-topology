/-
Pushing polygons off a triangle inside its plane.
-/
import Canon.Lemmas.LinkHomotopy.Generic
import Canon.Lemmas.LinkHomotopy.Polygon

/-!
# Pushing polygons off a triangle

A triangle `a v b` is met by a closed set in finitely many points and in its sides `a v`, `v b`,
the side `a b` being free.  A polygon in general position outside the closed set is homotopic
there to a polygon off the triangle: each crossing point is pushed inside the plane over the free
side along a straight path missing the finitely many points.

## Main results

* `LinkHomotopy.segment_disjoint_of_vol`: segments in general position are disjoint.
* `LinkHomotopy.exists_segment_avoid`, `LinkHomotopy.exists_poly_avoid`.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-- Segments whose four end points are not coplanar are disjoint. -/
theorem segment_disjoint_of_vol {y z a v : ℂ × ℝ} (h : vol y z a v ≠ 0) :
    Disjoint (segment ℝ y z) (segment ℝ a v) := by
  refine Set.disjoint_left.2 fun x hx hx' => h ?_
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx
  obtain ⟨s, t, -, -, hst, he⟩ := hx'
  have e1 : vol y z a (p • y + q • z) = 0 := by
    rw [vol_combo y z a y z hpq, vol_self_first,
      show vol y z a z = 0 by simp only [vol]; ring, mul_zero, mul_zero, add_zero]
  have e2 : vol y z v (p • y + q • z) = 0 := by
    rw [vol_combo y z v y z hpq, vol_self_first,
      show vol y z v z = 0 by simp only [vol]; ring, mul_zero, mul_zero, add_zero]
  rw [← he, vol_combo y z a a v hst, show vol y z a a = 0 by simp only [vol]; ring, mul_zero,
    zero_add] at e1
  rw [← he, vol_combo y z v a v hst, show vol y z v v = 0 by simp only [vol]; ring, mul_zero,
    add_zero, vol_swap_right] at e2
  linear_combination (-(vol y z a v)) * hst + e1 - e2

/-- A segment in the plane side of one sign misses the triangle. -/
theorem segment_avoid_hull {a v b y z : ℂ × ℝ} (hy : vol a v b y ≠ 0)
    (h : 0 ≤ vol a v b y * vol a v b z) {x : ℂ × ℝ} (hx : x ∈ segment ℝ y z) (hxz : x ≠ z) :
    x ∉ convexHull ℝ {a, v, b} := by
  rintro hh
  obtain ⟨β, γ, -, -, -, rfl⟩ := mem_hull_iff.1 hh
  obtain ⟨p, q, hp, hq, hpq, he⟩ := hx
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_add] at hpq; subst hpq; exact hxz (by rw [← he]; simp)
  have := vol_planePoint a v b β γ
  rw [← he, vol_combo a v b y z hpq] at this
  have h' : p * (vol a v b y * vol a v b y) + q * (vol a v b y * vol a v b z) = 0 := by
    linear_combination (vol a v b y) * this
  linarith [mul_pos hp (mul_self_pos.2 hy), mul_nonneg hq h]

/-- **One crossing.**  A segment that crosses the plane of a triangle is homotopic, in the open
cylinder off the closed set, to a polygon off the triangle. -/
theorem exists_segment_avoid {C Q : Set (ℂ × ℝ)} (hC : IsClosed C) (hQ : Q.Finite)
    {a v b y z : ℂ × ℝ} (ha : a ∈ cylinder) (hb : b ∈ cylinder)
    (hCQ : C ∩ convexHull ℝ {a, v, b} ⊆ Q ∪ segment ℝ a v ∪ segment ℝ v b)
    (hfree : openSegment ℝ a b ⊆ innerCylinder)
    (hyz : segment ℝ y z ⊆ innerCylinder \ C) (hy : vol a v b y ≠ 0) (hz : vol a v b z ≠ 0)
    (h1 : vol y z a v ≠ 0) (h2 : vol y z v b ≠ 0) (h3 : vol y z a b ≠ 0) :
    ∃ l : List (ℂ × ℝ), (∀ u ∈ l, u ∈ innerCylinder) ∧
      (Path.segment y z).HomotopicIn (innerCylinder \ C) (poly y l z) ∧
      Edges (fun u w => segment ℝ u w ⊆ (convexHull ℝ {a, v, b})ᶜ) y l z := by
  classical
  by_cases hmeet : Disjoint (segment ℝ y z) (convexHull ℝ {a, v, b})
  · exact ⟨[], by simp, Path.HomotopicIn.refl (segment_path_mem hyz), hmeet.subset_compl_right⟩
  obtain ⟨x, hxs, hxh⟩ := not_disjoint_iff.1 hmeet
  obtain ⟨hxI, hxC⟩ := hyz hxs
  obtain ⟨p, q, hp, hq, hpq, hpqx⟩ := id hxs
  obtain ⟨β, γ, hβ0, hγ0, hβγ, hxp⟩ := mem_hull_iff.1 hxh
  have hside : ∀ u w, vol y z u w ≠ 0 → x ∉ segment ℝ u w := fun u w h hm =>
    Set.disjoint_left.1 (segment_disjoint_of_vol h) hxs hm
  -- the crossing lies inside the triangle
  have hβ : 0 < β := by
    refine hβ0.lt_of_ne fun e => hside a b h3 ?_
    rw [hxp, ← e]
    exact ⟨1 - γ, γ, by linarith, hγ0, by ring, by simp [planePoint]; module⟩
  have hγ : 0 < γ := by
    refine hγ0.lt_of_ne fun e => hside a v h1 ?_
    rw [hxp, ← e]
    exact ⟨1 - β, β, by linarith, hβ0, by ring, by simp [planePoint]; module⟩
  have hβγ' : β + γ < 1 := by
    refine hβγ.lt_of_ne fun e => hside v b h2 ?_
    rw [hxp]
    exact ⟨β, γ, hβ0, hγ0, e, by
      rw [planePoint, show γ = 1 - β by linarith]; module⟩
  -- a point of the free side seen from the crossing
  have hbad : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧
      ∃ w ∈ segment ℝ x (planePoint a v b 0 s), w ∈ C}.Finite := by
    let f : ℂ × ℝ → ℝ := fun w =>
      if h : ∃ r : ℝ × ℝ, r.1 ≠ 0 ∧ w = planePoint a v b (β * (1 - r.1)) ((1 - r.1) * γ + r.1 * r.2)
      then h.choose.2 else 0
    refine (hQ.image f).subset ?_
    rintro s ⟨hs, w, hw, hwC⟩
    obtain ⟨c, r, hc, hr, hcr, rfl⟩ := hw
    obtain rfl : c = 1 - r := by linarith
    have hwp : (1 - r) • x + r • planePoint a v b 0 s =
        planePoint a v b (β * (1 - r)) ((1 - r) * γ + r * s) := by
      rw [hxp]; simp only [planePoint]; module
    rw [hwp] at hwC
    have hr0 : r ≠ 0 := fun e => hxC (by
      rw [e] at hwC
      simp only [sub_zero, mul_one, one_mul, zero_mul, add_zero] at hwC
      rwa [← hxp] at hwC)
    have hcoef : 0 < (1 - r) * γ + r * s := by
      have : 0 < r * s := mul_pos (lt_of_le_of_ne hr hr0.symm) hs.1
      have : 0 ≤ (1 - r) * γ := mul_nonneg hc hγ.le
      linarith
    have hsum : β * (1 - r) + ((1 - r) * γ + r * s) < 1 := by
      have : r * s < r * 1 := mul_lt_mul_of_pos_left hs.2 (lt_of_le_of_ne hr hr0.symm)
      have : (1 - r) * (β + γ) ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hβγ hc
      linarith
    have hmem : planePoint a v b (β * (1 - r)) ((1 - r) * γ + r * s) ∈
        convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)) :=
      mem_hull_iff.2 ⟨_, _, mul_nonneg hβ0 hc, hcoef.le, hsum.le, rfl⟩
    have hwQ : planePoint a v b (β * (1 - r)) ((1 - r) * γ + r * s) ∈ Q := by
      rcases hCQ ⟨hwC, hmem⟩ with (h | ⟨u, u', hu, hu', huu, he⟩) | ⟨u, u', hu, hu', huu, he⟩
      · exact h
      · have : planePoint a v b u' 0 = u • a + u' • v := by
          rw [planePoint, show u = 1 - u' by linarith]; module
        obtain ⟨-, e⟩ := planePoint_inj hy (this.trans he)
        linarith
      · have : planePoint a v b u u' = u • v + u' • b := by
          rw [planePoint, show u' = 1 - u by linarith]; module
        obtain ⟨e1, e2⟩ := planePoint_inj hy (this.trans he)
        linarith
    refine ⟨_, hwQ, ?_⟩
    have hex : ∃ r' : ℝ × ℝ, r'.1 ≠ 0 ∧ planePoint a v b (β * (1 - r)) ((1 - r) * γ + r * s) =
        planePoint a v b (β * (1 - r'.1)) ((1 - r'.1) * γ + r'.1 * r'.2) := ⟨(r, s), hr0, rfl⟩
    simp only [f, dif_pos hex]
    obtain ⟨h₁, h₂⟩ := hex.choose_spec
    obtain ⟨e1, e2⟩ := planePoint_inj hy h₂
    have er : hex.choose.1 = r := by
      have := mul_left_cancel₀ hβ.ne' e1
      linarith
    rw [er] at e2
    exact mul_left_cancel₀ hr0 (by linarith)
  obtain ⟨s, hs, hsgood⟩ : ∃ s ∈ Ioo (0 : ℝ) 1, ∀ w ∈ segment ℝ x (planePoint a v b 0 s), w ∉ C := by
    obtain ⟨s, hs, hs'⟩ := (Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite hbad
    exact ⟨s, hs, fun w hw hwC => hs' ⟨hs, w, hw, hwC⟩⟩
  set e := planePoint a v b 0 s with he
  have heI : segment ℝ x e ⊆ innerCylinder := by
    rintro _ ⟨c, r, hc, hr, hcr, rfl⟩
    have hecyl : e ∈ cylinder := by
      rw [show e = (1 - s) • a + s • b by simp [he, planePoint]; module]
      exact convex_cylinder ha hb (by linarith [hs.2]) hs.1.le (by ring)
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_add] at hcr; subst hcr
      rw [zero_smul, zero_add, one_smul]
      exact hfree ⟨1 - s, s, by linarith [hs.2], hs.1, by ring,
        by simp [he, planePoint]; module⟩
    · exact combo_mem_innerCylinder hxI hecyl hc hr hcr
  have hS : IsOpen (innerCylinder \ C) := isOpen_innerCylinder.sdiff hC
  have hcseg : IsCompact (segment ℝ x e) := by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isCompact_convexHull ℝ
  obtain ⟨δ, hδ, hthick⟩ := hcseg.exists_thickening_subset_open hS
    fun w hw => ⟨heI hw, hsgood w hw⟩
  -- the small quantities
  have hlim : ∀ w : ℂ × ℝ, ∀ᶠ τ in nhdsWithin (0 : ℝ) (Ioi 0), ‖τ • w‖ < δ := fun w => by
    have hT : Filter.Tendsto (fun τ : ℝ => ‖τ • w‖) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((by fun_prop : Continuous fun τ : ℝ => ‖τ • w‖).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact hT.eventually (gt_mem_nhds hδ)
  obtain ⟨τ, ⟨⟨⟨h₁, h₂⟩, h₃⟩, hτ1⟩, hτ⟩ : ∃ τ : ℝ,
      (((‖τ • (y - x)‖ < δ ∧ ‖τ • (z - x)‖ < δ) ∧ ‖τ • (v - a)‖ < δ) ∧ τ < 1) ∧ τ ∈ Ioi (0 : ℝ) :=
    (((((hlim _).and (hlim _)).and (hlim _)).and
      (nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
  have hvx : vol a v b x = 0 := by rw [hxp]; exact vol_planePoint a v b β γ
  have hpv : p * vol a v b y + q * vol a v b z = 0 := by
    rw [← vol_combo a v b y z hpq, hpqx, hvx]
  set x₁ := τ • y + (1 - τ) • x with hx₁
  set x₂ := τ • z + (1 - τ) • x with hx₂
  set e' := planePoint a v b (-τ) s with he'
  have hv₁ : vol a v b x₁ = τ * vol a v b y := by
    rw [hx₁, vol_combo a v b y x (by ring), hvx, mul_zero, add_zero]
  have hv₂ : vol a v b x₂ = τ * vol a v b z := by
    rw [hx₂, vol_combo a v b z x (by ring), hvx, mul_zero, add_zero]
  have hve : vol a v b e' = 0 := vol_planePoint a v b _ _
  have hout : ∀ w, vol a v b w ≠ 0 → w ∉ convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)) := fun w hw hm => by
    obtain ⟨β', γ', -, -, -, rfl⟩ := mem_hull_iff.1 hm
    exact hw (vol_planePoint a v b β' γ')
  have heout : e' ∉ convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)) := fun hm => by
    obtain ⟨β', γ', hb', -, -, e1⟩ := mem_hull_iff.1 hm
    linarith [(planePoint_inj hy e1).1, show (0 : ℝ) < τ from hτ]
  have hx₁s : x₁ ∈ segment ℝ y z := (convex_segment y z) (left_mem_segment ℝ y z) hxs
    (le_of_lt hτ) (by linarith) (by ring)
  have hx₂s : x₂ ∈ segment ℝ y z := (convex_segment y z) (right_mem_segment ℝ y z) hxs
    (le_of_lt hτ) (by linarith) (by ring)
  have hnear : convexHull ℝ ({x₁, e', x₂} : Set (ℂ × ℝ)) ⊆ innerCylinder \ C := by
    refine (convexHull_min ?_ ((convex_segment x e).thickening δ)).trans hthick
    simp only [insert_subset_iff, singleton_subset_iff, Metric.mem_thickening_iff]
    refine ⟨⟨x, left_mem_segment ℝ x e, ?_⟩, ⟨e, right_mem_segment ℝ x e, ?_⟩,
      ⟨x, left_mem_segment ℝ x e, ?_⟩⟩
    · rw [dist_eq_norm, hx₁, show τ • y + (1 - τ) • x - x = τ • (y - x) by module]
      exact h₁
    · rw [dist_eq_norm, he, he', planePoint, planePoint,
        show a + -τ • (v - a) + s • (b - a) - (a + (0 : ℝ) • (v - a) + s • (b - a)) =
          -(τ • (v - a)) by module, norm_neg]
      exact h₃
    · rw [dist_eq_norm, hx₂, show τ • z + (1 - τ) • x - x = τ • (z - x) by module]
      exact h₂
  have hτ0 : τ ≠ 0 := (ne_of_lt hτ).symm
  refine ⟨[x₁, e', x₂], ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(hyz hx₁s).1, (hnear (subset_convexHull ℝ _ (by simp))).1, (hyz hx₂s).1⟩
  · have hseg : ∀ u w : ℂ × ℝ, u ∈ segment ℝ y z → w ∈ segment ℝ y z →
        segment ℝ u w ⊆ innerCylinder \ C := fun u w hu hw =>
      ((convex_segment y z).segment_subset hu hw).trans hyz
    refine Path.HomotopicIn.trans (q := poly y ([x₁] ++ [x₂]) z) ?_
      (poly_homotopicIn_insert (l₁ := [x₁]) (v := e') (l₂ := [x₂]) rfl rfl hnear ?_).symm
    · exact Path.HomotopicIn.of_convex (convex_segment y z) hyz
        (segment_path_mem subset_rfl)
        (poly_mem_of_convex (convex_segment y z) (left_mem_segment ℝ y z)
          (by simp [hx₁s, hx₂s]) (right_mem_segment ℝ y z))
    · exact ⟨hseg _ _ (left_mem_segment ℝ y z) hx₁s, hseg _ _ hx₁s hx₂s,
        hseg _ _ hx₂s (right_mem_segment ℝ y z)⟩
  · have key : ∀ u w, vol a v b u ≠ 0 → 0 ≤ vol a v b u * vol a v b w →
        w ∉ convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)) →
        segment ℝ u w ⊆ (convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)))ᶜ := fun u w hu h hw t ht => by
      rcases eq_or_ne t w with rfl | hne
      · exact hw
      · exact segment_avoid_hull hu h ht hne
    have n₁ : vol a v b x₁ ≠ 0 := by rw [hv₁]; exact mul_ne_zero hτ0 hy
    have n₂ : vol a v b x₂ ≠ 0 := by rw [hv₂]; exact mul_ne_zero hτ0 hz
    refine ⟨key y x₁ hy ?_ (hout _ n₁), key x₁ e' n₁ (by simp [hve]) heout, ?_, ?_⟩
    · rw [hv₁]
      calc (0 : ℝ) ≤ τ * (vol a v b y * vol a v b y) :=
            mul_nonneg (le_of_lt hτ) (mul_self_nonneg _)
        _ = _ := by ring
    · show segment ℝ e' x₂ ⊆ _
      rw [segment_symm]
      exact key x₂ e' n₂ (by simp [hve]) heout
    · exact key x₂ z n₂ (by
        rw [hv₂]
        calc (0 : ℝ) ≤ τ * (vol a v b z * vol a v b z) :=
              mul_nonneg (le_of_lt hτ) (mul_self_nonneg _)
          _ = _ := by ring) (hout _ hz)

/-- An edge of a polygon is off the triangle or in general position with it. -/
def EdgeGood (C : Set (ℂ × ℝ)) (a v b y z : ℂ × ℝ) : Prop :=
  segment ℝ y z ⊆ (convexHull ℝ {a, v, b})ᶜ ∨
    segment ℝ y z ⊆ innerCylinder \ C ∧ vol a v b y ≠ 0 ∧ vol a v b z ≠ 0 ∧
      vol y z a v ≠ 0 ∧ vol y z v b ≠ 0 ∧ vol y z a b ≠ 0

/-- The edges of two polygons joined at a vertex. -/
theorem Edges.append {P : ℂ × ℝ → ℂ × ℝ → Prop} : ∀ {a : ℂ × ℝ} {l₁ : List (ℂ × ℝ)}
    {v : ℂ × ℝ} {l₂ : List (ℂ × ℝ)} {b : ℂ × ℝ}, Edges P a l₁ v → Edges P v l₂ b →
    Edges P a (l₁ ++ v :: l₂) b
  | _, [], _, _, _, h, h' => ⟨h, h'⟩
  | _, _ :: _, _, _, _, h, h' => ⟨h.1, h.2.append h'⟩

/-- Polygons joined at a vertex form a polygon up to homotopy. -/
theorem poly_trans_homotopicIn {S : Set (ℂ × ℝ)} : ∀ {a : ℂ × ℝ} {l₁ : List (ℂ × ℝ)}
    {v : ℂ × ℝ} {l₂ : List (ℂ × ℝ)} {b : ℂ × ℝ}, Edges (fun x y => segment ℝ x y ⊆ S) a l₁ v →
    Edges (fun x y => segment ℝ x y ⊆ S) v l₂ b →
    ((poly a l₁ v).trans (poly v l₂ b)).HomotopicIn S (poly a (l₁ ++ v :: l₂) b)
  | _, [], _, _, _, h, h' =>
      Path.HomotopicIn.refl (Path.trans_mem (segment_path_mem h) (poly_mem h'))
  | _, _ :: _, _, _, _, h, h' =>
      (Path.HomotopicIn.assoc (segment_path_mem h.1) (poly_mem h.2) (poly_mem h')).trans
        ((Path.HomotopicIn.refl (segment_path_mem h.1)).hcomp (poly_trans_homotopicIn h.2 h'))

/-- The edges of a polygon lie in a set containing its image. -/
theorem edges_of_poly_mem {S : Set (ℂ × ℝ)} {a : ℂ × ℝ} {l : List (ℂ × ℝ)} {b : ℂ × ℝ}
    (h : ∀ t, poly a l b t ∈ S) : Edges (fun x y => segment ℝ x y ⊆ S) a l b :=
  (edges_subset_range a l b).mono fun _ _ hxy => hxy.trans (range_subset_iff.2 h)

/-- **Pushing a polygon off a triangle.**  A polygon with inner vertices whose edges are off the
triangle or in general position with it is homotopic, in the closed cylinder off the closed set,
to a polygon with inner vertices off the triangle. -/
theorem exists_poly_avoid {C Q : Set (ℂ × ℝ)} (hC : IsClosed C) (hQ : Q.Finite)
    {a v b : ℂ × ℝ} (ha : a ∈ cylinder) (hb : b ∈ cylinder)
    (hCQ : C ∩ convexHull ℝ {a, v, b} ⊆ Q ∪ segment ℝ a v ∪ segment ℝ v b)
    (hfree : openSegment ℝ a b ⊆ innerCylinder) :
    ∀ {A : ℂ × ℝ} {l : List (ℂ × ℝ)} {B : ℂ × ℝ}, (∀ u ∈ l, u ∈ innerCylinder) →
      Edges (fun y z => segment ℝ y z ⊆ cylinder \ C) A l B →
      Edges (EdgeGood C a v b) A l B →
      ∃ l' : List (ℂ × ℝ), (∀ u ∈ l', u ∈ innerCylinder) ∧ (l ≠ [] → l' ≠ []) ∧
        (poly A l B).HomotopicIn (cylinder \ C) (poly A l' B) ∧
        Edges (fun y z => segment ℝ y z ⊆ (convexHull ℝ {a, v, b})ᶜ) A l' B := by
  have one : ∀ y z, segment ℝ y z ⊆ cylinder \ C → EdgeGood C a v b y z →
      ∃ l' : List (ℂ × ℝ), (∀ u ∈ l', u ∈ innerCylinder) ∧
        (Path.segment y z).HomotopicIn (cylinder \ C) (poly y l' z) ∧
        Edges (fun y z => segment ℝ y z ⊆ (convexHull ℝ {a, v, b})ᶜ) y l' z := by
    intro y z h hg
    rcases hg with hg | ⟨hI, h₁, h₂, h₃, h₄, h₅⟩
    · exact ⟨[], by simp, Path.HomotopicIn.refl (segment_path_mem h), hg⟩
    · obtain ⟨l', hl', hh, he⟩ :=
        exists_segment_avoid hC hQ ha hb hCQ hfree hI h₁ h₂ h₃ h₄ h₅
      exact ⟨l', hl', hh.mono (sdiff_le_sdiff_right innerCylinder_subset), he⟩
  intro A l
  induction l generalizing A with
  | nil =>
    intro B _ hS hg
    obtain ⟨l', h1, h2, h3⟩ := one A B hS hg
    exact ⟨l', h1, fun h => absurd rfl h, h2, h3⟩
  | cons u l ih =>
    intro B hl hS hg
    obtain ⟨l₁, h1, h2, h3⟩ := one A u hS.1 hg.1
    obtain ⟨l₂, k1, -, k2, k3⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hS.2 hg.2
    refine ⟨l₁ ++ u :: l₂, ?_, fun _ => by simp, ?_, h3.append k3⟩
    · simp only [List.mem_append, List.mem_cons]
      rintro w (hw | rfl | hw)
      exacts [h1 w hw, hl _ (by simp), k1 w hw]
    · exact (h2.hcomp k2).trans
        (poly_trans_homotopicIn (edges_of_poly_mem h2.mem_right) (edges_of_poly_mem k2.mem_right))

end LinkHomotopy
