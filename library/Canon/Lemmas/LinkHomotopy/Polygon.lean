/-
Polygonal paths, their approximation of paths, and the insertion of a vertex.
-/
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Mathlib.Topology.Subpath

/-!
# Polygonal paths

The polygon through a list of vertices is the composite of the straight paths between consecutive
points.  A path is homotopic, in every open set containing it, to the polygons through points close
to fine samples of it, and the insertion of a vertex moves a polygon inside its image and the new
triangle.

## Main definitions and results

* `LinkHomotopy.poly`, `LinkHomotopy.Edges`: the polygon and the property of all its edges.
* `LinkHomotopy.poly_homotopicIn_insert`: inserting a vertex.
* `LinkHomotopy.homotopicIn_poly`: a path and the polygon through points near its samples.
* `Path.HomotopicIn.subpath_trans`: subpaths compose inside the set of the path.
-/

open Set
open scoped unitInterval

noncomputable section

namespace Path

variable {X : Type*} [TopologicalSpace X] {S : Set X} {a b : X}

/-- Homotopy inside a set is kept by renaming the end points. -/
theorem HomotopicIn.cast {p q : Path a b} (h : p.HomotopicIn S q) {a' b' : X} (ha : a' = a)
    (hb : b' = b) : (p.cast ha hb).HomotopicIn S (q.cast ha hb) := by
  subst ha hb
  exact h

/-- Two consecutive pieces of a path are homotopic to their union inside every set containing
the path. -/
theorem HomotopicIn.subpath_trans {q : Path a b} (hq : ∀ t, q t ∈ S) (u v w : I) :
    ((q.subpath u v).trans (q.subpath v w)).HomotopicIn S (q.subpath u w) := by
  have h : ∀ u v t, q.subpath u v t ∈ S := fun u v t => hq _
  refine ⟨trans_mem (h u v) (h v w), h u w, ?_⟩
  rw [subtypeMk_trans _ _ (h u v) (h v w)]
  exact ⟨Homotopy.subpathTransSubpath (q.subtypeMk hq) u v w⟩

end Path

namespace LinkHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- The polygon from `a` through the points of a list to `b`. -/
def poly : ∀ (a : E) (_ : List E) (b : E), Path a b
  | a, [], b => Path.segment a b
  | a, v :: l, b => (Path.segment a v).trans (poly v l b)

/-- A property of all edges of a polygon. -/
def Edges (P : E → E → Prop) : E → List E → E → Prop
  | a, [], b => P a b
  | a, v :: l, b => P a v ∧ Edges P v l b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A property of the edges passes to a weaker property. -/
theorem Edges.mono {P Q : E → E → Prop} (h : ∀ x y, P x y → Q x y) :
    ∀ {a : E} {l : List E} {b : E}, Edges P a l b → Edges Q a l b
  | _, [], _, hl => h _ _ hl
  | _, _ :: _, _, hl => ⟨h _ _ hl.1, hl.2.mono h⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A property holds for all edges if it holds for all pairs of vertices. -/
theorem edges_of_forall {P : E → E → Prop} {T : Set E} (h : ∀ x ∈ T, ∀ y ∈ T, P x y) :
    ∀ {a : E} {l : List E} {b : E}, a ∈ T → (∀ v ∈ l, v ∈ T) → b ∈ T → Edges P a l b
  | a, [], b, ha, _, hb => h a ha b hb
  | a, v :: l, b, ha, hl, hb =>
      ⟨h a ha v (hl v (by simp)),
        edges_of_forall h (hl v (by simp)) (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hb⟩

/-- A segment path stays in a set containing the segment. -/
theorem segment_path_mem {a b : E} (h : segment ℝ a b ⊆ S) (t : I) : Path.segment a b t ∈ S :=
  h (by rw [← Path.range_segment]; exact mem_range_self t)

/-- A polygon whose edges lie in a set stays in it. -/
theorem poly_mem : ∀ {a : E} {l : List E} {b : E},
    Edges (fun x y => segment ℝ x y ⊆ S) a l b → ∀ t, poly a l b t ∈ S
  | _, [], _, h => segment_path_mem h
  | _, _ :: _, _, h => Path.trans_mem (segment_path_mem h.1) (poly_mem h.2)

/-- Every point of an edge is a point of the polygon. -/
theorem edges_subset_range : ∀ (a : E) (l : List E) (b : E),
    Edges (fun x y => segment ℝ x y ⊆ range (poly a l b)) a l b
  | a, [], b => (Path.range_segment a b).ge
  | a, v :: l, b => by
    have h := Path.trans_range (Path.segment a v) (poly v l b)
    refine ⟨fun x hx => ?_, (edges_subset_range v l b).mono fun x y hxy z hz => ?_⟩
    · rw [← Path.range_segment] at hx
      exact h.symm ▸ Or.inl hx
    · exact h.symm ▸ Or.inr (hxy hz)

/-- A polygon in a convex set with all its vertices. -/
theorem poly_mem_of_convex {K : Set E} (hK : Convex ℝ K) {a b : E} {l : List E} (ha : a ∈ K)
    (hl : ∀ v ∈ l, v ∈ K) (hb : b ∈ K) (t : I) : poly a l b t ∈ K :=
  poly_mem (edges_of_forall (fun _ hx _ hy => hK.segment_subset hx hy) ha hl hb) t

/-- A polygon with one more vertex is homotopic to the polygon inside every set that contains its
edges and the new triangle. -/
theorem poly_homotopicIn_insert : ∀ {a : E} {l₁ : List E} {v : E} {l₂ : List E} {b x y : E},
    x = (a :: l₁).getLast (List.cons_ne_nil _ _) → y = (l₂ ++ [b]).head (by simp) →
    convexHull ℝ {x, v, y} ⊆ S → Edges (fun x y => segment ℝ x y ⊆ S) a (l₁ ++ l₂) b →
    (poly a (l₁ ++ v :: l₂) b).HomotopicIn S (poly a (l₁ ++ l₂) b)
  | a, [], v, [], b, x, y, hx, hy, h, _ => by
    rw [show x = a from hx, show y = b from hy] at h
    exact Path.HomotopicIn.bend h
  | a, [], v, w :: l, b, x, y, hx, hy, h, he => by
    rw [show x = a from hx, show y = w from hy] at h
    have hh : ∀ z ∈ ({a, v, w} : Set E), z ∈ convexHull ℝ ({a, v, w} : Set E) :=
      fun z hz => subset_convexHull ℝ _ hz
    have hc := convex_convexHull ℝ ({a, v, w} : Set E)
    have h1 : ∀ t, Path.segment a v t ∈ S :=
      segment_path_mem ((hc.segment_subset (hh a (by simp)) (hh v (by simp))).trans h)
    have h2 : ∀ t, Path.segment v w t ∈ S :=
      segment_path_mem ((hc.segment_subset (hh v (by simp)) (hh w (by simp))).trans h)
    exact (Path.HomotopicIn.assoc h1 h2 (poly_mem he.2)).symm.trans
      ((Path.HomotopicIn.bend h).hcomp (Path.HomotopicIn.refl (poly_mem he.2)))
  | a, c :: l₁, v, l₂, b, x, y, hx, hy, h, he => by
    refine Path.HomotopicIn.hcomp (Path.HomotopicIn.refl (segment_path_mem he.1)) ?_
    refine poly_homotopicIn_insert ?_ hy h he.2
    rw [hx, List.getLast_cons_cons]

/-- The sample times `min (k / (M + 1)) 1`. -/
def sampleTime (M k : ℕ) : I :=
  projIcc 0 1 zero_le_one ((k : ℝ) / (M + 1))

/-- A sample time up to the last one, as a real number. -/
theorem sampleTime_val {M k : ℕ} (hk : k ≤ M + 1) : (sampleTime M k : ℝ) = k / (M + 1) := by
  rw [sampleTime, projIcc_of_mem]
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast hk

/-- The points `v k, …, v M`. -/
def sampleList (v : ℕ → E) (k : ℕ) : ℕ → List E
  | 0 => []
  | m + 1 => v k :: sampleList v (k + 1) m

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The members of a list of samples. -/
theorem mem_sampleList {v : ℕ → E} : ∀ {k m : ℕ} {x : E},
    x ∈ sampleList v k m ↔ ∃ j, k ≤ j ∧ j < k + m ∧ v j = x
  | k, 0, x => by simp [sampleList]; omega
  | k, m + 1, x => by
    rw [sampleList, List.mem_cons, mem_sampleList]
    constructor
    · rintro (rfl | ⟨j, h1, h2, rfl⟩)
      · exact ⟨k, le_rfl, by omega, rfl⟩
      · exact ⟨j, by omega, by omega, rfl⟩
    · rintro ⟨j, h1, h2, rfl⟩
      rcases eq_or_lt_of_le h1 with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨j, h, by omega, rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A list of samples cut in two. -/
theorem sampleList_add (v : ℕ → E) : ∀ k a b : ℕ,
    sampleList v k (a + b) = sampleList v k a ++ sampleList v (k + a) b
  | k, 0, b => by simp [sampleList]
  | k, a + 1, b => by
    rw [Nat.succ_add, sampleList, sampleList, sampleList_add v (k + 1) a b,
      show k + 1 + a = k + (a + 1) by omega]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Lists of the same samples are equal. -/
theorem sampleList_congr {v w : ℕ → E} : ∀ {k m : ℕ}, (∀ l, k ≤ l → l < k + m → v l = w l) →
    sampleList v k m = sampleList w k m
  | _, 0, _ => rfl
  | k, m + 1, h => by
    rw [sampleList, sampleList, h k le_rfl (by omega),
      sampleList_congr fun l h1 h2 => h l (by omega) (by omega)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The last point of samples after their predecessor. -/
theorem getLast_sampleList (v : ℕ → E) : ∀ k m : ℕ,
    (v k :: sampleList v (k + 1) m).getLast (List.cons_ne_nil _ _) = v (k + m)
  | k, 0 => rfl
  | k, m + 1 => by
    simp only [sampleList, List.getLast_cons_cons]
    rw [getLast_sampleList v (k + 1) m, show k + 1 + m = k + (m + 1) by omega]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The first point of samples before their successor. -/
theorem head_sampleList (v : ℕ → E) : ∀ k m : ℕ,
    (sampleList v k m ++ [v (k + m)]).head (by simp) = v k
  | _, 0 => rfl
  | _, _ + 1 => rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Distinct samples form a list without repetition. -/
theorem nodup_sampleList {v : ℕ → E} : ∀ {k m : ℕ},
    (∀ i j, k ≤ i → i < k + m → k ≤ j → j < k + m → v i = v j → i = j) → (sampleList v k m).Nodup
  | _, 0, _ => List.nodup_nil
  | k, m + 1, h => List.nodup_cons.2 ⟨fun hm => by
      obtain ⟨j, h1, h2, e⟩ := mem_sampleList.1 hm
      have := h j k (by omega) (by omega) le_rfl (by omega) e
      omega, nodup_sampleList fun i j a b c d => h i j (by omega) (by omega) (by omega) (by omega)⟩

/-- A path, run from a sample time, is homotopic to the polygon through points near the later
samples, after the straight path from a point near that sample. -/
theorem homotopicIn_poly_tail {K : Set E} (hK : Convex ℝ K) {a b : E} (q : Path a b) {η : ℝ}
    (hS : ∀ t, Metric.ball (q t) (3 * η) ∩ K ⊆ S) (hq : ∀ t, q t ∈ K) {M : ℕ}
    (hM : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / (M + 1) → dist (q s) (q t) < η) (v : ℕ → E)
    (hv : ∀ k, 1 ≤ k → k ≤ M → v k ∈ K ∧ dist (v k) (q (sampleTime M k)) < η) :
    ∀ m k, k + m = M → ∀ w ∈ K, dist w (q (sampleTime M k)) < η →
      ((Path.segment w (q (sampleTime M k))).trans
        ((q.subpath (sampleTime M k) 1).cast rfl q.target.symm)).HomotopicIn S
        (poly w (sampleList v (k + 1) m) b) := by
  have hη : 0 < η := by simpa using hM 0 0 (by simp; positivity)
  have near : ∀ k, k ≤ M → ∀ t : I,
      dist (q (Icc.convexComb (sampleTime M k) (sampleTime M (k + 1)) t))
        (q (sampleTime M k)) < η := fun k hk t => by
    refine hM _ _ ?_
    rw [Icc.coe_convexComb, sampleTime_val (by omega), sampleTime_val (by omega)]
    have : (1 - (t : ℝ)) * (k / (M + 1)) + t * ((↑(k + 1) : ℝ) / (M + 1)) - k / (M + 1) =
        t / (M + 1) := by push_cast; field_simp; ring
    rw [this, abs_of_nonneg (div_nonneg t.2.1 (by positivity))]
    exact div_le_div_of_nonneg_right t.2.2 (by positivity)
  intro m
  induction m with
  | zero =>
    intro k hk w hw hwd
    have hT : sampleTime M (k + 1) = 1 := Subtype.ext (by
      rw [sampleTime_val (by omega), show k = M by omega]
      push_cast
      exact div_self (by positivity))
    refine Path.HomotopicIn.of_convex ((convex_ball (q (sampleTime M k)) (3 * η)).inter hK)
      (hS _) (Path.trans_mem (segment_path_mem ?_) fun t => ?_) (segment_path_mem ?_)
    · exact ((convex_ball _ _).inter hK).segment_subset
        ⟨Metric.mem_ball.2 (by linarith), hw⟩ ⟨Metric.mem_ball.2 (by simpa using by linarith), hq _⟩
    · refine ⟨Metric.mem_ball.2 ?_, hq _⟩
      have := near k (by omega) t
      rw [hT] at this
      exact this.trans (by linarith)
    · refine ((convex_ball _ _).inter hK).segment_subset ⟨Metric.mem_ball.2 (by linarith), hw⟩
        ⟨Metric.mem_ball.2 ?_, by simpa using hq 1⟩
      have := near k (by omega) 1
      rw [hT, Icc.convexComb_one, Path.target] at this
      linarith
  | succ m ih =>
    intro k hk w hw hwd
    obtain ⟨hvK, hvd⟩ := hv (k + 1) (by omega) (by omega)
    have hqS : ∀ t, q t ∈ S := fun t => hS t ⟨Metric.mem_ball_self (by positivity), hq t⟩
    set u := sampleTime M k with hu
    set u' := sampleTime M (k + 1) with hu'
    set B := Metric.ball (q u) (3 * η) ∩ K with hB
    have hBc : Convex ℝ B := (convex_ball _ _).inter hK
    have hdu : dist (q u') (q u) < η := by simpa using near k (by omega) 1
    have mw : w ∈ B := ⟨Metric.mem_ball.2 (by linarith), hw⟩
    have mu' : q u' ∈ B := ⟨Metric.mem_ball.2 (by linarith), hq _⟩
    have mu : q u ∈ B := ⟨Metric.mem_ball_self (by positivity), hq _⟩
    have mv : v (k + 1) ∈ B := ⟨Metric.mem_ball.2 (by
      have := dist_triangle (v (k + 1)) (q u') (q u); linarith), hvK⟩
    have mq : ∀ t, q.subpath u u' t ∈ B := fun t =>
      ⟨Metric.mem_ball.2 (by
        have := near k (by omega) t
        exact this.trans (by linarith)), hq _⟩
    have hsub : ∀ x y : I, ∀ t, q.subpath x y t ∈ S := fun x y t => hqS _
    have segS : ∀ {x y : E}, x ∈ B → y ∈ B → ∀ t, Path.segment x y t ∈ S :=
      fun hx hy t => hS u (segment_path_mem (hBc.segment_subset hx hy) t)
    have hsplit : ((q.subpath u 1).cast rfl q.target.symm).HomotopicIn S
        ((q.subpath u u').trans ((q.subpath u' 1).cast rfl q.target.symm)) := by
      rw [show (q.subpath u u').trans ((q.subpath u' 1).cast rfl q.target.symm) =
        ((q.subpath u u').trans (q.subpath u' 1)).cast rfl q.target.symm from
          Path.ext (funext fun t => by simp only [Path.cast_coe, Path.trans_apply])]
      exact (Path.HomotopicIn.subpath_trans hqS u u' 1).symm.cast rfl q.target.symm
    have hc : ∀ t, ((q.subpath u' 1).cast rfl q.target.symm) t ∈ S := fun t => hqS _
    refine ((Path.HomotopicIn.refl (segS mw mu)).hcomp hsplit).trans ?_
    refine ((Path.HomotopicIn.assoc (segS mw mu) (hsub u u') hc).symm).trans ?_
    have h1 : ((Path.segment w (q u)).trans (q.subpath u u')).HomotopicIn S
        ((Path.segment w (v (k + 1))).trans (Path.segment (v (k + 1)) (q u'))) :=
      Path.HomotopicIn.of_convex hBc (hS u)
        (Path.trans_mem (segment_path_mem (hBc.segment_subset mw mu)) mq)
        (Path.trans_mem (segment_path_mem (hBc.segment_subset mw mv))
          (segment_path_mem (hBc.segment_subset mv mu')))
    refine (h1.hcomp (Path.HomotopicIn.refl hc)).trans ?_
    refine (Path.HomotopicIn.assoc (segS mw mv) (segS mv mu') hc).trans ?_
    exact (Path.HomotopicIn.refl (segS mw mv)).hcomp (ih (k + 1) (by omega) _ hvK hvd)

/-- A path is homotopic to the polygon through points near its samples inside every set that
contains the part of a convex set near the path. -/
theorem homotopicIn_poly {K : Set E} (hK : Convex ℝ K) {a b : E} (q : Path a b) {η : ℝ}
    (hS : ∀ t, Metric.ball (q t) (3 * η) ∩ K ⊆ S) (hq : ∀ t, q t ∈ K) {M : ℕ}
    (hM : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / (M + 1) → dist (q s) (q t) < η) (v : ℕ → E)
    (hv : ∀ k, 1 ≤ k → k ≤ M → v k ∈ K ∧ dist (v k) (q (sampleTime M k)) < η) :
    q.HomotopicIn S (poly a (sampleList v 1 M) b) := by
  have hη : 0 < η := by simpa using hM 0 0 (by simp; positivity)
  have h0 : sampleTime M 0 = 0 := Subtype.ext (by simp [sampleTime_val])
  have h := homotopicIn_poly_tail hK q hS hq hM v hv M 0 (zero_add M) a
    (by simpa using hq 0) (by simpa [h0] using hη)
  obtain ⟨hl, hr, hh⟩ := h
  have hqS : ∀ t, q t ∈ S := fun t => hS t ⟨Metric.mem_ball_self (by positivity), hq t⟩
  refine Path.HomotopicIn.trans (q := (Path.refl a).trans q) ?_ ?_
  · exact ⟨hqS, Path.trans_mem (fun _ => by simpa using hqS 0) hqS, by
      rw [Path.subtypeMk_trans _ _ (fun _ => by simpa using hqS 0) hqS]
      exact ⟨(Path.Homotopy.reflTrans _).symm⟩⟩
  · refine ⟨Path.trans_mem (fun _ => by simpa using hqS 0) hqS, hr, ?_⟩
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun _ => rfl) hh
    refine Subtype.ext ?_
    simp only [Path.coe_subtypeMk_apply, Path.trans_apply]
    split_ifs <;> simp [h0, Path.subpath, Icc.convexComb_zero_one]

end LinkHomotopy
