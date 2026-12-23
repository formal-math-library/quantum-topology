/-
Merging a new strand with an old one along the faces and the wall of the cylinder.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Squeeze

/-!
# Merging two strands

Over the points with one more in front, the new strand is joined to the line over `p i` along the
faces, or joined along the wall to the `i`-th strand.  Either path is off the other strands, so
it gives a class over the points `p`, and link-homotopic configurations give equal classes.

## Main definitions and results

* `LinkHomotopy.Merge.pathOne`, `LinkHomotopy.Merge.pathTwo`: the two merged paths.
* `LinkHomotopy.Merge.insertClass_eq`: the invariance.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder)

noncomputable section

namespace LinkHomotopy

namespace Config

/-- A point on a face over none of the points is off the strands. -/
theorem mem_free_of_face {n : ℕ} {q : Fin n → ℂ} {D : Config q} {x : ℂ × ℝ} (hx : x ∈ cylinder)
    (hh : x.2 = 0 ∨ x.2 = 1) (hq : ∀ j, x.1 ≠ q j) : x ∈ D.free := by
  refine ⟨hx, fun j t e => ?_⟩
  rcases eq_or_ne t 0 with rfl | h0
  · exact hq j (by rw [← e]; simp)
  rcases eq_or_ne t 1 with rfl | h1
  · exact hq j (by rw [← e]; simp)
  obtain ⟨a, b⟩ := D.height_mem j t h0 h1
  rw [e] at a b
  rcases hh with h | h <;> linarith

/-- The open cylinder off the strands is open. -/
theorem isOpen_inner_free {n : ℕ} {q : Fin n → ℂ} (D : Config q) :
    IsOpen (innerCylinder ∩ D.free) := by
  have e : innerCylinder ∩ D.free = innerCylinder \ ⋃ j, range (D.path j) := by
    ext x
    simp only [free, mem_inter_iff, mem_sdiff, mem_iUnion, mem_range, not_exists]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, innerCylinder_subset h.1, h.2⟩⟩
  rw [e]
  exact isOpen_innerCylinder.sdiff
    (isClosed_iUnion_of_finite fun j => (isCompact_range (D.path j).continuous).isClosed)

/-- A strand is off the other strands. -/
theorem path_mem_free {n m : ℕ} {p : Fin n → ℂ} (c : Config p) (f : Fin m → Fin n)
    (hf : Injective f) {i : Fin n} (hi : ∀ j, f j ≠ i) (t : I) :
    c.path i t ∈ (c.restrict f hf).free :=
  ⟨c.mem i t, fun j s => c.path_ne (f j) i (hi j) s t⟩

end Config

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}

namespace Merge

variable (i) (z : openDisc) (hz : ∀ j, z ≠ p j)

/-- The points with one more in front. -/
def points : Fin (n + 2) ↪ openDisc :=
  ⟨Fin.cons z p, Fin.cons_injective_iff.2 ⟨fun ⟨j, h⟩ => hz j h.symm, p.injective⟩⟩

variable {z hz}

/-- The strands other than the new one and the `i`-th. -/
def rest (X : Config (centres (points z hz))) : Config (centres (i.succAboveEmb.trans p)) :=
  X.restrict (fun j => (i.succAbove j).succ)
    ((Fin.succ_injective _).comp Fin.succAbove_right_injective)

/-- The new strand, joined to the line over `p i` along the two faces. -/
def pathOne (X : Config (centres (points z hz))) :
    Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1) :=
  (Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
    ((X.path 0).trans (Path.segment (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 1)))

/-- The way back to the start of the `i`-th strand along the wall of the cylinder. -/
def wallRoute (z : openDisc) (w : ℂ) : Path (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 0) :=
  (Path.segment (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 1)).trans
    ((Path.segment ((centres p i, 1) : ℂ × ℝ) (w, 1)).trans
      ((Path.segment ((w, 1) : ℂ × ℝ) (w, 0)).trans
        (Path.segment ((w, 0) : ℂ × ℝ) (centres p i, 0))))

/-- The new strand, then the `i`-th, joined along the faces and the wall. -/
def pathTwo (w : ℂ) (X : Config (centres (points z hz))) :
    Path ((centres p i, 0) : ℂ × ℝ) (centres p i, 1) :=
  (Path.segment ((centres p i, 0) : ℂ × ℝ) ((z : ℂ), 0)).trans
    ((X.path 0).trans ((wallRoute i z w).trans (X.path i.succ)))

variable {i}

/-- A segment in a face that misses the points is off the strands. -/
theorem segment_face_mem {m : ℕ} {q : Fin m → ℂ} {D : Config q} {x y : ℂ} {h : ℝ}
    (hh : h = 0 ∨ h = 1) (hs : segment ℝ x y ⊆ Metric.closedBall 0 1)
    (hq : ∀ j, q j ∉ segment ℝ x y) (t : I) :
    Path.segment ((x, h) : ℂ × ℝ) (y, h) t ∈ D.free := by
  have hm : Path.segment ((x, h) : ℂ × ℝ) (y, h) t ∈ segment ℝ ((x, h) : ℂ × ℝ) (y, h) := by
    rw [← Path.range_segment]
    exact mem_range_self t
  obtain ⟨h1, h2⟩ := Prod.segment_subset _ _ hm
  simp only [segment_same, mem_singleton_iff] at h2
  refine Config.mem_free_of_face ⟨hs h1, ?_⟩ (h2.symm ▸ hh) fun j e => hq j (e ▸ h1)
  rw [h2]
  rcases hh with rfl | rfl <;> norm_num

variable {w : ℂ}

/-- The hypotheses on the connecting segments. -/
theorem segment_subset_disc (hw : ‖w‖ = 1) :
    segment ℝ (centres p i) w ⊆ Metric.closedBall 0 1 :=
  (convex_closedBall 0 1).segment_subset
    (Metric.ball_subset_closedBall (centres_mem_ball p i)) (mem_closedBall_zero_iff.2 hw.le)

/-- The new strand joined along the faces is off the rest. -/
theorem pathOne_mem (hPz : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) z)
    (X : Config (centres (points z hz))) (t : I) : pathOne i X t ∈ (rest i X).free := by
  have hd : segment ℝ (centres p i) (z : ℂ) ⊆ Metric.closedBall 0 1 :=
    (convex_closedBall 0 1).segment_subset (Metric.ball_subset_closedBall (centres_mem_ball p i))
      (Metric.ball_subset_closedBall z.2)
  exact Path.trans_mem (segment_face_mem (Or.inl rfl) hd hPz)
    (Path.trans_mem (X.path_mem_free _ _ fun j => Fin.succ_ne_zero _)
      (segment_face_mem (Or.inr rfl) (segment_symm ℝ (z : ℂ) _ ▸ hd)
        fun j => segment_symm ℝ (z : ℂ) _ ▸ hPz j)) t

/-- The two strands joined along the wall are off the rest. -/
theorem pathTwo_mem (hw : ‖w‖ = 1)
    (hPz : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) z)
    (hPw : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) w)
    (X : Config (centres (points z hz))) (hX : ∀ j t, ‖((rest i X).path j t).1‖ < 1) (t : I) :
    pathTwo i w X t ∈ (rest i X).free := by
  have hd : segment ℝ (centres p i) (z : ℂ) ⊆ Metric.closedBall 0 1 :=
    (convex_closedBall 0 1).segment_subset (Metric.ball_subset_closedBall (centres_mem_ball p i))
      (Metric.ball_subset_closedBall z.2)
  refine Path.trans_mem (segment_face_mem (Or.inl rfl) hd hPz)
    (Path.trans_mem (X.path_mem_free _ _ fun j => Fin.succ_ne_zero _) (Path.trans_mem ?_
      (X.path_mem_free _ _ fun j e => Fin.succAbove_ne i j (Fin.succ_injective _ e)))) t
  refine Path.trans_mem (segment_face_mem (Or.inr rfl) (segment_symm ℝ (z : ℂ) _ ▸ hd)
      fun j => segment_symm ℝ (z : ℂ) _ ▸ hPz j)
    (Path.trans_mem (segment_face_mem (Or.inr rfl) (segment_subset_disc hw) hPw)
      (Path.trans_mem (fun s => ?_) (segment_face_mem (Or.inl rfl)
        (segment_symm ℝ w _ ▸ segment_subset_disc hw) fun j => segment_symm ℝ w _ ▸ hPw j)))
  have hm : Path.segment ((w, 1) : ℂ × ℝ) (w, 0) s ∈ segment ℝ ((w, 1) : ℂ × ℝ) (w, 0) := by
    rw [← Path.range_segment]
    exact mem_range_self s
  obtain ⟨h1, h2⟩ := Prod.segment_subset _ _ hm
  simp only [segment_same, mem_singleton_iff] at h1
  refine Config.mem_free_of_norm hX ⟨mem_closedBall_zero_iff.2 ?_,
    (convex_Icc (0 : ℝ) 1).segment_subset ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ h2⟩ ?_
  · rw [h1]; exact hw.le
  · rw [h1]; exact hw

/-- Link-homotopic configurations have equal merged classes. -/
theorem insertClass_eq (hw : ‖w‖ = 1)
    (hPz : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) z)
    (hPw : ∀ j, centres p (i.succAbove j) ∉ segment ℝ (centres p i) w)
    {X X' : Config (centres (points z hz))} (h : X.Homotopic X')
    (hX : ∀ j t, ‖((rest i X).path j t).1‖ < 1) (hX' : ∀ j t, ‖((rest i X').path j t).1‖ < 1) :
    Config.insertClass (pathOne i X) (rest i X) (pathOne_mem hPz X) =
        Config.insertClass (pathOne i X') (rest i X') (pathOne_mem hPz X') ∧
      Config.insertClass (pathTwo i w X) (rest i X) (pathTwo_mem hw hPz hPw X hX) =
        Config.insertClass (pathTwo i w X') (rest i X') (pathTwo_mem hw hPz hPw X' hX') := by
  obtain ⟨C, hC, rfl, rfl, hCn⟩ := h.exists_family_norm_lt
    (s := range fun j => (i.succAbove j).succ)
    (fun k ⟨j, hj⟩ t => hj ▸ hX j t) fun k ⟨j, hj⟩ t => hj ▸ hX' j t
  have hs : ∀ x y : ℂ × ℝ, Continuous fun w : I × I => Path.segment x y w.2 := fun x y =>
    (Path.segment x y).continuous.comp continuous_snd
  have hr : Continuous fun v : I × I => wallRoute (p := p) i z w v.2 :=
    (wallRoute (p := p) i z w).continuous.comp continuous_snd
  constructor
  · refine Config.insertClass_family (fun u => rest i (C u)) (fun u => pathOne i (C u))
      (fun j => hC _) ?_ fun u => pathOne_mem hPz (C u)
    exact Path.trans_continuous_family (a := fun _ : I => ((centres p i, 0) : ℂ × ℝ))
      (b := fun _ => (((z : ℂ), 0) : ℂ × ℝ)) (c := fun _ => ((centres p i, 1) : ℂ × ℝ))
      (fun _ => Path.segment _ _) (hs _ _)
      (fun u => ((C u).path 0).trans (Path.segment (((z : ℂ), 1) : ℂ × ℝ) (centres p i, 1)))
      (Path.trans_continuous_family (a := fun _ : I => (((z : ℂ), 0) : ℂ × ℝ))
        (b := fun _ => (((z : ℂ), 1) : ℂ × ℝ)) (c := fun _ => ((centres p i, 1) : ℂ × ℝ))
        (fun u => (C u).path 0) (hC 0) (fun _ => Path.segment _ _) (hs _ _))
  · refine Config.insertClass_family (fun u => rest i (C u)) (fun u => pathTwo i w (C u))
      (fun j => hC _) ?_
      fun u => pathTwo_mem hw hPz hPw (C u) fun j t => hCn u _ ⟨j, rfl⟩ t
    exact Path.trans_continuous_family (a := fun _ : I => ((centres p i, 0) : ℂ × ℝ))
      (b := fun _ => (((z : ℂ), 0) : ℂ × ℝ)) (c := fun _ => ((centres p i, 1) : ℂ × ℝ))
      (fun _ => Path.segment _ _) (hs _ _)
      (fun u => ((C u).path 0).trans ((wallRoute (p := p) i z w).trans ((C u).path i.succ)))
      (Path.trans_continuous_family (a := fun _ : I => (((z : ℂ), 0) : ℂ × ℝ))
        (b := fun _ => (((z : ℂ), 1) : ℂ × ℝ)) (c := fun _ => ((centres p i, 1) : ℂ × ℝ))
        (fun u => (C u).path 0) (hC 0)
        (fun u => (wallRoute i z w).trans ((C u).path i.succ))
        (Path.trans_continuous_family (a := fun _ : I => (((z : ℂ), 1) : ℂ × ℝ))
          (b := fun _ => ((centres p i, 0) : ℂ × ℝ)) (c := fun _ => ((centres p i, 1) : ℂ × ℝ))
          (fun _ => wallRoute i z w) hr (fun u => (C u).path i.succ) (hC i.succ)))

end Merge

end LinkHomotopy

end
