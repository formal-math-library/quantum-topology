/-
Framed tangles with the same class are isotopic.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Motion
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Ends

/-!
# Framed tangles in space with the same class

## Main statements

* `FurtherTheorems.FramedCurves.HasClass.isIsotopic`: framed tangles with the same class are isotopic.
-/

open Set Filter Topology HigherBord Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

open HigherFusion.Ribbon (PointConfig linePairs lineWord mem_linePairs pairwise_linePairs IsEnded)

variable {w : List Bool} {p : Fin w.length → ℝ}

/-- Points with signs on the middle line. -/
def rowConfig (w : List Bool) {p : Fin w.length → ℝ} (hp : StrictMono p)
    (h : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    PointConfig w.length where
  point i := (p i, 0)
  frame _ := (0, -1)
  speed i := bif w.get i then -1 else 1
  point_injective i j hij := hp.injective (congrArg Prod.fst hij)
  point_mem i := ⟨h i, by norm_num⟩
  frame_ne i h := by simpa using congrArg Prod.snd h
  speed_ne i := by cases w.get i <;> norm_num

variable (hp : StrictMono p) (h01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1)

theorem isLine_rowConfig : (rowConfig w hp h01).IsLine := fun _ => ⟨rfl, rfl⟩

theorem word_rowConfig : (isLine_rowConfig hp h01).straightening.word = w := by
  rw [PointConfig.IsLine.word_straightening, lineWord]
  have h : linePairs (fun i => ((rowConfig w hp h01).point i).1) (rowConfig w hp h01).speed =
      List.ofFn fun i => (p i, w.get i) := by
    have : Std.Irrefl fun p q : ℝ × Bool => p.1 < q.1 := ⟨fun p => lt_irrefl _⟩
    refine (pairwise_linePairs hp.injective).eq_of_mem_iff (List.pairwise_ofFn.2 fun i j hij =>
      hp hij) fun q => ?_
    rw [mem_linePairs, List.mem_ofFn']
    refine exists_congr fun i => ?_
    have hs : decide ((rowConfig w hp h01).speed i < 0) = w.get i := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      change (bif w.get i then -1 else 1 : ℝ) < 0 ↔ _
      cases w.get i <;> simp
    rw [hs]
    exact eq_comm
  rw [h, List.map_ofFn]
  exact List.ofFn_get w

variable {a b : List Bool} {M : FramedCurves 1 a b} {J J' : Set ℝ}

/-- Vertical lines over a row, seen in the box. -/
theorem isAlong_box (h : Runs M.carrier M.frameAt J' w p) (hJ : J ⊆ J') (hJ' : J ⊆ Ioo (-1) 2) :
    (rowConfig w hp h01).IsAlong J (boxPart M.still) (boxTangent fun y => M.frameAt y.1)
      (boxFraming fun y => M.frameAt y.1) := by
  have key : ∀ (x : Space) (i : Fin w.length),
    x = (rowConfig w hp h01).above i (HigherFusion.Ribbon.height x) ↔
      toCube x = place (p i) (toCube x FramedCurves.height) := fun x i => by
    have := fromCube_eq_iff (x := toCube x) (r := p i)
    rwa [fromCube_toCube] at this
  refine ⟨fun y hy => ?_, fun y hyM hy i hi => ?_⟩
  · have h1 := (h (toCube y.1) (hJ hy)).1
    exact (and_iff_left (hJ' hy)).trans (h1.trans (exists_congr fun i => (key _ i).symm))
  · have h1 := (h (toCube y.1) (hJ hy)).2 i ((key _ i).1 hi)
    obtain ⟨h2, h3⟩ :=
      box_of_signFrame (f := fun y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ => M.frameAt y.1)
      (y := y) h1
    refine ⟨h2.trans ?_, h3.trans ?_⟩
    · change _ = (bif w.get i then -1 else 1 : ℝ) • (!₂[0, 0, 1] : Space)
      ext j
      fin_cases j <;> simp
    · rfl

/-- Tangles that are vertical next to the faces, seen in the box. -/
theorem isEnded_box {p : Fin a.length → ℝ} {q : Fin b.length → ℝ} (hp : StrictMono p)
    (hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hq : StrictMono q) (hq01 : ∀ i, q i ∈ Ioo (0 : ℝ) 1)
    (h : Runs M.carrier M.frameAt (Iic (1 / 4)) a p)
    (h' : Runs M.carrier M.frameAt (Ici (3 / 4)) b q) :
    IsEnded (boxPart M.still) (boxTangent fun y => M.frameAt y.1) (boxFraming fun y =>
      M.frameAt y.1)
      (rowConfig a hp hp01) (rowConfig b hq hq01) where
  family := (isBoxFamily_box M.isFamily_still).toIsCurveFamily
  inside y hy := mem_Ioo_of_boxSet M.isFamily_still hy.1
  tangent := isFibreField_box M.isFamily_still
  continuous := (isFramingField_box M.isFamily_still).continuousOn
  normal y hy := boxFraming_ne_smul M.isFamily_still hy
  along₀ := isAlong_box hp hp01 h (fun t ht => ht.2.le) fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  along₁ := isAlong_box hq hq01 h' (fun t ht => ht.1.le) fun t ht =>
    ⟨lt_trans (by norm_num) ht.1, ht.2⟩

/-- A row of points. -/
theorem exists_row (n : ℕ) : ∃ p : Fin n → ℝ, StrictMono p ∧ ∀ i, p i ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun i => (i + 1 : ℝ) / (n + 1), fun i j hij => by
    have : (i : ℝ) < j := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith), fun i => ⟨by positivity, by
    have : (i : ℝ) < n := by exact_mod_cast i.2
    exact (div_lt_one (by positivity)).2 (by linarith)⟩⟩

/-- **Framed tangles with the same class are isotopic.** -/
theorem HasClass.isIsotopic {N : FramedCurves 1 a b} {g : TangleB.FramedHom a b} (hM : M.HasClass g)
    (hN : N.HasClass g) : M.IsIsotopic N := by
  obtain ⟨p, hp, hp01⟩ := exists_row a.length
  obtain ⟨q, hq, hq01⟩ := exists_row b.length
  obtain ⟨M', h, hb, ht⟩ := M.exists_runs_ends hp hp01 hq hq01
  obtain ⟨N', h', hb', ht'⟩ := N.exists_runs_ends hp hp01 hq hq01
  exact h.trans ((isIsotopic_of_isEnded _ _ (word_rowConfig hp hp01) (word_rowConfig hq hq01)
    (isEnded_box hp hp01 hq hq01 hb ht) (isEnded_box hp hp01 hq hq01 hb' ht') (hM.of_isIsotopic h)
    (hN.of_isIsotopic h')).trans h'.symm)

end FurtherTheorems.FramedCurves
