import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarPoints
import Canon.Published3.Bordism.FramedPoints

/-!
# Framed points as sequences of numbers

`Canon.Bordism.FramedPoints r` is a finite set of sequences that are zero in the end, with a frame
of `ℝ^(r + 1)` for every sequence, of which only the frames at the points matter. The official
framed points lie in the space `RealInfty` and have frames at the points only.

## Main definition

* `Published3.Links.PlanarPoints.toFramedPoints`: the official framed points.

## Main result

* `Published3.Links.PlanarPoints.framedPoints_agreement`
-/

noncomputable section

namespace Published3.Links.PlanarPoints

variable {r : ℕ}

/-- A sequence that is zero in the end, as a point of `ℝ^∞`. -/
def toRealInfty (x : ℕ → ℝ) (hx : ∃ N, ∀ j, N ≤ j → x j = 0) : RealInfty :=
  Finsupp.ofSupportFinite x <| by
    obtain ⟨N, hN⟩ := hx
    exact (Set.finite_lt_nat N).subset fun j hj => not_le.1 fun h => hj (hN j h)

/-- The official framed points with the same points and the same frames at them. -/
def toFramedPoints (X : Canon.Bordism.FramedPoints r) : FramedPoints (r + 1) where
  points := X.points.attach.map ⟨fun x => toRealInfty x.1 (X.eventually_zero x.1 x.2),
    fun _ _ h => Subtype.ext (congrArg DFunLike.coe h)⟩
  frame p := X.frame p.1
  linearIndependent p := X.linearIndependent _ <| by
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 p.2
    rw [← hx]
    exact x.2

/-- The points are the same. -/
theorem mem_points_toFramedPoints (X : Canon.Bordism.FramedPoints r) (x : RealInfty) :
    x ∈ (toFramedPoints X).points ↔ (x : ℕ → ℝ) ∈ X.points := by
  refine Finset.mem_map.trans ⟨?_, fun h => ⟨⟨x, h⟩, Finset.mem_attach _ _,
    DFunLike.coe_injective rfl⟩⟩
  rintro ⟨y, -, rfl⟩
  exact y.2

/-- Official framed points are given by the points and the frames. -/
theorem framedPoints_ext_iff {n : ℕ} {X Y : FramedPoints n} : X = Y ↔
    (∀ x, x ∈ X.points ↔ x ∈ Y.points) ∧ ∀ x hx hx', X.frame ⟨x, hx⟩ = Y.frame ⟨x, hx'⟩ := by
  constructor
  · rintro rfl
    exact ⟨fun _ => Iff.rfl, fun _ _ _ => rfl⟩
  · rintro ⟨h, h'⟩
    obtain ⟨P, f, hf⟩ := X
    obtain ⟨Q, g, hg⟩ := Y
    obtain rfl : P = Q := Finset.ext h
    obtain rfl : f = g := funext fun x => h' x.1 x.2 x.2
    rfl

/-- **Framed points.** All official framed points come from framed points of the proofs, and two of
these give the same ones if and only if they have the same points and the same frames at them. -/
theorem framedPoints_agreement :
    Function.Surjective (toFramedPoints (r := r)) ∧
      ∀ X Y : Canon.Bordism.FramedPoints r, toFramedPoints X = toFramedPoints Y ↔
        X.points = Y.points ∧ ∀ x ∈ X.points, X.frame x = Y.frame x := by
  classical
  refine ⟨fun Y => ?_, fun X Y => framedPoints_ext_iff.trans ?_⟩
  · have hY {x : ℕ → ℝ} : x ∈ Y.points.map ⟨DFunLike.coe, DFunLike.coe_injective⟩ ↔
        ∃ p : Y.points, p.1 = x := by simp
    refine ⟨⟨Y.points.map ⟨DFunLike.coe, DFunLike.coe_injective⟩, fun x h => ?_,
      fun x => if h : ∃ p : Y.points, p.1 = x then Y.frame h.choose else 0, fun x h => ?_⟩,
      framedPoints_ext_iff.2 ⟨fun x => ?_, fun x h h' => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := hY.1 h
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (Finsupp.support (M := ℝ) p.1)
      exact ⟨N, fun j hj => Finsupp.notMem_support_iff.1 fun h =>
        (Finset.mem_range.1 (hN h)).not_ge hj⟩
    · rw [dif_pos (hY.1 h)]
      exact Y.linearIndependent _
    · rw [mem_points_toFramedPoints, hY]
      exact ⟨fun ⟨p, hp⟩ => DFunLike.coe_injective hp ▸ p.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
    · have hx : ∃ p : Y.points, (p.1 : ℕ → ℝ) = x := ⟨⟨x, h'⟩, rfl⟩
      exact (dif_pos hx).trans
        (congrArg Y.frame (Subtype.ext (DFunLike.coe_injective hx.choose_spec)))
  · simp only [mem_points_toFramedPoints]
    constructor
    · rintro ⟨h, h'⟩
      have hP : X.points = Y.points := Finset.ext fun x =>
        ⟨fun hx => (h (toRealInfty x (X.eventually_zero x hx))).1 hx,
          fun hx => (h (toRealInfty x (Y.eventually_zero x hx))).2 hx⟩
      exact ⟨hP, fun x hx => h' (toRealInfty x (X.eventually_zero x hx)) hx
        ((Finset.ext_iff.1 hP x).1 hx)⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun x => by rw [h], fun x hx _ => h' x hx⟩

end Published3.Links.PlanarPoints
