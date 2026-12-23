/-
Khovanov homology of the left-handed trefoil over the field with two elements.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Diagram.ExistsCode
import Mathlib.Algebra.Field.ZMod

/-!
# Khovanov homology of the left-handed trefoil over two elements

The thirty enhanced states of the standard diagram with three negative crossings are sorted by
height and degree.  In each degree a few explicit minors bound the ranks of the differential from
below, one cycle bounds a rank from above, and counting gives the dimensions.

## Main results

* `KhovanovB.finrank_homology_leftTrefoilCode`: the dimensions on the standard diagram.
* `KhovanovB.finrank_homology_of_isDiagramOfSphere_leftTrefoil`: the same on every diagram of the
  left-handed trefoil of the 3-sphere.
-/

open scoped Manifold

namespace KhovanovB

open Module Diagram Diagram.Example

section RankBounds

variable {D : PD}

/-- The differential of a basis vector, read in one coordinate. -/
private theorem differential_single_eq_incidence (x y : EnhancedState D) :
    differential (ZMod 2) D (Pi.single x 1) y = (incidence D x y : ZMod 2) := by
  rw [differential_apply, Finset.sum_eq_single x (fun z _ hzx => by
    rw [Pi.single_eq_of_ne hzx, zero_mul]) (fun hx => absurd (Finset.mem_univ x) hx),
    Pi.single_eq_same, one_mul]

/-- Basis vectors of the right height and degree are chains of the piece. -/
private theorem single_mem_bracketPiece {a b : ℤ} {x : EnhancedState D}
    (hx : x.height = a ∧ x.qDegree = b) :
    (Pi.single x 1 : EnhancedState D → ZMod 2) ∈ bracketPiece (ZMod 2) D a b := by
  intro z hz
  by_cases hzx : z = x
  · rwa [hzx]
  · rw [Pi.single_eq_of_ne hzx] at hz
    exact absurd rfl hz

/-- A regular minor of size `k` bounds the rank of the differential from below. -/
private theorem le_finrank_map_of_minor {a b : ℤ} {k : ℕ} (x y : Fin k → EnhancedState D)
    (hx : ∀ r, (x r).height = a ∧ (x r).qDegree = b)
    (h : ∀ c : Fin k → ZMod 2,
      (∀ s, ∑ r, c r * (incidence D (x r) (y s) : ZMod 2) = 0) → c = 0) :
    k ≤ finrank (ZMod 2) ((bracketPiece (ZMod 2) D a b).map (differential (ZMod 2) D)) := by
  let v : Fin k → (EnhancedState D → ZMod 2) := fun r =>
    differential (ZMod 2) D (Pi.single (x r) 1)
  have hv : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    refine congrFun (h c fun s => ?_) r
    have h1 := congrFun hc (y s)
    simpa [v, differential_single_eq_incidence] using h1
  have hle : Submodule.span (ZMod 2) (Set.range v) ≤
      (bracketPiece (ZMod 2) D a b).map (differential (ZMod 2) D) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, rfl⟩
    exact Submodule.mem_map_of_mem (single_mem_bracketPiece (hx r))
  have h2 := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hv, Fintype.card_fin] at h2

/-- A nonzero cycle in a piece keeps the rank of the differential below the number of its
enhanced states. -/
private theorem finrank_map_lt_of_cycle {a b : ℤ} {k : ℕ} (x : Fin (k + 1) → EnhancedState D)
    (hxi : Function.Injective x) (hx : ∀ r, (x r).height = a ∧ (x r).qDegree = b)
    (h : ∀ y, ∑ r, (incidence D (x r) y : ZMod 2) = 0) :
    finrank (ZMod 2) ((bracketPiece (ZMod 2) D a b).map (differential (ZMod 2) D)) <
      finrank (ZMod 2) (bracketPiece (ZMod 2) D a b) := by
  let P := bracketPiece (ZMod 2) D a b
  let d := (differential (ZMod 2) D).domRestrict P
  let f : P := ⟨∑ r, Pi.single (x r) 1,
    Submodule.sum_mem _ fun r _ => single_mem_bracketPiece (hx r)⟩
  have hf : f ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg Subtype.val h0) (x 0)
    simp only [f, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single (0 : Fin (k + 1))
      (fun r _ hr => Pi.single_eq_of_ne (fun e => hr (hxi e).symm) 1)
      (fun h' => absurd (Finset.mem_univ _) h'), Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hker : f ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker]
    show differential (ZMod 2) D (∑ r, Pi.single (x r) 1) = 0
    funext y
    simpa [map_sum, differential_single_eq_incidence] using h y
  have h1 : 0 < finrank (ZMod 2) (LinearMap.ker d) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, hker⟩, fun e => hf (congrArg Subtype.val e)⟩
  have h2 := d.finrank_range_add_finrank_ker
  have h3 : LinearMap.range d = P.map (differential (ZMod 2) D) := by
    simp [d, LinearMap.range_domRestrict]
  rw [h3] at h2
  show finrank (ZMod 2) (P.map (differential (ZMod 2) D)) < finrank (ZMod 2) P
  omega

end RankBounds

/-- An enhanced state of the standard diagram of the left-handed trefoil: the smoothing and
darts on the circles labelled `x`. -/
private def leftState (s : (trefoilCode true).State) (xs : List (trefoilCode true).Dart) :
    EnhancedState (trefoilCode true) :=
  ⟨s, fun C => xs.any fun d => C == (trefoilCode true).dartCircle s d⟩

/-- The dart `i` at the crossing `c` of the standard diagram of the left-handed trefoil. -/
private def leftDart (c : Fin 3) (i : ZMod 4) : (trefoilCode true).Dart := (c, i)

/-- A state of the standard diagram of the left-handed trefoil. -/
private def smoothing (a b c : Bool) : (trefoilCode true).State := ![a, b, c]

/-- The heights and degrees of the thirty enhanced states of the standard diagram of the
left-handed trefoil, with multiplicities. -/
private def leftDegrees : Multiset (ℤ × ℤ) :=
  Multiset.replicate 1 (0, -3) + Multiset.replicate 3 (0, -1) + Multiset.replicate 3 (0, 1) +
    Multiset.replicate 1 (0, 3) + Multiset.replicate 3 (1, -1) + Multiset.replicate 6 (1, 1) +
    Multiset.replicate 3 (1, 3) + Multiset.replicate 3 (2, 1) + Multiset.replicate 3 (2, 3) +
    Multiset.replicate 1 (3, 1) + Multiset.replicate 2 (3, 3) + Multiset.replicate 1 (3, 5)

/-- The multiplicities of the four heights in each of the five degrees that occur. -/
private theorem count_leftDegrees {b : ℤ} (hb : b = -3 ∨ b = -1 ∨ b = 1 ∨ b = 3 ∨ b = 5) :
    Multiset.count (0, b) leftDegrees =
        (if b = -3 ∨ b = 3 then 1 else if b = 5 then 0 else 3) ∧
      Multiset.count (1, b) leftDegrees =
        (if b = -1 ∨ b = 3 then 3 else if b = 1 then 6 else 0) ∧
      Multiset.count (2, b) leftDegrees = (if b = 1 ∨ b = 3 then 3 else 0) ∧
      Multiset.count (3, b) leftDegrees =
        (if b = 3 then 2 else if b = 1 ∨ b = 5 then 1 else 0) := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- There are no enhanced states of height `-1` or `4`. -/
private theorem count_leftDegrees_eq_zero (b : ℤ) :
    Multiset.count (-1, b) leftDegrees = 0 ∧ Multiset.count (4, b) leftDegrees = 0 := by
  simp [leftDegrees]

/-- The enhanced states of the standard diagram of the left-handed trefoil have these heights and
degrees. -/
private theorem degrees_leftTrefoil :
    (Finset.univ : Finset (EnhancedState (trefoilCode true))).val.map
        (fun x => (x.height, x.qDegree)) = leftDegrees := by
  decide +kernel

/-- The rank of the differential on the chains of height `a` and degree `b`. -/
private noncomputable def leftRank (a b : ℤ) : ℕ :=
  finrank (ZMod 2)
    ((bracketPiece (ZMod 2) (trefoilCode true) a b).map (differential (ZMod 2) (trefoilCode true)))

private theorem rank_zero_three : 1 ≤ leftRank 0 3 :=
  le_finrank_map_of_minor ![leftState (smoothing false false false) []]
    ![leftState (smoothing true false false) []] (by decide +kernel) (by decide +kernel)

private theorem rank_one_three : 2 ≤ leftRank 1 3 :=
  le_finrank_map_of_minor
    ![leftState (smoothing true false false) [], leftState (smoothing false true false) []]
    ![leftState (smoothing true false true) [], leftState (smoothing false true true) []]
    (by decide +kernel) (by decide +kernel)

private theorem rank_two_three : 1 ≤ leftRank 2 3 :=
  le_finrank_map_of_minor ![leftState (smoothing true true false) []]
    ![leftState (smoothing true true true) [leftDart 0 0]] (by decide +kernel) (by decide +kernel)

private theorem rank_zero_one : 3 ≤ leftRank 0 1 :=
  le_finrank_map_of_minor
    ![leftState (smoothing false false false) [leftDart 0 0],
      leftState (smoothing false false false) [leftDart 0 2],
      leftState (smoothing false false false) [leftDart 1 0]]
    ![leftState (smoothing true false false) [leftDart 1 0],
      leftState (smoothing false true false) [leftDart 0 2],
      leftState (smoothing false false true) [leftDart 0 0]]
    (by decide +kernel) (by decide +kernel)

private theorem rank_one_one : 2 ≤ leftRank 1 1 :=
  le_finrank_map_of_minor
    ![leftState (smoothing true false false) [leftDart 0 0],
      leftState (smoothing false true false) [leftDart 0 0]]
    ![leftState (smoothing true false true) [leftDart 0 0],
      leftState (smoothing false true true) [leftDart 0 0]]
    (by decide +kernel) (by decide +kernel)

private theorem rank_two_one : 1 ≤ leftRank 2 1 :=
  le_finrank_map_of_minor ![leftState (smoothing true true false) [leftDart 0 0]]
    ![leftState (smoothing true true true) [leftDart 0 0, leftDart 0 1]]
    (by decide +kernel) (by decide +kernel)

private theorem rank_zero_neg_one : 2 ≤ leftRank 0 (-1) ∧ leftRank 0 (-1) < 3 := by
  refine ⟨le_finrank_map_of_minor
    ![leftState (smoothing false false false) [leftDart 0 0, leftDart 0 2],
      leftState (smoothing false false false) [leftDart 0 0, leftDart 1 0]]
    ![leftState (smoothing true false false) [leftDart 0 0, leftDart 1 0],
      leftState (smoothing false true false) [leftDart 0 0, leftDart 0 2]] (by decide +kernel) (by decide +kernel), ?_⟩
  refine lt_of_lt_of_eq (finrank_map_lt_of_cycle
    ![leftState (smoothing false false false) [leftDart 0 0, leftDart 0 2],
      leftState (smoothing false false false) [leftDart 0 0, leftDart 1 0],
      leftState (smoothing false false false) [leftDart 0 2, leftDart 1 0]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
  rw [EulerPoincare.finrank_of_mem_iff_supported _ _ (fun f => Iff.rfl), card_height_qDegree,
    degrees_leftTrefoil]
  decide

/-- **Khovanov homology of the standard diagram of the left-handed trefoil over two elements.** -/
theorem finrank_homology_leftTrefoilCode (i j : ℤ) :
    finrank (ZMod 2) (homology (ZMod 2) (trefoilCode true) (trefoilCodeOrientation true) i j) =
      if (i, j) ∈ ({(0, -1), (0, -3), (-2, -5), (-2, -7), (-3, -7), (-3, -9)} : Finset (ℤ × ℤ))
        then 1 else 0 := by
  -- the counting identity in every height and degree
  have key : ∀ a b : ℤ,
      (finrank (ZMod 2) (homology (ZMod 2) (trefoilCode true) (trefoilCodeOrientation true)
          (a - 3) (b - 6)) : ℤ) + leftRank a b + leftRank (a - 1) b =
        Multiset.count (a, b) leftDegrees := by
    intro a b
    have h := finrank_homology_eq_count_sub_finrank_map (ZMod 2)
      (PD.isPlanar (trefoilCode true)) (trefoilCodeOrientation true) 0 3 (by decide) (by decide)
      _ degrees_leftTrefoil (a - 3) (b - 6) a (a - 1) b (by push_cast; ring) rfl
      (by push_cast; ring)
    unfold leftRank
    omega
  obtain ⟨a, rfl⟩ : ∃ a, i = a - 3 := ⟨i + 3, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b - 6 := ⟨j + 6, by ring⟩
  by_cases hab : (a, b) ∈ leftDegrees
  · -- the counting identities in all heights of the degree `b`
    have e0 := key 0 b
    have e1 := key 1 b
    have e2 := key 2 b
    have e3 := key 3 b
    have em := key (-1) b
    have e4 := key 4 b
    have r03 := rank_zero_three
    have r13 := rank_one_three
    have r23 := rank_two_three
    have r01 := rank_zero_one
    have r11 := rank_one_one
    have r21 := rank_two_one
    have r0n := rank_zero_neg_one
    obtain ⟨cm, c4⟩ := count_leftDegrees_eq_zero b
    have hsupp : (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧
        (b = -3 ∨ b = -1 ∨ b = 1 ∨ b = 3 ∨ b = 5) := by
      simp only [leftDegrees, Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq, ne_eq]
        at hab
      omega
    obtain ⟨ha, hb⟩ := hsupp
    obtain ⟨c0, c1, c2, c3⟩ := count_leftDegrees hb
    norm_num at e0 e1 e2 e3 em e4
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;>
      norm_num [-Multiset.count_eq_zero] at c0 c1 c2 c3 ⊢ <;> omega
  · have h := key a b
    rw [Multiset.count_eq_zero_of_notMem hab] at h
    rw [if_neg]
    · omega
    · intro hm
      apply hab
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
      have hp : a = 3 ∧ (b = 5 ∨ b = 3) ∨ a = 1 ∧ (b = 1 ∨ b = -1) ∨
          a = 0 ∧ (b = -1 ∨ b = -3) := by
        omega
      rcases hp with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
        simp [leftDegrees]

/-- **Khovanov homology of the left-handed trefoil over two elements**, on every diagram of the
knot in the 3-sphere. -/
theorem finrank_homology_of_isDiagramOfSphere_leftTrefoil (D : PD) (o : D.Orientation)
    (hD : D.IsDiagramOfSphere o Knot.leftTrefoil.toSphere) (i j : ℤ) :
    finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      if (i, j) ∈ ({(0, -1), (0, -3), (-2, -5), (-2, -7), (-3, -7), (-3, -9)} : Finset (ℤ × ℤ))
        then 1 else 0 := by
  rw [← finrank_homology_leftTrefoilCode i j]
  obtain ⟨L, hL, hDL⟩ := hD
  obtain ⟨P, hP, L', hL', hPL⟩ := Diagram.PD.isDiagramOf_trefoilCode_leftTrefoil
  have hT : (trefoilCode true).IsDiagramOf (trefoilCodeOrientation true) L :=
    ⟨P, hP, L', ((Knot.Link.isotopic_toSphere_iff.1 hL).symm).trans hL', hPL⟩
  obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain (ZMod 2) (hDL.planarChain hT) i j
  exact e.finrank_eq

end KhovanovB
