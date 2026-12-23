/-
The comparison of forms and cochains on the triangulated circle.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Circle
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Comparison

/-!
# The comparison of forms and cochains on the triangulated circle

On the circle `ℝ / ℤ`, triangulated by the boundary of a triangle, with the trivial connection
and frames with constant values, the closed one-form `X dt` corresponds to the cochains `c` of
degree one with `c {0, 1} + c {1, 2} - c {0, 2} = -X`: the primitives of the form over the open
stars of the vertices are the angle times `X`, up to constants, and the angles over the open
stars of the vertices `0` and `2` differ by a full turn over the edge `{0, 2}`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Manifold IsReidemeisterTorsion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- **The comparison on the circle, in degree one.**  On the circle `ℝ / ℤ`, triangulated by the
boundary of a triangle, take the trivial connection and the frames with the constant values
`u j` over the open stars.  A cochain `c` corresponds to the closed form `X dt` exactly when
`c {0, 1} + c {1, 2} - c {0, 2} = -X`, the cochains being read as elements of the Lie algebra in
the frame `u`.  The left side is the value of the cochain on the circle, run once through the
vertices `0`, `1`, `2`; the form `X dt` has the integral `X`. -/
theorem isDeRhamCocycle_circleForm_iff {u : Fin r → 𝔸}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G)) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (c : Finset (Fin 3) → Fin r → ℝ) :
    IsDeRhamCocycle (Connection.trivial (𝓡 1) (FlatTorus 1) G) circleTriangulation
        (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) 1 0
        (fun _ => circleForm X) c ↔
      ∑ j, (c {0, 1} j + c {1, 2} j - c {0, 2} j) • u j = -X := by
  have hface : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ faces circleTriangulation := fun v =>
    mem_faces_circleTriangulation ⟨Finset.singleton_nonempty v,
      (by decide : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ≠ Finset.univ) v⟩
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have hframe : ∀ (s : Finset (Fin 3)) (x : FlatTorus 1), x ∈ openStarB circleTriangulation s →
      ∑ j, c s j • (openStarB circleTriangulation s).indicator (fun _ => u j) x =
        ∑ j, c s j • u j := fun s x hx => by
    simp only [Set.indicator_of_mem hx]
  -- the angles over the open stars of the edges
  have lift01 : ∀ x ∈ openStarB circleTriangulation {0, 1},
      circleLift (circleCut {1}) x = circleLift (circleCut {0}) x := by
    intro x hx
    have a := circleLift_circleCut (hface 1) h01 (by decide) hx
    have b := circleLift_circleCut (hface 0) h01 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a b
    rw [a, b]
  have lift12 : ∀ x ∈ openStarB circleTriangulation {1, 2},
      circleLift (circleCut {2}) x = circleLift (circleCut {1}) x := by
    intro x hx
    have a := circleLift_circleCut (hface 2) h12 (by decide) hx
    have b := circleLift_circleCut (hface 1) h12 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a b
    rw [a, b]
  have lift02 : ∀ x ∈ openStarB circleTriangulation {0, 2},
      circleLift (circleCut {2}) x = circleLift (circleCut {0}) x + 1 := by
    intro x hx
    have a := circleLift_circleCut (hface 2) h02 (by decide) hx
    have b := circleLift_circleCut (hface 0) h02 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a
    rw [if_pos (by decide)] at b
    rw [a, b]
    ring
  have hsplit : ∑ j, (c {0, 1} j + c {1, 2} j - c {0, 2} j) • u j =
      ∑ j, c {0, 1} j • u j + ∑ j, c {1, 2} j • u j - ∑ j, c {0, 2} j • u j := by
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  constructor
  · rintro ⟨θ, h1, h0⟩
    have key : ∀ v : Fin 3, ∃ C : 𝔸, ∀ x ∈ openStarB circleTriangulation {v},
        θ {v} x ![] = circleLift (circleCut {v}) x • X + C := by
      intro v
      obtain ⟨C, -, hC⟩ := exists_eq_circleLift_smul_add_of_function (G := G)
        (f := fun x => θ {v} x ![]) (isOpen_openStar circleTriangulation {v})
        (isPreconnected_openStar circleTriangulation (hface v)) (c := circleCut {v})
        (fun x hx => ne_angle_circleCut (hface v) hx) hX (fun x hx => by
          obtain ⟨a1, a2, a3⟩ := h1 {v} (hface v) (Finset.card_singleton v) x hx
          rw [← Manifold.eq_constOfIsEmpty (θ {v})]
          exact ⟨a1, a2 ![], a3⟩)
      exact ⟨C, hC⟩
    choose C hC using key
    have hval : ∀ (s : Finset (Fin 3)) (a b : Fin 3), a < b → s = {a, b} →
        s ∈ faces circleTriangulation → ∀ x ∈ openStarB circleTriangulation s,
        θ {b} x ![] - θ {a} x ![] = ∑ j, c s j • u j := by
      intro s a b hab hs hsf x hx
      subst hs
      have e := h0 {a, b} hsf (by rw [Finset.card_pair hab.ne]) x hx
      simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply] at e
      have h00 : (0 : Fin 0 → TangentSpace (𝓡 1) x) = ![] := Subsingleton.elim _ _
      rw [sum_erase_pair (fun t => θ t x 0) hab, hframe _ x hx, h00] at e
      exact e
    have E01 : C 1 - C 0 = ∑ j, c {0, 1} j • u j := by
      obtain ⟨x, hx⟩ := openStar_nonempty circleTriangulation h01
      have e := hval {0, 1} 0 1 (by decide) rfl h01 x hx
      rw [hC 1 x (openStar_anti circleTriangulation (by decide) hx),
        hC 0 x (openStar_anti circleTriangulation (by decide) hx), lift01 x hx] at e
      rw [← e]
      abel
    have E12 : C 2 - C 1 = ∑ j, c {1, 2} j • u j := by
      obtain ⟨x, hx⟩ := openStar_nonempty circleTriangulation h12
      have e := hval {1, 2} 1 2 (by decide) rfl h12 x hx
      rw [hC 2 x (openStar_anti circleTriangulation (by decide) hx),
        hC 1 x (openStar_anti circleTriangulation (by decide) hx), lift12 x hx] at e
      rw [← e]
      abel
    have E02 : X + C 2 - C 0 = ∑ j, c {0, 2} j • u j := by
      obtain ⟨x, hx⟩ := openStar_nonempty circleTriangulation h02
      have e := hval {0, 2} 0 2 (by decide) rfl h02 x hx
      rw [hC 2 x (openStar_anti circleTriangulation (by decide) hx),
        hC 0 x (openStar_anti circleTriangulation (by decide) hx), lift02 x hx, add_smul,
        one_smul] at e
      rw [← e]
      abel
    rw [hsplit, ← E01, ← E12, ← E02]
    abel
  · intro hsum
    rw [hsplit] at hsum
    set S01 : 𝔸 := ∑ j, c {0, 1} j • u j with hS01
    set S12 : 𝔸 := ∑ j, c {1, 2} j • u j with hS12
    set S02 : 𝔸 := ∑ j, c {0, 2} j • u j with hS02
    have hSmem : ∀ s : Finset (Fin 3), ∑ j, c s j • u j ∈ Submodule.span ℝ (lieAlgebra G) :=
      fun s => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hu j)
    set D : Finset (Fin 3) → 𝔸 := fun s =>
      if s = {1} then S01 else if s = {2} then S01 + S12 else 0 with hD
    have hDmem : ∀ s, D s ∈ Submodule.span ℝ (lieAlgebra G) := by
      intro s
      simp only [hD]
      split_ifs
      · exact hSmem _
      · exact Submodule.add_mem _ (hSmem _) (hSmem _)
      · exact Submodule.zero_mem _
    have hD0 : D {0} = 0 := by simp [hD]
    have hD1 : D {1} = S01 := by simp [hD]
    have hD2 : D {2} = S01 + S12 := by
      have h21 : ({2} : Finset (Fin 3)) ≠ {1} := by decide
      simp [hD, h21]
    refine ⟨fun s x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
      (circleLift (circleCut s) x • X + D s), fun s hs _ x hx =>
        ⟨contDiffWithinAt_formInChart_circleLift_smul _ X _ (ne_angle_circleCut hs hx),
          fun v => Submodule.add_mem _ (Submodule.smul_mem _ _ hX) (hDmem s),
          covariantExtDeriv_circleLift_smul _ X _ (ne_angle_circleCut hs hx)⟩, ?_⟩
    intro s hs hcard x hx
    have hval : ∀ a b : Fin 3, a < b → s = {a, b} →
        (∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card •
          (fun (t : Finset (Fin 3)) (x : FlatTorus 1) =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
              (circleLift (circleCut t) x • X + D t)) (s.erase v)) x 0 =
          (circleLift (circleCut {b}) x • X + D {b}) -
            (circleLift (circleCut {a}) x • X + D {a}) := by
      intro a b hab hsab
      subst hsab
      simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply]
      exact sum_erase_pair (fun t => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡 1) x) (Fin 0) (circleLift (circleCut t) x • X + D t) 0) hab
    rw [hframe s x hx]
    rcases eq_of_mem_faces_circleTriangulation_of_card hs hcard with rfl | rfl | rfl
    · refine (hval 0 1 (by decide) rfl).trans ?_
      rw [lift01 x hx, hD0, hD1, ← hS01]
      abel
    · refine (hval 1 2 (by decide) rfl).trans ?_
      rw [lift12 x hx, hD1, hD2, ← hS12]
      abel
    · refine (hval 0 2 (by decide) rfl).trans ?_
      rw [lift02 x hx, hD0, hD2, add_smul, one_smul, ← hS02]
      have : S02 = X + S01 + S12 := by
        have h := hsum
        rw [sub_eq_iff_eq_add] at h
        rw [← sub_eq_zero]
        have : S01 + S12 = -X + S02 := h
        rw [sub_eq_zero]
        calc S02 = X + (-X + S02) := by abel
          _ = X + (S01 + S12) := by rw [this]
          _ = X + S01 + S12 := by abel
      rw [this]
      abel

end Gauge
