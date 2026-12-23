/-
From a simple closed polygon to the polygons inscribed in its rounding, through simple polygons.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.MonotonePolygon
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Segment

/-!
# A polygon and the inscribed polygons of its rounded knot

A simple closed polygon of `ℝ³` becomes a smooth knot by rounding its corners.  The straight
interpolation of the two parametrised curves is a family of locally monotone simple closed curves,
so its fine inscribed polygons are simple.  Hence the polygon, cut into many edges, is joined to
every fine equally spaced inscribed polygon of the knot by a path of simple polygons with a fixed
number of vertices.

* `Knot.exists_link_forall_path_polygonPath`: the knot, the ambient isotopy in the 3-sphere and
  the paths of polygons.
-/

open Set
open scoped Manifold

namespace Knot

/-- A chain of points on a segment from one end to the other covers the segment with its steps. -/
theorem exists_mem_segment_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {x y z : E} {k : ℕ}
    (hk : 1 ≤ k) (a : ℕ → E) (h0 : a 0 = x) (hk' : a k = y)
    (ha : ∀ i ≤ k, a i ∈ segment ℝ x y) (hz : z ∈ segment ℝ x y) :
    ∃ i < k, z ∈ segment ℝ (a i) (a (i + 1)) := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  have hc : ∀ i, ∃ c : ℝ, (i = 0 → c = 0) ∧ (i = k → c = 1) ∧
      (i ≤ k → AffineMap.lineMap x y c = a i) := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨0, fun _ => rfl, fun h => absurd h (by omega), fun _ => by simp [h0]⟩
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨1, fun h => absurd h hi, fun _ => rfl, fun _ => by simp [hk']⟩
    by_cases hle : i ≤ k
    · obtain ⟨c, -, hc⟩ := (segment_eq_image_lineMap ℝ x y ▸ ha i hle :)
      exact ⟨c, fun h => absurd h hi, fun h => absurd h hik, fun _ => hc⟩
    · exact ⟨0, fun _ => rfl, fun h => absurd h hik, fun h => absurd h hle⟩
  choose c hc0 hck hca using hc
  have key : ∀ l, 1 ≤ l → s ≤ c l → ∃ i < l, c i ≤ s ∧ s ≤ c (i + 1) := by
    intro l
    induction l with
    | zero => omega
    | succ l ih =>
      intro _ hl
      by_cases h : s ≤ c l
      · rcases Nat.eq_zero_or_pos l with rfl | hl'
        · exact ⟨0, by omega, (hc0 0 rfl).symm ▸ hs.1, hl⟩
        · obtain ⟨i, hi, h'⟩ := ih hl' h
          exact ⟨i, by omega, h'⟩
      · exact ⟨l, by omega, (not_le.1 h).le, hl⟩
  obtain ⟨i, hi, h₁, h₂⟩ := key k hk ((hck k rfl).symm ▸ hs.2)
  refine ⟨i, hi, ?_⟩
  rw [← hca i hi.le, ← hca (i + 1) hi, ← image_segment, segment_eq_Icc (h₁.trans h₂)]
  exact mem_image_of_mem _ ⟨h₁, h₂⟩

/-- The parameters `t` cut the period `[0, n + 1]` into `m + 1` steps, `k` of them in every unit
interval but the last. -/
theorem exists_polygon_subdivision (n m k : ℕ) (hk : 1 ≤ k) (hkm : (n + 1) * k ≤ m + 1) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t (m + 1) = n + 1 ∧
      (∀ i ≤ m, t i < t (i + 1) ∧ t (i + 1) ≤ t i + 1 / k) ∧
      (∀ i ≤ m, ∃ j : Fin (n + 1),
        t i ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1) ∧ t (i + 1) ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1)) ∧
      ∀ j : Fin (n + 1), ∃ i₀ l : ℕ, 1 ≤ l ∧ i₀ + l ≤ m + 1 ∧ t i₀ = (j : ℕ) ∧
        t (i₀ + l) = (j : ℕ) + 1 ∧ ∀ i ≤ l, t (i₀ + i) ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1) := by
  obtain ⟨d, hd⟩ : ∃ d, m + 1 = n * k + d := ⟨m + 1 - n * k, by
    have : n * k ≤ (n + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ n)
    omega⟩
  have hdk : k ≤ d := by
    have : (n + 1) * k = n * k + k := Nat.succ_mul n k
    omega
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdk' : (1 : ℝ) / d ≤ 1 / k := one_div_le_one_div_of_le hk₀ (by exact_mod_cast hdk)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ,
      ∀ i : ℕ, t i = if i ≤ n * k then (i : ℝ) / k else (n : ℝ) + ((i : ℝ) - n * k) / d :=
    ⟨_, fun _ => rfl⟩
  have htl : ∀ i : ℕ, i ≤ n * k → t i = (i : ℝ) / k := fun i hi => by rw [ht, if_pos hi]
  have htr : ∀ i : ℕ, n * k ≤ i → t i = (n : ℝ) + ((i : ℝ) - n * k) / d := fun i hi => by
    rcases hi.eq_or_lt with rfl | h
    · rw [htl _ le_rfl]
      push_cast
      rw [mul_div_assoc, div_self hk₀.ne', sub_self, zero_div]
      ring
    · rw [ht, if_neg (by omega)]
  have hm1 : ((m : ℝ) + 1) = n * k + d := by exact_mod_cast hd
  refine ⟨t, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · rw [htl 0 (Nat.zero_le _)]
    simp
  · rw [htr _ (by omega)]
    push_cast
    rw [hm1, add_sub_cancel_left, div_self hd₀.ne']
  · by_cases h : i + 1 ≤ n * k
    · rw [htl i (by omega), htl _ h]
      push_cast
      rw [add_div]
      exact ⟨by linarith [one_div_pos.2 hk₀], le_rfl⟩
    · rw [htr i (by omega), htr _ (by omega)]
      push_cast
      rw [add_sub_right_comm, add_div, ← add_assoc]
      exact ⟨by linarith [one_div_pos.2 hd₀], by linarith⟩
  · by_cases h : i + 1 ≤ n * k
    · have hj : i / k < n + 1 := by
        have h1 : i / k < n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
        omega
      refine ⟨⟨i / k, hj⟩, ?_⟩
      have h1 : ((i / k : ℕ) : ℝ) * k ≤ i := by exact_mod_cast Nat.div_mul_le_self i k
      have h2 : (i : ℝ) + 1 ≤ (((i / k : ℕ) : ℝ) + 1) * k := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ i (by omega) |>.trans_eq
          (Nat.mul_comm _ _))
      rw [htl i (by omega), htl _ h]
      simp only [mem_Icc, le_div_iff₀ hk₀, div_le_iff₀ hk₀]
      push_cast
      refine ⟨⟨h1, ?_⟩, ?_, h2⟩ <;> linarith
    · refine ⟨Fin.last n, ?_⟩
      have h1 : (n : ℝ) * k ≤ i := by exact_mod_cast (show n * k ≤ i by omega)
      have h2 : (i : ℝ) + 1 ≤ n * k + d := by exact_mod_cast (show i + 1 ≤ n * k + d by omega)
      rw [htr i (by omega), htr _ (by omega)]
      simp only [Fin.val_last, mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left,
        le_div_iff₀ hd₀, div_le_iff₀ hd₀]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rcases (Nat.le_of_lt_succ j.isLt).eq_or_lt with hj | hj
    · refine ⟨n * k, d, by omega, by omega, ?_, ?_, fun i hi => ?_⟩ <;>
        rw [hj, htr _ (by omega)] <;> push_cast
      · rw [sub_self, zero_div, add_zero]
      · rw [add_sub_cancel_left, div_self hd₀.ne']
      · rw [add_sub_cancel_left, mem_Icc, le_add_iff_nonneg_right, add_le_add_iff_left,
          div_le_one hd₀]
        exact ⟨div_nonneg (Nat.cast_nonneg i) hd₀.le, by exact_mod_cast hi⟩
    · have hjk : (j : ℕ) * k + k ≤ n * k := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right k hj
      refine ⟨(j : ℕ) * k, k, hk, by omega, ?_, ?_, fun i hi => ?_⟩ <;>
        rw [htl _ (by omega)] <;> push_cast
      · field_simp
      · field_simp
      · simp only [mem_Icc, le_div_iff₀ hk₀, div_le_iff₀ hk₀]
        have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- **A polygon and its rounding.**  For a simple closed polygon of `ℝ³` there is a smooth knot
whose image in the 3-sphere is ambient isotopic to that of the polygon and such that, for all
large `m` and every offset `a`, some continuous path of simple polygons with `m + 1` vertices
leads from a polygon with the same points as the given one to the polygon inscribed in the knot
at the parameters `a + i * (2π / (m + 1))`. -/
theorem exists_link_forall_path_polygonPath {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (hinj : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      AmbientIsotopic (stereoInv '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)))
        K.toSphere.carrier ∧
      ∃ N : ℕ, ∀ m, N ≤ m → ∀ a : ℝ, ∃ V : ℝ → Fin (m + 1) → EuclideanSpace ℝ (Fin 3),
        Continuous V ∧ (∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (V u)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
        polygonPath (V 0) '' (univ ×ˢ Ico (0 : ℝ) 1) =
          polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) ∧
        V 1 = fun i : Fin (m + 1) =>
          K 0 (a + (i : ℕ) * (2 * Real.pi / ((m : ℝ) + 1))) := by
  obtain ⟨p, γ, K, Ψ, hΨc, hΨ0, ⟨R, hR⟩, -, hK, hpc, hγc, hper, hγper, hedge, hKγ, hqinj,
    hqwin⟩ := exists_family_round_param v hinj isClosed_empty (empty_disjoint _)
  refine ⟨K, ?_, ?_⟩
  · rw [Link.carrier_toSphere, hK]
    exact ambientIsotopic_stereoInv_image_of_family Ψ hΨc hΨ0 R hR _
  have hL : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ u s, G u s = (1 - u) • p s + u • γ s := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh, H⟩ := exists_forall_path_polygonPath_of_monotone (G := G) hL
    (by
      simp only [hG]
      fun_prop)
    (fun u s => by rw [hG, hG, hper, hγper])
    (fun u hu s t e => hqinj u hu s t (by rwa [hG, hG] at e))
    (fun s => by
      obtain ⟨w, ρ, hρ, hw⟩ := hqwin s
      exact ⟨w, ρ, hρ, fun u hu => by simpa only [hG] using hw u hu⟩)
  have hnext : ∀ j : Fin (n + 1), p ((j : ℕ) + 1) = v (j + 1) := by
    intro j
    rw [← (hedge (j + 1)).1, Fin.val_add_one]
    split_ifs with hj
    · rw [hj, Fin.val_last]
      simpa using hper 0
    · push_cast
      rfl
  have hin : ∀ (j : Fin (n + 1)) (s : ℝ), s ∈ Icc ((j : ℕ) : ℝ) ((j : ℕ) + 1) →
      p s ∈ segment ℝ (v j) (v (j + 1)) := fun j s hs => by
    simpa using (hedge j).2 (s - (j : ℕ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(n + 1) * (⌈1 / h⌉₊ + 1), fun m hm a => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈1 / h⌉₊ + 1 := ⟨_, rfl⟩
  rw [← hk] at hm
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkh : 1 / (k : ℝ) ≤ h := by
    rw [div_le_iff₀ hk₀, mul_comm, ← div_le_iff₀ hh]
    exact (Nat.le_ceil _).trans (by rw [hk]; push_cast; linarith)
  obtain ⟨t, ht0, htend, htstep, htedge, htmarks⟩ :=
    exists_polygon_subdivision n m k (by omega) (by omega)
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ, ∀ i : ℕ,
      t' i = ((n : ℝ) + 1) / (2 * Real.pi) * (a + i * (2 * Real.pi / ((m : ℝ) + 1))) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ i : ℕ, t' (i + 1) = t' i + ((n : ℝ) + 1) / ((m : ℝ) + 1) := fun i => by
    rw [ht', ht']
    push_cast
    field_simp
    ring
  obtain ⟨V, hV, hVinj, hV0, hV1⟩ := H m t t' (by rw [ht0, htend, zero_add])
    (by
      rw [ht', ht']
      push_cast
      field_simp
      ring)
    (fun i hi => ⟨(htstep i hi).1, (htstep i hi).2.trans (by linarith)⟩)
    (fun i _ => by
      refine ⟨by rw [hd]; linarith [div_pos hL (show (0 : ℝ) < (m : ℝ) + 1 by positivity)], ?_⟩
      have h1 : ((n : ℝ) + 1) / ((m : ℝ) + 1) ≤ 1 / k := by
        rw [div_le_div_iff₀ (by positivity) hk₀, one_mul]
        exact_mod_cast (show (n + 1) * k ≤ m + 1 by omega)
      rw [hd]
      linarith)
  refine ⟨V, hV, hVinj, ?_, ?_⟩
  · rw [image_polygonPath, image_polygonPath, hV0]
    have hG0 : ∀ s, G 0 s = p s := fun s => by simp [hG]
    simp only [hG0]
    -- the next vertex of the last edge
    have hsucc : ∀ i : Fin (m + 1), p (t ((i + 1 : Fin (m + 1)) : ℕ)) = p (t ((i : ℕ) + 1)) := by
      intro i
      rw [Fin.val_add_one]
      split_ifs with hi
      · rw [hi, Fin.val_last, htend, ht0]
        simpa using (hper 0).symm
      · rfl
    refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j z hz => ?_)
    · obtain ⟨j, h₁, h₂⟩ := htedge i i.is_le
      rw [hsucc]
      exact ((convex_segment _ _).segment_subset (hin j _ h₁) (hin j _ h₂)).trans
        (subset_iUnion (fun j => segment ℝ (v j) (v (j + 1))) j)
    · obtain ⟨i₀, l, hl, hle, h₁, h₂, h₃⟩ := htmarks j
      obtain ⟨i, hi, hz'⟩ := exists_mem_segment_succ hl (fun i => p (t (i₀ + i)))
        (by rw [add_zero, h₁]; exact (hedge j).1) (by rw [h₂]; exact hnext j)
        (fun i hi => hin j _ (h₃ i hi)) hz
      refine mem_iUnion.2 ⟨⟨i₀ + i, by omega⟩, ?_⟩
      rw [hsucc]
      exact hz'
  · rw [hV1]
    funext i
    rw [hG, hKγ, ht']
    simp

end Knot
