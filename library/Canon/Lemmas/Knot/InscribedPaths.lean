/-
Inscribed polygons of isotopic knots, and tameness of polygonal knots.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.Knot.Polygonal
import Canon.Lemmas.Knot.PolygonTube
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Reidemeister.IsotopySlides

/-!
# Inscribed polygons of isotopic knots

A smooth knot of `ℝ³` has, for every large `n`, an inscribed polygon with `n + 1` vertices at
equally spaced parameters.  For isotopic knots these polygons are joined by a path in the space of
simple closed polygons; reversing a knot reverses the order of the vertices, which leaves the
polygon as a set unchanged.

## Main results

* `Knot.Link.exists_inscribed_path`: the path for isotopic knots.
* `Knot.Link.exists_inscribed_path_of_isotopicB_or_reverse`: the path for knots that are isotopic
  up to the direction.
* `Knot.IsPiecewiseLinearKnot.isTame`: piecewise linear knots are tame.
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Knot

section Reversal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- An edge of the polygon with the vertices in the opposite order is the opposite edge. -/
theorem polygonPath_comp_neg (v : Fin (n + 1) → E) (i : Fin (n + 1)) (s : ℝ) :
    polygonPath (fun j => v (-j)) (i, s) = polygonPath v (-i - 1, 1 - s) := by
  simp only [polygonPath, AffineMap.lineMap_apply_one_sub, sub_add_cancel, neg_add']

/-- The polygon with the vertices in the opposite order has the same points. -/
theorem image_polygonPath_comp_neg (v : Fin (n + 1) → E) :
    polygonPath (fun j => v (-j)) '' (univ ×ˢ Ico (0 : ℝ) 1) =
      polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  rw [image_polygonPath, image_polygonPath]
  rw [← ((Equiv.neg (Fin (n + 1))).trans (Equiv.subRight 1)).surjective.iUnion_comp
    fun i => segment ℝ (v i) (v (i + 1))]
  refine iUnion_congr fun i => ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [sub_add_cancel, segment_symm, ← neg_add']

/-- The polygon with the vertices in the opposite order is simple if the polygon is. -/
theorem injOn_polygonPath_comp_neg {v : Fin (n + 1) → E}
    (h : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (polygonPath fun j => v (-j)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  have hf : ∀ p ∈ (univ : Set (Fin (n + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∃ q ∈ (univ : Set (Fin (n + 1))) ×ˢ Ico (0 : ℝ) 1,
        polygonPath (fun j => v (-j)) p = polygonPath v q ∧
          q = if p.2 = 0 then (-p.1, (0 : ℝ)) else (-p.1 - 1, 1 - p.2) := by
    rintro ⟨i, s⟩ ⟨-, h0, h1⟩
    by_cases hs : s = 0
    · subst hs
      exact ⟨(-i, 0), ⟨mem_univ _, le_rfl, one_pos⟩, by simp [polygonPath], by simp⟩
    · exact ⟨(-i - 1, 1 - s), ⟨mem_univ _, by linarith,
        by have := lt_of_le_of_ne h0 (Ne.symm hs); linarith⟩,
        polygonPath_comp_neg v i s, by simp [hs]⟩
  intro p hp p' hp' he
  obtain ⟨q, hq, hpq, hq'⟩ := hf p hp
  obtain ⟨q', hq₂, hpq', hq₂'⟩ := hf p' hp'
  have hqq : q = q' := h hq hq₂ (hpq.symm.trans (he.trans hpq'))
  rw [hq', hq₂'] at hqq
  obtain ⟨i, s⟩ := p
  obtain ⟨i', s'⟩ := p'
  obtain ⟨-, h0, h1⟩ := hp
  obtain ⟨-, h0', h1'⟩ := hp'
  split_ifs at hqq with hs hs'
  all_goals simp_all only [Prod.mk.injEq]
  · simpa using hqq
  · linarith [hqq.2]
  · linarith [hqq.2]
  · exact ⟨by simpa using hqq.1, by linarith [hqq.2]⟩

end Reversal

namespace Link

/-- The point of a reversed knot at the vertex `-i` is the point of the knot at the vertex `i`. -/
theorem reverse_inscribed_neg (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
    (i : Fin (n + 1)) :
    k.reverse 0 (((-i : Fin (n + 1)) : ℕ) * (2 * Real.pi / (n + 1 : ℕ))) =
      k 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ))) := by
  change k 0 (-(((-i : Fin (n + 1)) : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) = _
  by_cases hi : i = 0
  · subst hi
    simp
  · have h : ((-i : Fin (n + 1)) : ℕ) = n + 1 - i := by
      rw [Fin.val_neg, if_neg hi]
    rw [h, Nat.cast_sub i.isLt.le, sub_mul, mul_div_cancel₀ _ (by positivity), neg_sub]
    exact (k.periodic 0).sub_eq _

/-- For large `n` the polygons with `n + 1` vertices inscribed in two isotopic knots of `ℝ³` are
joined by a path of simple closed polygons. -/
theorem exists_inscribed_path {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : k.IsotopicB k') :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ γ : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3), Continuous γ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (γ u)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
      γ 0 = (fun i : Fin (n + 1) => k 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) ∧
      γ 1 = fun i : Fin (n + 1) => k' 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ))) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hG := Reidemeister.isCurveFamily_of_isotopy F hF
  obtain ⟨N, κ, hκ, H⟩ := hG.exists_isEmbedded_of_close
  refine ⟨N, fun n hn => ?_⟩
  refine ⟨fun u i => F u 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ))),
    continuous_pi fun i => (hG.continuous 0).comp (continuous_id.prodMk continuous_const),
    fun u hu => ?_, rfl, rfl⟩
  have hemb := H (n + 1) (by omega) u hu 0
    (Reidemeister.inscribed (n + 1) 0 fun i => F u i) fun p => by
      rw [sub_self, norm_zero]
      positivity
  rintro ⟨i, s⟩ ⟨-, hs⟩ ⟨j, t⟩ ⟨-, ht⟩ he
  obtain ⟨hij, rfl⟩ := hemb ((0 : Fin 1), (i : ZMod (n + 1))) ((0 : Fin 1), (j : ZMod (n + 1)))
    s hs t ht (by
      simp only [Reidemeister.edgePoint, Reidemeister.inscribed, Reidemeister.cyclicNext, zero_add]
      simp only [polygonPath, AffineMap.lineMap_apply_module] at he
      exact he)
  exact Prod.ext (Prod.ext_iff.1 hij).2 rfl

/-- For large `n` the polygons with `n + 1` vertices inscribed in two knots of `ℝ³` that are
isotopic up to the direction are joined by a path of simple closed polygons, the last one being
run through in one of the two directions. -/
theorem exists_inscribed_path_of_isotopicB_or_reverse
    {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : k.IsotopicB k' ∨ k.reverse.IsotopicB k') :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ γ : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3), Continuous γ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (γ u)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
      γ 0 = (fun i : Fin (n + 1) => k 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) ∧
      polygonPath (γ 1) '' (univ ×ˢ Ico (0 : ℝ) 1) =
        polygonPath (fun i : Fin (n + 1) => k' 0 ((i : ℕ) * (2 * Real.pi / (n + 1 : ℕ)))) ''
          (univ ×ˢ Ico (0 : ℝ) 1) := by
  rcases h with h' | h'
  · obtain ⟨N, H⟩ := exists_inscribed_path h'
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨γ, hc, hi, h0, h1⟩ := H n hn
    exact ⟨γ, hc, hi, h0, by rw [h1]⟩
  · obtain ⟨N, H⟩ := exists_inscribed_path h'
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨γ, hc, hi, h0, h1⟩ := H n hn
    refine ⟨fun u i => γ u (-i), continuous_pi fun i => (continuous_apply (-i)).comp hc,
      fun u hu => injOn_polygonPath_comp_neg (hi u hu), ?_, ?_⟩
    · funext i
      change γ 0 (-i) = _
      rw [h0]
      exact reverse_inscribed_neg k n i
    · change polygonPath (fun i => γ 1 (-i)) '' _ = _
      rw [image_polygonPath_comp_neg, h1]

end Link

/-- A piecewise linear knot of the 3-sphere is tame: a simple closed polygon on the boundary of
the cube has a tube. -/
theorem IsPiecewiseLinearKnot.isTame {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsPiecewiseLinearKnot K) : IsTame K := by
  obtain ⟨n, v, hinj, himg⟩ := h
  have hK : roundNormalize '' (cubeProjection '' K) = K := by
    rw [image_image]
    exact (image_congr fun x _ => roundNormalize_cubeNormalize_coe x).trans (image_id K)
  obtain ⟨ν, hc, hi, hν⟩ := exists_solidTorus_of_closedPolygon_sphere v (polygonPath v)
    (fun _ _ => rfl) hinj fun p hp => by
      obtain ⟨x, -, hx⟩ : polygonPath v p ∈ cubeProjection '' K :=
        himg ▸ mem_image_of_mem _ hp
      rw [← hx]
      exact norm_cubeNormalize_coe x
  rw [himg, hK] at hν
  exact ⟨ν, (hc.isClosedEmbedding hi).isEmbedding, hν,
    hν ▸ range_mem_nhdsSet_image_core_of_chartedSpace hc hi⟩

end Knot
