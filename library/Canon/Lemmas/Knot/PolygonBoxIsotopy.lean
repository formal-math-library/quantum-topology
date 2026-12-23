/-
Polygons of a box of ℝ³ whose roundings are isotopic up to direction are PL isotopic in the box.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.InscribedPaths
import Canon.Lemmas.Knot.PolygonRoundingPath
import Canon.Lemmas.PiecewiseLinear.PolygonChain

/-!
# Piecewise linear isotopy of polygons through rounded knots

Two simple closed polygons of a box are rounded to smooth knots.  If these are smoothly isotopic
up to direction, then the polygons are joined by paths of simple polygons.  Shrunk into the box,
these paths are piecewise linear isotopies.

## Main results

* `Knot.boxIsotopic_of_isotopicB_or_reverse`: the statement.
-/

noncomputable section

open Set PiecewiseLinear
open scoped Manifold

namespace Knot

/-- The coordinates of the points of a polygon form the polygon of the coordinates. -/
theorem image_polygonPath_ofLp {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))
    (S : Set (Fin (n + 1) × ℝ)) :
    polygonPath (fun i => WithLp.ofLp (v i)) '' S = WithLp.ofLp '' (polygonPath v '' S) := by
  rw [image_image]
  exact image_congr fun p _ =>
    polygonPath_linear_comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap v p

/-- The coordinates of a simple polygon form a simple polygon. -/
theorem injOn_polygonPath_ofLp {n : ℕ} {v : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (polygonPath fun i => WithLp.ofLp (v i)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  intro p hp q hq he
  have e : ∀ r, polygonPath (fun i => WithLp.ofLp (v i)) r = WithLp.ofLp (polygonPath v r) :=
    polygonPath_linear_comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv.toLinearMap v
  rw [e, e] at he
  exact h hp hq (WithLp.ofLp_injective _ he)

/-- The small multiples of the two ends of a path of simple polygons of Euclidean space are
isotopic in a box. -/
theorem exists_forall_boxIsotopic_smul_ofLp {n : ℕ} {R : ℝ} (hR : 0 < R)
    {γ : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 3)} (hc : Continuous γ)
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (polygonPath (γ u)) (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ δ > 0, ∀ c ∈ Ioc (0 : ℝ) δ,
      BoxIsotopic R
          ((c • ·) '' (WithLp.ofLp '' (polygonPath (γ 0) '' (univ ×ˢ Ico (0 : ℝ) 1))))
          ((c • ·) '' (WithLp.ofLp '' (polygonPath (γ 1) '' (univ ×ˢ Ico (0 : ℝ) 1)))) ∧
        BoxIsotopic R
          ((c • ·) '' (WithLp.ofLp '' (polygonPath (γ 1) '' (univ ×ˢ Ico (0 : ℝ) 1))))
          ((c • ·) '' (WithLp.ofLp '' (polygonPath (γ 0) '' (univ ×ˢ Ico (0 : ℝ) 1)))) := by
  simp only [← image_polygonPath_ofLp]
  exact exists_forall_boxIsotopic_smul (v := fun u i => WithLp.ofLp (γ u i)) hR
    (continuous_pi fun i => (PiLp.continuous_ofLp 2 _).comp
      ((continuous_apply i).comp hc)).continuousOn
    fun u hu => injOn_polygonPath_ofLp (hγ u hu)

/-- Suppose that knots of `ℝ³` with ambient isotopic images in the 3-sphere are isotopic up to the
direction.  Then two simple closed polygons of a box of `ℝ³` whose images in the 3-sphere are
ambient isotopic are carried into each other by a piecewise linear isotopy supported in the
box. -/
theorem boxIsotopic_of_isotopicB_or_reverse {n₁ n₂ : ℕ} {R : ℝ}
    {v₁ : Fin (n₁ + 1) → Fin 3 → ℝ} {v₂ : Fin (n₂ + 1) → Fin 3 → ℝ}
    (hv₁ : InjOn (polygonPath v₁) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv₂ : InjOn (polygonPath v₂) (univ ×ˢ Ico (0 : ℝ) 1)) (hR₁ : ‖v₁‖ < R) (hR₂ : ‖v₂‖ < R)
    (hdir : ∀ k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      AmbientIsotopic k.toSphere.carrier k'.toSphere.carrier →
        k.IsotopicB k' ∨ k.reverse.IsotopicB k')
    (h : AmbientIsotopic
      (stereoInv '' (WithLp.toLp 2 '' (polygonPath v₁ '' (univ ×ˢ Ico (0 : ℝ) 1))))
      (stereoInv '' (WithLp.toLp 2 '' (polygonPath v₂ '' (univ ×ˢ Ico (0 : ℝ) 1))))) :
    BoxIsotopic R (polygonPath v₁ '' (univ ×ˢ Ico (0 : ℝ) 1))
      (polygonPath v₂ '' (univ ×ˢ Ico (0 : ℝ) 1)) := by
  have hR : 0 < R := (norm_nonneg v₁).trans_lt hR₁
  have htoLp : ∀ {m : ℕ} (v : Fin (m + 1) → Fin 3 → ℝ),
      WithLp.toLp 2 '' (polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1)) =
        polygonPath (fun i => WithLp.toLp 2 (v i)) '' (univ ×ˢ Ico (0 : ℝ) 1) := fun {m} v => by
    rw [image_image]
    exact image_congr fun p _ => (polygonPath_linear_comp
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toLinearMap v p).symm
  have hinj : ∀ {m : ℕ} (v : Fin (m + 1) → Fin 3 → ℝ),
      InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1) →
      InjOn (polygonPath fun i => WithLp.toLp 2 (v i) : _ → EuclideanSpace ℝ (Fin 3))
        (univ ×ˢ Ico (0 : ℝ) 1) := fun {m} v hv p hp q hq he => by
    have e : ∀ r, polygonPath (fun i => WithLp.toLp 2 (v i)) r = WithLp.toLp 2 (polygonPath v r) :=
      polygonPath_linear_comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toLinearMap v
    rw [e, e] at he
    exact hv hp hq ((EuclideanSpace.equiv (Fin 3) ℝ).symm.injective he)
  simp only [htoLp] at h
  obtain ⟨k₁, hk₁, N₁, H₁⟩ := exists_link_forall_path_polygonPath _ (hinj v₁ hv₁)
  obtain ⟨k₂, hk₂, N₂, H₂⟩ := exists_link_forall_path_polygonPath _ (hinj v₂ hv₂)
  obtain ⟨N, H⟩ := Link.exists_inscribed_path_of_isotopicB_or_reverse
    (hdir k₁ k₂ ((hk₁.symm.trans h).trans hk₂))
  set m := max N (max N₁ N₂)
  obtain ⟨γ₁, hc₁, hi₁, h₁0, h₁1⟩ := H₁ m ((le_max_left _ _).trans (le_max_right _ _)) 0
  obtain ⟨γ₂, hc₂, hi₂, h₂0, h₂1⟩ := H₂ m ((le_max_right _ _).trans (le_max_right _ _)) 0
  obtain ⟨γ, hc, hi, h0, h1⟩ := H m (le_max_left _ _)
  obtain ⟨δ₁, hδ₁, B₁⟩ := exists_forall_boxIsotopic_smul_ofLp hR hc₁ hi₁
  obtain ⟨δ₂, hδ₂, B₂⟩ := exists_forall_boxIsotopic_smul_ofLp hR hc₂ hi₂
  obtain ⟨δ, hδ, B⟩ := exists_forall_boxIsotopic_smul_ofLp hR hc hi
  set c := min 1 (min δ (min δ₁ δ₂))
  have hc0 : 0 < c := lt_min one_pos (lt_min hδ (lt_min hδ₁ hδ₂))
  have b₁ := (B₁ c ⟨hc0, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))⟩).1
  have b₂ := (B₂ c ⟨hc0, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩).2
  have b := (B c ⟨hc0, (min_le_right _ _).trans (min_le_left _ _)⟩).1
  have hP : ∀ {k : ℕ} (v : Fin (k + 1) → Fin 3 → ℝ),
      WithLp.ofLp '' (polygonPath (fun i => (WithLp.toLp 2 (v i) : EuclideanSpace ℝ (Fin 3))) ''
        (univ ×ˢ Ico (0 : ℝ) 1)) = polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) := fun {k} v => by
    rw [← image_polygonPath_ofLp]
  rw [h₁0, hP v₁, h₁1] at b₁
  rw [h₂0, hP v₂, h₂1] at b₂
  rw [h0, h1] at b
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at b₁ b₂ b
  exact ((((boxIsotopic_smul hv₁ hR₁ ⟨hc0, min_le_left _ _⟩).1.trans b₁).trans b).trans b₂).trans
    (boxIsotopic_smul hv₂ hR₂ ⟨hc0, min_le_left _ _⟩).2

end Knot
