/-
The link of a pattern with the unknot determines the satellites.
-/
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubeTransport
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Published3.Knot.ComplementaryCircle

/-!
# Patterns and links with an unknotted component

A pattern is a link in a solid torus.  When the solid torus is the exterior of the unknot, the
pattern and the unknot form a link of the 3-sphere, and this link determines the satellites of the
pattern.

## Main results

* `Knot.exists_isotopicB_of_complementaryTube`
-/

open Set Metric
open scoped Manifold ContDiff

namespace Knot

open SphereTube Published3

/-- The points far from the great circle lie in a solid torus of the complementary tube. -/
theorem mem_image_complementaryTube {a : ℝ} (ha : 0 < a)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : a < ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖) :
    y ∈ complementaryTube 0 '' (univ ×ˢ closedBall (0 : ℂ) a⁻¹) := by
  have hs : ‖zCoord (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere y
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simp only [Complex.sq_norm, Complex.normSq_apply, zCoord, wCoord]
    linarith
  have hl : ‖lastCoords (Manifold.sphereEquiv Manifold.swapPairs y : EuclideanSpace ℝ (Fin 4))‖ =
      ‖zCoord (y : EuclideanSpace ℝ (Fin 4))‖ := congrArg _ (Kirby.wCoord_swapPairs _)
  have hy' : a < ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ := hy
  obtain ⟨t, w, h, hw⟩ := exists_tube_eq (Manifold.sphereEquiv Manifold.swapPairs y) (by
    rw [hl]
    nlinarith [norm_nonneg (zCoord (y : EuclideanSpace ℝ (Fin 4)))])
  have h1 : complementaryTube 0 (t, w) = y := Subtype.ext (Kirby.ext_zCoord_wCoord
    ((Kirby.zCoord_swapPairs _).trans
      ((congrArg (fun x => wCoord x.1) h).trans (Kirby.wCoord_swapPairs _)))
    ((Kirby.wCoord_swapPairs _).trans
      ((congrArg (fun x => zCoord x.1) h).trans (Kirby.zCoord_swapPairs _))))
  refine ⟨(t, w), ⟨mem_univ _, ?_⟩, h1⟩
  have h2 : 1 - ‖zCoord (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
      ‖wCoord (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by linarith
  rw [mem_closedBall_zero_iff, hw, hl, h2, Real.sqrt_sq (norm_nonneg _), inv_eq_one_div]
  exact div_le_div₀ zero_le_one (by nlinarith) ha hy'.le

/-- The complementary tube misses the great circle. -/
theorem lastCoords_complementaryTube_ne (p : ℝ × ℂ) :
    lastCoords (complementaryTube 0 p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  have h : lastCoords (complementaryTube 0 p : EuclideanSpace ℝ (Fin 4)) =
      ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) :=
    (Kirby.wCoord_swapPairs _).trans (zCoord_tubeFun 0 p)
  rw [h]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero (rho_pos _).ne')) (Complex.exp_ne_zero _)

/-- **The link of a pattern with the unknot determines the satellites.**  Let `P` and `Q` be
families of closed curves in the solid torus that is the exterior of the unknot, and let the link of
`P` and the unknot be isotopic to that of `Q` and the unknot.  Every tube of a knot of the 3-sphere
carries `P` and `Q` to isotopic links. -/
theorem exists_isotopicB_of_complementaryTube {m : ℕ}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    {P Q : Fin m → ℝ → ℝ × ℂ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} (h : L.IsotopicB L')
    (h0 : ∀ s, L 0 s = greatCircle 0 s) (h0' : ∀ s, L' 0 s = greatCircle 0 s)
    (hP : ∀ i s, L i.succ s = complementaryTube 0 (P i s))
    (hQ : ∀ i s, L' i.succ s = complementaryTube 0 (Q i s))
    {D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (hD : ∀ i s, D i s = T 0 (P i s)) :
    ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m,
      (∀ i s, D' i s = T 0 (Q i s)) ∧ D.IsotopicB D' := by
  have := Manifold.connectedSpace_sphere 3
  have hbd : ∀ {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
      {P : Fin m → ℝ → ℝ × ℂ}, (∀ i s, L i.succ s = complementaryTube 0 (P i s)) →
      ∃ b > 0, ∀ (i : Fin m) t, b ≤ ‖lastCoords (L i.succ t : EuclideanSpace ℝ (Fin 4))‖ :=
    fun {L P} hP => by
      obtain ⟨b, hb, h⟩ := (isCompact_iUnion fun i : Fin m =>
        L.isCompact_range_component i.succ).exists_forall_le'
          (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            ‖lastCoords (y : EuclideanSpace ℝ (Fin 4))‖) (by fun_prop) (a := 0) (by
            rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
            simp only [hP]
            exact norm_pos_iff.2 (lastCoords_complementaryTube_ne _))
      exact ⟨b, hb, fun i t => h _ (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  obtain ⟨b₁, hb₁, h₁⟩ := hbd hP
  obtain ⟨b₂, hb₂, h₂⟩ := hbd hQ
  set b := min (1 / 2) (min b₁ b₂)
  have hb : 0 < b := lt_min (by norm_num) (lt_min hb₁ hb₂)
  have hb1 : b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨g, hg, hfix⟩ := h.exists_diffeomorph_fix_greatCircle h0 h0' (half_pos hb)
    (half_lt_self hb) hb1 (fun i t => ((min_le_right _ _).trans (min_le_left _ _)).trans (h₁ i t))
    fun i t => ((min_le_right _ _).trans (min_le_right _ _)).trans (h₂ i t)
  obtain ⟨Ψ, hΨo, hΨ⟩ := complementaryTube.exists_diffeomorph_transport T g
    (R := (b / 2)⁻¹) fun x hx => hfix x (not_lt.1 fun h =>
      hx (mem_image_complementaryTube (half_pos hb) h))
  refine ⟨D.mapDiffeo Ψ, fun i s => ?_, (D.isotopicB_mapDiffeo_sphere Ψ (hΨo _)).symm⟩
  show Ψ (D i s) = _
  rw [hD]
  exact hΨ _ _ (by rw [← hP, ← hQ]; exact hg i s)

end Knot
