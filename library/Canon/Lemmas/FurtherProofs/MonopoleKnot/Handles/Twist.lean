/-
The twist of a closure of a knot along its surface.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.Manifold.ImplantTransport

/-!
# The twist along the surface of a closure

In the closure of a knot by an annulus the surface of the closure is a torus.  The closure is
twisted along it in the direction of the first coordinate, so that a map to the circle with the
value of this coordinate is multiplied by the map dual to the surface.

## Main results

* `MonopoleKnot.exists_twist`
-/

noncomputable section

open Set Function Topology Filter
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

attribute [local instance] finrank_real_complex_fact'

/-- The first coordinate of the torus multiplied by `z`. -/
private def rotate (z : Circle) (y : T3) : T3 :=
  torusPoint (torusCoord 0 y * z) (torusCoord 1 y) (torusCoord 2 y)

private theorem rotate_squareInTorus (z p : Circle) (w : ℂ) :
    rotate z (squareInTorus p w) = squareInTorus (p * z) w := by
  simp [rotate, squareInTorus]

private theorem rotate_rotate (z w : Circle) (y : T3) :
    rotate z (rotate w y) = rotate (w * z) y := by
  simp [rotate, mul_assoc]

private theorem rotate_one (y : T3) : rotate 1 y = y := by
  simp [rotate, torusPoint_torusCoord]

private theorem rotate_mem_piece {z : Circle} {y : T3} (hy : y ∈ piece) : rotate z y ∈ piece := by
  rintro ⟨⟨p, w⟩, hw, h⟩
  refine hy ⟨(p * z⁻¹, w), hw, ?_⟩
  have h1 := congrArg (rotate z⁻¹) h
  rw [rotate_rotate, mul_inv_cancel, rotate_one] at h1
  exact (rotate_squareInTorus _ _ _).symm.trans h1

private theorem innerDual_rotate (z : Circle) (y : T3) : innerDual (rotate z y) = innerDual y := by
  have h1 : torusCoord 1 (rotate z y) = torusCoord 1 y := torusCoord_one _ _ _
  have h2 : torusCoord 2 (rotate z y) = torusCoord 2 y := torusCoord_two _ _ _
  have h3 : squareCoord (rotate z y) = squareCoord y := by rw [squareCoord, squareCoord, h1, h2]
  have h4 : rotate z y ∈ openSquare ↔ y ∈ openSquare := by
    rw [openSquare, mem_ofPred_eq, mem_ofPred_eq, h1, h2]
  by_cases h : y ∈ openSquare
  · rw [innerDual, innerDual, if_pos h, if_pos (h4.2 h), h3]
  · rw [innerDual, innerDual, if_neg h, if_neg (mt h4.1 h), h2]

/-- The turn by which the torus part is twisted. -/
private theorem exists_turn : ∃ s : piece → Circle, ContMDiff (𝓡 3) (𝓡 1) ∞ s ∧
    ∀ y, (s y : ℂ) = -innerDual y.1 := by
  have h1 (y : piece) : ‖-innerDual y.1‖ = 1 := by
    rw [norm_neg, innerDual]
    split_ifs <;> exact (norm_neg _).trans (Circle.norm_coe _)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : piece => -innerDual y.1 := fun y =>
    (contDiff_neg.contMDiff.contMDiffAt (x := innerDual y.1)).comp y
      ((contMDiffAt_innerDual y).comp y (contMDiff_subtype_val y))
  exact ⟨fun y => ⟨-innerDual y.1, mem_sphere_zero_iff_norm.2 (h1 y)⟩, h2.codRestrict_sphere _,
    fun _ => rfl⟩

/-- The twist of the torus part is a diffeomorphism with compact support. -/
private theorem exists_twist_piece {s : piece → Circle} (hs : ContMDiff (𝓡 3) (𝓡 1) ∞ s)
    (h : ∀ y, (s y : ℂ) = -innerDual y.1) :
    ∃ (Γ : piece ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ piece) (C : Set piece), IsCompact C ∧ (∀ y ∉ C, Γ y = y) ∧
      ∀ y, (Γ y).1 = rotate (s y) y.1 := by
  let r (e : Circle → Circle) (y : piece) : piece := ⟨rotate (e (s y)) y.1, rotate_mem_piece y.2⟩
  have hr {e : Circle → Circle} (he : ContMDiff (𝓡 1) (𝓡 1) ∞ e) :
      ContMDiff (𝓡 3) (𝓡 3) ∞ (r e) := by
    have hv (k) : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y : piece => torusCoord k y.1 :=
      (contMDiff_torusCoord k).comp contMDiff_subtype_val
    refine Manifold.contMDiff_opens_iff.2 fun y => ?_
    exact contMDiffAt_torusPoint (((hv 0).mul (he.comp hs)) y) (hv 1 y) (hv 2 y)
  have hsr (e : Circle → Circle) (y : piece) : s (r e y) = s y := Circle.ext (by
    rw [h, h]
    exact congrArg Neg.neg (innerDual_rotate _ _))
  refine ⟨⟨⟨r id, r Inv.inv, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩, hr contMDiff_id,
    hr (contMDiff_inv (𝓡 1) ∞)⟩, {y | y.1 ∉ openSquare ∩ {y | squareLevel (squareCoord y) < 1 / 3}},
    ?_, fun y hy => Subtype.ext ?_, fun y => rfl⟩
  · show rotate (s (r id y))⁻¹ (rotate (s y) y.1) = y.1
    rw [hsr, rotate_rotate, mul_inv_cancel, rotate_one]
  · show rotate (s (r Inv.inv y)) (rotate (s y)⁻¹ y.1) = y.1
    rw [hsr, rotate_rotate, inv_mul_cancel, rotate_one]
  · have hO : IsOpen (openSquare ∩ {y | squareLevel (squareCoord y) < 1 / 3}) := by
      have hc : Continuous squareLevel := by
        unfold squareLevel
        fun_prop
      exact ContinuousOn.isOpen_inter_preimage (f := fun y => squareLevel (squareCoord y))
        (fun y hy => (hc.continuousAt.comp (contMDiffAt_squareCoord hy).continuousAt
          ).continuousWithinAt) isOpen_openSquare isOpen_Iio
    rw [Subtype.isCompact_iff]
    convert hO.isClosed_compl.isCompact
    refine Subset.antisymm (image_subset_iff.2 fun y hy => hy) fun y hy =>
      ⟨⟨y, fun h => hy ?_⟩, hy, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_squareSublevel_iff (c := 1 / 4) (by norm_num)).1 h
    exact ⟨h1, lt_of_le_of_lt h2 (by norm_num)⟩
  · obtain ⟨h1, h2⟩ := not_not.1 hy
    have h3 : s y = 1 := Circle.ext (by
      rw [h, innerDual, if_pos h1, levelCut_of_le (le_of_lt h2)]
      simp)
    show rotate (s y) y.1 = y.1
    rw [h3, rotate_one]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- **The twist along the surface of the closure.**  It multiplies the first coordinate of the torus
part by minus the map dual to the surface, and keeps the other two. -/
theorem exists_twist : ∃ R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T,
    (∀ y, ∃ y', R ((gluing T).inr y) = (gluing T).inr y' ∧
      (torusCoord 0 y'.1 : ℂ) = -(torusCoord 0 y.1 * surfaceDual T ((gluing T).inr y)) ∧
      torusCoord 1 y'.1 = torusCoord 1 y.1 ∧ torusCoord 2 y'.1 = torusCoord 2 y.1) ∧
    (∀ p, surfaceDual T (R p) = surfaceDual T p) ∧
    ∀ p ∉ range (gluing T).inr, R p = p ∧ surfaceDual T p = -1 := by
  obtain ⟨s, hs, hsd⟩ := exists_turn
  obtain ⟨Γ, C, hC, hΓ, hΓs⟩ := exists_twist_piece hs hsd
  have : Nonempty piece := ⟨basePiece⟩
  obtain ⟨R, hR, hR'⟩ := Manifold.exists_diffeomorph_comp_eq (gluing T).inr_injective
    (fun y => (gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) y) hC Γ hΓ
  have hd (y : piece) : surfaceDual T ((gluing T).inr y) = innerDual y.1 :=
    glueFun_inr T (fun x hx => innerDual_toPiece T hx) y
  refine ⟨R, fun y => ⟨Γ y, hR y, ?_, ?_, ?_⟩, fun p => ?_, fun p hp => ⟨hR' p hp, ?_⟩⟩
  · rw [hΓs, rotate, torusCoord_zero, Circle.coe_mul, hsd, hd, mul_neg]
  · rw [hΓs, rotate, torusCoord_one]
  · rw [hΓs, rotate, torusCoord_two]
  · by_cases hp : p ∈ range (gluing T).inr
    · obtain ⟨y, rfl⟩ := hp
      rw [hR, hd, hd, hΓs, innerDual_rotate]
    · rw [hR' p hp]
  · obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · have h1 : shellLevel T x.1 ≤ 1 / 3 := by
        by_cases h2 : x.1 ∈ range (T 0)
        · obtain ⟨⟨t, w⟩, h3⟩ := h2
          have h4 : 2 ≤ ‖w‖ := not_lt.1 fun h4 => hp ⟨_, (gluing T).inr_σ
            (show x ∈ shellBand T from ⟨(t, w), ⟨trivial, mem_ball_zero_iff.2 h4⟩, h3⟩)⟩
          rw [← h3, (shell_data T).1]
          exact (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h4 2)).trans (by norm_num)
        · simp [shellLevel, show discCoord T x.1 = 0 from extend_apply' _ _ _ h2]
      show outerDual T x = -1
      rw [outerDual, squareHeight, levelCut_of_le h1]
      simp
    · exact absurd ⟨y, rfl⟩ hp

end FurtherProofs.MonopoleKnot
