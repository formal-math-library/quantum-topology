/-
Half tubes over a framed link that contains rings of a flat piece of the boundary.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.FilledDisc
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.RingBand
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Tubes
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideDisc

/-!
# Half tubes over rings

A slide of framed links happens in a piece of the plane that is embedded in the 3-manifold: a ring
round a point is replaced by a ring round two points.  The file gives half tubes of a 4-manifold
with boundary whose bands are the rings of such a piece and the rest of the link.

## Main definitions

* `FurtherNotions.RelativeHandlebody.tubeBands`: the bands `S¹ × [-1, 1]` of half tubes.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_halfTubes_ring`: half tubes over two rings and a framed
  link.
-/

open Set Function Metric Skein Skein.PlanarAnnuli
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open FurtherNotions.KirbySlide (IsPiece wideDisc ring_eq)

/-- The bands `S¹ × [-1, 1]` of half tubes. -/
def tubeBands {B : Type*} {n : ℕ} (T : Fin n → Circle × EuclideanHalfSpace 3 → B) : Set B :=
  {x | ∃ i u, ∃ r ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, r, 0], le_rfl⟩) = x}

/-- A map carries the bands of half tubes to the bands of their images. -/
theorem tubeBands_comp {B B' : Type*} {n : ℕ} (g : B → B')
    (T : Fin n → Circle × EuclideanHalfSpace 3 → B) :
    tubeBands (fun i => g ∘ T i) = g '' tubeBands T := by
  ext x
  constructor
  · rintro ⟨i, u, r, hr, rfl⟩
    exact ⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, u, r, hr, rfl⟩, rfl⟩
    exact ⟨i, u, r, hr, rfl⟩

/-- The bands of two families of half tubes together are the bands of both. -/
theorem tubeBands_append {B : Type*} {n m : ℕ} (T : Fin n → Circle × EuclideanHalfSpace 3 → B)
    (S : Fin m → Circle × EuclideanHalfSpace 3 → B) :
    tubeBands (Fin.append T S) = tubeBands T ∪ tubeBands S := by
  ext x
  constructor
  · rintro ⟨i, h⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by rwa [Fin.append_left] at h⟩
    | right i => exact Or.inr ⟨i, by rwa [Fin.append_right] at h⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨Fin.castAdd m i, by rwa [Fin.append_left]⟩
    · exact ⟨Fin.natAdd n i, by rwa [Fin.append_right]⟩

/-- The bands of half tubes over the bands of a framed link. -/
theorem tubeBands_eq_image {B M : Type*} {n : ℕ} {T : Fin n → Circle × EuclideanHalfSpace 3 → B}
    {j : M → B} {b : Fin n → ℝ × ℝ → M}
    (h : ∀ i s t, |t| ≤ 1 → T i (Circle.exp (2 * Real.pi * s), side t) = j (b i (s, t))) :
    tubeBands T = j '' bandSet b := by
  ext x
  constructor
  · rintro ⟨i, u, r, hr, rfl⟩
    refine ⟨_, ⟨i, (u : ℂ).arg / (2 * Real.pi), r, abs_le.2 hr, rfl⟩, ?_⟩
    rw [← h i _ r (abs_le.2 hr), mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    rfl
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, _, t, abs_le.1 ht, h i s t ht⟩

/-! ### The rings of the disc -/

/-- The distances of a complex number from `-3`, `3` and the origin satisfy the triangle
inequality. -/
theorem norm_add_three_add (z : ℂ) :
    6 ≤ ‖z + 3‖ + ‖z - 3‖ ∧ ‖z‖ ≤ ‖z - 3‖ + 3 ∧ ‖z‖ ≤ ‖z + 3‖ + 3 := by
  have h1 := norm_sub_le (z + 3) (z - 3)
  have h2 := norm_add_le (z - 3) 3
  have h3 := norm_sub_le (z + 3) 3
  rw [show z + 3 - (z - 3) = 6 by ring, show ‖(6 : ℂ)‖ = 6 by norm_num] at h1
  rw [sub_add_cancel, show ‖(3 : ℂ)‖ = 3 by norm_num] at h2
  rw [add_sub_cancel_right, show ‖(3 : ℂ)‖ = 3 by norm_num] at h3
  exact ⟨h1, h2, h3⟩

/-- The rings are compact. -/
theorem isCompact_ring (c : ℂ) (ρ : ℝ) : IsCompact (ring c ρ) :=
  (isCompact_closedBall _ _).diff isOpen_ball

/-- The unit ring round `3` lies in the disc with two holes. -/
theorem ring_three_subset {ε : ℝ} (hε : 0 < ε) : ring 3 1 ⊆ wideDisc ε := fun z hz => by
  rw [ring_eq] at hz
  obtain ⟨h1, h2, -⟩ := norm_add_three_add z
  exact ⟨by linarith [hz.2], by linarith [hz.2], by linarith [hz.1]⟩

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B] [T2Space B]
  [IsManifold (𝓡∂ 4) ∞ B] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {j : M → B}

/-- **Half tubes over two rings and a framed link.**  Let `j` embed an oriented 3-manifold into the
boundary of a 4-manifold, let `p` be a piece of the plane in the 3-manifold that does not meet the
framed link `C`, and let it contain the ring round the point `3` and another ring.  Then there are
half tubes over the first ring, in its own polar coordinates, and half tubes over `C` and the other
ring, all disjoint. -/
theorem exists_halfTubes_ring (o : Manifold.Orientation (𝓡 3) M) (hj : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j)
    (hi : Injective j) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j x))
    (hb : ∀ x, (𝓡∂ 4).IsBoundaryPoint (j x)) {p : ℂ → M} {ε : ℝ} {C : FramedLink (𝓡 3) M}
    (hp : IsPiece p (wideDisc ε) C) (hε : 0 < ε) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ring c ρ ⊆ wideDisc ε) (hc3 : Disjoint (ring 3 1) (ring c ρ)) :
    ∃ (m : ℕ) (S₂ : Fin 1 → Circle × EuclideanHalfSpace 3 → B)
      (S : Fin m → Circle × EuclideanHalfSpace 3 → B), IsHalfTubeFamily (Fin.append S₂ S) ∧
      (∀ (u : Circle) t, |t| ≤ 1 → S₂ 0 (u, side t) = j (p (3 + rim t * u))) ∧
      tubeBands S₂ = j '' (p '' ring 3 1) ∧ tubeBands S = j '' (C ∪ p '' ring c ρ) := by
  have h3 := ring_three_subset hε
  obtain ⟨b₂, hb₂, hb₂e, hb₂s⟩ := exists_ringBand hp (c := 3) contDiff_rim deriv_rim_pos
    (by rw [rim_neg_one]; exact one_pos) fun z h1 h2 => h3 (by
      rw [ring_eq]
      rw [rim_neg_one] at h1
      rw [rim_one] at h2
      exact ⟨h1, by linarith⟩)
  have hr : ContDiff ℝ ∞ (radius ρ (ρ + 1)) := by
    unfold radius
    fun_prop
  have hrd : ∀ t, 0 < deriv (radius ρ (ρ + 1)) t := fun t => by
    have h1 : HasDerivAt (radius ρ (ρ + 1)) (1 * ((ρ + 1 - ρ) / 2)) t :=
      ((hasDerivAt_id t).mul_const _).const_add _
    rw [h1.deriv, add_sub_cancel_left]
    norm_num
  have hr1 : radius ρ (ρ + 1) (-1) = ρ := by simp [radius]; ring
  have hr2 : radius ρ (ρ + 1) 1 = ρ + 1 := by simp [radius]; ring
  obtain ⟨b₁, hb₁, -, hb₁s⟩ := exists_ringBand hp (c := c) hr hrd (by rwa [hr1]) fun z h1 h2 =>
    hc (by
      rw [ring_eq]
      rw [hr1] at h1
      rw [hr2] at h2
      exact ⟨h1, h2⟩)
  rw [rim_neg_one, rim_one] at hb₂s
  rw [hr1, hr2, ← ring_eq] at hb₁s
  obtain ⟨k, bC, hbC, hC⟩ := C.exists_bands
  have hC' : (C : Set M) = bandSet bC := hC
  have hbb : IsBandFamily (𝓡 3)
      (Fin.append (fun _ : Fin 1 => b₂) (Fin.append (fun _ : Fin 1 => b₁) bC)) := by
    refine hb₂.append (hb₁.append hbC ?_) ?_
    · rw [hb₁s, ← hC']
      exact (hp.disjoint.mono_right (image_mono hc)).symm
    · rw [bandSet_append, hb₂s, hb₁s, ← hC', disjoint_union_right]
      rw [ring_eq, one_add_one_eq_two] at h3 hc3
      exact ⟨disjoint_image_image fun x hx y hy e =>
        disjoint_left.1 hc3 hx (hp.injOn (h3 hx) (hc hy) e ▸ hy),
        (hp.disjoint.mono_right (image_mono h3)).symm⟩
  obtain ⟨τ, h1, h2, h3⟩ := exists_tubes o (by simp) hbb
  obtain ⟨S, hS, hSe⟩ := exists_halfTubes hj hi hd hb h1 h2
  have hSb : ∀ i s t, |t| ≤ 1 → S i (Circle.exp (2 * Real.pi * s), side t) =
      j (Fin.append (fun _ : Fin 1 => b₂) (Fin.append (fun _ : Fin 1 => b₁) bC) i (s, t)) :=
      fun i s t ht => by
    rw [← h3 i s t ht, ← hSe i _ t (by simpa using ht)]
    rfl
  refine ⟨1 + k, fun i => S (Fin.castAdd _ i), fun i => S (Fin.natAdd _ i), ?_, fun u t ht => ?_,
    ?_, ?_⟩
  · rwa [Fin.append_castAdd_natAdd]
  · have h4 := hSb (Fin.castAdd _ 0) ((u : ℂ).arg / (2 * Real.pi)) t ht
    rw [Fin.append_left, hb₂e _ t ht, mul_div_cancel₀ _ (by positivity), Circle.exp_arg] at h4
    exact h4
  · rw [tubeBands_eq_image (j := j) (b := fun _ : Fin 1 => b₂) fun i s t ht => by
      rw [hSb _ s t ht, Fin.append_left], hb₂s, ring_eq, one_add_one_eq_two]
  · rw [tubeBands_eq_image (j := j) (b := Fin.append (fun _ : Fin 1 => b₁) bC) fun i s t ht => by
      rw [hSb _ s t ht, Fin.append_right], bandSet_append, hb₁s, ← hC', union_comm]

end FurtherNotions.RelativeHandlebody

end
