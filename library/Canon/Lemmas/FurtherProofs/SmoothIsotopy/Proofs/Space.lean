/-
Diffeomorphisms of space isotopic to the identity through homeomorphisms are so smoothly.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.Slabs

/-!
# Topological and smooth isotopies of space

Let a diffeomorphism of space be isotopic to the identity through homeomorphisms with support in a
compact part of an open set.  Then it is isotopic to the identity through diffeomorphisms with
support in a compact part of the set.

Route: cut into thin slabs in the three directions of the coordinates the diffeomorphism becomes a
composite of diffeomorphisms with support in small balls, and these are isotopic to the identity by
Cerf's theorem.

## Main results

* `FurtherProofs.SmoothIsotopy.isIsotopicToIdIn_of_isIsotopicToIdRel`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.SmoothIsotopy

open Canon (IsIsotopicToIdRel IsIsotopicToIdIn)

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeomorphism of space with support in a compact part of a ball is isotopic to the identity
inside the ball. -/
theorem isIsotopicToIdIn_ball {q : E3} {R : ℝ} (hR : 0 < R) {D : Set E3} (hD : IsCompact D)
    (hDR : D ⊆ ball q R) (g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (hg : ∀ x ∉ D, g x = x) :
    IsIsotopicToIdIn (𝓡 3) (ball q R) g := by
  let u := OpenPartialHomeomorph.univBall q R
  have hut : u.target = ball q R := OpenPartialHomeomorph.univBall_target _ hR
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u := fun y =>
    ⟨{ toPartialEquiv := u.toPartialEquiv
       open_source := u.open_source
       open_target := u.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun :=
         hut ▸ (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := q) (r := R)).contMDiffOn },
      by rw [hus]; exact mem_univ y, fun _ _ => rfl⟩
  have hr : range u = ball q R := by rw [← image_univ, ← hus, u.image_source_eq_target, hut]
  have huD : u '' (u.symm '' D) = D := u.image_symm_image_of_subset_target (hut ▸ hDR)
  have h := HandleCalculus.Gamma4.isIsotopicToIdIn_of_supported_space
    (fun k hk hb => HandleCalculus.Gamma4.markingEquiv_refl hk hb) hu
    (injOn_univ.1 (hus ▸ u.injOn)) (C := u.symm '' D)
    (hD.image_of_continuousOn (u.continuousOn_symm.mono (hut ▸ hDR))) g (by rwa [huD])
  rwa [hr] at h

/-- **Topological isotopies of space are smooth.** A diffeomorphism of space that is isotopic to the
identity through homeomorphisms with support in a compact part of an open set is isotopic to the
identity through diffeomorphisms with support in a compact part of the set. -/
theorem isIsotopicToIdIn_of_isIsotopicToIdRel {C U : Set E3} (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (f : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (hf : IsIsotopicToIdRel Cᶜ f.toHomeomorph) :
    IsIsotopicToIdIn (𝓡 3) U f := by
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, thickening (40 * r) C ⊆ U := by
    obtain ⟨r, hr, hrU⟩ := hC.exists_thickening_subset_open hU hCU
    exact ⟨r / 40, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num)]⟩
  -- the coordinates
  let e : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
  let π : Fin 3 → E3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have he : ∀ i, π i (e i) = 1 := fun i => by simp [e, π]
  have hπ : ∀ i j, i ≠ j → π i (e j) = 0 := fun i j hij => by simp [e, π, hij]
  have he0 : ∀ i, e i ≠ 0 := fun i h => by simpa [h] using he i
  have hen : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have hmove : ∀ (p : E3) (i : Fin 3) (t s a : ℝ), p ∈ thickening s C → |t| ≤ a →
      p + t • e i ∈ thickening (s + a) C := fun p i t s a hp ht => by
    obtain ⟨z, hz, hpz⟩ := mem_thickening_iff.1 hp
    refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
    have h1 : dist (p + t • e i) p ≤ a := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hen, mul_one]
      exact ht
    linarith [dist_triangle (p + t • e i) p z]
  have hslab : ∀ i c (s : ℝ), IsOpen {p : E3 | |π i p - c| < s} := fun i c s =>
    isOpen_lt (by fun_prop) continuous_const
  have hcomp : ∀ g h : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, IsIsotopicToIdIn (𝓡 3) U g →
      IsIsotopicToIdIn (𝓡 3) U h → IsIsotopicToIdIn (𝓡 3) U (g ∘ h) := fun _ _ hg hh => hg.comp hh
  -- the first direction
  refine induction_slabs (he 0) hC (V := thickening r C) isOpen_thickening
    (self_subset_thickening hr C) hr (P := IsIsotopicToIdIn (𝓡 3) U) hcomp
    (fun c₀ D₀ hD₀ hD₀V hD₀c g hg => ?_) f hf
  obtain ⟨C₁, hC₁W, hC₁, hg₁⟩ := exists_isIsotopicToIdRel_slab (he 0) (hπ 0 1 (by decide)) (he0 1)
    hD₀ (W := thickening (r + 3 * r) C ∩ {p | |π 0 p - c₀| < 3 * r})
    (isOpen_thickening.inter (hslab _ _ _)) hr hD₀c (fun p hp t ht => ⟨hmove p 0 t _ _ (hD₀V hp) (by
      have h1 := abs_le.1 ht
      have h2 := abs_le.1 (hD₀c p hp)
      exact abs_le.2 ⟨by linarith, by linarith⟩), by
      show |π 0 (p + t • e 0) - c₀| < 3 * r
      rw [map_add, map_smul, he, smul_eq_mul, mul_one]
      linarith⟩) g.toHomeomorph hg
  -- the second direction
  refine induction_slabs (he 1) hC₁ (isOpen_thickening.inter (hslab _ _ _)) hC₁W hr
    (P := IsIsotopicToIdIn (𝓡 3) U) hcomp (fun c₁ D₁ hD₁ hD₁V hD₁c g' hg' => ?_) g hg₁
  obtain ⟨C₂, hC₂W, hC₂, hg₂⟩ := exists_isIsotopicToIdRel_slab (he 0) (hπ 0 1 (by decide)) (he0 1)
    hD₁ (W := thickening (r + 3 * r + 9 * r) C ∩ {p | |π 0 p - c₀| < 7 * r} ∩
      {p | |π 1 p - c₁| < 2 * r})
    ((isOpen_thickening.inter (hslab _ _ _)).inter (hslab _ _ _)) (show 0 < 3 * r by positivity)
    (fun p hp => (hD₁V hp).2.le) (fun p hp t ht => ⟨⟨hmove p 0 t _ _ (hD₁V hp).1 (by
      have h1 := abs_le.1 ht
      have h2 := abs_lt.1 (show |π 0 p - c₀| < 3 * r from (hD₁V hp).2)
      exact abs_le.2 ⟨by linarith, by linarith⟩), by
      show |π 0 (p + t • e 0) - c₀| < 7 * r
      rw [map_add, map_smul, he, smul_eq_mul, mul_one]
      linarith⟩, by
      show |π 1 (p + t • e 0) - c₁| < 2 * r
      rw [map_add, map_smul, hπ 1 0 (by decide), smul_zero, add_zero]
      linarith [hD₁c p hp]⟩) g'.toHomeomorph hg'
  -- the third direction
  refine induction_slabs (he 2) hC₂ ((isOpen_thickening.inter (hslab _ _ _)).inter (hslab _ _ _))
    hC₂W hr (P := IsIsotopicToIdIn (𝓡 3) U) hcomp (fun c₂ D₂ hD₂ hD₂V hD₂c g'' hg'' => ?_) g' hg₂
  -- a small ball
  rcases D₂.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [show ⇑g'' = id from funext fun x => hg'' x (notMem_empty x)]
    exact IsIsotopicToIdIn.id
  let q : E3 := !₂[c₀, c₁, c₂]
  have hq : D₂ ⊆ ball q (8 * r) := fun x hx => by
    have h0 : |x 0 - c₀| < 7 * r := (hD₂V hx).1.2
    have h1 : |x 1 - c₁| < 2 * r := (hD₂V hx).2
    have h2 : |x 2 - c₂| ≤ r := hD₂c x hx
    rw [mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_three]
    simp only [q, Real.dist_eq, sq_abs]
    have := sq_lt_sq' (by linarith [(abs_lt.1 h0).1]) (abs_lt.1 h0).2
    have := sq_lt_sq' (by linarith [(abs_lt.1 h1).1]) (abs_lt.1 h1).2
    have := sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
    simp
    nlinarith
  refine (isIsotopicToIdIn_ball (by positivity) hD₂ hq g'' hg'').mono fun x hx => hrU ?_
  obtain ⟨z, hz, hpz⟩ := mem_thickening_iff.1 (hD₂V hp).1.1
  refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
  have h1 := mem_ball.1 (hq hp)
  rw [dist_comm] at h1
  linarith [dist_triangle4 x q p z, mem_ball.1 hx]

end FurtherProofs.SmoothIsotopy

end
