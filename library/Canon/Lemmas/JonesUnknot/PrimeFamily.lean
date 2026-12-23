/-
Infinitely many prime links with the Jones polynomial of a trivial link.
-/
import Canon.Lemmas.JonesUnknot.FanLink
import Canon.Lemmas.JonesUnknot.PrimePart
import Canon.Lemmas.LinkPoly.JonesExactValues
import Mathlib.Order.OrderIsoNat

/-!
# Infinitely many prime links with the Jones polynomial of a trivial link

For every `n` the closed braid of `Braid.TrivialJones.fanWord n j` has `j + 2` components and the
Jones polynomial of the trivial link, and one of its components has the determinant
`8 (n + 1) (n + 2) + 5`.  By `JonesUnknot.exists_isPrime` there is a prime link with as many
components, the same Jones polynomial and a component of the same determinant.  A link has finitely
many components, so infinitely many of these prime links are pairwise inequivalent.

* `JonesUnknot.exists_infinite_isPrime`: the infinite set of links.
-/

open scoped Manifold
open LaurentPolynomial Diagram Knot LinkPoly Knot.Link

namespace JonesUnknot

/-- **Infinitely many prime links with the Jones polynomial of a trivial link.**  For every number
`j + 2` of components there is an infinite set of pairwise inequivalent prime links with the Jones
polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (j + 1)`. -/
theorem exists_infinite_isPrime (j : ℕ) :
    ∃ C : Set (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (j + 2)),
      C.Infinite ∧ C.Pairwise (fun L L' => ¬ L.Equivalent L') ∧
        ∀ L ∈ C, L.toSphere.IsPrime ∧ L.jonesPolynomial = (-T 1 - T (-1)) ^ (j + 1) := by
  let x : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hx : (x : ℂ) ^ 2 = -1 := Complex.I_sq
  -- for every `n` a prime link with a component that belongs to `n`
  have hex : ∀ n : ℕ, ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (j + 2),
      M.toSphere.IsPrime ∧ M.jonesPolynomial = (-T 1 - T (-1)) ^ (j + 1) ∧
        ∃ a, ‖eval₂ (Int.castRingHom ℂ) x (M.component a).jonesPolynomial‖ =
          (8 * (n + 1) * (n + 2) + 5 : ℕ) := by
    intro n
    obtain ⟨L, ⟨P, o, hP, hj⟩, hlk, P', o', hP', hn⟩ := exists_link_of_fanWord n j
    have hv : ‖eval₂ (Int.castRingHom ℂ) x (L.component 1).jonesPolynomial‖ =
        (8 * (n + 1) * (n + 2) + 5 : ℕ) := by
      rw [← jones_eq_jonesPolynomial hP', eval₂_jones_eq_jonesAt, hn x hx]
    have h1 : (L.component 1).jonesPolynomial ≠ 1 := by
      intro h
      rw [h, map_one, norm_one] at hv
      norm_cast at hv
      omega
    obtain ⟨M, hM, hMj, a, ha⟩ := exists_isPrime ((jones_eq_jonesPolynomial hP).symm.trans hj)
      (hangsTogether_of_fan (L.linkingNumber_symm) hlk) h1
    exact ⟨M, hM, hMj, a, by rw [ha, hv]⟩
  choose M hM hMj a ha using hex
  have : IsTrans (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (j + 2)) Link.Equivalent :=
    ⟨fun _ _ _ => Equivalent.trans⟩
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq Link.Equivalent M
  · -- the link has finitely many components
    exfalso
    have h : ∀ n, ∃ b, ‖eval₂ (Int.castRingHom ℂ) x ((M (g 0)).component b).jonesPolynomial‖ =
        (8 * (g (n + 1) + 1) * (g (n + 1) + 2) + 5 : ℕ) := by
      intro n
      obtain ⟨σ, hσ⟩ := hg 0 (n + 1) (by omega)
      refine ⟨σ (a (g (n + 1))), ?_⟩
      rw [← ha, ← jonesPolynomial_congr (hσ.component _)]
      rfl
    choose b hb using h
    obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite b
    have h1 := hb m
    rw [h, hb n] at h1
    norm_cast at h1
    have h2 : StrictMono fun p : ℕ => 8 * (p + 1) * (p + 2) + 5 := by
      intro p q hpq
      dsimp only
      gcongr
    exact hmn (by simpa using (g.injective (h2.injective h1)).symm)
  · have hne : ∀ m n, m ≠ n → ¬ (M (g m)).Equivalent (M (g n)) := fun m n hmn =>
      hmn.lt_or_gt.elim (hg m n) fun h h' => hg n m h h'.symm
    refine ⟨Set.range (M ∘ g), Set.infinite_range_of_injective fun m n h => ?_, ?_, ?_⟩
    · by_contra hmn
      exact hne m n hmn (by rw [show M (g m) = M (g n) from h]; exact Equivalent.refl _)
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
      exact hne m n fun hmn => h (hmn ▸ rfl)
    · rintro _ ⟨m, rfl⟩
      exact ⟨hM _, hMj _⟩

end JonesUnknot
