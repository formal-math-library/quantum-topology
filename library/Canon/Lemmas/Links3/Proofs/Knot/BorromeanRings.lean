import Canon.Bridge.Proofs.TuraevViro.BorromeanIdeal
import Canon.Bridge.Proofs.TuraevViro.BorromeanStateSum
import Canon.Lemmas.Braid.Combing.Artin
import Canon.Lemmas.Braid.Pure
import Canon.Published3.Braid.BrunnianBraid

/-!
# The braid and the complement of the Borromean rings

The Turaev–Viro invariants of the Borromean rings are found with the braid word `(σ₀⁻¹ σ₁)³`, whose
closure they are, and with an ideal triangulation of the sphere without the neighbourhoods of three
curves. The braid is conjugate to the official Brunnian braid on three strands, and the subset of
the sphere is homeomorphic to every compact complement of the rings.

## Main results

* `Published3.Links.BorromeanRings.isConj_word`: the braids are conjugate.
* `Published3.Links.BorromeanRings.nonempty_homeomorph`: the complements are homeomorphic.
-/

namespace Published3.Links.BorromeanRings

open Braid Knot Knot.BorromeanIdeal
open scoped Manifold commutatorElement

/-- Two elements with the braid relation. -/
theorem isConj_pow {G : Type*} [Group G] {s t : G} (h : s * t * s = t * s * t) (n : ℕ) :
    IsConj ((s⁻¹ * t) ^ n) ((s * t⁻¹) ^ n) := by
  have h₁ : SemiconjBy (s * t * s) s t := by
    rw [SemiconjBy, ← mul_assoc, ← mul_assoc, ← h]
  have h₂ : SemiconjBy (s * t * s) t s := by
    rw [SemiconjBy, mul_assoc, mul_assoc, ← mul_assoc t, ← h]
  have h₃ : SemiconjBy t (t⁻¹ * s) (s * t⁻¹) := by
    simp [SemiconjBy]
  exact isConj_iff.2 ⟨t * (s * t * s), mul_inv_eq_of_eq_mul
    ((h₃.mul_left (h₁.inv_right.mul_right h₂)).pow_right n)⟩

/-- The Brunnian braid on three strands is `(σ₀ σ₁⁻¹)³`. -/
theorem brunnianBraid_one : brunnianBraid 1 =
    (BraidGroup.σ (0 : Fin (3 - 1)) * (BraidGroup.σ (1 : Fin (3 - 1)))⁻¹) ^ 3 := by
  have h₀ : BraidGroup.inclSucc 2 (PureBraidGroup.A 0 1) = BraidGroup.σ (0 : Fin (3 - 1)) ^ 2 := by
    rw [show PureBraidGroup.A 0 1 = BraidGroup.σ (0 : Fin (2 - 1)) ^ 2 from
      PureBraidGroup.A_adjacent (n := 2) 0, map_pow, BraidGroup.inclSucc_σ]
    rfl
  have h₁ : PureBraidGroup.A (1 : Fin 3) 2 = BraidGroup.σ (1 : Fin (3 - 1)) ^ 2 :=
    PureBraidGroup.A_adjacent (n := 3) 1
  have h := Combing.braid_conj (BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl)
  refine (congrArg₂ (fun x y => ⁅x, y⁆) h₀ h₁).trans ?_
  generalize BraidGroup.σ (0 : Fin (3 - 1)) = a at h ⊢
  generalize BraidGroup.σ (1 : Fin (3 - 1)) = b at h ⊢
  rw [commutatorElement_def, sq, sq, pow_succ, sq]
  calc a * a * (b * b) * (a * a)⁻¹ * (b * b)⁻¹
      = a * (a * b * a⁻¹) * (a * b * a⁻¹) * a⁻¹ * b⁻¹ * b⁻¹ := by group
    _ = a * b⁻¹ * a * (a * b * a⁻¹) * b⁻¹ * b⁻¹ := by
      nth_rw 1 2 [h]
      group
    _ = a * b⁻¹ * (a * b⁻¹) * (a * b⁻¹) := by
      rw [h]
      group

/-- **The braid.** The braid of the word is conjugate to the Brunnian braid on three strands. -/
theorem isConj_word :
    IsConj (BraidGroup.mk 3 (FreeGroup.mk Canon.Borromean.word)) (brunnianBraid 1) := by
  rw [brunnianBraid_one]
  exact isConj_pow (BraidGroup.σ_braid rfl) 3

/-- **The complement.** Every compact complement of the Borromean rings is homeomorphic to the
sphere without the neighbourhoods of the three curves. -/
theorem nonempty_homeomorph {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : L.IsBorromeanRings) {X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hX : L.IsCompactComplement X) : Nonempty (borromeanCore ≃ₜ X) := by
  obtain ⟨T, rfl⟩ := hX
  obtain ⟨T₀, -, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    borromeanRings isOpen_univ (Set.subset_univ _)
  obtain ⟨e⟩ := T₀.nonempty_homeomorph_exterior_of_isOpenEmbedding isOpenEmbedding_coreTube
    (fun i j h => disjoint_range_coreTube h) range_coreTube_core
  obtain ⟨e'⟩ := T.nonempty_homeomorph_exterior_borromeanRings hL T₀
  exact ⟨(Homeomorph.setCongr borromeanCore_eq).trans (e.trans e'.symm)⟩

end Published3.Links.BorromeanRings
