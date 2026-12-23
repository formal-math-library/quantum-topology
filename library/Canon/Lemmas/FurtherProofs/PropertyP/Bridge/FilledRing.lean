/-
The coverings of the ring with slits for the holes which are used.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HalfBraid
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitFilling

/-!
# Fillings of the ring

Smooth holes and crossing ones are moved until they are strands which differ by half a turn, and so
are smooth holes and those which are joined in the other way.  So the covering of the ring without
the smooth holes gets another filling, which contains the covering without the other holes.

## Main results

* `FurtherProofs.PropertyP.SlitFilling.isRingMap_comp`,
  `FurtherProofs.PropertyP.SlitFilling.exists_isFilledPart_comp`: the covering with slits and
  isomorphic coverings.
* `FurtherProofs.PropertyP.exists_slitFilling_crossingRing`,
  `FurtherProofs.PropertyP.exists_slitFilling_foldRing`
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

namespace SlitFilling

variable {F F₀ : RingHole} {m : ℕ} (S : SlitFilling F F₀ m) {P₀ P : Piece (Fin 2 → ℤˣ) pairTwist}
  {b₀ : P₀ → ℂ × ℂ} {b : P → ℂ × ℂ} {α : F₀.piece m → P₀} {β : P → F.piece m}

/-- The sum is related to coverings which are isomorphic to the given ones. -/
theorem isRingMap_comp (hα : IsRingIsomorphism (F₀.base m) b₀ α)
    (hβ : IsRingIsomorphism b (F.base m) β) : IsRingMap (W := S.total) b₀ b (fun _ => unitI) S.part
      S.smul_mem (α ∘ S.toOld) (S.left ∘ S.push ∘ β) :=
  S.isRingMap.comp hα hβ

/-- The sum is another filling of coverings which are isomorphic to the old one. -/
theorem exists_isFilledPart_comp (hα : IsRingIsomorphism (F₀.base m) b₀ α) :
    ∃ K : Set P₀, IsFilledPart (W := S.total) (fun _ => unitI) (fun _ => unitI) S.part S.smul_mem
      (α ∘ S.toOld) S.time (fun _ : Fin 1 => S.torusEnd) K ∧
        ∃ K', K ⊆ K' ∧ IsCompact K' ∧ ∀ x ∈ K', ringHeight (b₀ x) < 4 := by
  obtain ⟨K, hK, K', hKK, hK', h4⟩ := S.exists_isFilledPart
  obtain ⟨T, hT, hTu, -⟩ := hα.exists_turn
  exact ⟨α '' K, hK.comp hα.isPart ⟨T, hT, hTu⟩ hα.surjective, α '' K', image_mono hKK,
    hK'.image hα.isPart.contMDiff.continuous, forall_mem_image.2 fun x hx =>
      hα.ringHeight_lt x (h4 x hx)⟩

end SlitFilling

/-- **Crossing holes** in the place of smooth ones. -/
theorem exists_slitFilling_crossingRing (m : ℕ) :
    ∃ (_ : SlitFilling crossEnd smoothEnd m) (α : smoothEnd.piece m → smoothRing.piece m)
      (β : crossingRing.piece m → crossEnd.piece m),
      IsRingIsomorphism (smoothEnd.base m) (smoothRing.base m) α ∧
        IsRingIsomorphism (crossingRing.base m) (crossEnd.base m) β := by
  obtain ⟨S⟩ := isHalfBraid_crossEnd.nonempty_slitFilling m
  obtain ⟨α, hα⟩ := exists_isRingIsomorphism_smoothEnd m
  obtain ⟨α', hα', -⟩ := hα.exists_symm
  obtain ⟨β, hβ⟩ := exists_isRingIsomorphism_crossEnd m
  exact ⟨S, α', β, hα', hβ⟩

/-- **Holes which are joined in the other way** in the place of smooth ones. -/
theorem exists_slitFilling_foldRing (m : ℕ) :
    ∃ (_ : SlitFilling (axisEnd 1) (axisEnd (-1)) m)
      (α : (axisEnd (-1)).piece m → smoothRing.piece m)
      (β : foldRing.piece m → (axisEnd 1).piece m),
      IsRingIsomorphism ((axisEnd (-1)).base m) (smoothRing.base m) α ∧
        IsRingIsomorphism (foldRing.base m) ((axisEnd 1).base m) β := by
  obtain ⟨S⟩ := isHalfBraid_axisEnd.nonempty_slitFilling m
  obtain ⟨α, hα⟩ := exists_isRingIsomorphism_smoothRing m
  obtain ⟨α', hα', -⟩ := hα.exists_symm
  obtain ⟨β, hβ⟩ := exists_isRingIsomorphism_foldRing m
  exact ⟨S, α', β, hα', hβ⟩

end FurtherProofs.PropertyP
