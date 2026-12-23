/-
The group of a cusp is malnormal.
-/
import Canon.Lemmas.Hyperbolic.CuspBasisHoroballs
import Canon.Lemmas.Hyperbolic.CuspSlope
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# Cusp groups are malnormal

An element that conjugates a translation of a cusp into the group of the cusp fixes the centre of
the horoball, so moves the horoball to one about the same centre; the two meet, and the element
lies in the group of the cusp.

## Main results

* `Hyperbolic.CompleteStructure.CuspBasis.exists_eq_of_conj_eq`
-/

open Matrix Set

noncomputable section

namespace Hyperbolic.CompleteStructure.CuspBasis

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- **Cusp groups are malnormal.** If `γ` conjugates one element `m ^ p * l ^ q`, `(p, q) ≠ 0`, of
a cusp group to another, it is an element of that group, provided it is a Möbius map. -/
theorem exists_eq_of_conj_eq (B : S.CuspBasis k) (i : Fin k)
    (hπ : Function.Surjective (moebius.subgroupComap S.Γ)) {γ : S.Γ} {d d' : ℤ × ℤ} (hd : d ≠ 0)
    (hconj : γ * (B.meridian i ^ d.1 * B.longitude i ^ d.2) * γ⁻¹ =
      B.meridian i ^ d'.1 * B.longitude i ^ d'.2) :
    ∃ e : ℤ × ℤ, γ = B.meridian i ^ e.1 * B.longitude i ^ e.2 := by
  obtain ⟨g, a, b, hli, hm, hl, hprec, -⟩ := B.isCuspBasis
  obtain ⟨⟨A, hA⟩, hAγ⟩ := hπ γ
  have hγ : moebius A = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) := congrArg Subtype.val hAγ
  have hw : (d.1 : ℂ) * a i + d.2 * b i ≠ 0 := fun h0 => by
    refine B.zpow_mul_zpow_apply_ne i hd (g i • UpperHalfSpace.mk 0 1 one_pos) ?_
    rw [B.zpow_mul_zpow_apply_smul i (hm i) (hl i), h0]
    simp [UpperHalfSpace.shift]
  have h₁ : ∀ p, ((B.meridian i ^ d'.1 * B.longitude i ^ d'.2 : S.Γ) :
      UpperHalfSpace ≃ᵢ UpperHalfSpace) ((A * g i) • p) =
      (A * g i) • UpperHalfSpace.shift (d.1 * a i + d.2 * b i) p := by
    intro p
    have h := congrArg (fun z : S.Γ => (z : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((A * g i) • p))
      hconj
    refine h.symm.trans ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hγ, ← map_inv, IsometryEquiv.mul_apply]
    rw [moebius_apply, moebius_apply, mul_smul, inv_smul_smul, mul_smul]
    refine congrArg (A • ·) ?_
    have h' := B.zpow_mul_zpow_apply_smul i (hm i) (hl i) d p
    simpa only [Subgroup.coe_mul, Subgroup.coe_zpow, IsometryEquiv.mul_apply] using h'
  obtain ⟨c, hc, hball⟩ := exists_horoball_eq_of_translation hw h₁
    (B.zpow_mul_zpow_apply_smul i (hm i) (hl i) d')
  have himage : horoball (A * g i) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g i) := by
    rw [horoball, horoball, image_image]
    exact image_congr fun p _ => by rw [← hγ, moebius_apply, mul_smul]
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 (c + 1) (by linarith)
  have hp : g i • p ∈ horoball (g i) := ⟨p, show 1 < c + 1 by linarith, rfl⟩
  have hne : ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g i) ∩
      horoball (g i)).Nonempty :=
    ⟨g i • p, by rw [← himage, hball]; exact ⟨p, show c < c + 1 by linarith, rfl⟩, hp⟩
  obtain ⟨e, he⟩ := (B.mem_closure_pair_iff i _).1 (hprec i i γ γ.2 hne).2
  exact ⟨e, (Subtype.ext he).symm⟩

end Hyperbolic.CompleteStructure.CuspBasis

end
