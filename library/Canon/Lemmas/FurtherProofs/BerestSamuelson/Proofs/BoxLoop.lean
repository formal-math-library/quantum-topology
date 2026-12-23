/-
Loops round the axis of a box beside a knot in space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.MirrorPairing
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.SpaceClass

/-!
# Loops round the axis of a box

A box beside a knot in space carries a loop round its axis.  If a link misses the box, then the loop
is a trivial circle beside it; if it meets the box in the axis only, then the loop goes once round a
strand.  The Kauffman bracket relations evaluate both.

## Main results

* `Canon.PlatModel.spaceClass_union_loop`: the loop off a link.
* `Canon.PlatModel.spaceClass_union_loop_strand`: the loop round a strand.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein Canon.Skein.Encircling
open LineKink (framed)

variable {R : Type*} [CommRing R] {A : Rˣ} {K : Canon.Knot}
  {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
  {Q : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}

/-- A link of space beside a knot holds framed points in a box of the complement, with and without
the loop round its axis. -/
theorem exists_holdsInBox (hβ : IsPositiveEmbedding (standardOrientation 3) β)
    (hβK : ∀ p, β p ∉ K.1.image) (hT : IsLinkIn K.1.imageᶜ T)
    (hQ : ∀ q, q.1 ∈ modelBox → (framed (𝓡 3) β q ∈ T ↔ q ∈ Q))
    (hQ' : ∀ q ∈ Q, axisRadiusSq q.1 ≤ 25 / 64) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → K.sphereComplement) (C : Set _)
      (L L₀ : FramedLink (𝓡 3) K.sphereComplement),
      IsPositiveEmbedding K.complementOrientation φ ∧ HoldsInBox φ C Q L₀ ∧
        HoldsInBox φ C (Q ∪ meridianAt 0) L ∧ spaceClass K R A T = SkeinModule.mk _ R A L₀ ∧
          spaceClass K R A (T ∪ framed (𝓡 3) β '' meridianAt 0) = SkeinModule.mk _ R A L := by
  let φ : EuclideanSpace ℝ (Fin 3) → K.sphereComplement := fun p =>
    ⟨toSphereThree (β p), fun ⟨_, hq, e⟩ => hβK p (toSphereThree_injective e ▸ hq)⟩
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun u =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ u).1
      ((contMDiff_toSphereThree.comp hβ.2.1) u)
  have hφ : IsPositiveEmbedding K.complementOrientation φ := by
    refine isPositiveEmbedding_of_isOrientationPreserving hs (fun u v e => ?_) fun u => ?_
    · exact hβ.1.injective (toSphereThree_injective (congrArg Subtype.val e))
    · exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
        (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
        ((preservesOrientationAt_toSphereThree _).comp (hβ.isOrientationPreserving u)
          (contMDiff_toSphereThree.mdifferentiableAt (by simp))
          (hβ.2.1.mdifferentiableAt (by simp)))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
  have hv : ∀ q, tangentMap (𝓡 3) (𝓡 3) Subtype.val (framed (𝓡 3) φ q) =
      tangentMap (𝓡 3) (𝓡 3) toSphereThree (framed (𝓡 3) β q) := fun q => by
    rw [framed, framed, ← tangentMap_comp_at _
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp)), ← tangentMap_comp_at _
      (contMDiff_toSphereThree.mdifferentiableAt (by simp)) (hβ.2.1.mdifferentiableAt (by simp))]
    rfl
  obtain ⟨L₀, hL₀⟩ := hT.exists_complementLink
  have hmem : ∀ q, q.1 ∈ modelBox → (framed (𝓡 3) φ q ∈ L₀.support ↔ q ∈ Q) := fun q hq => by
    rw [← hQ q hq, ← K.injective_tangentMap_val.mem_set_image, hL₀, hv,
      (injective_tangentMap toSphereThree_injective
        mfderiv_toSphereThree_injective).mem_set_image]
  have h₀ : HoldsInBox φ {z ∈ L₀.support | z.proj ∉ φ '' modelBox} Q L₀ := by
    refine ⟨disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    · ext z
      constructor
      · intro hz
        by_cases h : z.proj ∈ φ '' modelBox
        · obtain ⟨p, hp, e⟩ := h
          obtain ⟨z, ζ⟩ := z
          obtain rfl : φ p = z := e
          obtain ⟨w, rfl⟩ := (hφ.bijective_mfderiv p).2 ζ
          exact .inr ⟨(p, w), ⟨(hmem (p, w) hp).1 hz, hp⟩, rfl⟩
        · exact .inl ⟨hz, h⟩
      · rintro (hz | ⟨q, hq, rfl⟩)
        exacts [hz.1, (hmem q hq.2).2 hq.1]
  obtain ⟨L, hL⟩ := h₀.exists_addMeridians hφ hQ' (T := {0}) (by simp)
  rw [show ⋃ τ ∈ ({0} : Finset ℝ), meridianAt τ = meridianAt 0 by simp] at hL
  refine ⟨φ, _, L, L₀, hφ, h₀, hL, spaceClass_eq hL₀, spaceClass_eq ?_⟩
  have hm : inBox (Q ∪ meridianAt 0) = inBox Q ∪ meridianAt 0 := by
    ext q
    constructor
    · rintro ⟨h | h, hq⟩
      exacts [.inl ⟨h, hq⟩, .inr h]
    · rintro (h | h)
      exacts [⟨.inl h.1, h.2⟩, ⟨.inr h, mem_modelBox_of_mem_meridianAt (by simp) h⟩]
  rw [hL.2, hm, image_union (framed (𝓡 3) φ), ← union_assoc, ← h₀.2, image_union, hL₀, image_union,
    image_image, image_image]
  simp only [hv]

/-- **The loop of a box off a link** is a trivial circle beside it. -/
theorem spaceClass_union_loop (A : Rˣ) (hβ : IsPositiveEmbedding (standardOrientation 3) β)
    (hβK : ∀ p, β p ∉ K.1.image) (hT : IsLinkIn K.1.imageᶜ T)
    (hd : ∀ q, q.1 ∈ modelBox → framed (𝓡 3) β q ∉ T) :
    spaceClass K R A (T ∪ framed (𝓡 3) β '' meridianAt 0) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • spaceClass K R A T := by
  obtain ⟨φ, C, L, L₀, hφ, h₀, h, e₀, e⟩ := exists_holdsInBox (R := R) (A := A) (Q := ∅) hβ hβK hT
    (fun q hq => iff_of_false (hd q hq) (notMem_empty q)) (by simp)
  rw [e, e₀, h.mk_eq_smul_of_meridianAt hφ h₀ one_pos (by simp) (by simp)]

/-- **The loop of a box round a strand** of a link. -/
theorem spaceClass_union_loop_strand (A : Rˣ) (hβ : IsPositiveEmbedding (standardOrientation 3) β)
    (hβK : ∀ p, β p ∉ K.1.image) (hT : IsLinkIn K.1.imageᶜ T)
    (hd : ∀ q, q.1 ∈ modelBox → (framed (𝓡 3) β q ∈ T ↔ q ∈ lineSet {0})) :
    spaceClass K R A (T ∪ framed (𝓡 3) β '' meridianAt 0) =
      -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • spaceClass K R A T := by
  obtain ⟨φ, C, L, L₀, hφ, h₀, h, e₀, e⟩ := exists_holdsInBox (R := R) (A := A) hβ hβK hT hd
    fun q hq => by
      rw [axisRadiusSq, Finset.mem_singleton.1 hq.1, hq.2.1]
      norm_num
  rw [e, e₀, oneStrandValue (fun _ => 0) (by simp) φ hφ C L L₀ (by simpa [loopedRow] using h)
    (by simpa [loopedRow] using h₀), loopEigen]
  congr 1
  ring

end Canon.PlatModel
