/-
The framed Kontsevich integral of a knot as a closed braid, for every associator.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.Drinfeld
import Canon.Lemmas.Braid.SphereClosure
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.ClosureTwist
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# The Kontsevich integral of a knot as a closed braid, for every associator

An associator with coproduct equal to its square and without term of degree one need not be
horizontal.  Its zigzag is nevertheless that of every other one, since closing a strand loses
nothing and both close to the framed integral of the hump.  The closure of a braid to a knot does
not see the twist between two associators, so the formula of a Drinfeld associator for the
framed integral of a closed braid holds for all of them.

## Main results

* `Kontsevich.zigzag_congr`
* `Kontsevich.framedLinkIntegral_eq_closurePerm`
* `Kontsevich.exists_isotopicB_isClosedBraidFrom`: every knot is a closed braid.
* `Kontsevich.finalFramedIntegral_mul_expTheta_apply`: the integral of framing zero of a Morse knot
  times the exponential of half the writhe is the closure of the braid.
* `Kontsevich.finalFramedIntegral_unknot_eq`: for the unknot it is the closure of the inverse of
  the zigzag.
-/

open scoped Manifold
open StrandChord ChordDiagram Braid
open GradedCompletion (component)

noncomputable section

namespace Kontsevich

variable {Φ Φ' : CompletedChordAlgebra ℂ (Fin 3)} {n : ℕ}

/-- Two associators with coproduct equal to their squares and without terms of degree one have
the same zigzag. -/
theorem zigzag_congr (h : IsAssociator ℂ Φ) (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    (h' : IsAssociator ℂ Φ') (hΦ' : CompletedChordAlgebra.IsComulSquare ℂ Φ')
    (h1' : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ' = 0) :
    zigzag ℂ Φ = zigzag ℂ Φ' := by
  refine GradedCompletion.ext fun d => (ChordAlgebra.closure_single_bijective ℂ).1 ?_
  rw [← circleClosure_apply, ← circleClosure_apply,
    ← framedIntegral_hump kzAssociator_isAssociator h hΦ h1,
    framedIntegral_hump kzAssociator_isAssociator h' hΦ' h1']

/-- In a closed braid with one component the permutation of the word is one cycle. -/
theorem sameCycle_of_isClosedBraidFrom {w : List (Fin (n - 1) × Bool)} {f : Fin 1 → Fin n}
    {C : Link3 1} (hC : Braid.IsClosedBraidFrom w f C) (k : Fin n) :
    (strandPerm w).SameCycle (f 0) k := by
  obtain ⟨c, hc, -⟩ := hC.1 k
  rwa [Subsingleton.elim c 0] at hc

/-- **The framed integral of a knot as a closed braid, for every associator.**  For a framed knot
isotopic to the closed braid of a word, framed by its writhe, the framed integral is the closure
along the permutation of the image of the word times the inverse of the zigzag on all strands. -/
theorem framedLinkIntegral_eq_closurePerm (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    {w : List (Fin (n - 1) × Bool)} {f : Fin 1 → Fin n} {C : Link3 1}
    (hC : Braid.IsClosedBraidFrom w f C)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toLink.IsotopicB C)
    (hw : L.framing 0 = ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f 0)) (ReshetikhinTuraev.Component.mk w (f 0)))
    (x₀ : Fin n) (d : ℕ) :
    (framedLinkIntegral L d : Space ℂ 1) =
      ChordAlgebra.closurePerm ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) x₀
        (component (ChordAlgebra.degreePart ℂ (Fin n)) d
          ((braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
            CompletedChordAlgebra.pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ)))) := by
  obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one
  obtain ⟨o, ho⟩ : ∃ o, o = List.iterate
      (⇑(BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹) (f 0) (Fintype.card (Fin n)) :=
    ⟨_, rfl⟩
  have hcyc : ∀ k, (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle (f 0) k := by
    intro k
    rw [← strandPerm_eq_toPerm_inv]
    exact sameCycle_of_isClosedBraidFrom hC k
  have hmem : ∀ k, k ∈ o := ho ▸ Equiv.Perm.mem_iterate_of_sameCycle hcyc
  have hrot : o.map (strandPerm w) = o.rotate 1 := by
    have hper := Equiv.Perm.iterate_card_apply_of_mem (ho ▸ hmem)
    rw [strandPerm_eq_toPerm_inv, ho]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_rotate, List.getElem_iterate, List.getElem_iterate,
      List.length_iterate, Function.IsPeriodicPt.iterate_mod_apply hper,
      Function.iterate_succ_apply']
  rw [framedLinkIntegral_eq_closures_evalChords kzAssociator_isAssociator hφ hC L hL
      (fun c => by rw [Subsingleton.elim c 0]; exact hw) (comp := fun _ => 0) (o := fun _ => o)
      (fun s i => by simp [hmem s, Subsingleton.elim i 0])
      (fun _ => ho ▸ Equiv.Perm.nodup_iterate_of_mem (ho ▸ hmem))
      (fun i => hmem _) (fun _ => hrot) d,
    ChordAlgebra.closures_eq_closure ℂ hmem,
    ← zigzag_congr h hΦ h1 (isAssociator_evalChords hφ)
      (CompletedChordAlgebra.isComulSquare_evalChords ℂ 1 hφ.groupLike)
      (CompletedChordAlgebra.component_one_evalChords ℂ 1 hφ.component_one),
    ChordAlgebra.closurePerm_basePoint ℂ _ x₀ (f 0),
    BraidRep.closurePerm_component_braidRep_mul_congr (isAssociator_evalChords hφ) h
      (fun x => CompletedChordAlgebra.commute_pull_const ℂ 0 _ x), ho]
  rfl

/-- Every knot is isotopic to the closed braid of a word. -/
theorem exists_isotopicB_isClosedBraidFrom (K : Link3 1) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n) (C : Link3 1),
      Braid.IsClosedBraidFrom w f C ∧ K.IsotopicB C := by
  obtain ⟨K₁, h01, hbr⟩ := K.exists_isotopic_braided
  obtain ⟨N, β, w, C, -, ⟨f, hC⟩, hiso⟩ := Braid.IsBraided.exists_isClosure (K := K₁) hbr
  exact ⟨N, w, f, C, hC, h01.trans hiso.symm⟩

/-- A change of the framing of a knot multiplies the final framed integral by the exponential of
half the diagram with one chord. -/
theorem finalFramedIntegral_eq_zero_mul_expTheta (K : Link3 1) (w : Fin 1 → ℤ) :
    finalFramedIntegral K w =
      finalFramedIntegral K 0 * framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  rw [finalFramedIntegral_eq_toFramed_mul, finalFramedIntegral_eq_toFramed_mul, Pi.zero_apply,
    Int.cast_zero, zero_div, framedIntegral.expTheta_zero, mul_one]

/-- **A Morse knot as a closed braid, for every associator.**  The final framed integral of
framing zero times `exp (e Θ / 2)`, `e` the writhe of the braid, is the closure along the
permutation of the image of the word times the inverse of the zigzag on all strands. -/
theorem finalFramedIntegral_mul_expTheta_apply (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    {w : List (Fin (n - 1) × Bool)} {f : Fin 1 → Fin n} {C : Link3 1}
    (hC : Braid.IsClosedBraidFrom w f C) {K : Link3 1} (hK : K.IsMorse) (hKC : K.IsotopicB C)
    (x₀ : Fin n) (d : ℕ) :
    ((finalFramedIntegral K 0 * framedIntegral.expTheta ((ReshetikhinTuraev.linkingMatrix w
        (ReshetikhinTuraev.Component.mk w (f 0)) (ReshetikhinTuraev.Component.mk w (f 0)) : ℂ) / 2))
        d : Space ℂ 1) =
      ChordAlgebra.closurePerm ℂ (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) x₀
        (component (ChordAlgebra.degreePart ℂ (Fin n)) d
          ((braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
            CompletedChordAlgebra.pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ)))) := by
  let L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨K, fun _ => ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f 0)) (ReshetikhinTuraev.Component.mk w (f 0))⟩
  rw [← framedLinkIntegral_eq_closurePerm h hΦ h1 hC L hKC rfl x₀ d,
    ← finalFramedIntegral_eq_zero_mul_expTheta K L.framing]
  obtain ⟨hD, hDM⟩ := (framedLinkIntegral.morsePosition L).2
  rw [finalFramedIntegral_eq_of_isotopic hK hDM hD]
  rfl

/-- The final framed integral of framing zero of a Morse unknot is the closure of the inverse of
the zigzag of every associator. -/
theorem finalFramedIntegral_unknot_eq (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    {K : Link3 1} (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    finalFramedIntegral K 0 = circleClosure ℂ (Ring.inverse (zigzag ℂ Φ)) := by
  have hu : circleClosure ℂ (zigzag ℂ Φ) * circleClosure ℂ (Ring.inverse (zigzag ℂ Φ)) = 1 := by
    rw [← circleClosure_mul, Ring.mul_inverse_cancel _ (isUnit_zigzag h), circleClosure_one]
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot K hK hO, ← framedIntegral_zero,
    framedIntegral_hump kzAssociator_isAssociator h hΦ h1]
  rw [← mul_one (Ring.inverse (circleClosure ℂ (zigzag ℂ Φ))), ← hu, ← mul_assoc,
    Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ hu), one_mul]

end Kontsevich

end
