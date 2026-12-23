/-
The bare tori of the group of a three-manifold with a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FlatsMeet
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SolidKinds

/-!
# Bare tori are edges

The group of a three-manifold acts on the tree of a least family of tori.  A bare torus meets no
fibre class, so its elements different from the identity are in no other flat.  Therefore it is the
group of an edge between two vertices without fibres.

## Main results

* `UniversalPairing.IsTorusTree.eq_of_isBareTorus`: flats that meet a bare torus.
* `UniversalPairing.IsTorusTree.exists_eq_of_isBareTorus`: bare tori are groups of edges.
-/

open MulAction

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {l : X} {P Q : Subgroup X}
  (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
include hT hV hKK

/-- **A flat that meets a bare torus** is equal to it. -/
theorem IsTorusTree.eq_of_isBareTorus (hP : IsBareTorus P) (hQ : IsFlat Q) (hl : l ≠ 1)
    (hlP : l ∈ P) (hlQ : l ∈ Q) : P = Q :=
  hT.eq_of_isFlat hV hKK hl (fun _ _ hv h => hP.not_isFibreClass hlP (h ▸ hv.isFibreClass))
    hP.toIsFlat hQ hlP hlQ

/-- **Every bare torus is the group of an edge.** -/
theorem IsTorusTree.exists_eq_of_isBareTorus (hP : IsBareTorus P) :
    ∃ v w, T.Adj v w ∧ stabilizer X v ⊓ stabilizer X w = P := by
  obtain ⟨x, hx⟩ := hP.toIsFlat.exists_inf_stabilizer_ne_bot hT.isTree
    (fun g _ _ h => hT.smul_adj g h) hT.torsionFree
  obtain ⟨⟨l, hlP, hlx⟩, hl⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hx
  replace hl : l ≠ 1 := fun h => hl (Subtype.ext h)
  have hc : ∀ v t, IsSeifertVertex T v t → PowerClass.mk l ≠ .mk t := fun v t hv h =>
    hP.not_isFibreClass hlP (h ▸ hv.isFibreClass)
  have hl1 : PowerClass.mk l ≠ .mk 1 := fun h => hl
    (hT.torsionFree l (isOfFinOrder_iff_zpow_eq_one.2 (PowerClass.mk_eq_mk_one.1 h)))
  obtain ⟨v, hv⟩ := hT.exists_stabilizer_le hV hKK hl1 hc ⟨l, hlx, rfl⟩
  have hPv : P ≤ stabilizer X v := fun p hp => hv <| by
    rw [mem_stabilizer_iff, PowerClass.smul_mk, (hP.toIsFlat.commute hp hlP).eq,
      mul_inv_cancel_right]
  obtain ⟨w, hw, hPw⟩ : ∃ w, T.Adj v w ∧ ∀ p ∈ P, p • w = w := by
    rcases hV v with h | ⟨t, h⟩ | h
    · exact h.exists_adj hT hPv (fun a ha b hb => hP.toIsFlat.commute ha hb) hP.not_isCyclic
    · -- the square of `l` is in a flat with the fibre
      have hsq : Commute (l * l) t := by
        rcases h.isFibreOf.2 l (hPv hlP) with e | e
        · exact .mul_left (mul_inv_eq_iff_eq_mul.1 e) (mul_inv_eq_iff_eq_mul.1 e)
        · refine mul_inv_eq_iff_eq_mul.1 ?_
          rw [mul_inv_rev, show l * l * t * (l⁻¹ * l⁻¹) = l * (l * t * l⁻¹) * l⁻¹ by group, e,
            ← inv_inj, conj_inv, inv_inv, e]
      have hl2 : PowerClass.mk (l * l) = .mk l := by
        rw [← zpow_two, PowerClass.mk_zpow l two_ne_zero]
      obtain ⟨Q, hQ, hlQ⟩ := UniversalPairing.exists_isFlat (s := {l * l, t}) (by
        rintro x (rfl | rfl) y (rfl | rfl)
        exacts [.refl _, hsq, hsq.symm, .refl _]) fun z hz => by
          obtain ⟨i, hi⟩ := hz (.inl rfl)
          obtain ⟨j, rfl⟩ := hz (.inr rfl)
          refine hc v _ h ?_
          rw [← hl2, ← hi]
          exact (PowerClass.mk_zpow z fun hi0 => hl1 (by rw [← hl2, ← hi, hi0]; simp)).trans
            (PowerClass.mk_zpow z fun hj0 => h.ne_one (by rw [hj0]; simp)).symm
      obtain rfl := hT.eq_of_isBareTorus hV hKK hP hQ
        (fun e => hl1 (by rw [← hl2, e])) (mul_mem hlP hlP) (hlQ (.inl rfl))
      exact absurd h.isFibreClass (hP.not_isFibreClass (hlQ (.inr rfl)))
    · obtain ⟨-, b, -, hb, -⟩ := id h
      exact ⟨b, hb, fun p hp => h.smul_eq_of_isFlat hT hP.toIsFlat hPv hb hp⟩
  exact ⟨v, w, hw, (hT.eq_of_isBareTorus hV hKK hP (hT.isFlat hV hKK hw) hl hlP
    ⟨hPv hlP, hPw l hlP⟩).symm⟩

end UniversalPairing
