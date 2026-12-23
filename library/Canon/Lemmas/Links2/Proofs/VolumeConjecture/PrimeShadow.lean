/-
Prime shadows of signed Gauss words and prime link diagrams.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Prime

/-!
# Prime shadows of signed Gauss words

The tabulation of the small knots tests on the faces of the shadow of a signed Gauss word, counted
on natural numbers, whether the shadow is prime. For the word of a diagram in the plane this says
that the diagram is prime.

## Main results

* `Published2.Links.VolumeConjecture.isPrimeShadow_iff`
-/

namespace Published2.Links.VolumeConjecture

open _root_.Diagram VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

/-- The least point found in a walk along a cycle is not above any point of the walk. -/
private theorem cycleLeast_le {f : ℕ → ℕ} {x : ℕ} (fuel : ℕ) {j acc : ℕ} (hj : 0 < j)
    (hacc : ∀ i < j, acc ≤ f^[i] x) :
    ∀ i < j + fuel, cycleLeast f x fuel (f^[j] x) acc ≤ f^[i] x := by
  induction fuel generalizing j acc with
  | zero => exact hacc
  | succ fuel ih =>
    rw [cycleLeast]
    split_ifs with h
    · intro i _
      rw [← Function.IsPeriodicPt.iterate_mod_apply (n := j) h i]
      exact hacc _ (Nat.mod_lt _ hj)
    · intro i hi
      rw [← Function.iterate_succ_apply' f]
      refine ih (Nat.succ_pos j) (fun i hi => ?_) i (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (min_le_left _ _).trans (hacc i hi)
      · exact min_le_right _ _

/-- The labels of the faces of a shadow are the cycles of a permutation, if the ends are numbered so
that the permutation is the walk round the faces. -/
private theorem faceLabels_eq_iff {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {p : List ℕ} {t : List Bool} {r : α → ℕ} (hr : Function.Injective r)
    (hlt : ∀ a, r a < 2 * p.length) (h : ∀ a, r (σ a) = faceStep p t (r a)) (a b : α) :
    (faceLabels p t).getD (r a) 0 = (faceLabels p t).getD (r b) 0 ↔ σ.SameCycle a b := by
  have hit (i : ℕ) (a : α) : r ((σ ^ i) a) = (faceStep p t)^[i] (r a) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, Function.iterate_succ_apply']
  have hpow (i : ℕ) (a : α) : σ.SameCycle a ((σ ^ i) a) := ⟨i, by simp⟩
  refine ⟨fun hl => ?_, fun hab => ?_⟩
  · obtain ⟨i, j, hij⟩ := exists_iterate_eq_of_faceLabels (hlt a) (hlt b) hl
    rw [← hit, ← hit] at hij
    exact (hpow i a).trans (hr hij ▸ (hpow j b).symm)
  · have hget (a : α) : (faceLabels p t).getD (r a) 0 =
        cycleLeast (faceStep p t) (r a) (2 * p.length) (faceStep p t (r a)) (r a) := by
      simp [faceLabels, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hlt a)]
    have hcard : Fintype.card α ≤ 2 * p.length := by
      simpa using Fintype.card_le_of_injective (fun a => (⟨r a, hlt a⟩ : Fin (2 * p.length)))
        fun a b hab => hr (congrArg Fin.val hab)
    have hle {a b : α} (hab : σ.SameCycle a b) :
        (faceLabels p t).getD (r a) 0 ≤ (faceLabels p t).getD (r b) 0 := by
      obtain ⟨j, hj⟩ := exists_cycleLeast_eq (faceStep p t) (r b) (2 * p.length)
        (faceStep p t (r b)) (r b) ⟨1, rfl⟩ ⟨0, rfl⟩
      obtain ⟨i, hi, he⟩ := exists_lt_card_pow_eq_of_sameCycle (hab.trans (hpow j b))
      rw [hget b, ← hj, ← hit, ← he, hit, hget a]
      exact cycleLeast_le (2 * p.length) one_pos
        (fun i hi => by obtain rfl : i = 0 := (by omega); rfl) i (by omega)
    exact le_antisymm (hle hab) (hle hab.symm)

/-- **Prime shadows are shadows of prime diagrams**: the shadow of a signed Gauss word with a
diagram in the plane is prime exactly when the diagram is prime. -/
theorem isPrimeShadow_iff {W : SignedWord} (h : W.Valid) (hp : W.diagram.IsPlanar) :
    IsPrimeShadow W.pairing W.senses ↔
      (PD.ofUnoriented W.diagram.toUnorientedDiagram hp).IsPrime := by
  let P := PD.ofUnoriented W.diagram.toUnorientedDiagram hp
  have hlen : W.pairing.length = 2 * W.size := by simp [pairing, h.length_word]
  let r : P.Dart → ℕ := W.endNumber
  have hlt (d : P.Dart) : r d < 2 * W.pairing.length := (h.endNumber_lt d).trans_eq (by omega)
  have hcycle := faceLabels_eq_iff (σ := P.nextCorner) (r := r) h.endNumber_injective hlt
    h.endNumber_faceStep
  have hedge (d : P.Dart) : r (P.edge d) = shadowArc W.pairing.length (r d) :=
    hlen ▸ h.endNumber_edge d
  have hpieces : P.numPieces ≤ 1 := by
    rcases Nat.eq_zero_or_pos W.size with h0 | h0
    · exact (P.numPieces_eq_zero_iff.2 h0).trans_le zero_le_one
    · rw [← P.pieceCount_edge]
      exact (W.diagram.toUnorientedDiagram.numClassesUnder_turn_eq_pieceCount.symm.trans
        (h.numClassesUnder_diagram h0)).le
  have hsurj (x : ℕ) (hx : x < 2 * W.pairing.length) : ∃ d, r d = x := by
    have hb : Function.Bijective fun d => (⟨r d, hlt d⟩ : Fin (2 * W.pairing.length)) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨fun a b hab => h.endNumber_injective (congrArg Fin.val hab), by
          change Fintype.card (Fin W.size × ZMod 4) = _
          rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fin]
          omega⟩
    obtain ⟨d, hd⟩ := hb.2 ⟨x, hx⟩
    exact ⟨d, congrArg Fin.val hd⟩
  have hiff : IsPrimeShadow W.pairing W.senses ↔ ∀ d d' : P.Dart, r d' < r d →
      ¬ (P.nextCorner.SameCycle d d' ∧ P.nextCorner.SameCycle (P.edge d) (P.edge d')) := by
    simp only [IsPrimeShadow, primeCheck, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      ← hcycle, hedge, Bool.and_eq_false_iff, beq_eq_false_iff_ne, not_and_or]
    refine ⟨fun hs d d' hd => hs _ (hlt d) _ hd, fun hs x hx y hy => ?_⟩
    obtain ⟨d, rfl⟩ := hsurj x hx
    obtain ⟨d', rfl⟩ := hsurj y (hy.trans hx)
    exact hs d d' hy
  refine hiff.trans ⟨fun hs => ⟨hpieces, fun d d' h1 h2 => ?_⟩, fun hP d d' hd hdd => ?_⟩
  · rcases lt_trichotomy (r d) (r d') with hd | hd | hd
    · exact absurd ⟨h1.symm, h2.symm⟩ (hs d' d hd)
    · exact (h.endNumber_injective hd).symm
    · exact absurd ⟨h1, h2⟩ (hs d d' hd)
  · exact hd.ne (congrArg r (hP.2 d d' hdd.1 hdd.2))

end Published2.Links.VolumeConjecture
