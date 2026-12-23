/-
Markings on the two sides of a move agree.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.AnnulusSquares
import Canon.Lemmas.FoamCategories.Kirby.Invariance.EssentialAnnuli

/-!
# Agreement across a move

Markings whose ways correspond around the region of a move agree through the region maps of their
cables: dots outside the region pass exactly, annuli up to a scalar, which is a unit where annuli
are essential.

## Main results

* `FoamCat.TangleMarking.agree_of_region`: agreement from the cuts and spans of the states.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool}

namespace TangleMarking

variable {T T' : FramedTangle r u v} {M : TangleMarking T} {M' : TangleMarking T'} {b d d' : ℕ}
  {ps : Fin r → List (List (ℕ × ℕ) × List (ℕ × ℕ))}

/-- **Markings along corresponding ways agree**, given region maps and spans at their states. -/
theorem agree_of_region (hd : 0 < d) (hd' : 0 < d') (hb : b + d ≤ T.layers.length)
    (hb' : b + d' ≤ T'.layers.length)
    (hpt : ∀ i, 0 < (M.point i).1 ∧ ((M.point i).1 ≤ b ∨ b + d ≤ (M.point i).1))
    (hpt' : ∀ i, M'.point i = movePoint b d d' (M.point i))
    (hstrand : ∀ m i a, M'.markedStrand m i a = M.markedStrand m i a)
    (hp : ∀ i, M.path i = ((ps i).map Prod.fst).flatten)
    (hp' : ∀ i, M'.path i = ((ps i).map Prod.snd).flatten)
    (hcorr : ∀ i, ∀ p ∈ ps i, Corresponds b d d' p.1 p.2)
    (hfirst : ∀ i, ∀ p ∈ (ps i).head?, ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ p.1 = [s])
    (hadj : ∀ i n, ∀ hn : n + 1 < (ps i).length,
      (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ (ps i)[n].1 = [s]) ∨
        ∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ (ps i)[n + 1].1 = [s])
    (hes : M.HasEssentialAnnuli k) (hes' : M'.HasEssentialAnnuli k)
    (hcol : ∀ t m, ∃ e : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ≅
        towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m),
      IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) e.hom)
    (hmid : ∀ (t : Fin r → ℤ) (m : Fin r → ℕ) i a (δ : ℤ), a ≤ m i → ∀ n, 0 < n →
      n < (ps i).length →
      ∃ E : towerArrow k u.length
          (M.turnbackTower t m i (((ps i).take n).map Prod.fst).flatten a δ)
          (M.towerAfter_turnbackTower t m i _ a _) ⟶
        towerArrow k u.length (M'.turnbackTower t m i (((ps i).take n).map Prod.snd).flatten a δ)
          (M'.towerAfter_turnbackTower t m i _ a _),
        IsRegionMap (2 * b) (2 * d - 1) (2 * d' - 1) E)
    (hend : ∀ (t : Fin r → ℤ) (m : Fin r → ℕ) i a (δ : ℤ), a ≤ m i →
      ∀ n, ∀ hn : n + 1 < (ps i).length,
      (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ (ps i)[n].1 = [s]) →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1)
        (M'.turnbackTower t m i (((ps i).take (n + 1)).map Prod.snd).flatten a δ)
        (M'.turnbackTower t m i (((ps i).take (n + 1)).map Prod.snd).flatten a δ))
    (hlast : ∀ (t t' : Fin r → ℤ) (m m' : Fin r → ℕ) i a, a ≤ m i → m' i = m i + 2 → t' i = t i →
      (∀ c, c ≠ i → t' c = t c ∧ m' c = m c) → ∀ n, n + 2 = (ps i).length →
      (∀ p ∈ (ps i).getLast?, ∀ s ∈ p.2, b ≤ s.1 ∧ s.1 < b + d') →
      HasSpannedRange k u.length (2 * b) (2 * d' + 1)
          (M'.turnbackTower t m i (((ps i).take (n + 1)).map Prod.snd).flatten a (-1))
          (M'.colourTower t' m') ∧
        HasSpannedRange k u.length (2 * b) (2 * d' + 1) (M'.colourTower t' m')
          (M'.turnbackTower t m i (((ps i).take (n + 1)).map Prod.snd).flatten a 1)) :
    M.Agree k M' := by
  choose E hE using hcol
  have hpt₀ : ∀ c, 0 < (M.point c).1 := fun c => (hpt c).1
  have hpt₀' : ∀ c, 0 < (M'.point c).1 := fun c => by
    have := hpt c
    rw [hpt' c, movePoint]
    simp only
    split_ifs <;> omega
  let e : ∀ t m, M.cableObj k t m ≅ M'.cableObj k t m := fun t m =>
    ⟨(E t m).hom, (E t m).inv, (E t m).hom_inv_id, (E t m).inv_hom_id⟩
  refine ⟨e, fun _ _ => 1, fun g i a b₀ t t' m m' hn hm hd₀ ho f f' hf hf' => ?_⟩
  rcases g with ⟨⟩ | _ | _
  · refine ⟨1, fun _ => rfl, ?_⟩
    rw [Units.val_one, one_smul]
    obtain rfl : m = m' := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      exacts [hn.symm.trans hm, (ho j h).2]
    simp only [IsGenMap] at hf hf'
    rw [hstrand] at hf'
    refine (hE t m).comm_dot (hE t' m) hf hf' ?_
    have := hpt i
    rw [hpt' i, movePoint]
    simp only
    split_ifs <;> omega
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd₀
    have hne : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c :=
      fun c hc => ⟨(ho c hc).1.symm, (ho c hc).2.symm⟩
    obtain ⟨c, hc⟩ := exists_unit_of_exists_smul (i := e t m) (j := e t' m') (f' := f')
      (fun h0 => hes .cup i a b₀ t t' m m' nofun hn hm hd₀ ho f hf h0)
      (exists_smul_birth M M' hd hd' hb hb' hpt₀ hpt₀' (hp i) (hp' i) (hcorr i) (hfirst i)
        (hadj i) (by omega) (by omega) (by omega) hne (hE t m) (hE t' m')
        (hmid t m i a _ (by omega)) (hend t m i a _ (by omega))
        (fun n hn' hl => (hlast t t' m m' i a (by omega) (by omega) (by omega) hne n hn' hl).1)
        hf hf' fun h0 => hes' .cup i a b₀ t t' m m' nofun hn hm hd₀ ho f' hf' h0)
    exact ⟨c, nofun, hc⟩
  · simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd₀
    obtain ⟨c, hc⟩ := exists_unit_of_exists_smul (i := e t m) (j := e t' m') (f' := f')
      (fun h0 => hes .cap i a b₀ t t' m m' nofun hn hm hd₀ ho f hf h0)
      (exists_smul_death M M' hd hd' hb hb' hpt₀ hpt₀' (hp i) (hp' i) (hcorr i) (hfirst i)
        (hadj i) (by omega) (by omega) (by omega) (fun c hc => ho c hc) (hE t' m') (hE t m)
        (hmid t' m' i a _ (by omega)) (hend t' m' i a _ (by omega))
        (fun n hn' hl =>
          (hlast t' t m' m i a (by omega) (by omega) (by omega) (fun c hc => ho c hc) n hn' hl).2)
        hf hf' fun h0 => hes' .cap i a b₀ t t' m m' nofun hn hm hd₀ ho f' hf' h0)
    exact ⟨c, nofun, hc⟩

end TangleMarking

end FoamCat

end
