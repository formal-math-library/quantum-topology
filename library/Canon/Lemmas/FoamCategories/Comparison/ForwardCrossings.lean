/-
Diagrams with all crossings forwards.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingRotation
import Canon.Lemmas.FoamCategories.Comparison.DualHomology

/-!
# Diagrams with all crossings forwards

At most three rotations make both strands of a crossing run forwards; the rotations are framed
isotopies that keep the homology of the factors of the diagram.

* `FoamCat.ColouredKR.exists_forwardCrossings`: the diagram.
* `FoamCat.nonempty_dualFoamHomology_congr`: homotopy equivalent complexes have the same foam
  homology of duals.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory KacMoody Diagram.Layered

namespace FoamCat

namespace ColouredKR

variable {n : ℕ}

/-- The number of rotations after which the crossing of a layer runs forwards. -/
def crossingTurns : LinkLayer n → ℕ
  | (_, .inr (.inr (.inr (x, y, _))), _) =>
    if x.forward then (if y.forward then 0 else 1) else if y.forward then 3 else 2
  | _ => 0

/-- **A diagram can be rotated until all crossings run forwards.** -/
theorem exists_forwardCrossings (D : LinkDiagram n) :
    ∃ D' : LinkDiagram n, FramedIsotopic D D' ∧
      (∀ p x y over q, ((p, .cross x y over, q) : LinkLayer n) ∈ D'.1 →
        x.forward = true ∧ y.forward = true) ∧
      ∀ (k : Type) [Field k] [CharZero k]
        (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
          (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k),
        (∀ a b positive t t', CrossingStep positive t t' →
          MarkedWeb.IsMorphism n (χ a b positive t t') 1) →
        SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
          (listFamily (factors k D' χ)) (listFamily (factors k D χ)) := by
  induction hm : (D.1.map crossingTurns).sum using Nat.strong_induction_on generalizing D with
  | _ m ih =>
    by_cases h : ∀ l ∈ D.1, crossingTurns l = 0
    · refine ⟨D, .refl _, fun p x y over q hl => ?_, fun _ _ _ _ _ => SameTotal.refl⟩
      have hl' := h _ hl
      simp only [crossingTurns, Piece.cross] at hl'
      cases hx : x.forward <;> cases hy : y.forward <;> simp [hx, hy] at hl' ⊢
    push Not at h
    obtain ⟨l, hl, hl'⟩ := h
    obtain ⟨p, pc, q⟩ := l
    obtain ⟨B, C, hBC⟩ := List.append_of_mem hl
    rcases pc with e | z | z | ⟨x, y, over⟩
    · exact e.elim
    · exact absurd rfl hl'
    · exact absurd rfl hl'
    have hD : D.1 = B ++ [(p, .cross x y over, q)] ++ C := by simpa [Piece.cross] using hBC
    let D' : LinkDiagram n :=
      ⟨B ++ rotatedLayers p q x y over ++ C, (hD ▸ D.2 : IsTanglePath [] _ []).replace
        fun _ _ => isTanglePath_rotatedLayers⟩
    have hlt : (D'.1.map crossingTurns).sum < m := by
      rw [← hm, hD]
      simp only [D', rotatedLayers, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, crossingTurns, Piece.cross, Piece.cup, Piece.cap,
        Strand.reverse_forward]
      rcases x with ⟨c, hc, hc', _ | _⟩ <;> rcases y with ⟨d, hd, hd', _ | _⟩ <;>
        simp [crossingTurns] at hl' ⊢
    obtain ⟨E, hE, hfwd, hsame⟩ := ih _ hlt D' rfl
    exact ⟨E, .trans _ _ _ (framedIsotopic_rotate B C p q x y over D D' hD rfl) hE, hfwd,
      fun k _ _ χ hχ => (hsame k χ hχ).trans
        (sameTotal_rotate B C p q x y over D D' hD rfl χ hχ)⟩

end ColouredKR

section Homology

variable {k : Type u} [Field k] {n m : ℕ}

/-- Homotopy equivalent complexes have the same homology of foams out of the dual. -/
theorem nonempty_dualFoamHomology_congr {a : NFoam k n}
    {K L : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ} (e : HomotopyEquiv K L) (i j : ℤ) :
    Nonempty (dualFoamHomology K i j ≅ dualFoamHomology L i j) :=
  letI : ∀ x y : NFoamBullet k n, Linear k (x ⟶ y) :=
    Shifted.formalSumsHomLinear k (NFoamBulletDiagrams k n) smul_mem_bulletDegree
  letI : Linear k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear k
  ⟨((((linearYoneda k (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      ((toBullet a a).obj (qIdentity a j))).mapHomotopyEquiv
        (opComplexHomotopyEquiv ((toBullet a a).mapHomotopyEquiv e))).toHomologyIso i)⟩

end Homology

end FoamCat
