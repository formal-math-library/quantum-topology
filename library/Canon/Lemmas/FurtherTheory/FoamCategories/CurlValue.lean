/-
The complex of a curl on a strand.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.LayerWebs
import Canon.Lemmas.FoamCategories.Invariance.CurlMoves

/-!
# The complex of a curl

A curl on a strand has, up to homotopy, the complex of the straight strands moved to one degree and
shifted.  For a strand of colour `a` and a positive crossing these are the degree `-a` and the shift
`a * (n - a + 1)`.

* `FurtherTheory.FoamCurls.killedImage_killedMember`: a product of divided powers in one degree.
* `FurtherTheory.FoamCurls.exists_curl_web`: the complex of a curl.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits PresentedBicategory KacMoody FoamCat
  Diagram.Layered HomologicalComplex

namespace FurtherTheory.FoamCurls

variable {k : Type u} [Field k] {n : ℕ}

/-- The image of a product of divided powers in one degree is its thick web in that degree. -/
theorem killedImage_killedMember {m : ℕ} {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) w = mu)
    (hb : WordBounded n (plainWord w) lam) (d t : ℤ) :
    Nonempty ((hΦ.killedImage (killedMember k n w lam mu hw d t)).1.X d ≅
        (Idempotents.toKaroubi _).obj
          (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (thickWord w lam) t)) ∧
      ∀ i : ℤ, i ≠ d → IsZero ((hΦ.killedImage (killedMember k n w lam mu hw d t)).1.X i) := by
  have := hΦ.killedHomFunctor_additive lam mu
  have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n mu) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨e⟩ := ThickWebs.nonempty_divPow_iso hΦ w lam mu hw hb t
  exact ⟨⟨(hΦ.killedHomFunctor lam mu).mapIso (singleObjXSelf (ComplexShape.up ℤ) d _) ≪≫ e⟩,
    fun i hi => (hΦ.killedHomFunctor lam mu).map_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) d _ i hi)⟩

/-- The degree and the shift of a crossing next to a turn, by the colour of the strand. -/
theorem turnDegree_eq (x : Strand n) (over : Bool) :
    turnDegree x.reverse over = (bif over then -1 else 1) * x.colour ∧
      turnQuantum x.reverse over =
        (bif over then 1 else -1) * (x.colour * (n - x.colour + 1)) := by
  obtain ⟨a, h₀, h₁, f⟩ := x
  have h₂ : min (a : ℤ) ((n - a : ℕ) : ℤ) + ((a + a - n : ℕ) : ℤ) = a := by omega
  have h₃ : ((n - a : ℕ) : ℤ) = n - a := Nat.cast_sub h₁.le
  rw [h₃] at h₂
  cases over <;> cases f <;>
    simp [turnDegree, turnQuantum, crossingShift, strandCrossingSign, Strand.label, Strand.reverse,
      min_comm (n - a) a, max_comm (n - a) a] <;>
    constructor <;> rw [h₃] <;> linarith

variable {s : ℕ} {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **The complex of a curl** on a strand between others is, up to homotopy, the web of the straight
strands in one degree, with a shift. -/
theorem exists_curl_web (hΦ : IsFoamation n Φ) (x : Strand n) (over : Bool)
    (p q : List (Strand n)) (he : Even (p.length + q.length + 1))
    (hs : p.length + q.length + 5 ≤ 2 * s)
    (h : IsTanglePath (p ++ [x] ++ q) [((p, Piece.cup x, x :: q) : LinkLayer n),
      (p ++ [x], Piece.cross x.reverse x over, q), (p ++ [x], Piece.cap x.reverse, q)]
      (p ++ [x] ++ q)) :
    let a := Φ.obj (glWeight k (stageWeight s (p ++ [x] ++ q)))
    let d : ℤ := (bif over then -1 else 1) * x.colour
    ∃ L : CochainComplex (completedObj Φ (stageWeight s (p ++ [x] ++ q)) ⟶
        completedObj Φ (stageWeight s (p ++ [x] ++ q))) ℤ,
      Nonempty (HomotopyEquiv (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ _ _ h).1 L) ∧
      Nonempty (L.X d ≅ (Idempotents.toKaroubi _).obj
        (webSum a a [] ((bif over then 1 else -1) * (x.colour * (n - x.colour + 1))))) ∧
      ∀ i : ℤ, i ≠ d → IsZero (L.X i) := by
  intro a d
  have hnil : stageWeight s (p ++ [x] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) [] =
      stageWeight s (p ++ [x] ++ q) := by simp [QuantumGroup.Udot.wtDiv]
  have h' : IsTanglePath (p ++ [x] ++ q) [((p, Piece.cup x, x :: q) : LinkLayer n),
      (p ++ [x], Piece.cross x.reverse x.reverse.reverse over, q),
      (p ++ [x], Piece.cap x.reverse, q)] (p ++ [x] ++ q) := by
    rw [Strand.reverse_reverse]
    exact h
  have e := nonempty_pathComplex_cupTurn hΦ x.reverse x over p (x :: q) (p ++ [x]) q rfl
    (by simp) (by simp) (by simpa [add_comm, add_left_comm, add_assoc] using he)
    (by simp; omega) (by
      rw [Strand.reverse_reverse]
      exact fun h0 => hasFactorialMultiplicity_zigzag (k := k) (s := s) p q x he (by omega) h0)
    hnil h'
  simp only [Strand.reverse_reverse] at e
  obtain ⟨hd, ht⟩ := turnDegree_eq x over
  rw [hd, ht] at e
  have hb : WordBounded n (plainWord ([] : List (ℤˣ × Fin (2 * s - 1) × ℕ)))
      (stageWeight s (p ++ [x] ++ q)) :=
    (wordBounded_nodeWord (w := []) le_rfl
      (length_stageObject (s := s) (u := p ++ [x] ++ q) (by simpa [add_comm, add_left_comm,
        add_assoc] using he) (by simp; omega)) (fun _ => le_of_mem_stageObject _) rfl).1
  obtain ⟨i, hz⟩ := killedImage_killedMember hΦ [] _ _ hnil hb d
    ((bif over then 1 else -1) * (x.colour * (n - x.colour + 1)))
  exact ⟨_, e, i, hz⟩

end FurtherTheory.FoamCurls

end
