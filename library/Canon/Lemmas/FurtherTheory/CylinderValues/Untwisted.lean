/-
The untwisted diagram of three clasps.
-/
import Canon.Lemmas.FurtherTheory.CylinderValues.Clasps
import Canon.Lemmas.FurtherTheory.YTripod.Classes
import Canon.Lemmas.Tangle.Ribbon.EventRelations

/-!
# The untwisted diagram of three clasps

When the double crossings of the commutator above three clasps are undone at once, all its
crossings cancel and the clasps lie side by side.  Words of slabs with one morphism of the ribbon
category have one value, so the value of this diagram is that of the row of clasps.

## Main definitions

* `FurtherTheory.CylinderValues.claspBetween`, `FurtherTheory.CylinderValues.commutatorSlabs`: the
  words of slabs of a clasp and of the commutator.

## Main results

* `FurtherTheory.CylinderValues.ofWord_slabWord_arcs`.
* `FurtherTheory.CylinderValues.isSurgeryValue_of_sameValue`.
* `FurtherTheory.CylinderValues.iDegreePart_one_of_untwisted`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open CategoryTheory FiniteTypeFoundations StrandChord
open Autonomous.WordCat (Slab IsPath Steps)
open TangleB.RibbonCat (sig ofWord)

/-- Words that differ by interchanges have one morphism. -/
theorem ofWord_eq_of_steps {v w : List Bool} {W W' : List (Slab sig)} (e : Steps W W')
    (h : IsPath v W w) (h' : IsPath v W' w) : ofWord W h = ofWord W' h' :=
  congrArg TangleB.RibbonCat.proj.map (Autonomous.WordCat.homMk_eq_of_steps e h h')

/-- **A crossing and the opposite one cancel** anywhere in a word. -/
theorem exists_ofWord_cancel {v w : List Bool} (A : List (Slab sig)) {B : List (Slab sig)}
    {L R : List Bool} {p s t : Bool}
    (h : IsPath v (A ++ (⟨L, .box (p, s, t), R⟩ :: ⟨L, .box (!p, t, s), R⟩ :: B)) w) :
    ∃ h' : IsPath v (A ++ B) w, ofWord _ h = ofWord _ h' := by
  have e : A ++ (⟨L, .box (p, s, t), R⟩ :: ⟨L, .box (!p, t, s), R⟩ :: B) =
      A ++ (([⟨[], .box (p, s, t), []⟩, ⟨[], .box (!p, t, s), []⟩] : List (Slab sig)).map
        (Slab.addLeft L ∘ Slab.addRight R) ++ B) := by simp [Slab.addLeft, Slab.addRight]
  have h' : IsPath v (A ++ B) w := by
    obtain ⟨a, h1, rfl, -, h2⟩ := Autonomous.WordCat.isPath_append_iff.1 h
    exact h1.append h2
  refine ⟨h', ?_⟩
  rw [TangleB.RibbonCat.ofWord_congr e h (e ▸ h)]
  exact TangleB.RibbonCat.ofWord_eq_of_window (x' := []) (e ▸ h) h' fun _ _ =>
    TangleB.RibbonCat.ofWord_cross_cross p s t

/-- A clasp between further strands, from below. -/
def claspBetween (L R : List Bool) : List (Slab sig) :=
  [⟨L, .cup true, [true, false] ++ R⟩, ⟨L ++ [true], .box (false, false, true), [false] ++ R⟩,
    ⟨L ++ [true], .box (false, true, false), [false] ++ R⟩, ⟨L ++ [true, false], .cap false, R⟩]

/-- The slabs of a list of levels, from below. -/
def slabs (ls : List Kontsevich.Level) : List (Slab sig) :=
  (ls.map fun l => (levelSlab l).toList).reverse.flatten

/-- The slabs of one list of levels above another. -/
theorem slabs_append (l m : List Kontsevich.Level) : slabs (l ++ m) = slabs m ++ slabs l := by
  simp [slabs]

/-- The slabs of the commutator whose double crossings are undone at once. -/
def commutatorSlabs : List (Slab sig) :=
  [⟨[true], .box (true, false, true), [false, true, false]⟩,
    ⟨[true, true, false], .box (true, false, true), [false]⟩,
    ⟨[true, true], .box (true, false, true), [false, false]⟩,
    ⟨[], .box (false, true, true), [true, false, false, false]⟩,
    ⟨[], .box (true, true, true), [true, false, false, false]⟩,
    ⟨[true], .box (false, true, true), [false, false, false]⟩,
    ⟨[true], .box (true, true, true), [false, false, false]⟩,
    ⟨[], .box (false, true, true), [true, false, false, false]⟩,
    ⟨[], .box (true, true, true), [true, false, false, false]⟩,
    ⟨[true], .box (false, true, true), [false, false, false]⟩,
    ⟨[true], .box (true, true, true), [false, false, false]⟩,
    ⟨[true, true], .box (false, true, false), [false, false]⟩,
    ⟨[true, true, false], .box (false, true, false), [false]⟩,
    ⟨[true], .box (false, true, false), [false, true, false]⟩]

/-- The word of the untwisted diagram: three clasps below the commutator. -/
theorem slabWord_arcs : (YTripod.arcs ![true, false, true, false]).slabWord =
    (claspBetween [] [true, false, true, false] ++ (claspBetween [true, false] [true, false] ++
      claspBetween [true, false, true, false] [])) ++ commutatorSlabs := by
  show slabs (_ ++ _ ++ _ ++ _ ++ _) = _
  rw [slabs_append, slabs_append, slabs_append, slabs_append, List.append_assoc, List.append_assoc]
  rfl

/-- **The commutator is undone.** -/
theorem ofWord_commutatorSlabs {v w : List Bool} (h : IsPath v commutatorSlabs w)
    (h' : IsPath v [] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨h, e₁⟩ := exists_ofWord_cancel (commutatorSlabs.take 3) h
  obtain ⟨h, e₂⟩ := exists_ofWord_cancel (commutatorSlabs.take 3) h
  obtain ⟨h, e₃⟩ := exists_ofWord_cancel (commutatorSlabs.take 3) h
  obtain ⟨h, e₄⟩ := exists_ofWord_cancel (commutatorSlabs.take 3) h
  obtain ⟨h, e₅⟩ := exists_ofWord_cancel (commutatorSlabs.take 2) h
  obtain ⟨h, e₆⟩ := exists_ofWord_cancel (commutatorSlabs.take 1) h
  obtain ⟨h, e₇⟩ := exists_ofWord_cancel [] h
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇)))))

/-- A clasp is drawn between the same strands on both lines. -/
theorem isPath_claspBetween : IsPath [true, false] (claspBetween [] []) [true, false] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Clasps side by side pass each other.** -/
theorem steps_claspSlabs :
    Steps (claspBetween [] [true, false, true, false] ++ (claspBetween [true, false] [true, false] ++
      claspBetween [true, false, true, false] [])) (claspSlabs 3) := by
  have h₁ : Steps ((claspBetween [] [true, false] ++ claspBetween [true, false] []).map
      (Slab.addRight [true, false]) ++ (claspBetween [] []).map
        (Slab.addLeft [true, false, true, false])) _ :=
    Autonomous.WordCat.exchange_words (X := [true, false, true, false])
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ isPath_claspBetween
  have h₂ := (Autonomous.WordCat.exchange_words isPath_claspBetween isPath_claspBetween).map
    (f := List.map (Slab.addRight [true, false])) fun _ _ h => h.addRight [true, false]
  exact h₁.trans (h₂.append_left _)

/-- **The untwisted diagram is a row of clasps.** -/
theorem ofWord_slabWord_arcs {v w : List Bool}
    (h : IsPath v (YTripod.arcs ![true, false, true, false]).slabWord w)
    (h' : IsPath v (claspSlabs 3) w) : ofWord _ h = ofWord _ h' := by
  rw [TangleB.RibbonCat.ofWord_congr slabWord_arcs h (slabWord_arcs ▸ h)]
  obtain ⟨a, hK, hC⟩ := Autonomous.WordCat.isPath_append_iff.1 (slabWord_arcs ▸ h)
  obtain rfl : a = w := by
    obtain ⟨ha, -, -, -, -, -, -, -, -, -, -, -, -, -, hw⟩ := id hC
    exact ha.trans hw
  exact (TangleB.RibbonCat.ofWord_append hK hC).trans ((congrArg (ofWord _ hK ≫ ·)
    (ofWord_commutatorSlabs hC rfl)).trans ((Category.comp_id _).trans
      (ofWord_eq_of_steps steps_claspSlabs hK h')))

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- Series on one skeleton agree when the joining along the names carries one to the other. -/
theorem completedChordsToJacobi_eq_of_join {X : Type} [Fintype X] [DecidableEq X]
    {c c' : X → Bool} (hc : c' = c) {a b : CompletedChordAlgebra ℚ X}
    (hj : Jacobi.IsJoining (Jacobi.skeletonKinds c) (Jacobi.skeletonKinds c') fun x => [x])
    (h : ∀ d, (completedChordsToJacobi ℚ c' b).1 d =
      Jacobi.TangleSpace.join ℚ _ _ _ hj ((completedChordsToJacobi ℚ c a).1 d)) :
    completedChordsToJacobi ℚ c a = completedChordsToJacobi ℚ c b := by
  subst hc
  exact Subtype.ext (funext fun d => by rw [h, Jacobi.TangleSpace.join_refl])

/-- **Diagrams without circles that have the same value** have the same surgery values, when their
arcs of one name enter at one place. -/
theorem isSurgeryValue_of_sameValue {g f : ℕ} {D D' : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)}
    {Lk : Matrix (Fin 0) (Fin 0) ℤ} {u : JacobiSeries ℚ (ArcIndex g f)}
    (h : QTangleDecomposition.SameValue Φ D D') (hc : D.closed = Sum.isRight)
    (hc' : D'.closed = Sum.isRight) (hp : ∀ a, D.entryPlace (.inl a) = D'.entryPlace (.inl a))
    (hu : IsSurgeryValue Φ D Lk u) : IsSurgeryValue Φ D' Lk u := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  obtain rfl : π = Equiv.refl _ := Equiv.ext fun x => by
    rcases x with a | i
    · refine D.eq_of_entryPlace_eq (by rw [hπ.closed, hc']; rfl) (by rw [hc]; rfl) ?_
      rw [hπ.entry _ (by rw [hc']; rfl), ← hp]
      rfl
    · exact i.elim0
  have hn : ∀ E : QTangleDecomposition (ArcIndex g f ⊕ Fin 0),
      (fun x => E.numMinima x + if Sum.isRight x then 1 else 0) = E.numMinima := fun E =>
    funext fun x => by
      rcases x with a | i
      · rfl
      · exact i.elim0
  refine hu.of_eq (hc'.trans hc.symm) ?_
  rw [hn, hn]
  exact completedChordsToJacobi_eq_of_join (hc'.trans hc.symm) hπ.isJoining e

/-- **The untwisted diagram of three clasps has no tripod** in its value. -/
theorem iDegreePart_one_of_untwisted (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {u : JacobiSeries ℚ (ArcIndex 3 3)}
    (hu : IsSurgeryValue Φ (YTripod.arcs ![true, false, true, false]) 0 u) :
    JacobiSeries.iDegreePart ℚ _ 1 u = 0 := by
  obtain ⟨E, v, hc, ht, hb, hp, hs, hv, h1⟩ := exists_claspRow Φ 3
  set D := YTripod.arcs ![true, false, true, false]
  have htop : D.top = E.top := ht.symm
  have hbot : D.bottom = E.bottom := hb.symm
  have hE : IsPath (boundarySigns D.bottom) (claspSlabs 3) (boundarySigns D.top) := by
    rw [← hs, htop, hbot]
    exact E.isPath_slabWord
  have hsame := wordsAgree_of_ofWord_eq hA hΦ D.isPath_slabWord hE (ofWord_slabWord_arcs _ _)
    _ _ D E rfl hs htop hbot
  have hu' := isSurgeryValue_of_sameValue hsame rfl hc
    (fun a => ((YTripod.places_arcs _ a).1.trans (hp a).symm)) hu
  rwa [hu'.eq hc hv]

end FurtherTheory.CylinderValues

end
