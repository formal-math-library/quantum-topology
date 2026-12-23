/-
The homology of the cables of a round circle.
-/
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.CircleDots
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.CircleRanks
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.PolRecognition
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The homology of the cables of a round circle

The homology of a complex of closed smoothings consists of the maps from the empty smoothing, in
all homological degrees and shifts.  Homology takes a satellite functor of a round circle to the
polynomial representation.

## Main definitions

* `FoamCat.tautologicalHomology`: Bar-Natan's tautological homology.

## Main results

* `FoamCat.nonempty_iso_unknotFunctor`: the cables of a round circle.
-/

open CategoryTheory BarNatan Diagram.Layered Opposite

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- **The homology of a complex of closed smoothings**: in the bidegree `(i, j)` the maps from the
empty smoothing in the homological degree `i` with the shift `-j`. -/
def tautologicalHomology (k : Type) [CommRing k] :
    TangleHomotopyCategory k 0 ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k) :=
  Functor.pi' fun p => (linearCoyoneda k (TangleHomotopyCategory k 0)).obj
    (op ((tangleClass k 0).obj (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1))

/-- The maps from one object are linear. -/
instance linear_linearCoyoneda_obj {C : Type*} [Category.{0} C] [Preadditive C] [Linear k C]
    (E : Cᵒᵖ) : ((linearCoyoneda k C).obj E).Linear k where
  map_smul f c := ModuleCat.hom_ext (LinearMap.ext fun u => Linear.comp_smul _ _ _ u c f)

/-- A linear functor after one that is linear in each place. -/
theorem LinearInEach.comp {r : ℕ} {C D : Type*} [Category C] [Preadditive C] [Linear k C]
    [Category D] [Preadditive D] [Linear k D] {Φ : (Fin r → ShiftedDottedTL k) ⥤ C}
    (h : LinearInEach Φ) (G : C ⥤ D) [G.Additive] [G.Linear k] : LinearInEach (Φ ⋙ G) :=
  fun i rest => by
    have := (h i rest).1
    have := (h i rest).2
    exact ⟨inferInstanceAs
        ((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ) ⋙ G).Additive,
      inferInstanceAs
        (((Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ) ⋙ G).Linear k)⟩

section Circle

variable {k : Type} [Field k] [CharZero k] {T : FramedTangle 1 [] []} (M : TangleMarking T)
  (hT : T.layers = [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])])
  {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
  (hM : ∀ t m, towerAfter 0 (M.colourTower t m) = 0)
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ towerObj k 0 (M.colourTower t m) (hM t m))
  (H : ∀ (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) (a b : ℕ) (hn : a + DottedTLGen.dot.dom + b = m 0), ∃ f,
    IsDotMap (M.markedStrand m 0 a) (junctionPosition (M.point 0).1) (M.colourTower t m)
        (M.colourTower (Function.update t 0 (t 0 - DottedTLGen.dot.degree))
          (Function.update m 0 (a + DottedTLGen.dot.cod + b))) (hM t m) (hM _ _) f ∧
      Φ.map (tupleGen .dot t m 0 a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv)

include H hT

/-- **Homology takes a satellite functor of a round circle to the polynomial representation.** -/
theorem nonempty_iso_unknotFunctor (hΦ : LinearInEach Φ) : Nonempty (Φ ⋙ tautologicalHomology k ≅
    (KirbyColour.unknotFunctor (k := k)).toFunctor) := by
  have circles : ∀ t m, ∃ O : Smoothing 0, O.loopCount = m 0 ∧ Nonempty (Φ.obj (powerTuple k t m) ≅
      (tangleClass k 0).obj (summandKom 0 (ShiftedDotted.of k O (-t 0))).1) := fun t m => by
    obtain ⟨O, hO, ⟨i⟩⟩ := exists_nestedTower_iso (k := k) (m 0) (-t 0)
      (colourTower_circle M hT t m) (hM t m)
    exact ⟨O, hO, ⟨e t m ≪≫ i⟩⟩
  have key : ∀ p : ℤ × ℤ, Nonempty (Φ ⋙ (tautologicalHomology k ⋙ GradedObject.eval p) ≅
      (KirbyColour.unknotFunctor (k := k)).toFunctor ⋙ GradedObject.eval p) := by
    rintro ⟨i, q⟩
    rcases eq_or_ne i 0 with rfl | hi
    · have h : ∀ n : ℕ, ∃ (φ : lowTuple k q n ⟶ highTuple k q n)
          (u : (tangleClass k 0).obj (summandKom 0 (ShiftedDotted.emptyShifted k (-q))).1 ⟶
            Φ.obj (lowTuple k q n)), u ≫ Φ.map φ ≠ 0 := fun n => by
        have := exists_comp_map_ne_zero_of_circle M hT hM e H (q + n) n
        rwa [show q + n - 2 * n = q - n by ring, show -(q + n) + n = -q by ring] at this
      choose φ u hu using h
      refine KirbyColour.nonempty_iso_unknotFunctor_eval ?_ q (fun t m => ?_) (b := u) (φ := φ) hu
      · exact hΦ.comp ((linearCoyoneda k (TangleHomotopyCategory k 0)).obj _)
      · obtain ⟨O, hO, ⟨i⟩⟩ := circles t m
        obtain ⟨E⟩ := nonempty_emptyHom_equiv (k := k) hO (t 0) q
        exact ⟨(((linearCoyoneda k (TangleHomotopyCategory k 0)).obj _).mapIso i).toLinearEquiv ≪≫ₗ
          E⟩
    · refine ⟨Limits.IsZero.iso (Functor.isZero _ fun X => ?_) (Functor.isZero _ fun X => ?_)⟩
      · obtain ⟨t, m, rfl⟩ := ShiftedDottedTL.exists_eq_powerTuple X
        obtain ⟨O, -, ⟨j⟩⟩ := circles t m
        have : Subsingleton ((tangleClass k 0).obj (summandKom i
            (ShiftedDotted.emptyShifted k (-q))).1 ⟶ Φ.obj (powerTuple k t m)) :=
          ⟨fun f g => (cancel_mono j.hom).1 ((eq_zero_of_oneSummand hi (f ≫ j.hom)).trans
            (eq_zero_of_oneSummand hi (g ≫ j.hom)).symm)⟩
        exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k _)
      · have : Subsingleton (KirbyColour.unknotPart (X 0) (i, q)) := by
          rw [KirbyColour.unknotPart, if_neg hi]
          infer_instance
        exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k _)
  exact ⟨NatIso.pi' fun p => (key p).some⟩

end Circle

end FoamCat

end
