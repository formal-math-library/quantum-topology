/-
Annuli and dots of cables on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.AnnulusValues
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableHandles
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DotSide

/-!
# The generators on labelled states

The maps of annuli and dots of a cabling functor and those of the towers of cables are, on the
classes of labelled states, multiples of the same maps.

## Main results

* `FoamCat.CableComparison.exists_cup`, `FoamCat.CableComparison.exists_cap`,
  `FoamCat.CableComparison.exists_dot`.
-/

open CategoryTheory
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open scoped Manifold

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []} {S : CableSetting T}
  {A : Lasagna.Theory.{0} k 2} {F : MultilinearFunctor k r}
  {e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}
  {η : ∀ (t : Fin r → ℤ) (m : Fin r → ℕ) (p : ℤ × ℤ), F.toFunctor.obj (powers k t m) p ≃ₗ[k]
    A.space (framedCable S.tube m) (shiftedDegree t p)}

section

variable (he : ActsByMovies e) {m : Fin r → ℕ} {i : Fin r} (C : FramedComparison k S m)
  (C' : FramedComparison k S (addPair m i)) {t : Fin r → ℤ} {j : ℕ} (hj : j ≤ m i)
include he

/-- **Annuli that are born** act on both sides by multiples of one map. -/
theorem CableComparison.exists_cup (hη : ∀ p x, IsImageUnder (IsPairBirth S.tube m i j) (η t m p x)
      (η t (addPair m i) p (F.toFunctor.map (cupAt t m i j hj) p x))) :
    ∃ f, S.marking.IsGeneratorMap .cup t t m (addPair m i) i j (S.towerAfter_stages t m)
        (S.towerAfter_stages t (addPair m i)) f ∧
      ∃ (U : StateClasses k (S.framedCode m) →ₗ[k] StateClasses k (S.framedCode (addPair m i)))
          (x y : k),
        ∀ p, (∀ v, S.valueClass e η t (addPair m i) p (F.toFunctor.map (cupAt t m i j hj) p v) =
            x • U (S.valueClass e η t m p v)) ∧
          ∀ v, C'.stagesClass t p ((tautologicalHomology k).map f p v) =
            y • U (C.stagesClass t p v) := by
  obtain ⟨-, -, -, -, P, E, hP, hE, -⟩ := exists_birth_shell A S.tube hj
  obtain ⟨G, hG, hv⟩ := C.exists_common_birth C' t hj hP
  obtain ⟨U, x, y, h₁, h₂⟩ := hv.exists_common_map he (hK := S.isVerticalLink_cable m)
    (hK' := S.isVerticalLink_cable (addPair m i)) hE (C'.isStateComparison t)
  exact ⟨_, hG, U, x, y, fun p => ⟨fun v => h₁ _ _ _ _ (hη p v P hP E hE), h₂ p⟩⟩

/-- **Annuli that die** act on both sides by multiples of one map. -/
theorem CableComparison.exists_cap (hη : ∀ p x, IsImageUnder (IsPairDeath S.tube m i j)
      (η t (addPair m i) p x) (η t m p (F.toFunctor.map (capAt t m i j hj) p x))) :
    ∃ f, S.marking.IsGeneratorMap .cap t t (addPair m i) m i j
        (S.towerAfter_stages t (addPair m i)) (S.towerAfter_stages t m) f ∧
      ∃ (U : StateClasses k (S.framedCode (addPair m i)) →ₗ[k] StateClasses k (S.framedCode m))
          (x y : k),
        ∀ p, (∀ v, S.valueClass e η t m p (F.toFunctor.map (capAt t m i j hj) p v) =
            x • U (S.valueClass e η t (addPair m i) p v)) ∧
          ∀ v, C.stagesClass t p ((tautologicalHomology k).map f p v) =
            y • U (C'.stagesClass t p v) := by
  obtain ⟨-, -, -, -, P, E, hP, hE, -⟩ := exists_death_shell A S.tube hj
  obtain ⟨G, hG, hv⟩ := C.exists_common_death C' t hj hP
  obtain ⟨U, x, y, h₁, h₂⟩ := hv.exists_common_map he (hK := S.isVerticalLink_cable (addPair m i))
    (hK' := S.isVerticalLink_cable m) hE (C.isStateComparison t)
  exact ⟨_, hG, U, x, y, fun p => ⟨fun v => h₁ _ _ _ _ (hη p v P hP E hE), h₂ p⟩⟩

/-- **Dots** act on both sides by multiples of one map, by a unit that does not depend on the
shifts. -/
theorem CableComparison.exists_dot (hA : A.IsKhRTwo) (h : 0 < m i) (hη : ∀ t p x, IsImageUnder
      (IsHandledCylinder S.tube m ⟨i, 0, h⟩) (η t m p x)
      (let y := η (t - Pi.single i 2) m p (F.toFunctor.map (KirbyColour.dotAt t m ⟨i, 0, h⟩) p x)
       y + y)) :
    ∃ (U : StateClasses k (S.framedCode m) →ₗ[k] StateClasses k (S.framedCode m)) (c : kˣ), ∀ t,
      ∃ f,
      S.marking.IsGeneratorMap .dot t (t - Pi.single i 2) m m i 0 (S.towerAfter_stages t m)
          (S.towerAfter_stages (t - Pi.single i 2) m) f ∧
        ∀ p, (∀ v, S.valueClass e η (t - Pi.single i 2) m p
            (F.toFunctor.map (KirbyColour.dotAt t m ⟨i, 0, h⟩) p v) =
              (c : k) • U (S.valueClass e η t m p v)) ∧
          ∀ v, C.stagesClass (t - Pi.single i 2) p ((tautologicalHomology k).map f p v) =
            U (C.stagesClass t p v) := by
  obtain ⟨hj, up, hup⟩ := S.marking.exists_point_strand i
  have hs : S.marking.markedStrand m i 0 = (((levelWord [] T.layers (S.marking.point i).1).take
      (S.marking.point i).2).map fun x => cableBase m x.1).sum + laneIndex (m i) up 0 := by
    simp [TangleMarking.markedStrand, hup, laneIndex]
  obtain ⟨q, hq⟩ := C.reading.exists_liesOn _ (isPlace_parallel T m hj hup h)
  obtain ⟨c, hc⟩ := S.exists_linkClass_handle hA he (a := ⟨i, 0, h⟩) (q := q)
    ((C.liesOn_iff _ _ i up ⟨0, h⟩ hj hup q).1 hq)
  refine ⟨pointClassMap k (mirrorDrawn (S.cable arePlaces_copyRadius)) q, c, fun t => ?_⟩
  obtain ⟨f, hf⟩ := S.marking.exists_isGeneratorMap_dot (k := k) h (S.towerAfter_stages t m)
    (S.towerAfter_stages (t - Pi.single i 2) m)
  exact ⟨f, hf, fun p => ⟨fun v => hc _ _ _ _ (hη t p v), C.stagesClass_dot hf (hs ▸ hq) p⟩⟩

end

end FoamCat

end
