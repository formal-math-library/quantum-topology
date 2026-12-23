/-
The Euler characteristic of a twisted curve in the class of two stories.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveIndex
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.Stories

/-!
# The Euler characteristic of the glued class

An embedded curve for the glued twist in the sum of the classes of embedded curves of two stories,
with their chords one list after the other, has a source of the Euler characteristic of theirs
glued along the punctures at which they meet.

## Main results

* `BorderedFloer.Isotopy.eulerCharacteristic_add`: the Euler characteristic.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer AlgebraicTopology

noncomputable section

namespace BorderedFloer.Isotopy

open Strips
open Strips.Adjunction (maslovNumber)

variable {k : ℕ} {Z : PointedMatchedCircle k} {S : TwoStories Z}
  {X₁ : Type} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 2) X₁]
  {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {J J' : S.StructureFamily} {x y z : S.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set S.Surface} {V : S.Surface → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {n₁ : S.Surface → ℤ}
  {Pm₂ Pp₂ E₂ : Set X₂} {u₂ : X₂ → S.Surface} {v₂ : X₂ → ℂ} {n₂ : S.Surface → ℤ}
  {Pm Pp E : Set Y} {u : Y → S.Surface} {v : Y → ℂ}

/-- **The glued Euler characteristic.** -/
theorem eulerCharacteristic_add (hN : N ∈ 𝓝 S.puncture) (hV₁ : IsAngularField S.first V)
    (hV₂ : IsAngularField S.second V) {s : ℝ} (hV : IsAngularField (S.glued s) V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver N)
    (h₁ : S.first.IsCurve J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁)
    (h₂ : S.second.IsCurve J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (h : (S.glued s).IsCurve J' x y (ρs₁ ++ ρs₂) Pm Pp E u v)
    (hn₁ : S.first.IsDomain Pm₁ Pp₁ u₁ v₁ n₁) (hn₂ : S.second.IsDomain Pm₂ Pp₂ u₂ v₂ n₂)
    {n : S.Surface → ℤ} (hn : (S.glued s).IsDomain Pm Pp u v n)
    (hsum : EqOn n (n₁ + n₂) (S.alphaSet ∪ S.betaSet)ᶜ) :
    eulerCharacteristic Y =
      eulerCharacteristic X₁ + eulerCharacteristic X₂ - S.genus := by
  have hs := isSimpleCurve_of_isCurve h
  have hs₁ := isSimpleCurve_of_isCurve h₁
  have hs₂ := isSimpleCurve_of_isCurve h₂
  have hn' : (S.glued s).IsDomain Pm Pp u v (n₁ + n₂) :=
    hn.imp fun w hw => ⟨hw.1, fun a ha => hsum ha ▸ hw.2 a ha⟩
  have e := embeddedIndex_eq_levelWeight h hn' hN hJ' hV
  have e₁ := embeddedIndex_eq_levelWeight h₁ hn₁ hN hJ hV₁
  have e₂ := embeddedIndex_eq_levelWeight h₂ hn₂ hN hJ hV₂
  have hadd := (hs₁.isChordDomain hN hJ hn₁).embeddedIndex_add (hs₂.isChordDomain hN hJ hn₂)
  have hM : maslovNumber S.1 V (n₁ + n₂) x y =
      maslovNumber S.1 V n₁ x z + maslovNumber S.1 V n₂ z y := by
    have := maslovNumber_sum hV.toIsAngularField ![x, z, y] ![n₁, n₂] (n₀ := n₁ + n₂)
      (by simp [Fin.sum_univ_two, EqOn])
    simpa [Fin.sum_univ_two] using this
  rw [hadd, e₁, e₂] at e
  simp only [levelWeight, eulerMeasure_add, hM, List.length_append] at e
  push_cast at e
  have c : eulerCharacteristic Y = S.genus -
      ramification S.1 Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} := hs.eulerCharacteristic_eq
  have c₁ : eulerCharacteristic X₁ = S.genus -
      ramification S.1 Pm₁ Pp₁ v₁ {c | c.re ∈ Ioo (0 : ℝ) 1} := hs₁.eulerCharacteristic_eq
  have c₂ : eulerCharacteristic X₂ = S.genus -
      ramification S.1 Pm₂ Pp₂ v₂ {c | c.re ∈ Ioo (0 : ℝ) 1} := hs₂.eulerCharacteristic_eq
  have key : ramification S.1 Pm₁ Pp₁ v₁ {c | c.re ∈ Ioo (0 : ℝ) 1} +
      ramification S.1 Pm₂ Pp₂ v₂ {c | c.re ∈ Ioo (0 : ℝ) 1} =
      ramification S.1 Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} := by
    refine (Nat.cast_inj (R := ℚ)).1 ?_
    push_cast
    linarith
  omega

end BorderedFloer.Isotopy
