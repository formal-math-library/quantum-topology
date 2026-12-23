/-
Potentials on the regions of a state, restricted to components of a checkerboard colouring.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerCycles
import Canon.Lemmas.Khovanov.Odd.RegionPotential

/-!
# Potentials on whole components of a colouring

Let `T` be a set of crossings that cuts every cycle of the graph of a checkerboard colouring in a
cycle, a union of blocks of that graph.  The normalised potential of a function on the circles of
a state splits into a part that changes only across crossings of `T` and a part that changes only
across the others.  The first part is the potential of the function on the side of `T`; it is
linear in the function and restricts to finer states.

* `Diagram.PD.IsSidePotential`, `Diagram.PD.existsUnique_sidePotential`: the potentials on `T`.
-/

namespace Diagram

namespace PD

open KhovanovOdd StateCircles

variable (D : PD) (χ : D.Dart → Bool)

/-- The part on `T` of the normalised potential of `f`: constant on joined regions and across the
crossings outside `T`, changing across those of `T` as the potential does. -/
structure IsSidePotential (T : Finset D.Crossing) (s : D.State) (f u : D.Dart → ℤ) : Prop where
  const : ∀ x y, D.regionSetoid χ s x y → u x = u y
  off : ∀ c ∉ T, u (c, 0) = u (c, 2)
  on : ∃ w, D.IsPotential χ s f w ∧ ∀ c ∈ T, w (c, 0) - u (c, 0) = w (c, 2) - u (c, 2)
  base : ∀ x, u (D.pieceBase χ x) = 0

variable {D χ} {T : Finset D.Crossing}

/-- Potentials on `T` of sums are sums of potentials on `T`. -/
theorem IsSidePotential.sum {ι : Type*} {s : D.State} {S : Finset ι} {f u : ι → D.Dart → ℤ}
    (a : ι → ℤ) (h : ∀ i ∈ S, D.IsSidePotential χ T s (f i) (u i)) :
    D.IsSidePotential χ T s (fun x => ∑ i ∈ S, a i * f i x) fun x => ∑ i ∈ S, a i * u i x where
  const x y hxy := Finset.sum_congr rfl fun i hi => by rw [(h i hi).const x y hxy]
  off c hc := Finset.sum_congr rfl fun i hi => by rw [(h i hi).off c hc]
  on := by
    have hon := fun i hi => (h i hi).on
    choose w hw hwu using hon
    classical
    let w' : ι → D.Dart → ℤ := fun i => if hi : i ∈ S then w i hi else 0
    have hw' : ∀ i ∈ S, D.IsPotential χ s (f i) (w' i) ∧
        ∀ c ∈ T, w' i (c, 0) - u i (c, 0) = w' i (c, 2) - u i (c, 2) := fun i hi => by
      simp only [w', hi, dite_true]
      exact ⟨hw i hi, hwu i hi⟩
    refine ⟨_, IsPotential.sum a fun i hi => (hw' i hi).1, fun c hc => ?_⟩
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    exact Finset.sum_congr rfl fun i hi => by rw [(hw' i hi).2 c hc]
  base x := Finset.sum_eq_zero fun i hi => by rw [(h i hi).base x, mul_zero]

/-- A potential on `T` at a state is one at every state with finer regions. -/
theorem IsSidePotential.of_le {s t : D.State} {f u : D.Dart → ℤ}
    (h : D.IsSidePotential χ T t f u) (hR : D.regionSetoid χ s ≤ D.regionSetoid χ t)
    (hW : D.regionSetoid (D.oppColouring χ) s ≤ D.regionSetoid (D.oppColouring χ) t) :
    D.IsSidePotential χ T s f u := by
  obtain ⟨w, hw, hwu⟩ := h.on
  exact ⟨fun x y e => h.const x y (hR e), h.off, ⟨w, ⟨fun x y e => hw.const x y (hR e),
    fun x y e => hw.rest x y (hW e), hw.base⟩, hwu⟩, h.base⟩

/-- A potential on `T` is its own. -/
theorem IsSidePotential.self {s : D.State} {f u : D.Dart → ℤ}
    (h : D.IsSidePotential χ T s f u) : D.IsSidePotential χ T s u u :=
  ⟨h.const, h.off, ⟨u, ⟨h.const, fun _ _ _ => by simp, h.base⟩, fun _ _ => by simp⟩, h.base⟩

/-- **The potential on `T` exists and is unique.** -/
theorem existsUnique_sidePotential (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d)
    (hT : ∀ Z, IsCheckerCycle D χ Z → IsCheckerCycle D χ (Z ∩ T)) (s : D.State) (f : D.Dart → ℤ)
    (hf : ∀ x y, D.dartCircle s x = D.dartCircle s y → f x = f y) :
    ∃! u, D.IsSidePotential χ T s f u := by
  classical
  obtain ⟨w, hw, huniq⟩ := existsUnique_potential h1 h2 s f hf
  have hwσ : ∀ x y, D.dartCircle (D.checkerState χ) x = D.dartCircle (D.checkerState χ) y →
      w x = w y := fun x y h => hw.const x y (regionSetoid_of_checkerCircle s h)
  obtain ⟨u, hoff, hon⟩ := exists_splitting T hT fun C =>
    if h : ∃ x, D.dartCircle (D.checkerState χ) x = C then w h.choose else 0
  have hval : ∀ x, (if h : ∃ z, D.dartCircle (D.checkerState χ) z = D.dartCircle (D.checkerState χ) x
      then w h.choose else 0) = w x := fun x => by
    have h : ∃ z, D.dartCircle (D.checkerState χ) z = D.dartCircle (D.checkerState χ) x := ⟨x, rfl⟩
    rw [dif_pos h]
    exact hwσ _ _ h.choose_spec
  simp only [hval] at hon
  let p := connSetoid D.edge (D.smooth (D.compState (D.checkerState χ)))
    (D.smooth (D.checkerState χ))
  have hb : ∀ x y, p x y → D.pieceBase χ x = D.pieceBase χ y := fun x y h => by
    rw [pieceBase, pieceBase, Quotient.sound h]
  have hbb : ∀ x, D.pieceBase χ (D.pieceBase χ x) = D.pieceBase χ x := fun x =>
    hb _ _ (Quotient.mk_out x)
  have hpair : ∀ c : D.Crossing, p (c, 0) (c, 2) := fun c =>
    regionSetoid_pair (s := D.compState (D.checkerState χ)) (by simp [compState])
  let u₀ : D.Dart → ℤ := fun x => u (D.dartCircle (D.checkerState χ) x)
  let v : D.Dart → ℤ := fun x => u₀ x - u₀ (D.pieceBase χ x)
  refine ⟨v, ⟨fun x y h => ?_, fun c hc => ?_, ⟨w, hw, fun c hc => ?_⟩, fun x => ?_⟩,
    fun v' hv' => ?_⟩
  · refine regionSetoid_le_ker (h := v) (fun x y e => ?_) (fun c hc => ?_) h
    · simp only [v, u₀, e, hb x y (regionSetoid_of_checkerCircle (D.compState _) e)]
    · have e : u₀ (c, 0) = u₀ (c, 2) := by
        by_cases hcT : c ∈ T
        · have := hon c hcT
          rw [hw.const _ _ (regionSetoid_pair hc)] at this
          exact sub_right_inj.1 this
        · exact hoff c hcT
      simp only [v, e, hb _ _ (hpair c)]
  · simp only [v, u₀, hoff c hc, hb _ _ (hpair c)]
  · simp only [v, u₀, hb _ _ (hpair c)]
    linear_combination hon c hc
  · show u₀ _ - u₀ (D.pieceBase χ (D.pieceBase χ x)) = 0
    rw [hbb]
    exact sub_self _
  · funext x
    obtain ⟨w', hw', hwu'⟩ := hv'.on
    obtain rfl : w' = w := huniq w' hw'
    have hle : p ≤ Setoid.ker fun z => v' z - v z := by
      refine regionSetoid_le_ker (s := D.compState (D.checkerState χ)) (fun x y e => ?_)
        fun c _ => ?_
      · simp only [v, u₀, e, hv'.const x y (regionSetoid_of_checkerCircle s e),
          hb x y (regionSetoid_of_checkerCircle (D.compState _) e)]
      · by_cases hcT : c ∈ T
        · simp only [v, u₀, hb _ _ (hpair c)]
          linear_combination hon c hcT - hwu' c hcT
        · simp only [v, u₀, hoff c hcT, hv'.off c hcT, hb _ _ (hpair c)]
    have e : v' (D.pieceBase χ x) - v (D.pieceBase χ x) = v' x - v x := hle (Quotient.mk_out x)
    have hv0 : v (D.pieceBase χ x) = 0 := by
      show u₀ _ - u₀ (D.pieceBase χ (D.pieceBase χ x)) = 0
      rw [hbb]
      exact sub_self _
    rw [hv'.base, hv0] at e
    linear_combination -e

end PD

end Diagram
