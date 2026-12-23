/-
The count of holomorphic disks between the real axis and the punctured unit circle.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity

/-!
# Counting the disks of the bigon

In the complex plane, seen as its own first symmetric product, the real axis and the unit circle
without the point `-i` meet at `-1` and `1`.  For the standard complex structure the count
`HeegaardFloer.diskCount` of holomorphic disks in the classes of Maslov index one is:

* from `-1` to `1`: one if the class of the bigon satisfies the condition on the classes, and
  zero otherwise (`HeegaardFloer.PlaneModel.diskCount_bigon_of_pos`,
  `HeegaardFloer.PlaneModel.diskCount_bigon_of_neg`);
* from `1` to `-1`: zero, there is no holomorphic disk
  (`HeegaardFloer.PlaneModel.diskCount_reversed`);
* from a point to itself: zero, these classes have Maslov index zero
  (`HeegaardFloer.PlaneModel.diskCount_same`).

The multiplicities of the classes at a point `p` off the two curves are forced: at a point of
the open upper half of the unit disc, the region between the curves, a class from `-1` to `1`
has multiplicity `1`, a class from `1` to `-1` multiplicity `-1` and a class from a point to
itself multiplicity `0`; at a point of the open lower half disc, or outside the closed unit disc
and off the real axis, every class has multiplicity `0`.  The class of the bigon has these
multiplicities (`HeegaardFloer.PlaneModel.hasClassMultiplicity_bigonClass_iff_of_im_pos`,
`HeegaardFloer.PlaneModel.hasClassMultiplicity_bigonClass_iff_of_off`).
-/

open Set Metric Complex

open scoped Manifold

namespace HeegaardFloer

namespace PlaneModel

/-- Every class of Whitney disks from `-1` to `1` between the real axis and the unit circle
without `-i` has Maslov index one, and no other Maslov index. -/
theorem hasClassMaslovIndex_bigon_iff
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1)) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- Every class of Whitney disks from a point to itself between the real axis and the unit
circle without `-i` has Maslov index zero, and no other Maslov index. -/
theorem hasClassMaslovIndex_same_iff (x : ℂ)
    (φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x)) (μ : ℤ) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_zero_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_zero_of_isWhitneyDisk h).2 rfl⟩

/-- A class of Whitney disks from `-1` to `1` has multiplicity one at a point of the open upper
half of the unit disc, if it has a multiplicity there. -/
theorem eq_one_of_hasClassMultiplicity_of_im_pos
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1)} {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p φ n) : n = 1 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_one_of_hasMultiplicity_of_im_pos hU hp him hn

/-- A class of Whitney disks from `1` to `-1` has multiplicity minus one at a point of the open
upper half of the unit disc, if it has a multiplicity there. -/
theorem eq_neg_one_of_hasClassMultiplicity_of_im_pos
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1)} {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p φ n) : n = -1 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_neg_one_of_hasMultiplicity_of_im_pos hU hp him hn

/-- A class of Whitney disks from a point to itself has multiplicity zero at a point of the
open upper half of the unit disc, if it has a multiplicity there. -/
theorem eq_zero_of_hasClassMultiplicity_of_im_pos {x : ℂ}
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x)} {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p φ n) : n = 0 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_zero_of_hasMultiplicity_of_im_pos hU hp him hn

/-- A class of Whitney disks has multiplicity zero at a point of the open lower half of the
unit disc, and at a point outside the closed unit disc and off the real axis, if it has a
multiplicity there. -/
theorem eq_zero_of_hasClassMultiplicity_of_off {x y : ℂ}
    {φ : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => y)} {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p φ n) : n = 0 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_zero_of_hasMultiplicity_of_off hU hp hn

/-- The class of the bigon has multiplicity one at every point of the open upper half of the
unit disc, and no other multiplicity. -/
theorem hasClassMultiplicity_bigonClass_iff_of_im_pos {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im)
    {n : ℤ} :
    HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p bigonClass n ↔ n = 1 :=
  ⟨eq_one_of_hasClassMultiplicity_of_im_pos hp him, fun h =>
    ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk, rfl,
      (hasMultiplicity_bigonDisk_iff_of_im_pos hp him).2 h⟩⟩

/-- The class of the bigon has multiplicity zero at every point of the open lower half of the
unit disc and at every point outside the closed unit disc and off the real axis, and no other
multiplicity. -/
theorem hasClassMultiplicity_bigonClass_iff_of_off {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {n : ℤ} :
    HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) p bigonClass n ↔ n = 0 :=
  ⟨eq_zero_of_hasClassMultiplicity_of_off hp, fun h =>
    ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk, rfl,
      (hasMultiplicity_bigonDisk_iff_of_off hp).2 h⟩⟩

/-- The bigon is counted once: for the standard complex structure, the number of holomorphic
disks from `-1` to `1` in the classes of Maslov index one that satisfy `P` is one when the
class of the bigon satisfies `P`. -/
theorem diskCount_bigon_of_pos
    {P : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) → Prop}
    (hP : P bigonClass) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (fun _ => -1) (fun _ => 1) P =
      1 := by
  unfold diskCount
  rw [finsum_eq_single _ bigonClass]
  · rw [if_pos ⟨(hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl, hP⟩]
    rw [ncard_unparametrizedModuli_bigonClass, Nat.cast_one]
  · intro φ hφ
    split_ifs
    · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, Set.ncard_empty, Nat.cast_zero]
    · rfl

/-- When the class of the bigon does not satisfy `P`, no disk from `-1` to `1` is counted. -/
theorem diskCount_bigon_of_neg
    {P : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) → Prop}
    (hP : ¬ P bigonClass) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (fun _ => -1) (fun _ => 1) P =
      0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · have hφ : φ ≠ bigonClass := fun e => hP (e ▸ h.2)
    rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, Set.ncard_empty, Nat.cast_zero]
  · rfl

/-- No disk from `1` to `-1` is counted: there is no holomorphic disk in this direction. -/
theorem diskCount_reversed
    (P : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1) → Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (fun _ => 1) (fun _ => -1) P =
      0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · rw [unparametrizedModuli_reversed_eq_empty φ, Set.ncard_empty, Nat.cast_zero]
  · rfl

/-- No disk from a point to itself is counted: these classes have Maslov index zero. -/
theorem diskCount_same (x : ℂ)
    (P : WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x) → Prop) :
    diskCount (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0})
      (fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}) standardStructure (fun _ => x) (fun _ => x) P =
      0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact one_ne_zero ((hasClassMaslovIndex_same_iff x φ 1).1 h)

end PlaneModel

end HeegaardFloer
