/-
The deformed cube of circles on a face, in terms of the incidence numbers of the cube.
-/
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.MatchingFiltration

/-!
# The deformed matrix through the incidence numbers of the cube

A reverse edge map is the transpose of the edge map with the labels of all circles exchanged.
Hence the deformed matrix of a cube of circles is the incidence matrix plus its transpose with
exchanged labels, weighted by the coefficient of the crossing at which the two states differ.
The lemmas on incidence numbers of a cube and of its faces therefore give those on the deformed
matrix.

## Main results

* `KhovanovB.CubeCommutes.deformedMatrix_eq_add`: this description of the deformed matrix.
* `KhovanovB.CubeFace.deformedMatrix_lift`, `KhovanovB.CubeFace.deformedMatrix_lift_of_ne`: the
  deformed matrix on the lifts over a face.
* `KhovanovB.CubeCommutes.qDegree_le_of_deformedMatrix_ne_zero`: the deformed matrix does not
  raise the degree.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function

variable {n : ℕ} {Circ : (Fin n → Bool) → Type*}

/-- The enhanced state with the labels of all circles exchanged. -/
def flipLabels (x : Σ s : Fin n → Bool, Circ s → Bool) : Σ s : Fin n → Bool, Circ s → Bool :=
  ⟨x.1, fun C => !x.2 C⟩

/-- Exchanging the labels keeps the state. -/
@[simp] theorem flipLabels_fst (x : Σ s : Fin n → Bool, Circ s → Bool) : (flipLabels x).1 = x.1 :=
  rfl

/-- The labels of an enhanced state with exchanged labels. -/
theorem flipLabels_snd (x : Σ s : Fin n → Bool, Circ s → Bool) (C : Circ x.1) :
    (flipLabels x).2 C = !x.2 C :=
  rfl

variable {X : Type*} [Fintype X] [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R]
  {circleOf : ∀ s, X → Circ s} {p q : Fin n → X}

/-- An incidence number vanishes unless the second state is the first with one crossing changed
from `0` to `1`. -/
theorem cubeIncidence_ne_zero_state {m Δ : Bool → Bool → Bool → ℤ}
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : cubeIncidence circleOf p q m Δ x y ≠ 0) :
    ∃ c, x.1 c = false ∧ y.1 = update x.1 c true := by
  by_contra hno
  refine h ((cubeIncidence_eq circleOf p q m Δ x y).trans (Finset.sum_eq_zero fun c _ => ?_))
  rw [edgeEntry, if_neg (fun h' => hno ⟨c, h'⟩), mul_zero]

/-- An incidence number into a state with the 0-smoothing at a crossing where the first state has
the 1-smoothing is zero. -/
theorem cubeIncidence_eq_zero_of_backward {m Δ : Bool → Bool → Bool → ℤ}
    {x y : Σ s : Fin n → Bool, Circ s → Bool} {k : Fin n} (hx : x.1 k = true)
    (hy : y.1 k = false) : cubeIncidence circleOf p q m Δ x y = 0 := by
  by_contra h
  obtain ⟨c, hc, he⟩ := cubeIncidence_ne_zero_state h
  have h1 := congrFun he k
  by_cases hk : k = c
  · rw [hk, hc] at hx
    exact Bool.noConfusion hx
  · rw [update_of_ne hk, hx, hy] at h1
    exact Bool.noConfusion h1

/-- An incidence number between states that differ at two crossings is zero. -/
theorem cubeIncidence_eq_zero_of_two {m Δ : Bool → Bool → Bool → ℤ}
    {x y : Σ s : Fin n → Bool, Circ s → Bool} {k k' : Fin n} (hne : k ≠ k')
    (hk : x.1 k ≠ y.1 k) (hk' : x.1 k' ≠ y.1 k') : cubeIncidence circleOf p q m Δ x y = 0 := by
  by_contra h
  obtain ⟨c, -, he⟩ := cubeIncidence_ne_zero_state h
  by_cases hkc : k = c
  · exact hk' (by rw [he, update_of_ne (fun e => hne (hkc.trans e.symm))])
  · exact hk (by rw [he, update_of_ne hkc])

variable (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
  MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))

include hMS in
/-- **The deformed matrix through incidence numbers.**  It is the incidence number plus the
incidence number of the two enhanced states in the opposite order with exchanged labels, times
the sum of the coefficients of the crossings at which the two states differ. -/
theorem deformedMatrix_eq_add (a : Fin n → R) (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    deformedMatrix circleOf p q a x y =
      (cubeIncidence circleOf p q mulCoeff comulCoeff x y : R) +
        (∑ c ∈ univ.filter fun c => x.1 c ≠ y.1 c, a c) *
          (cubeIncidence circleOf p q mulCoeff comulCoeff (flipLabels y) (flipLabels x) : R) := by
  rw [deformedMatrix_apply, cubeIncidence_eq, cubeIncidence_eq, Int.cast_sum, Int.cast_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hrev := reverseEntry_eq_edgeEntry_flipLabels hMS c x y
  rw [deformedEntry, hrev, mul_add, Int.cast_mul, Int.cast_mul]
  congr 1
  change (edgeSign x.1 c : R) * (a c *
      ((edgeEntry circleOf p q mulCoeff comulCoeff c (flipLabels y) (flipLabels x) : ℤ) : R)) = _
  by_cases h0 : edgeEntry circleOf p q mulCoeff comulCoeff c (flipLabels y) (flipLabels x) = 0
  · simp [h0]
  · have hst := edgeEntry_ne_zero_state h0
    simp only [flipLabels_fst] at hst ⊢
    have hfil : (univ.filter fun k => x.1 k ≠ y.1 k) = {c} := by
      ext k
      rw [mem_filter, mem_singleton]
      by_cases hk : k = c
      · subst hk
        simp [hst]
      · simp [hst, hk]
    rw [hfil, Finset.sum_singleton, hst, edgeSign_update_self]
    ring

include hMS in
/-- Between states of which the second has the 1-smoothing at a crossing where the first has the
0-smoothing, the deformed matrix is the incidence matrix. -/
theorem deformedMatrix_eq_cubeIncidence (a : Fin n → R) {x y : Σ s : Fin n → Bool, Circ s → Bool}
    {k : Fin n} (hx : x.1 k = false) (hy : y.1 k = true) :
    deformedMatrix circleOf p q a x y =
      (cubeIncidence circleOf p q mulCoeff comulCoeff x y : R) := by
  rw [deformedMatrix_eq_add hMS,
    cubeIncidence_eq_zero_of_backward (x := flipLabels y) (y := flipLabels x) hy hx, Int.cast_zero,
    mul_zero, add_zero]

include hMS in
/-- The deformed matrix between states that differ at two crossings is zero. -/
theorem deformedMatrix_eq_zero_of_two (a : Fin n → R) {x y : Σ s : Fin n → Bool, Circ s → Bool}
    {k k' : Fin n} (hne : k ≠ k') (hk : x.1 k ≠ y.1 k) (hk' : x.1 k' ≠ y.1 k') :
    deformedMatrix circleOf p q a x y = 0 := by
  rw [deformedMatrix_eq_add hMS, cubeIncidence_eq_zero_of_two hne hk hk',
    cubeIncidence_eq_zero_of_two (x := flipLabels y) (y := flipLabels x) hne hk.symm hk'.symm,
    Int.cast_zero, mul_zero, add_zero]

variable [∀ s, Fintype (Circ s)]

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- Exchanging all labels changes the sign of the difference of the numbers of the two labels. -/
theorem qDegree_flipLabels (x : Σ s : Fin n → Bool, Circ s → Bool) :
    CubeDegree.qDegree (flipLabels x) = 2 * CubeDegree.height x - CubeDegree.qDegree x := by
  have hl : CubeDegree.labelSum (fun b => if b then -1 else 1) (flipLabels x) =
      -CubeDegree.labelSum (fun b => if b then -1 else 1) x := by
    unfold CubeDegree.labelSum
    simp only [flipLabels_fst, flipLabels_snd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun C _ => (by decide : ∀ b : Bool,
      (if (!b) = true then (-1 : ℤ) else 1) = -if b = true then -1 else 1) (x.2 C)
  have hh : CubeDegree.height (flipLabels x) = CubeDegree.height x := rfl
  unfold CubeDegree.qDegree
  rw [hl, hh]
  ring

include hMS in
/-- The deformed matrix keeps the degree or lowers it by two. -/
theorem qDegree_le_of_deformedMatrix_ne_zero (hsurj : ∀ s, Surjective (circleOf s)) (a : Fin n → R)
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : deformedMatrix circleOf p q a x y ≠ 0) :
    CubeDegree.qDegree y ≤ CubeDegree.qDegree x := by
  rw [deformedMatrix_eq_add hMS] at h
  by_cases h1 : cubeIncidence circleOf p q mulCoeff comulCoeff x y = 0
  · have h2 : cubeIncidence circleOf p q mulCoeff comulCoeff (flipLabels y) (flipLabels x) ≠ 0 :=
      fun h2 => h (by simp [h1, h2])
    obtain ⟨hh, hq⟩ :=
      CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero circleOf p q hsurj hMS h2
    rw [qDegree_flipLabels, qDegree_flipLabels] at hq
    have e : CubeDegree.height x = CubeDegree.height y + 1 := hh
    omega
  · exact (CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero circleOf p q hsurj hMS h1).2.le

end CubeCommutes

namespace CubeFace

open Finset Function ReidemeisterII CubeCommutes

variable {n n' : ℕ} {X X' : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} {circ : ∀ s, X → Circ s} {p q : Fin n → X}
  {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'} {j : Fin n → Fin n'}
  {ext : (Fin n → Bool) → Fin n' → Bool} {φ : X → X'} {O : Set X'}

/-- Exchanging the labels of a lift gives a lift of the exchanged labels, the label of the
spectator circle exchanged as well. -/
theorem Lift.flipLabels {ℓ : Bool} {x : Gen Circ} {x' : Gen Circ'}
    (h : Lift circ circ' ext φ O ℓ x x') :
    Lift circ circ' ext φ O (!ℓ) (CubeCommutes.flipLabels x) (CubeCommutes.flipLabels x') := by
  refine ⟨h.1, fun z => ?_, fun w hw => ?_⟩
  · exact congrArg (fun b => !b) (h.2.1 z)
  · exact congrArg (fun b => !b) (h.2.2 w hw)

/-- The crossings at which two states of a face differ are the images of those at which the
states of the small cube differ. -/
theorem IsFace.sum_differ {R : Type*} [CommRing R]
    (hF : IsFace circ p q circ' p' q' j ext φ O) (a' : Fin n' → R) (s t : Fin n → Bool) :
    (∑ c ∈ univ.filter fun c => ext s c ≠ ext t c, a' c) =
      ∑ c ∈ univ.filter fun c => s c ≠ t c, a' (j c) := by
  classical
  refine (Finset.sum_bij (fun c _ => j c) (fun c hc => ?_) (fun c _ c' _ h => hF.inj h)
    (fun c' hc' => ?_) fun c _ => rfl).symm
  · rw [mem_filter] at hc ⊢
    exact ⟨mem_univ _, by rw [hF.ext_apply, hF.ext_apply]; exact hc.2⟩
  · rw [mem_filter] at hc'
    by_cases hj : ∃ c, j c = c'
    · obtain ⟨c, rfl⟩ := hj
      rw [hF.ext_apply, hF.ext_apply] at hc'
      exact ⟨c, mem_filter.2 ⟨mem_univ _, hc'.2⟩, rfl⟩
    · exact absurd (hF.ext_off s t c' fun c e => hj ⟨c, e⟩) hc'.2

variable [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)]
  {R : Type*} [CommRing R]

/-- **The deformed matrix of a face.**  Two lifts with the same spectator label have the entry of
the generators they lie over, up to the gauge of the signs of the face. -/
theorem deformedMatrix_lift (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s : Fin n' → Bool) (c : Fin n'), s c = false →
      MergeOrSplit (circ' s) (circ' (update s c true)) (p' c) (q' c))
    (η : (Fin n → Bool) → ℤ)
    (hη : ∀ s c, s c = false →
      CubeCommutes.edgeSign (ext s) (j c) =
        η s * CubeCommutes.edgeSign s c * η (update s c true))
    (a : Fin n → R) (a' : Fin n' → R) (ha : ∀ c, a' (j c) = a c)
    {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ : Bool} (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ y y') :
    deformedMatrix circ' p' q' a' x' y' =
      (η x.1 : R) * deformedMatrix circ p q a x y * (η y.1 : R) := by
  have hI := (isCubeIncidence_cubeIncidence circ p q CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff).gauge η
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff
  have hMSf : ∀ s c, s c = false → MergeOrSplit (circ' (ext s))
      (circ' (ext (update s c true))) (p' (j c)) (q' (j c)) := fun s c hc => by
    rw [hF.ext_update]
    exact hMS' _ _ ((hF.ext_apply s c).trans hc)
  have h1 := inc_lift hF hI hI' CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hη hMS hMSf
    hx hy
  have h2 := inc_lift hF hI hI' CubeRelabel.mulCoeff_comm CubeRelabel.comulCoeff_comm hη hMS hMSf
    hy.flipLabels hx.flipLabels
  simp only [flipLabels_fst] at h2
  rw [deformedMatrix_eq_add (fun s s' c hc hs => hs ▸ hMS' s c hc),
    deformedMatrix_eq_add (fun s s' c hc hs => hs ▸ hMS s c hc), h1, h2, hx.1, hy.1,
    hF.sum_differ, Finset.sum_congr rfl fun c _ => ha c]
  push_cast
  ring

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- Two lifts over a face with different labels on the spectator circle have entry zero in the
deformed matrix. -/
theorem deformedMatrix_lift_of_ne (hF : IsFace circ p q circ' p' q' j ext φ O)
    (hMS' : ∀ (s : Fin n' → Bool) (c : Fin n'), s c = false →
      MergeOrSplit (circ' s) (circ' (update s c true)) (p' c) (q' c))
    (a' : Fin n' → R) {x y : Gen Circ} {x' y' : Gen Circ'} {ℓ ℓ' : Bool} (hne : ℓ ≠ ℓ')
    {w : X'} (hw : w ∈ O) (hx : Lift circ circ' ext φ O ℓ x x')
    (hy : Lift circ circ' ext φ O ℓ' y y') : deformedMatrix circ' p' q' a' x' y' = 0 := by
  have hI' := isCubeIncidence_cubeIncidence circ' p' q' CubeCommutes.mulCoeff
    CubeCommutes.comulCoeff
  rw [deformedMatrix_eq_add (fun s s' c hc hs => hs ▸ hMS' s c hc),
    inc_lift_of_ne hF hI' hne hw hx hy,
    inc_lift_of_ne hF hI' (fun h => hne (by cases ℓ <;> cases ℓ' <;> simp_all)) hw hy.flipLabels
      hx.flipLabels, Int.cast_zero, mul_zero, add_zero]

end CubeFace

end KhovanovB
