/-
Square faces of the odd cube in the point model, and signs of the edges up to gauge.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.Khovanov.Odd.PointSpace
import Mathlib.Tactic.NoncommRing

/-!
# Square faces of the odd cube of resolutions

The cube of resolutions is given by the circle of every state through every point and two points
at every crossing.  In a ring in which the variables `e x` of the points anticommute, an edge
that splits a circle acts by `1` and an edge that merges two circles by the difference of the
variables of its two points.  On a chain that is annihilated by the differences of points lying
on one circle the two composites around a face are equal, opposite or both zero.

## Main results

* `KhovanovOdd.face_anticommute`: with signs whose product around the face is the prescribed
  one, the two composites around a face cancel.
* `KhovanovOdd.face_anticommute_pointSpace`: the same in the point spaces.
* `KhovanovOdd.edgeFactor_face_eq_zero`: both composites around a ladybug vanish.
* `KhovanovOdd.exists_gauge_of_faceProduct_eq`: two assignments of signs with the same products
  around all faces differ by a sign at every state.
-/

namespace KhovanovOdd

open KhovanovB KhovanovB.CubeCommutes Function

variable {X A B : Type*} {E : Type*} [Ring E]

open scoped Classical in
/-- The factor of an edge: `1` for a split and the difference of the two points for a merge. -/
noncomputable def edgeFactor (e : X → E) (f : X → A) (p q : X) : E :=
  if f p = f q then 1 else e p - e q

/-- The factor of a split is `1`. -/
theorem edgeFactor_of_eq (e : X → E) {f : X → A} {p q : X} (h : f p = f q) :
    edgeFactor e f p q = 1 := by
  simp [edgeFactor, h]

/-- The factor of a merge is the difference of the two points. -/
theorem edgeFactor_of_ne (e : X → E) {f : X → A} {p q : X} (h : f p ≠ f q) :
    edgeFactor e f p q = e p - e q := by
  simp [edgeFactor, h]

/-- Differences of anticommuting variables anticommute. -/
theorem sub_mul_sub_comm (e : X → E) (he : ∀ x y, e x * e y = -(e y * e x)) (p q p' q' : X) :
    (e p - e q) * (e p' - e q') = -((e p' - e q') * (e p - e q)) := by
  simp only [sub_mul, mul_sub, he p p', he p q', he q p', he q q']
  abel

variable {A00 A10 A01 A11 : Type*} {f00 : X → A00} {f10 : X → A10} {f01 : X → A01}
  {f11 : X → A11} {p1 q1 p2 q2 : X}

/-- Both composites around a ladybug vanish on a chain annihilated by the circles of the first
state. -/
theorem edgeFactor_face_eq_zero (e : X → E) {w : E}
    (hw : ∀ x y, f00 x = f00 y → (e x - e y) * w = 0) (e1 : f00 p1 = f00 q1)
    (e2 : f00 p2 = f00 q2) (n2 : f10 p2 ≠ f10 q2) :
    edgeFactor e f10 p2 q2 * (edgeFactor e f00 p1 q1 * w) = 0 := by
  rw [edgeFactor_of_ne e n2, edgeFactor_of_eq e e1, one_mul, hw _ _ e2]

/-- **A face of the odd cube anticommutes.**  The signs of the four edges have product `1` when
both crossings merge on both sides of the face and `-1` in the other faces with parallel edges
of one kind; when both crossings merge the same two circles and then split, the product is `-1`
exactly when the tails lie on one circle; on a ladybug nothing is asked. -/
theorem face_anticommute (e : X → E) (he : ∀ x y, e x * e y = -(e y * e x)) {w : E}
    (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (h1' : MergeOrSplit f01 f11 p1 q1) (h2' : MergeOrSplit f10 f11 p2 q2)
    (hw : ∀ x y, f00 x = f00 y → (e x - e y) * w = 0)
    {εa εb' εb εa' : ℤ} (ha : εa * εa = 1) (hb' : εb' * εb' = 1)
    (hmm : f00 p1 ≠ f00 q1 → f01 p1 ≠ f01 q1 → f00 p2 ≠ f00 q2 → f10 p2 ≠ f10 q2 →
      εa * εb' * (εb * εa') = 1)
    (hs1 : f00 p1 = f00 q1 → f01 p1 = f01 q1 → εa * εb' * (εb * εa') = -1)
    (hs2 : f00 p2 = f00 q2 → f10 p2 = f10 q2 → εa * εb' * (εb * εa') = -1)
    (hpar : f00 p1 ≠ f00 q1 → f01 p1 = f01 q1 → f00 p1 = f00 p2 →
      εa * εb' * (εb * εa') = -1)
    (hpar' : f00 p1 ≠ f00 q1 → f01 p1 = f01 q1 → f00 p1 ≠ f00 p2 →
      εa * εb' * (εb * εa') = 1) :
    (εb' * εa) • (edgeFactor e f10 p2 q2 * (edgeFactor e f00 p1 q1 * w)) +
      (εa' * εb) • (edgeFactor e f01 p1 q1 * (edgeFactor e f00 p2 q2 * w)) = 0 := by
  -- from the product, the sign of the second composite
  have second : ∀ u : ℤ, εa * εb' * (εb * εa') = u → εa' * εb = u * (εb' * εa) := by
    intro u hu
    linear_combination (-(εa' * εb) * (εb' * εb')) * ha + (-(εa' * εb)) * hb' + (εa * εb') * hu
  rcases face_types h1 h2 h1' h2' with ⟨t1, t2⟩ | ⟨n1, e1', n2, e2', hcl⟩ |
    ⟨e1, n1', e2, n2', -⟩
  · by_cases S1 : f00 p1 = f00 q1
    · rw [edgeFactor_of_eq e S1, edgeFactor_of_eq e (t1.1 S1), one_mul, one_mul,
        second _ (hs1 S1 (t1.1 S1))]
      by_cases S2 : f00 p2 = f00 q2
      · rw [edgeFactor_of_eq e S2, edgeFactor_of_eq e (t2.1 S2)]
        simp
      · rw [edgeFactor_of_ne e S2, edgeFactor_of_ne e fun h => S2 (t2.2 h)]
        simp
    · have S1' : f01 p1 ≠ f01 q1 := fun h => S1 (t1.2 h)
      rw [edgeFactor_of_ne e S1, edgeFactor_of_ne e S1']
      by_cases S2 : f00 p2 = f00 q2
      · rw [edgeFactor_of_eq e S2, edgeFactor_of_eq e (t2.1 S2), second _ (hs2 S2 (t2.1 S2))]
        simp
      · have S2' : f10 p2 ≠ f10 q2 := fun h => S2 (t2.2 h)
        rw [edgeFactor_of_ne e S2, edgeFactor_of_ne e S2', second _ (hmm S1 S1' S2 S2'),
          ← mul_assoc, ← mul_assoc, sub_mul_sub_comm e he p2 q2 p1 q1]
        simp [mul_assoc]
  · rw [edgeFactor_of_eq e e1', edgeFactor_of_eq e e2', edgeFactor_of_ne e n1,
      edgeFactor_of_ne e n2, one_mul, one_mul]
    have k : ∀ x y, f00 x = f00 y → e x * w = e y * w := fun x y h => by
      simpa [sub_mul, sub_eq_zero] using hw x y h
    rcases hcl with ⟨a, b⟩ | ⟨a, b⟩
    · rw [second _ (hpar n1 e1' a)]
      simp [sub_mul, k _ _ a, k _ _ b]
    · have hne : f00 p1 ≠ f00 p2 := fun h => n2 (h.symm.trans a)
      rw [second _ (hpar' n1 e1' hne)]
      simp [sub_mul, k _ _ a, k _ _ b]
      noncomm_ring
  · rw [edgeFactor_face_eq_zero e hw e1 e2 n2', edgeFactor_face_eq_zero e hw e2 e1 n1']
    simp

variable {R : Type*} [CommRing R] [DecidableEq X]

/-- The variables of two points anticommute in the exterior algebra. -/
theorem ι_single_mul_ι_single (x y : X) :
    ExteriorAlgebra.ι R (Pi.single x 1 : X → R) * ExteriorAlgebra.ι R (Pi.single y 1) =
      -(ExteriorAlgebra.ι R (Pi.single y 1) * ExteriorAlgebra.ι R (Pi.single x 1)) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- The factor of a merge in the exterior algebra is the class of the difference of the two
points. -/
theorem edgeFactor_ι (f : X → A) {p q : X} (h : f p ≠ f q) :
    edgeFactor (fun x => ExteriorAlgebra.ι R (Pi.single x 1 : X → R)) f p q =
      ExteriorAlgebra.ι R (pointDiff R p q) := by
  rw [edgeFactor_of_ne _ h, pointDiff, map_sub]

/-- `KhovanovOdd.face_anticommute` on the point space of the first state. -/
theorem face_anticommute_pointSpace {w : ExteriorAlgebra R (X → R)}
    (hw : w ∈ pointSpace R f00)
    (h1 : MergeOrSplit f00 f10 p1 q1) (h2 : MergeOrSplit f00 f01 p2 q2)
    (h1' : MergeOrSplit f01 f11 p1 q1) (h2' : MergeOrSplit f10 f11 p2 q2)
    {εa εb' εb εa' : ℤ} (ha : εa * εa = 1) (hb' : εb' * εb' = 1)
    (hmm : f00 p1 ≠ f00 q1 → f01 p1 ≠ f01 q1 → f00 p2 ≠ f00 q2 → f10 p2 ≠ f10 q2 →
      εa * εb' * (εb * εa') = 1)
    (hs1 : f00 p1 = f00 q1 → f01 p1 = f01 q1 → εa * εb' * (εb * εa') = -1)
    (hs2 : f00 p2 = f00 q2 → f10 p2 = f10 q2 → εa * εb' * (εb * εa') = -1)
    (hpar : f00 p1 ≠ f00 q1 → f01 p1 = f01 q1 → f00 p1 = f00 p2 →
      εa * εb' * (εb * εa') = -1)
    (hpar' : f00 p1 ≠ f00 q1 → f01 p1 = f01 q1 → f00 p1 ≠ f00 p2 →
      εa * εb' * (εb * εa') = 1) :
    let e : X → ExteriorAlgebra R (X → R) := fun x => ExteriorAlgebra.ι R (Pi.single x 1)
    (εb' * εa) • (edgeFactor e f10 p2 q2 * (edgeFactor e f00 p1 q1 * w)) +
      (εa' * εb) • (edgeFactor e f01 p1 q1 * (edgeFactor e f00 p2 q2 * w)) = 0 :=
  face_anticommute _ ι_single_mul_ι_single h1 h2 h1' h2'
    (fun x y h => by simpa [pointDiff] using mem_pointSpace.1 hw x y h)
    ha hb' hmm hs1 hs2 hpar hpar'

/-- **Edge signs are unique up to gauge.**  Two assignments of signs to the edges of the cube
with the same product around every face differ by a sign at every state. -/
theorem exists_gauge_of_faceProduct_eq {n : ℕ} (ε ε' : (Fin n → Bool) → Fin n → ℤ)
    (h : ∀ s c, ε s c * ε s c = 1) (h' : ∀ s c, ε' s c * ε' s c = 1)
    (hface : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      ε s c * ε (update s c true) c' * (ε s c' * ε (update s c' true) c) =
        ε' s c * ε' (update s c true) c' * (ε' s c' * ε' (update s c' true) c)) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false → ε' s c = η s * η (update s c true) * ε s c := by
  obtain ⟨η, hη, hρ⟩ := CubeGauge.exists_potential_of_le (fun s c => ε s c * ε' s c)
    (fun s c => by linear_combination (ε' s c * ε' s c) * h s c + h' s c)
    (fun s c c' hne hc hc' => by
      have f := hface s c c' hne hc hc'
      linear_combination
        (ε' s c * ε' (update s c true) c' * (ε s c' * ε (update s c' true) c)) * f +
        (-(ε s c * ε' s c * ε (update s c true) c' * ε' (update s c true) c') *
            (ε (update s c' true) c * ε (update s c' true) c)) * h s c' +
        (-(ε s c * ε' s c * ε (update s c true) c' * ε' (update s c true) c')) *
            h (update s c' true) c +
        (ε s c' * ε' s c' * ε (update s c' true) c * ε' (update s c' true) c *
            (ε' (update s c true) c' * ε' (update s c true) c')) * h' s c +
        (ε s c' * ε' s c' * ε (update s c' true) c * ε' (update s c' true) c) *
            h' (update s c true) c') n le_rfl
  exact ⟨η, hη, fun s c hs => by
    linear_combination (ε s c) * (hρ s c c.isLt hs) + (-(ε' s c)) * h s c⟩

end KhovanovOdd
