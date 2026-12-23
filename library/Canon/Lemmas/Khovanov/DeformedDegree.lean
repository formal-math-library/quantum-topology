/-
The degrees of the deformed cube of a diagram.
-/
import Canon.Khovanov.BigradedCohomology
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Lemmas.Khovanov.HomologyEuler
import Mathlib.Data.Matrix.Mul

/-!
# The degrees of the deformed cube

The edge maps raise the height by one and keep the degree; read backwards they lower the height
by one and the degree by two.  A matrix on the enhanced states respects spans of generators as
soon as its non-zero entries do.

## Main results

* `KhovanovB.CubeCommutes.degree_of_edgeEntry_ne_zero`,
  `KhovanovB.CubeCommutes.degree_of_reverseEntry_ne_zero`: the two bidegrees.
* `KhovanovB.mem_span_basisFun_iff`, `KhovanovB.vecMul_apply_ne_zero`: spans of generators.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset Function CubeDegree

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] {circleOf : ∀ s, X → Circ s}
  {p q : Fin n → X}

/-- A non-zero edge raises the height by one and keeps the degree. -/
theorem degree_of_edgeEntry_ne_zero (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : edgeEntry circleOf p q mulCoeff comulCoeff c x y ≠ 0) :
    height y = height x + 1 ∧ qDegree y = qDegree x := by
  obtain ⟨hx, hy⟩ : x.1 c = false ∧ y.1 = update x.1 c true :=
    of_not_not fun hn => h (if_neg hn)
  refine qDegree_of_cubeIncidence_mulCoeff_ne_zero circleOf p q hsurj hMS ?_
  rw [cubeIncidence_eq, Finset.sum_eq_single c]
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h
  · intro c' _ hc'
    have h0 : edgeEntry circleOf p q mulCoeff comulCoeff c' x y = 0 := by
      refine if_neg fun h' => hc' ?_
      by_contra hne
      have h2 := congrFun (hy.symm.trans h'.2) c'
      rw [update_self, update_of_ne hne, h'.1] at h2
      exact Bool.false_ne_true h2
    rw [h0, mul_zero]
  · exact fun hc => absurd (Finset.mem_univ c) hc

/-- A non-zero edge read backwards lowers the height by one and the degree by two. -/
theorem degree_of_reverseEntry_ne_zero (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {c : Fin n} {x y : Σ s : Fin n → Bool, Circ s → Bool}
    (h : reverseEntry circleOf p q mulCoeff comulCoeff c x y ≠ 0) :
    height y = height x - 1 ∧ qDegree y = qDegree x - 2 := by
  rw [reverseEntry_eq_edgeEntry_flipLabels hMS] at h
  obtain ⟨hh, hq⟩ := degree_of_edgeEntry_ne_zero hsurj hMS h
  have key : ∀ z : Σ s : Fin n → Bool, Circ s → Bool,
      qDegree (⟨z.1, fun C => !z.2 C⟩ : Σ s : Fin n → Bool, Circ s → Bool) =
        2 * height z - qDegree z := fun z => by
    show labelSum _ (⟨z.1, _⟩ : Σ s : Fin n → Bool, Circ s → Bool) + height z =
      2 * height z - (labelSum _ z + height z)
    have hs : ∀ C : Circ z.1, (if (!z.2 C) = true then (-1 : ℤ) else 1) =
        -(if z.2 C = true then (-1 : ℤ) else 1) := fun C => by cases z.2 C <;> rfl
    simp only [labelSum, hs, Finset.sum_neg_distrib]
    ring
  have hh' : height x = height y + 1 := hh
  rw [key x, key y] at hq
  constructor <;> omega

end CubeCommutes

open Diagram

variable {R : Type*} [CommRing R] {D : PD} (o : D.Orientation)

/-- The quantum degree of an enhanced state in terms of its degree in the cube. -/
theorem quantumDegree_eq_qDegree (x : EnhancedState D) :
    x.quantumDegree o = CubeDegree.qDegree (EnhancedState.equivSigma D x) +
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) := by
  rw [qDegree_equivSigma]
  unfold EnhancedState.quantumDegree EnhancedState.homologicalDegree EnhancedState.pDegree
    EnhancedState.qDegree EnhancedState.height
  ring

/-- The homological degree of an enhanced state in terms of its height in the cube. -/
theorem homologicalDegree_eq_height (x : EnhancedState D) :
    x.homologicalDegree o = CubeDegree.height (EnhancedState.equivSigma D x) -
      ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) := by
  rw [height_equivSigma]
  rfl

omit o in
/-- A chain lies in the span of the generators in a set exactly when it vanishes outside it. -/
theorem mem_span_basisFun_iff {ι : Type*} [Finite ι] {S : Set ι} {f : ι → R} :
    f ∈ Submodule.span R (Pi.basisFun R ι '' S) ↔ ∀ x, f x ≠ 0 → x ∈ S := by
  rw [Module.Basis.mem_span_image]
  simp [Set.subset_def, Finsupp.mem_support_iff, Pi.basisFun_repr]

/-- A chain lies in the steps of the quantum grading of the degrees in a set exactly when its
generators have such degrees. -/
theorem mem_iSup_quantumGrading_iff {P : ℤ → Prop} {f : EnhancedState D → R} :
    f ∈ (⨆ (j : ℤ) (_ : P j), quantumGrading R D o j) ↔ ∀ x, f x ≠ 0 → P (x.quantumDegree o) := by
  have h : (⨆ (j : ℤ) (_ : P j), quantumGrading R D o j) = Submodule.span R
      (Pi.basisFun R (EnhancedState D) '' {x | P (x.quantumDegree o)}) := by
    simp only [quantumGrading, ← Submodule.span_iUnion, ← Set.image_iUnion]
    congr
    ext x
    simp
  rw [h, mem_span_basisFun_iff]
  rfl

/-- The chains of one bidegree: those supported on the generators of that bidegree. -/
theorem mem_bigradedCochains_iff {i j : ℤ} {f : EnhancedState D → R} :
    f ∈ bigradedCochains R D o i j ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = j := by
  rw [bigradedCochains, Submodule.mem_inf, homologicalGrading, quantumGrading,
    mem_span_basisFun_iff, mem_span_basisFun_iff]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩

omit o in
/-- A matrix whose non-zero entries lead from the generators with the property `P` to generators
with the property `Q` does so for chains. -/
theorem vecMul_apply_ne_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι R} {P Q : ι → Prop}
    (hM : ∀ x y, M x y ≠ 0 → P x → Q y) {f : ι → R} (hf : ∀ x, f x ≠ 0 → P x) {y : ι}
    (hy : Matrix.vecMul f M y ≠ 0) : Q y := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact hM x y (right_ne_zero_of_mul hx) (hf x (left_ne_zero_of_mul hx))

end KhovanovB
