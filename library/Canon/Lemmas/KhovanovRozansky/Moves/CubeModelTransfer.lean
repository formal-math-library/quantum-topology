import Canon.Lemmas.KhovanovRozansky.Moves.CubeModel
import Canon.Lemmas.Soergel.Monoidal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous parts of the values of a model by a cube of quotients

Modulo a homogeneous ideal of a polynomial ring the class of a polynomial has homogeneous
components, the classes of the components of the polynomial.  A family of classes over the
vertices of a cube of quotients has therefore a part of every bidegree, and the value of a model
of a complex of graded bimodules by the cube on an element of bidegree `(a, b)` is its own part
of the bidegree `(a, b)` shifted by the bidegree of the model
(`KhovanovRozansky.CubeModel.component_Θ_of_mem`).
-/

open MvPolynomial MatrixFactorization Soergel Soergel.BimoduleComplex

namespace KhovanovRozansky

variable {ι : Type}

/-! ### Homogeneous components modulo a homogeneous ideal -/

/-- The homogeneous component of degree `d` of a class modulo an ideal, the variables having
degree `2`: the class of the component of a representative.  It does not depend on the
representative when the ideal is homogeneous (`quotComponent_mk`). -/
noncomputable def quotComponent (I : Ideal (MvPolynomial ι ℚ)) (d : ℤ)
    (x : MvPolynomial ι ℚ ⧸ I) : MvPolynomial ι ℚ ⧸ I :=
  Ideal.Quotient.mk I (weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d (Quotient.out x))

/-- Modulo a homogeneous ideal, the component of the class of `p` is the class of the component
of `p`. -/
theorem quotComponent_mk {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ p ∈ I, ∀ d : ℤ, weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ I) (d : ℤ)
    (p : MvPolynomial ι ℚ) :
    quotComponent I d (Ideal.Quotient.mk I p)
      = Ideal.Quotient.mk I (weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p) := by
  unfold quotComponent
  rw [Ideal.Quotient.eq, ← map_sub]
  refine hI _ ?_ d
  rw [← Ideal.Quotient.eq]
  exact Quotient.out_eq _

/-- The component of a sum of classes modulo a homogeneous ideal. -/
theorem quotComponent_add {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ p ∈ I, ∀ d : ℤ, weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ I) (d : ℤ)
    (x y : MvPolynomial ι ℚ ⧸ I) :
    quotComponent I d (x + y) = quotComponent I d x + quotComponent I d y := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, quotComponent_mk hI, quotComponent_mk hI, quotComponent_mk hI, map_add, map_add]

/-- The component of the zero class modulo a homogeneous ideal. -/
theorem quotComponent_zero {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ p ∈ I, ∀ d : ℤ, weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ I) (d : ℤ) :
    quotComponent I d 0 = 0 := by
  have h := quotComponent_mk hI d 0
  rwa [map_zero, map_zero, map_zero] at h

/-- The component of degree `d` of the class of a homogeneous polynomial of degree `d`. -/
theorem quotComponent_mk_same {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ p ∈ I, ∀ d : ℤ, weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ I) {d : ℤ}
    {p : MvPolynomial ι ℚ} (hp : HasDegree p d) :
    quotComponent I d (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I p := by
  rw [quotComponent_mk hI, IsWeightedHomogeneous.weightedHomogeneousComponent_same hp]

/-- The component of degree `d'` of the class of a homogeneous polynomial of another degree. -/
theorem quotComponent_mk_ne {I : Ideal (MvPolynomial ι ℚ)}
    (hI : ∀ p ∈ I, ∀ d : ℤ, weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ I)
    {d d' : ℤ} {p : MvPolynomial ι ℚ} (hp : HasDegree p d) (hd : d ≠ d') :
    quotComponent I d' (Ideal.Quotient.mk I p) = 0 := by
  rw [quotComponent_mk hI, IsWeightedHomogeneous.weightedHomogeneousComponent_ne d' hp hd.symm,
    map_zero]

/-! ### The parts of a family of classes -/

namespace QuotientCube

variable {T : Type}

/-- The part of a family of classes of bidegree `(A, B)`: at the vertices of cohomological degree
`B`, the homogeneous component of degree `A`, counted with the degree of the generator of the
vertex. -/
noncomputable def component (C : QuotientCube ι T) (A B : ℤ)
    (w : ∀ t, MvPolynomial ι ℚ ⧸ C.I t) : ∀ t, MvPolynomial ι ℚ ⧸ C.I t :=
  fun t => if C.deg t = B then quotComponent (C.I t) (A - C.shift t) (w t) else 0

/-- The part of a sum of two families of classes, when the ideals of the cube are homogeneous. -/
theorem component_add (C : QuotientCube ι T)
    (hI : ∀ t, ∀ p ∈ C.I t, ∀ d : ℤ,
      weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ C.I t)
    (A B : ℤ) (w w' : ∀ t, MvPolynomial ι ℚ ⧸ C.I t) :
    C.component A B (w + w') = C.component A B w + C.component A B w' := by
  funext t
  simp only [component, Pi.add_apply]
  split_ifs
  · exact quotComponent_add (hI t) _ _ _
  · rw [add_zero]

/-- The parts of the zero family of classes vanish, when the ideals of the cube are
homogeneous. -/
theorem component_zero (C : QuotientCube ι T)
    (hI : ∀ t, ∀ p ∈ C.I t, ∀ d : ℤ,
      weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ C.I t)
    (A B : ℤ) : C.component A B 0 = 0 := by
  funext t
  simp only [component, Pi.zero_apply]
  split_ifs
  · exact quotComponent_zero (hI t) _
  · rfl

end QuotientCube

namespace CubeModel

variable {m : ℕ} {T : Type} [Fintype T] {Y : BimoduleComplex ℚ m} {C : QuotientCube ι T}
  {top bot : Fin m → ι} {a₀ b₀ : ℤ}

/-! ### The parts of the values of a model -/

/-- The value of a model on an element of bidegree `(a, b)` is its own part of bidegree
`(a + a₀, b + b₀)`, and its other parts vanish. -/
theorem component_Θ_of_mem (M : CubeModel Y C top bot a₀ b₀)
    (hI : ∀ t, ∀ p ∈ C.I t, ∀ d : ℤ,
      weightedHomogeneousComponent (fun _ : ι => (2 : ℤ)) d p ∈ C.I t)
    {a b : ℤ} {u : Y.carrier} (hu : u ∈ Y.piece a b) (A B : ℤ) :
    C.component A B (M.Θ u) = if A = a + a₀ ∧ B = b + b₀ then M.Θ u else 0 := by
  funext t
  obtain ⟨h0, q, hq, hq'⟩ := M.Θ_piece a b u hu t
  simp only [QuotientCube.component]
  by_cases hB : C.deg t = B
  · rw [if_pos hB]
    by_cases hb : B = b + b₀
    · by_cases hA : A = a + a₀
      · rw [if_pos ⟨hA, hb⟩, hq', hA, quotComponent_mk_same (hI t) hq]
      · rw [if_neg fun h => hA h.1, hq', Pi.zero_apply]
        exact quotComponent_mk_ne (hI t) hq fun h => hA (by linarith)
    · rw [if_neg fun h => hb h.2, h0 (hB.trans_ne hb), Pi.zero_apply]
      exact quotComponent_zero (hI t) _
  · rw [if_neg hB]
    split_ifs with h
    · exact (h0 fun h' => hB (h'.trans h.2.symm)).symm
    · rfl

end CubeModel

end KhovanovRozansky
