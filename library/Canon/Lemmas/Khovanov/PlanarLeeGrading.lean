/-
Degrees of the enhanced states of a planar diagram: parity, and the two gradings of the homology
of a knot diagram for structure constants of Lee type.
-/
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Filtration.Involution

/-!
# Gradings on the homology of a cube of Lee type

Setting of `Canon.Lemmas.Khovanov.CubeCommutes`: an abstract cube of resolutions in which every
edge is a merge or a split, with structure constants `m`, `Δ` of Lee type: they vanish unless the
labels add up as in `x * x = 1`, and they do not change when the label of a factor and the label
of the product are changed together.  If the homology of the differential has dimension two and
all degrees have the same parity, then the filtration induced by the degree has exactly two
gradings `a` and `a + 2` on nonzero classes, attained on a basis, and `a` has the parity of the
degrees (`KhovanovB.CubeDegree.grading_of_lee_cube`).
-/

namespace KhovanovB

namespace CubeDegree

open CubeCommutes FilteredComplex

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]
  [Fintype (Σ s : Fin n → Bool, Circ s → Bool)] [DecidableEq (Σ s : Fin n → Bool, Circ s → Bool)]

/-- **The two gradings of the homology of a cube of Lee type.** Let `d` be the endomorphism of
the rational functions on the enhanced states whose matrix is the incidence matrix of a cube of
resolutions with structure constants of Lee type, and filter the functions by the degree shifted
by `sh`.  If every shifted degree is odd and the homology of `d` has dimension two, then there
is an odd integer `a` such that the gradings of the nonzero homology classes are at least `a`
and at most `a + 2`, and both values are attained on a basis of the homology. -/
theorem grading_of_lee_cube (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    (pt : X)
    (d : ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ))
    (hd : ∀ f y, d f y = ∑ x, f x * (cubeIncidence circleOf p q m Δ x y : ℚ))
    (sh : ℤ) (hodd : ∀ x : Σ s : Fin n → Bool, Circ s → Bool, Odd (qDegree x + sh))
    (hrank : Module.finrank ℚ
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2) :
    ∃ (x y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (a : ℤ),
      LinearIndependent ℚ ![x, y] ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        (fun x => qDegree x + sh))) x a ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        (fun x => qDegree x + sh))) y (a + 2) ∧
      IsLeast {i | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration
        (Pi.basisFun ℚ _) (fun x => qDegree x + sh))) z i} a ∧
      IsGreatest {i | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration
        (Pi.basisFun ℚ _) (fun x => qDegree x + sh))) z i} (a + 2) ∧
      Odd a := by
  have hA : ∀ x y : Σ s : Fin n → Bool, Circ s → Bool,
      (cubeIncidence circleOf p q m Δ x y : ℚ) ≠ 0 →
        (((qDegree y + sh : ℤ)) : ZMod 4) = ((qDegree x + sh : ℤ) : ZMod 4) := by
    intro x y hxy
    have hne : cubeIncidence circleOf p q m Δ x y ≠ 0 := by
      intro h
      apply hxy
      rw [h, Int.cast_zero]
    rcases (qDegree_of_cubeIncidence_ne_zero circleOf p q hsurj hMS m Δ hm hΔ hne).2 with h | h
    · rw [h]
    · rw [h]
      push_cast
      rw [show ((4 : ZMod 4)) = 0 from by decide]
      ring
  have hτq : ∀ x : Σ s : Fin n → Bool, Circ s → Bool,
      qDegree (flip circleOf pt x) + sh = qDegree x + sh + 2 ∨
        qDegree (flip circleOf pt x) + sh = qDegree x + sh - 2 := by
    intro x
    rcases qDegree_flip circleOf pt x with h | h
    · left
      rw [h]
      ring
    · right
      rw [h]
      ring
  have hτA : ∀ x y : Σ s : Fin n → Bool, Circ s → Bool,
      (cubeIncidence circleOf p q m Δ (flip circleOf pt x) (flip circleOf pt y) : ℚ) =
        (cubeIncidence circleOf p q m Δ x y : ℚ) := by
    intro x y
    rw [cubeIncidence_flip circleOf p q hMS m Δ hm1 hm2 hΔ1 hΔ2 pt x y]
  obtain ⟨x, y, a, i, j, hli, hx, hy, hmin, hmax, hai, -⟩ :=
    grading_of_involution_pi d (fun x y => (cubeIncidence circleOf p q m Δ x y : ℚ)) hd
      (fun x => qDegree x + sh) hA (flip circleOf pt) (flip_flip circleOf pt) hτq hτA hrank
  refine ⟨x, y, a, hli, hx, hy, hmin, hmax, ?_⟩
  have h4 : (4 : ℤ) ∣ a - (qDegree i + sh) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (qDegree i + sh) a 4).1 hai.symm
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hodd i
  obtain ⟨l, hl⟩ := h4
  exact ⟨k + 2 * l, by omega⟩

end CubeDegree

end KhovanovB

/-!
# Parity of the degrees of enhanced states

For an oriented planar diagram, the degree of an enhanced state (circles labelled `1` minus
circles labelled `x` plus the number of `1`-smoothings), shifted by the number of positive
crossings minus twice the number of negative crossings, has the parity of the number of
components of the link.  In particular all the shifted degrees of a knot diagram are odd.

Together with `KhovanovB.CubeDegree.grading_of_lee_cube` this gives
`KhovanovB.CubeDegree.grading_of_planar_lee`: for a planar diagram of a knot and structure
constants of Lee type, if the homology of the cube has dimension two then its nonzero classes
have exactly the gradings `a` and `a + 2` for an odd integer `a`, on a basis.
-/

namespace KhovanovB

namespace CubeDegree

open Finset CubeCommutes FilteredComplex

/-- **Parity of the degree.** On an oriented planar diagram the shifted degree of every enhanced
state has the parity of the number of components. -/
theorem qDegree_add_emod_two {D : Diagram.PD} (h : D.IsPlanar) (o : D.Orientation)
    (x : Σ s : D.State, D.Circle s → Bool) :
    (qDegree x + ((univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ)) % 2 = (D.numComponentsB : ℤ) % 2 := by
  have h1 : labelSum (fun b => if b then -1 else 1) x =
      (Fintype.card (D.Circle x.1) : ℤ) - 2 * ((univ.filter fun C => x.2 C = true).card : ℤ) := by
    unfold labelSum
    have : ∀ C : D.Circle x.1, (if x.2 C = true then (-1 : ℤ) else 1) =
        1 - 2 * (if x.2 C = true then 1 else 0) := by
      intro C
      split <;> norm_num
    rw [Finset.sum_congr rfl fun C _ => this C, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_boole]
    simp
  have h2 := h.numCircles_parity o x.1
  rw [← D.card_circle] at h2
  have h3 : height x = ((univ.filter fun c : D.Crossing => x.1 c = true).card : ℤ) := rfl
  unfold qDegree
  rw [h1, h3]
  omega

/-- On an oriented planar diagram of a knot the shifted degree of every enhanced state is odd. -/
theorem odd_qDegree_add {D : Diagram.PD} (h : D.IsPlanar) (o : D.Orientation)
    (h1 : D.numComponentsB = 1) (x : Σ s : D.State, D.Circle s → Bool) :
    Odd (qDegree x + (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
  have := qDegree_add_emod_two h o x
  rw [h1] at this
  rw [Int.odd_iff]
  omega

/-- A diagram with exactly one component has an arc. -/
theorem nonempty_edge_of_numComponents_eq_one {D : Diagram.PD} (h1 : D.numComponentsB = 1) :
    Nonempty D.Edge := by
  by_cases hl : 0 < D.loops
  · exact ⟨Sum.inr ⟨0, hl⟩⟩
  · have hc : 0 < D.numCrossings := by
      by_contra hc
      have := (D.numComponents_eq_zero_iff).2 ⟨by omega, by omega⟩
      omega
    exact ⟨D.edgeOf (⟨0, hc⟩, 0)⟩

/-- **The two gradings of the homology of a knot diagram, for structure constants of Lee type.**
Let `D` be an oriented planar diagram with one component and let `d` be the endomorphism of the
rational functions on its enhanced states whose matrix is the incidence matrix of the cube of
resolutions with structure constants `m`, `Δ` of Lee type.  Filter the functions by the degree
shifted by the number of positive crossings minus twice the number of negative crossings.  If the
homology of `d` has dimension two, there is an odd integer `a` such that the gradings of the
nonzero homology classes are at least `a` and at most `a + 2`, and both values are attained on a
basis of the homology. -/
theorem grading_of_planar_lee {D : Diagram.PD} (h : D.IsPlanar) (o : D.Orientation)
    (h1 : D.numComponentsB = 1) (m Δ : Bool → Bool → Bool → ℤ)
    (hm : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    (hm1 : ∀ a b c, m (!a) b (!c) = m a b c) (hm2 : ∀ a b c, m a (!b) (!c) = m a b c)
    (hΔ1 : ∀ a b c, Δ (!a) (!b) c = Δ a b c) (hΔ2 : ∀ a b c, Δ (!a) b (!c) = Δ a b c)
    [Fintype (Σ s : D.State, D.Circle s → Bool)] [DecidableEq (Σ s : D.State, D.Circle s → Bool)]
    (d : ((Σ s : D.State, D.Circle s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : D.State, D.Circle s → Bool) → ℚ))
    (hd : ∀ f y, d f y = ∑ x, f x * (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ))
    (hrank : Module.finrank ℚ
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2) :
    ∃ (x y : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) (a : ℤ),
      LinearIndependent ℚ ![x, y] ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        (fun x => qDegree x + (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))))) x a ∧
      HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        (fun x => qDegree x + (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))))) y (a + 2) ∧
      IsLeast {i | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration
        (Pi.basisFun ℚ _) (fun x => qDegree x + (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))))) z i} a ∧
      IsGreatest {i | ∃ z, z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration
        (Pi.basisFun ℚ _) (fun x => qDegree x + (((univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))))) z i} (a + 2) ∧
      Odd a := by
  obtain ⟨pt⟩ := nonempty_edge_of_numComponents_eq_one h1
  exact grading_of_lee_cube D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    D.circleOf_surjective
    (mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (fun s c hs => h.circleOf_merge_or_split s c hs))
    m Δ hm hΔ hm1 hm2 hΔ1 hΔ2 pt d hd _ (odd_qDegree_add h o h1) hrank

end CubeDegree

end KhovanovB
