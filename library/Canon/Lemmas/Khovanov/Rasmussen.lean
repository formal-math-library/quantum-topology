/-
Gradings of the Lee homology of a planar knot diagram: the algebra behind Rasmussen's invariant.
-/
import Canon.Khovanov.Rasmussen
import Canon.Lemmas.Khovanov.PlanarLeeGrading
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Filtration.Cancellation
import Canon.Lemmas.Lee.PlanarCube
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Gradings of the Lee homology of a planar knot diagram

For a planar diagram with one component, Lee homology has dimension two, and the filtration
induced by the `q`-grading gives its nonzero classes exactly two gradings, `s_min` and
`s_max = s_min + 2`, both odd.

## Main results

* `FilteredComplex.filteredEquiv_of_two_matchings`: two differential modules whose matrices
  become conjugate by units after cancelling matched generators have the same filtered homology.
* `KhovanovB.qFiltration_eq_degreeFiltration`: the `q`-filtration is the degree filtration of the
  standard basis.
* `KhovanovB.filteredEquiv_cube`: the filtered Lee complex has the filtered homology of the
  abstract cube of resolutions of the diagram.
* `KhovanovB.filteredEquiv_of_cube_matchings`: two planar diagrams whose cubes of resolutions
  become conjugate by signs after cancelling matched generators have the same filtered Lee
  homology.
* `KhovanovB.rasmussen_of_isPlanar`: the two gradings of a planar diagram with one component.
* `KhovanovB.leeHomology_of_isPlanar`: the same with a basis of Lee homology and the isomorphism
  with `ℚ ⊕ ℚ`.
-/

namespace FilteredComplex

variable {R : Type*} [CommRing R]

/-- **Two cancellations and a signed renaming.**  Let `A` and `A'` be square matrices with
`A * A = 0` and `A' * A' = 0`, each with a matching of some of its generators, such that the
unmatched generators of both are indexed by the same type `W`, and the two matrices left on the
unmatched generators are conjugate by a diagonal matrix of units.  If the degrees `q`, `q'` are
not lowered by `A`, `A'`, agree on the two generators of every matched pair, and agree on the
unmatched generators, then `x ↦ x ᵥ* A` and `x ↦ x ᵥ* A'` have the same filtered homology for the
degree filtrations. -/
theorem filteredEquiv_of_two_matchings {G G' K K' W : Type*} [Fintype G] [Fintype G'] [Fintype K]
    [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype W]
    (A : Matrix G G R) (hA : A * A = 0) (A' : Matrix G' G' R) (hA' : A' * A' = 0)
    (e : K ⊕ K ⊕ W ≃ G) (e' : K' ⊕ K' ⊕ W ≃ G') (ε : K → Rˣ) (ε' : K' → Rˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then (ε k : R) else 0)
    (hε' : ∀ k k', A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε' k : R) else 0)
    (u : W → Rˣ)
    (hB : ∀ w w', (u w : R) * (A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
          A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) =
      (A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
          A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) * (u w' : R))
    (q : G → ℤ) (q' : G' → ℤ) (hq : ∀ g g', A g g' ≠ 0 → q g ≤ q g')
    (hq' : ∀ g g', A' g g' ≠ 0 → q' g ≤ q' g')
    (hK : ∀ k, q (e (Sum.inl k)) = q (e (Sum.inr (Sum.inl k))))
    (hK' : ∀ k, q' (e' (Sum.inl k)) = q' (e' (Sum.inr (Sum.inl k))))
    (hW : ∀ w, q' (e' (Sum.inr (Sum.inr w))) = q (e (Sum.inr (Sum.inr w)))) :
    FilteredEquiv A.vecMulLinear (degreeFiltration (Pi.basisFun R G) q) A'.vecMulLinear
      (degreeFiltration (Pi.basisFun R G') q') := by
  have h1 := filteredEquiv_matching A hA e ε hε
    (Matrix.of fun w w' => A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) (fun _ _ => rfl) q hq hK
  have h2 := filteredEquiv_matching A' hA' e' ε' hε'
    (Matrix.of fun w w' => A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
        A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) (fun _ _ => rfl) q' hq' hK'
  have h3 := filteredEquiv_reindex
    (Matrix.of fun w w' => A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
      ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Rˣ) *
        A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (Matrix.of fun w w' => A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
      ∑ k, A' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) * ((ε' k)⁻¹ : Rˣ) *
        A' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w'))))
    (Equiv.refl W) u (fun w w' => hB w w') (fun w => q (e (Sum.inr (Sum.inr w))))
  have hqW : (fun w => q' (e' (Sum.inr (Sum.inr w)))) =
      fun w => q (e (Sum.inr (Sum.inr ((Equiv.refl W) w)))) := funext hW
  rw [hqW] at h2
  exact (h1.trans h3).trans h2.symm

end FilteredComplex

namespace KhovanovB

open FilteredComplex

variable (D : Diagram.PD) (o : D.Orientation)

/-- The `q`-filtration of Lee's complex is the degree filtration of the standard basis for the
`q`-grading of the enhanced states. -/
theorem qFiltration_eq_degreeFiltration :
    qFiltration D o = degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) (fun x => x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) :=
  rfl

/-- A chain lies in the `n`-th term of the `q`-filtration exactly when it is supported on the
enhanced states of `q`-grading at least `n`. -/
theorem mem_qFiltration_iff (n : ℤ) (f : EnhancedState D → ℚ) :
    f ∈ qFiltration D o n ↔ ∀ x, f x ≠ 0 → n ≤ x.qDegree
      + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  rw [qFiltration_eq_degreeFiltration, mem_degreeFiltration_basisFun_iff]

/-- Lee's differential applied to a chain, coefficient by coefficient. -/
theorem leeDifferential_apply (f : EnhancedState D → ℚ) (y : EnhancedState D) :
    leeDifferential D f y = ∑ x, f x * (leeIncidence D x y : ℚ) :=
  rfl

variable {D}

/-- The filtered Lee complex of a planar diagram has the filtered homology of the abstract cube
of resolutions of the diagram, with Lee's structure constants and the shifted degree. -/
theorem filteredEquiv_cube (h : D.IsPlanar) :
    FilteredEquiv
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        (fun x => CubeDegree.qDegree x +
          (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
            2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))))
      (leeDifferential D) (qFiltration D o) := by
  have key := filteredEquiv_reindex
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : EnhancedState D => (leeIncidence D x y : ℚ))
    (EnhancedState.equivSigma D) (fun _ => 1)
    (fun x y => by
      simp only [Units.val_one, one_mul, mul_one, Matrix.of_apply]
      unfold leeIncidence
      rw [cubeIncidence_eq_of_isPlanar h])
    (fun x => CubeDegree.qDegree x +
      (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
  have hq : qFiltration D o = degreeFiltration (Pi.basisFun ℚ (EnhancedState D))
      (fun x => CubeDegree.qDegree (EnhancedState.equivSigma D x) +
        (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
          2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
    rw [qFiltration_eq_degreeFiltration]
    congr 1
    funext x
    rw [← qDegree_eq_cube]
    ring
  rw [hq]
  exact key

/-- **Two matchings of the cubes of two planar diagrams.**  Let `D` and `D'` be oriented planar
diagrams with the same numbers of positive and of negative crossings.  Suppose that some of the
generators of the cube of resolutions of each are matched in pairs, with entries `±1` of Lee's
incidence matrix between the two generators of a pair and zero between different pairs, that the
two generators of a pair have the same degree, and that the unmatched generators of both cubes
are indexed by one type `W`, with the same degrees, so that the two matrices left on `W` after
the cancellation of the pairs are conjugate by a diagonal matrix of signs.  Then the filtered Lee
complexes of `D` and `D'` have the same filtered homology. -/
theorem filteredEquiv_of_cube_matchings {D D' : Diagram.PD} (o : D.Orientation)
    (o' : D'.Orientation) (h : D.IsPlanar) (h' : D'.IsPlanar)
    (hpos : (Finset.univ.filter fun c => D'.sign o' c = 1).card =
      (Finset.univ.filter fun c => D.sign o c = 1).card)
    (hneg : (Finset.univ.filter fun c => D'.sign o' c = -1).card =
      (Finset.univ.filter fun c => D.sign o c = -1).card)
    {K K' W : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype W]
    (e : K ⊕ K ⊕ W ≃ Σ s : D.State, D.Circle s → Bool)
    (e' : K' ⊕ K' ⊕ W ≃ Σ s : D'.State, D'.Circle s → Bool)
    (ε : K → ℤ) (ε' : K' → ℤ) (u : W → ℤ)
    (hε1 : ∀ k, ε k * ε k = 1) (hε1' : ∀ k, ε' k * ε' k = 1) (hu : ∀ w, u w * u w = 1)
    (hε : ∀ k k', CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e (Sum.inl k))
        (e (Sum.inr (Sum.inl k'))) = if k = k' then ε k else 0)
    (hε' : ∀ k k', CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
      (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e' (Sum.inl k))
        (e' (Sum.inr (Sum.inl k'))) = if k = k' then ε' k else 0)
    (hB : ∀ w w', u w * (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e (Sum.inr (Sum.inr w)))
          (e (Sum.inr (Sum.inr w'))) -
        ∑ k, CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e (Sum.inr (Sum.inr w)))
            (e (Sum.inr (Sum.inl k))) * ε k *
          CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
            (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e (Sum.inl k))
              (e (Sum.inr (Sum.inr w')))) =
      (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e' (Sum.inr (Sum.inr w)))
          (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
          (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e' (Sum.inr (Sum.inr w)))
            (e' (Sum.inr (Sum.inl k))) * ε' k *
          CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
            (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff (e' (Sum.inl k))
              (e' (Sum.inr (Sum.inr w')))) * u w')
    (hK : ∀ k, CubeDegree.qDegree (e (Sum.inl k)) = CubeDegree.qDegree (e (Sum.inr (Sum.inl k))))
    (hK' : ∀ k, CubeDegree.qDegree (e' (Sum.inl k)) =
      CubeDegree.qDegree (e' (Sum.inr (Sum.inl k))))
    (hW : ∀ w, CubeDegree.qDegree (e' (Sum.inr (Sum.inr w))) =
      CubeDegree.qDegree (e (Sum.inr (Sum.inr w)))) :
    FilteredEquiv (leeDifferential D) (qFiltration D o) (leeDifferential D')
      (qFiltration D' o') := by
  classical
  have unit : ∀ z : ℤ, z * z = 1 → ∃ v : ℚˣ, (v : ℚ) = z ∧ ((v⁻¹ : ℚˣ) : ℚ) = z := by
    intro z hz
    have hz' : (z : ℚ) * z = 1 := by exact_mod_cast hz
    exact ⟨⟨z, z, hz', hz'⟩, rfl, rfl⟩
  choose εu hεu hεu' using fun k => unit (ε k) (hε1 k)
  choose εu' hεu1 hεu1' using fun k => unit (ε' k) (hε1' k)
  choose uu huu _ using fun w => unit (u w) (hu w)
  have hmono : ∀ {E : Diagram.PD} (hE : E.IsPlanar) (n : ℤ)
      (g g' : Σ s : E.State, E.Circle s → Bool),
      (Matrix.of fun x y : Σ s : E.State, E.Circle s → Bool =>
        (CubeCommutes.cubeIncidence E.circleOf (fun c => E.edgeOf (c, 0))
          (fun c => E.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)) g g' ≠ 0 →
      CubeDegree.qDegree g + n ≤ CubeDegree.qDegree g' + n := by
    intro E hE n g g' hne
    have hne' : CubeCommutes.cubeIncidence E.circleOf (fun c => E.edgeOf (c, 0))
        (fun c => E.edgeOf (c, 2)) leeMulCoeff leeComulCoeff g g' ≠ 0 := by
      intro h0
      apply hne
      simp [Matrix.of_apply, h0]
    have := (CubeDegree.qDegree_of_cubeIncidence_ne_zero E.circleOf (fun c => E.edgeOf (c, 0))
      (fun c => E.edgeOf (c, 2)) E.circleOf_surjective
      (CubeCommutes.mergeOrSplit_of_forall E.circleOf (fun c => E.edgeOf (c, 0))
        (fun c => E.edgeOf (c, 2)) (fun s c hs => hE.circleOf_merge_or_split s c hs))
      leeMulCoeff leeComulCoeff (by decide) (by decide) hne').2
    omega
  have key := filteredEquiv_of_two_matchings
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (h.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ (fun _ _ => rfl))
    (Matrix.of fun x y : Σ s : D'.State, D'.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D'.circleOf (fun c => D'.edgeOf (c, 0))
        (fun c => D'.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (h'.lee_mul_self leeMulCoeff leeComulCoeff (by decide) (by decide) _ (fun _ _ => rfl))
    e e' εu εu'
    (fun k k' => by
      rw [Matrix.of_apply, hε, hεu]
      split <;> simp)
    (fun k k' => by
      rw [Matrix.of_apply, hε', hεu1]
      split <;> simp)
    uu
    (fun w w' => by
      simp only [Matrix.of_apply, hεu', hεu1', huu]
      exact_mod_cast hB w w')
    (fun x => CubeDegree.qDegree x +
      (((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (fun x => CubeDegree.qDegree x +
      (((Finset.univ.filter fun c => D'.sign o' c = 1).card : ℤ) -
        2 * ((Finset.univ.filter fun c => D'.sign o' c = -1).card : ℤ)))
    (fun g g' hne => hmono h _ g g' hne) (fun g g' hne => hmono h' _ g g' hne)
    (fun k => by rw [hK]) (fun k => by rw [hK'])
    (fun w => by rw [hW, hpos, hneg])
  exact ((filteredEquiv_cube o h).symm.trans key).trans (filteredEquiv_cube o' h')

/-- The Lee homology of a planar diagram with one component has dimension two. -/
theorem finrank_leeHomology_of_numComponents_eq_one (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    Module.finrank ℚ (LeeHomology D) = 2 := by
  have key := finrank_lee_homology_of_isPlanar h leeMulCoeff leeComulCoeff (by decide) (by decide)
    (Matrix.of fun x y => (leeIncidence D x y : ℚ)) (fun _ _ => rfl)
  rw [h1, pow_one] at key
  exact key

/-- **The gradings of the Lee homology of a knot diagram.**  Let `D` be an oriented planar diagram
with one component.  Its Lee homology has two linearly independent classes of gradings `s_min`
and `s_max` for the filtration induced by the `q`-grading; moreover `s_max = s_min + 2`, both
numbers are odd, and `s = s_min + 1` is even. -/
theorem rasmussen_of_isPlanar (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    (∃ x y : LeeHomology D, LinearIndependent ℚ ![x, y] ∧
      HasGrading (leeFiltration D o) x (sMin D o) ∧ HasGrading (leeFiltration D o) y (sMax D o)) ∧
    sMax D o = sMin D o + 2 ∧ Odd (sMin D o) ∧ Odd (sMax D o) ∧
    rasmussenS D o = sMin D o + 1 ∧ Even (rasmussenS D o) := by
  have hFE := filteredEquiv_cube o h
  obtain ⟨Φ, hΦ⟩ := id hFE
  have hrank := (Φ.finrank_eq).trans (finrank_leeHomology_of_numComponents_eq_one h h1)
  obtain ⟨x, y, a, hli, hx, hy, hmin, hmax, hodd⟩ :=
    CubeDegree.grading_of_planar_lee h o h1 leeMulCoeff leeComulCoeff
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)).vecMulLinear
      (fun _ _ => rfl) hrank
  have hsmin : sMin D o = a := ((hFE.isLeast_iff a).1 hmin).csInf_eq
  have hsmax : sMax D o = a + 2 := ((hFE.isGreatest_iff (a + 2)).1 hmax).csSup_eq
  refine ⟨⟨Φ x, Φ y, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : LinearIndependent ℚ (Φ ∘ ![x, y]) := hli.map' Φ.toLinearMap Φ.ker
    have h3 : Φ ∘ ![x, y] = ![Φ x, Φ y] := by
      funext i
      fin_cases i <;> rfl
    rw [h3] at h2
    exact h2
  · rw [hsmin]
    exact ⟨(hΦ a x).1 hx.1, fun h3 => hx.2 ((hΦ (a + 1) x).2 h3)⟩
  · rw [hsmax]
    exact ⟨(hΦ (a + 2) y).1 hy.1, fun h3 => hy.2 ((hΦ (a + 2 + 1) y).2 h3)⟩
  · rw [hsmin, hsmax]
  · rw [hsmin]
    exact hodd
  · rw [hsmax]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  · unfold rasmussenS
    rw [hsmax, hsmin]
    ring
  · unfold rasmussenS
    rw [hsmax]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩

/-- **Lee homology of a planar knot diagram.**  Let `D` be an oriented planar diagram with one
component.  Its Lee homology is isomorphic to `ℚ ⊕ ℚ` and has a basis of two classes of gradings
`s_min` and `s_max` for the filtration induced by the `q`-grading; moreover `s_max = s_min + 2`,
both numbers are odd, and `s = s_min + 1` is even. -/
theorem leeHomology_of_isPlanar (h : D.IsPlanar) (h1 : D.numComponentsB = 1) :
    Nonempty (LeeHomology D ≃ₗ[ℚ] ℚ × ℚ) ∧
      (∃ b : Module.Basis (Fin 2) ℚ (LeeHomology D),
        HasGrading (leeFiltration D o) (b 0) (sMin D o) ∧
          HasGrading (leeFiltration D o) (b 1) (sMax D o)) ∧
      sMax D o = sMin D o + 2 ∧ Odd (sMin D o) ∧ Odd (sMax D o) ∧
      rasmussenS D o = sMin D o + 1 ∧ Even (rasmussenS D o) := by
  obtain ⟨⟨x, y, hli, hx, hy⟩, hrest⟩ := rasmussen_of_isPlanar o h h1
  have hrank := finrank_leeHomology_of_numComponents_eq_one h h1
  let b : Module.Basis (Fin 2) ℚ (LeeHomology D) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [hrank]; rfl)
  have hb : ∀ i, b i = ![x, y] i := fun i => by
    simp [b]
  refine ⟨⟨b.equivFun.trans (LinearEquiv.finTwoArrow ℚ ℚ)⟩, ⟨b, ?_, ?_⟩, hrest⟩
  · rw [hb 0]
    exact hx
  · rw [hb 1]
    exact hy

end KhovanovB
