/-
The graded Euler characteristic and the finiteness of odd Khovanov homology.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Khovanov.Odd.Homology
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Khovanov.Odd.GradedBasis
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Diagram.Presents

/-!
# The Euler characteristic of the odd complex

The odd chain groups have the ranks of the even ones, so as soon as the differential squares to
zero the alternating sum of the ranks of the homology is the Khovanov state sum, the
unnormalized Jones polynomial of the diagram.
-/

open scoped Manifold LaurentPolynomial

namespace KhovanovOdd

open Module Diagram OddKhovanov KhovanovB

variable {D : PD}

/-- The chain group over `ℤ` is finitely generated. -/
theorem finite_chainGroup (D : PD) : Module.Finite ℤ (∀ s, CircleExterior ℤ D s) :=
  Module.Finite.of_basis (chainBasis ℤ D)

/-- Every odd Khovanov group over `ℤ` is finitely generated. -/
theorem finite_homology (o : D.Orientation) (a : Arrows D) (ε : OddKhovanov.Edge D → ℤˣ)
    (i j : ℤ) : Module.Finite ℤ (OddKhovanov.homology ℤ D o a ε i j) := by
  have := finite_chainGroup D
  have hN : IsNoetherian ℤ (∀ s, CircleExterior ℤ D s) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have : Module.Finite ℤ ↥(LinearMap.ker (OddKhovanov.differential ℤ a ε) ⊓
      chainPiece ℤ D o i j) := Module.Finite.iff_fg.2 (hN.noetherian _)
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- Only finitely many odd Khovanov groups are non-zero. -/
theorem finite_setOf_nontrivial_homology {R : Type*} [CommRing R] (o : D.Orientation)
    (a : Arrows D) (ε : OddKhovanov.Edge D → ℤˣ) :
    {p : ℤ × ℤ | Nontrivial (OddKhovanov.homology R D o a ε p.1 p.2)}.Finite := by
  refine (Set.finite_range fun x : EnhancedState D =>
    (x.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ),
      x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card)).subset ?_
  intro p hp
  by_contra hx
  have hbot : chainPiece R D o p.1 p.2 = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [mem_chainPiece_iff] at hf
    rw [Submodule.mem_bot]
    refine (chainBasis R D).ext_elem_iff.2 fun x => ?_
    rw [map_zero, Finsupp.zero_apply]
    by_contra hne
    obtain ⟨h1, h2⟩ := hf x hne
    exact hx ⟨x, Prod.ext (by simp only; omega) (by simp only; omega)⟩
  have hp' : Nontrivial (OddKhovanov.homology R D o a ε p.1 p.2) := hp
  refine not_subsingleton_iff_nontrivial.2 hp' ?_
  unfold OddKhovanov.homology
  have : Subsingleton ↥(LinearMap.ker (OddKhovanov.differential R a ε) ⊓
      chainPiece R D o p.1 p.2) := by
    rw [hbot, inf_bot_eq]
    infer_instance
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The rank of an odd Khovanov group depends only on the values of its two indices. -/
theorem finrank_homology_congr (o : D.Orientation) (a : Arrows D)
    (ε : OddKhovanov.Edge D → ℤˣ) {i i' j j' : ℤ} (hi : i = i') (hj : j = j') :
    finrank ℤ (OddKhovanov.homology ℤ D o a ε i j) =
      finrank ℤ (OddKhovanov.homology ℤ D o a ε i' j') := by
  subst hi hj
  rfl

/-- **The graded Euler characteristic of odd Khovanov homology** is the unnormalized Jones
polynomial of the diagram, as soon as the differential squares to zero. -/
theorem gradedEulerChar_homology (o : D.Orientation) (a : Arrows D)
    (ε : OddKhovanov.Edge D → ℤˣ)
    (hdd : OddKhovanov.differential ℤ a ε ∘ₗ OddKhovanov.differential ℤ a ε = 0) :
    (Module.gradedEulerChar ℤ fun i j => OddKhovanov.homology ℤ D o a ε i j) =
      LinkPoly.unnormalizedJones D o := by
  classical
  set m : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hm
  set q : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) with hq
  have key := finsum_negOnePow_finrank_subquotient_of_basis (chainBasis ℤ D)
    (OddKhovanov.differential ℤ a ε)
    (fun x => (x.height - m, x.qDegree + q - 2 * m)) (chainPiece ℤ D o)
    (fun i j f => by
      rw [mem_chainPiece_iff]
      refine forall₂_congr fun x _ => ?_
      rw [Prod.ext_iff]
      simp only [← hm, ← hq]
      omega)
    (fun _ _ f _ => LinearMap.congr_fun hdd f)
    (fun i j f hf => map_differential_chainPiece_le o a ε i j ⟨f, hf, rfl⟩) 0 0
    (fun j => (LaurentPolynomial.T j : ℤ[T;T⁻¹]))
  have hlhs : (Module.gradedEulerChar ℤ fun i j => OddKhovanov.homology ℤ D o a ε i j) =
      ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) *
        (finrank ℤ (OddKhovanov.homology ℤ D o a ε (p.1 + 0) (p.2 + 0)) : ℤ)) •
          (LaurentPolynomial.T p.2 : ℤ[T;T⁻¹]) := by
    unfold Module.gradedEulerChar
    refine finsum_congr fun p => ?_
    rw [finrank_homology_congr o a ε (add_zero p.1) (add_zero p.2)]
    rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine (hlhs.trans key).trans ?_
  rw [← PlanarCube.sum_states_eq_unnormalizedJones D o, ← PlanarCube.sum_enhancedStates D]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
  rw [KhovanovB.height_equivSigma, KhovanovB.qDegree_equivSigma]
  simp only [sub_zero, ← hm, ← hq]
  congr 2
  ring

/-- The unnormalized Jones polynomial is the same for any two diagrams of a link of the
3-sphere. -/
theorem unnormalizedJones_eq_of_isDiagramOfSphere {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) :
    LinkPoly.unnormalizedJones D o = LinkPoly.unnormalizedJones D' o' := by
  obtain ⟨L, hK, Dp, hpres, hdiag⟩ := hD
  obtain ⟨L', hK', hL'⟩ := hD'
  have h : D.IsDiagramOf o L' :=
    ⟨Dp, hpres, hdiag.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere_both hK hK')⟩
  exact LinkPoly.unnormalizedJones_eq_of_jones_eq h hL'
    fun _ => LinkPoly.jones_eq_of_isDiagramOf h hL'

end KhovanovOdd
