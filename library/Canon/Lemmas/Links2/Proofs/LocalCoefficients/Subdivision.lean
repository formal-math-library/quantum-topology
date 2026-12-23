import Canon.Lemmas.Links2.LocalCoefficients.Subdivision
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Lemmas.Links2.Proofs.Subdivision.AffineChains
import Canon.Lemmas.Links2.Proofs.Subdivision.Degenerate
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDuality

/-!
# Barycentric subdivision with coefficients in a system of rank one

A system of rank one is given in the proofs by a unit on each singular edge. The barycentric
subdivision of singular chains with these coefficients is the official one.

The homotopy from the identity to the subdivision is not the official one: it vanishes on points,
where the official one is the constant edge. The two agree up to degenerate simplices.

## Main results

* `Published2.Links.LocalCoefficients.chainEquiv_subdivide` and `totalSubdivide_eq`: the
  subdivisions agree, in one degree and in all degrees.
* `Published2.Links.LocalCoefficients.chainEquiv_homotopy_zero_ne`: the homotopies are different.
* `Published2.Links.LocalCoefficients.subdivisionHomotopy_sub_homotopy_mem` and
  `iteratedHomotopy_sub_totalHomotopy_mem`: they agree up to degenerate simplices.
-/

noncomputable section

open CategoryTheory
open Canon hiding subdivisionHomotopy

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (θ : EdgeTwist X R) {k n : ℕ}

open scoped Classical in
/-- The chain which an affine chain of the standard simplex gives along a singular simplex. -/
theorem chainEquiv_realize (σ : SingularSimplex X n) (c : AffineChains n k) :
    chainEquiv θ k (θ.realize σ k c) =
      alongChain (ofUnits (edgeTwistEquiv θ)) c (DFinsupp.single σ (1 : R)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
  | single w a =>
    rw [← Finsupp.smul_single_one w a, (θ.realize σ k).map_smul, map_zsmul, LinearMap.map_smul,
      LinearMap.smul_apply, EdgeTwist.realize_single, one_smul, map_smul, chainEquiv_single,
      alongChain_single]
    refine congrArg (a • ·) (Eq.trans ?_ (along_single (ofUnits (edgeTwistEquiv θ)) _ σ _).symm)
    refine (DFinsupp.single_smul _ _).symm.trans ?_
    refine congrArg (DFinsupp.single (σ.comp (affineSimplex w))) ?_
    refine congrArg (fun u : Rˣ => (u : R) * 1) ?_
    refine Eq.trans ?_ (unitAlong_unitsFunctor θ σ _ _).symm
    exact congrArg (θ.segment σ (simplexVertex 0)) (LinearChain.simplex_vertex _ w 0).symm

/-- The operators on chains given by an affine chain of the standard simplex agree. -/
theorem chainEquiv_extend (c : AffineChains n k) (x : TwistedChains X R n) :
    chainEquiv θ k (Finsupp.linearCombination R (fun σ => θ.realize σ k c) x) =
      alongChain (ofUnits (edgeTwistEquiv θ)) c (chainEquiv θ n x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← Finsupp.smul_single_one σ a, map_smul, map_smul, map_smul, map_smul,
      Finsupp.linearCombination_single, one_smul, chainEquiv_realize, chainEquiv_single]

/-- **Barycentric subdivision.**  The subdivision of singular chains given by the units on edges,
`EdgeTwist.subdivide`, is that of singular chains with coefficients in the system of rank one. -/
theorem chainEquiv_subdivide (x : TwistedChains X R k) :
    chainEquiv θ k (θ.subdivide k x) =
      subdivision (ofUnits (edgeTwistEquiv θ)) k (chainEquiv θ k x) := by
  rw [EdgeTwist.subdivide, chainEquiv_extend, AffineChains.subdivideAffine_eq]
  rfl

/-- Repeated barycentric subdivision. -/
theorem chainEquiv_subdivide_pow (r : ℕ) (x : TwistedChains X R k) :
    chainEquiv θ k ((θ.subdivide k ^ r) x) =
      (subdivision (ofUnits (edgeTwistEquiv θ)) k ^ r) (chainEquiv θ k x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, chainEquiv_subdivide, ih]

/-! ### The homotopy to barycentric subdivision -/

/-- The chains made of **degenerate simplices**, those that factor through a map of the standard
simplex onto one of its faces that sends two consecutive vertices to one. -/
def degenerateChains (L : Published2.LocalCoefficients.LocalSystem.{0, 0, 0} R X) (n : ℕ) :
    Submodule R (Chain L (n + 1)) where
  carrier := {x | ∀ τ, x τ ≠ 0 → ∃ (i : Fin (n + 1)) (ρ : C(stdSimplex ℝ (Fin (n + 1)), X)),
    ρ.comp (simplexMap i.predAbove) = τ}
  zero_mem' := fun τ h => absurd rfl h
  add_mem' := fun {x y} hx hy τ h => by
    by_cases h' : x τ = 0
    · refine hy τ fun h'' => h ?_
      rw [DFinsupp.add_apply, h', h'', add_zero]
    · exact hx τ h'
  smul_mem' := fun a x hx τ h => hx τ fun h' => h (by rw [DFinsupp.smul_apply, h', smul_zero])

/-- A linear chain of simplices with two equal consecutive vertices gives degenerate simplices. -/
theorem alongChain_mem_degenerateChains
    (L : Published2.LocalCoefficients.LocalSystem.{0, 0, 0} R X)
    {c : LinearChain (stdSimplex ℝ (Fin (n + 1))) (k + 1)}
    (hc : c ∈ Finsupp.supported ℤ ℤ {w | ∃ i : Fin (k + 1), w i.castSucc = w i.succ})
    (x : Chain L n) : alongChain L c x ∈ degenerateChains L k := by
  classical
  rw [alongChain, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun w hw => zsmul_mem ?_ _
  obtain ⟨i, hi⟩ := hc hw
  induction x using DFinsupp.induction with
  | h0 => rw [map_zero]; exact zero_mem _
  | ha σ a x _ _ hx =>
    rw [map_add, along_single]
    refine add_mem (fun τ hτ => ⟨i, σ.comp (LinearChain.simplex (convex_stdSimplex ℝ _)
      (w ∘ i.castSucc.succAbove)), ?_⟩) hx
    have h : (w ∘ i.castSucc.succAbove) ∘ i.predAbove = w := funext fun j => by
      obtain rfl | hj := eq_or_ne j i.castSucc
      · simp [hi]
      · exact congrArg w (Fin.succAbove_predAbove hj)
    have h1 := Subdivision.simplex_map (convex_stdSimplex ℝ _) (w ∘ i.castSucc.succAbove)
      i.predAbove
    rw [h] at h1
    refine (congrArg σ.comp h1).trans ?_
    by_contra h'
    exact hτ (DFinsupp.single_eq_of_ne (Ne.symm h'))

/-- **The homotopy to barycentric subdivision.**  For every chain the homotopy of the proofs,
`EdgeTwist.homotopy`, and the official one agree up to degenerate simplices. -/
theorem subdivisionHomotopy_sub_homotopy_mem (x : TwistedChains X R k) :
    subdivisionHomotopy (ofUnits (edgeTwistEquiv θ)) k (chainEquiv θ k x) -
      chainEquiv θ (k + 1) (θ.homotopy k x) ∈ degenerateChains (ofUnits (edgeTwistEquiv θ)) k := by
  rw [EdgeTwist.homotopy, chainEquiv_extend, subdivisionHomotopy, ← LinearMap.sub_apply, ← map_sub]
  refine alongChain_mem_degenerateChains _ (Subdivision.homotopy_sub_mem (convex_stdSimplex ℝ _)
    (T := Canon.subdivisionHomotopy k) rfl (fun k w => ?_) _) _
  rw [Canon.subdivisionHomotopy, Finsupp.linearCombination_single, one_smul,
    AffineChains.affineCone_eq, AffineChains.tupleBarycenter_eq, AffineChains.subdivideAffine_eq,
    AffineChains.affineBoundary_eq]

/-- The two homotopies are different: on a point of a nonempty space that of the proofs is zero, and
the official one is the constant edge. -/
theorem chainEquiv_homotopy_zero_ne [Nontrivial R] (σ : SingularSimplex X 0) :
    chainEquiv θ 1 (θ.homotopy 0 (Finsupp.single σ 1)) ≠
      subdivisionHomotopy (ofUnits (edgeTwistEquiv θ)) 0 (chainEquiv θ 0 (Finsupp.single σ 1)) := by
  classical
  intro h
  rw [EdgeTwist.homotopy, chainEquiv_extend, Canon.subdivisionHomotopy, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply, subdivisionHomotopy, LinearChain.subdivisionHomotopy,
    LinearChain.identity, Finsupp.linearCombination_single, one_smul, LinearChain.cone_single,
    alongChain_single, chainEquiv_single] at h
  have h' := DFinsupp.single_eq_zero.1
    ((along_single (ofUnits (edgeTwistEquiv θ)) _ σ (1 : R)).symm.trans h.symm)
  exact (unitAlong (edgeTwistEquiv θ) σ _ _).ne_zero ((mul_one _).symm.trans h')

/-- **The homotopy to repeated subdivision.**  For every chain the homotopy of the proofs,
`EdgeTwist.iterateHomotopy`, and the official one agree up to degenerate simplices. -/
theorem iteratedHomotopy_sub_iterateHomotopy_mem (r : ℕ) (x : TwistedChains X R k) :
    iteratedHomotopy (ofUnits (edgeTwistEquiv θ)) r k (chainEquiv θ k x) -
      chainEquiv θ (k + 1) (θ.iterateHomotopy k r x) ∈
        degenerateChains (ofUnits (edgeTwistEquiv θ)) k := by
  rw [EdgeTwist.iterateHomotopy, iteratedHomotopy, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← chainEquiv_subdivide_pow]
  exact subdivisionHomotopy_sub_homotopy_mem θ _

/-! ### Chains of all degrees -/

section Total

variable {W : Set X} (θ : EdgeTwist W R) (r : ℕ) (u : TotalChains W R)

/-- A simplex among the chains of all degrees. -/
private theorem single_eq_inclDegree (p : AnySimplex W) (a : R) :
    (Finsupp.single p a : TotalChains W R) = inclDegree p.1 (Finsupp.single p.2 a) :=
  (Finsupp.mapDomain_single (f := Sigma.mk p.1)).symm

/-- The subdivision of a chain of one degree among those of all degrees. -/
theorem totalSubdivide_inclDegree (c : TwistedChains W R k) :
    θ.totalSubdivide r (inclDegree k c) = inclDegree k ((θ.subdivide k ^ r) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← Finsupp.smul_single_one σ a]
    simp only [map_smul]
    congr 1
    simp [EdgeTwist.totalSubdivide, inclDegree]

/-- **Subdivision in all degrees.**  The repeated barycentric subdivision of chains of all degrees,
`EdgeTwist.totalSubdivide`, is in each degree the one of singular chains with coefficients in the
system of rank one. -/
theorem totalSubdivide_eq :
    chainEquiv θ k (degreePart k (θ.totalSubdivide r u)) =
      (subdivision (ofUnits (edgeTwistEquiv θ)) k ^ r) (chainEquiv θ k (degreePart k u)) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p a =>
    rw [single_eq_inclDegree, totalSubdivide_inclDegree]
    obtain rfl | hk := eq_or_ne p.1 k
    · rw [degreePart_inclDegree, degreePart_inclDegree, chainEquiv_subdivide_pow]
    · rw [degreePart_inclDegree_of_ne hk, degreePart_inclDegree_of_ne hk, map_zero, map_zero]

/-- The homotopy in all degrees has no part of degree zero. -/
theorem degreePart_totalHomotopy_zero : degreePart 0 (θ.totalHomotopy r u) = 0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p a =>
    rw [single_eq_inclDegree, EdgeTwist.totalHomotopy_inclDegree,
      degreePart_inclDegree_of_ne (Nat.succ_ne_zero _)]

/-- **The homotopy in all degrees.**  The homotopy to repeated subdivision on chains of all degrees,
`EdgeTwist.totalHomotopy`, and the official one for the system of rank one agree in each degree up
to degenerate simplices. -/
theorem iteratedHomotopy_sub_totalHomotopy_mem :
    iteratedHomotopy (ofUnits (edgeTwistEquiv θ)) r k (chainEquiv θ k (degreePart k u)) -
      chainEquiv θ (k + 1) (degreePart (k + 1) (θ.totalHomotopy r u)) ∈
        degenerateChains (ofUnits (edgeTwistEquiv θ)) k := by
  have h : degreePart (k + 1) (θ.totalHomotopy r u) = θ.iterateHomotopy k r (degreePart k u) := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single p a =>
      rw [single_eq_inclDegree, EdgeTwist.totalHomotopy_inclDegree]
      obtain rfl | hk := eq_or_ne p.1 k
      · rw [degreePart_inclDegree, degreePart_inclDegree]
      · rw [degreePart_inclDegree_of_ne hk,
          degreePart_inclDegree_of_ne (fun h => hk (Nat.succ_injective h)), map_zero]
  rw [h]
  exact iteratedHomotopy_sub_iterateHomotopy_mem θ r _

end Total

end Published2.Links.LocalCoefficients
