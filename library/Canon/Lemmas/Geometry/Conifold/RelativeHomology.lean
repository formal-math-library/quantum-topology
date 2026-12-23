import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SphereDiscPair
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Topology.LowSpheres

/-!
# The second relative homology of the resolved conifold modulo a solid torus

The resolved conifold retracts on its zero section, a two-sphere, by scaling the fibres, and a
solid torus retracts on a circle.  By the exact sequence of the pair the second relative homology
is free on the zero section and on a class bounded by the core of the solid torus.

## Main results

* `ConifoldTransition.isGeneratedBySphereAndDisc_of_homology`: the algebra of the exact sequence.
* `ConifoldTransition.isGeneratedBySphereAndDisc_of_isEmbedding`: the case of the resolved
  conifold and an embedded `S¹ × ℂ`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace ConifoldTransition

universe u

/-- If `H₁(X) = 0`, `H₂(P) → H₂(X)` is bijective with `H₂(P)` infinite cyclic, `H₁(L)` is
infinite cyclic and `H₂(L) = 0`, then `H₂(X, L)` is free on the image of a generator of `H₂(P)`
and a class whose boundary generates `H₁(L)`. -/
theorem isGeneratedBySphereAndDisc_of_homology {M : Type u} [TopologicalSpace M] (X P L : Set M)
    (hP : P ⊆ X) (hL : L ⊆ X) (hX : Subsingleton ((singularChainComplexB ℤ ↥X).homology 1))
    (hPX : Function.Bijective (inclusionHomologyMap ℤ X P hP 2).hom)
    (φ : (singularChainComplexB ℤ ↥P).homology 2 ≃ₗ[ℤ] ℤ)
    (hL2 : Subsingleton ((singularChainComplexB ℤ ↥L).homology 2))
    (ψ : (singularChainComplexB ℤ ↥L).homology 1 ≃ₗ[ℤ] ℤ) :
    IsGeneratedBySphereAndDisc X P L hP hL :=
  relativeHomology.exists_sphere_disc X P L hP hL hX hPX φ hL2 ψ

/-- A point of the resolved conifold stays in it when its matrix is scaled. -/
theorem scale_mem_resolvedConifold {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) (t : ℝ) : (x.1, t • x.2) ∈ resolvedConifold := by
  refine ⟨hx.1, ?_⟩
  show lineProjection x.1 * Matrix.of (t • x.2) = Matrix.of (t • x.2)
  rw [show Matrix.of (t • x.2) = t • Matrix.of x.2 from rfl, Matrix.mul_smul, hx.2]

/-- The origin of the fibre through a point of the resolved conifold lies on the zero section. -/
theorem origin_mem_zeroSection {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) : ((x.1, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ zeroSection := by
  have h := scale_mem_resolvedConifold hx 0
  rw [zero_smul] at h
  exact ⟨h, rfl⟩

/-- The inclusion of the zero section in the resolved conifold is a homotopy equivalence, the
inverse sending a point to the origin of its fibre. -/
def zeroSectionHomotopyEquiv (hP : zeroSection ⊆ resolvedConifold) :
    ContinuousMap.HomotopyEquiv ↥zeroSection ↥resolvedConifold where
  toFun := restrictPair (ContinuousMap.id _) (fun _ hx => hP hx)
  invFun :=
    ⟨fun x => ⟨(x.1.1, 0), origin_mem_zeroSection x.2⟩,
      (continuous_subtype_val.fst.prodMk continuous_const).subtype_mk
        fun x => origin_mem_zeroSection x.2⟩
  left_inv := by
    refine ⟨(ContinuousMap.Homotopy.refl _).cast (ContinuousMap.ext fun x => ?_) rfl⟩
    exact Subtype.ext (Prod.ext rfl x.2.2)
  right_inv :=
    ⟨{ toFun := fun p => ⟨(p.2.1.1, (p.1 : ℝ) • p.2.1.2), scale_mem_resolvedConifold p.2.2 _⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x => Subtype.ext (Prod.ext rfl (by simp [restrictPair]; rfl))
       map_one_left := fun x => Subtype.ext (Prod.ext rfl (by simp)) }⟩

/-- The zero section of the resolved conifold is the unit sphere of `ℝ³`. -/
def zeroSectionHomeomorphSphere :
    ↥zeroSection ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 where
  toFun x := ⟨WithLp.toLp 2 x.1.1, by
    have h := x.2.1.1
    simp [dotProduct, Fin.sum_univ_three] at h
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq, h]⟩
  invFun y := ⟨(WithLp.ofLp y.1, 0), ⟨by
    have h := EuclideanSpace.norm_sq_eq y.1
    rw [mem_sphere_zero_iff_norm.1 y.2] at h
    simp [Fin.sum_univ_three, sq] at h
    simp [dotProduct, Fin.sum_univ_three, ← h], by
      rw [show Matrix.of (0 : Fin 2 → Fin 2 → ℂ) = 0 from rfl, Matrix.mul_zero]⟩, rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.2.symm)
  right_inv y := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The solid torus `S¹ × ℂ` is homotopy equivalent to the unit circle of `ℝ²`. -/
theorem nonempty_homotopyEquiv_circle_prod_complex :
    Nonempty (ContinuousMap.HomotopyEquiv (Circle × ℂ)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv ℂ PUnit.{1}
  exact ⟨(((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr e).trans
    (Homeomorph.prodPUnit Circle).toHomotopyEquiv).trans
      Circle.homeomorphSphere.toHomotopyEquiv⟩

/-- The second relative homology of the resolved conifold modulo an embedded `S¹ × ℂ` is free on
the zero section and a class bounded by the core circle. -/
theorem isGeneratedBySphereAndDisc_of_isEmbedding
    (j : Circle × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (hj : Topology.IsEmbedding j)
    (hP : zeroSection ⊆ resolvedConifold) (hL : Set.range j ⊆ resolvedConifold) :
    IsGeneratedBySphereAndDisc resolvedConifold zeroSection (Set.range j) hP hL := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  let down : C ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let eX := zeroSectionHomotopyEquiv hP
  let eP := zeroSectionHomeomorphSphere.toHomotopyEquiv
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_circle_prod_complex
  let eL := hj.toHomeomorph.symm.toHomotopyEquiv.trans e₁
  obtain ⟨φ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 2) two_ne_zero
  obtain ⟨ψ⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  refine isGeneratedBySphereAndDisc_of_homology _ _ _ hP hL ?_ ?_
    (((singularHomologyLinearEquivOfHomotopyEquiv C 2 eP).trans φ).trans down) ?_
    (((singularHomologyLinearEquivOfHomotopyEquiv C 1 eL).trans ψ).trans down)
  · have := subsingleton_singularHomology_sphere (M := C) (d := 2) one_ne_zero (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv C 1
      (eX.symm.trans eP)).toEquiv.subsingleton
  · exact (singularHomologyLinearEquivOfHomotopyEquiv C 2 eX).bijective
  · have := subsingleton_singularHomology_sphere (M := C) (d := 1) two_ne_zero (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv C 2 eL).toEquiv.subsingleton

end ConifoldTransition
