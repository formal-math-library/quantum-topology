/-
The intersection form of a surface with one boundary circle in the coordinates of a basis.
-/
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The intersection form in coordinates

Let the boundary circle of an oriented surface with one boundary circle be run once in the direction
of the orientation, and let it be the surface relator in a free basis of the fundamental group.
Then the intersection number of two loops is the symplectic product of their coordinates.

## Main results

* `Surface.symplecticSum_eq_of_rows`: the rows of a symplectic matrix are a symplectic basis.
* `Surface.OneBoundary.exists_isIntersectionForm_coordinates`: the form in coordinates.
* `Surface.OneBoundary.isIntersectionForm_iff_forall_cocycles`: the form by its values on the
  classes dual to relative cocycles.
-/

open AlgebraicTopology CategoryTheory Matrix Opposite Set Simplicial TopManifold

noncomputable section

namespace Surface

variable {g : ℕ}

/-- The symplectic product by the standard matrix. -/
theorem dotProduct_J_mulVec (v w : Fin g ⊕ Fin g → ℤ) :
    v ⬝ᵥ J (Fin g) ℤ *ᵥ w = -symplecticSum v w := by
  obtain ⟨v1, v2, rfl⟩ : ∃ v1 v2, v = Sum.elim v1 v2 := ⟨v ∘ Sum.inl, v ∘ Sum.inr, by simp⟩
  obtain ⟨w1, w2, rfl⟩ : ∃ w1 w2, w = Sum.elim w1 w2 := ⟨w ∘ Sum.inl, w ∘ Sum.inr, by simp⟩
  rw [J, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [symplecticSum, dotProduct, neg_mulVec]
  ring

/-- The entries of the standard matrix are the products of unit vectors. -/
theorem J_apply (i j : Fin g ⊕ Fin g) :
    J (Fin g) ℤ i j = -symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  rw [← dotProduct_J_mulVec, single_one_dotProduct, mulVec_single_one, col_apply]

/-- The symplectic product by its values on unit vectors. -/
theorem symplecticSum_eq_sum (v w : Fin g ⊕ Fin g → ℤ) : symplecticSum v w =
    ∑ i, ∑ j, v i * (w j * symplecticSum (Pi.single i 1) (Pi.single j 1)) := by
  rw [← neg_inj, ← dotProduct_J_mulVec]
  simp only [dotProduct, mulVec, J_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If the columns of a matrix are a symplectic basis, then so are the rows. -/
theorem symplecticSum_eq_of_rows {a : Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ}
    (h : ∀ x y, symplecticSum (Pi.single x 1) (Pi.single y 1) =
      symplecticSum (fun j => a j x) fun j => a j y) (i j : Fin g ⊕ Fin g) :
    symplecticSum (a i) (a j) = symplecticSum (Pi.single i 1) (Pi.single j 1) := by
  have hM : of a ∈ symplecticGroup (Fin g) ℤ := by
    rw [SymplecticGroup.mem_iff']
    ext x y
    rw [mul_mul_apply, dotProduct_J_mulVec, J_apply, h]
    rfl
  have := congrFun (congrFun (SymplecticGroup.mem_iff.1 hM) i) j
  rw [mul_mul_apply, dotProduct_J_mulVec, J_apply, neg_inj] at this
  exact this

/-- The coordinates of a loop in a free basis of the fundamental group. -/
def coordinates {P : Type*} [Group P] (ε : P ≃* FreeGroup (Fin g ⊕ Fin g)) (x : P)
    (j : Fin g ⊕ Fin g) : ℤ :=
  Multiplicative.toAdd (valueHom ε (Pi.single j 1) x)

/-- Where the second homology vanishes, the relative class of a chain is fixed by its boundary. -/
theorem relChainClass_eq_of_boundary_eq {X : Type} [TopologicalSpace X] {S : Set X}
    (h2 : Subsingleton ((singularChainComplexB ℤ X).homology 2)) {w w' : singularChain X 2}
    (h : singularChainBoundary X 2 w = singularChainBoundary X 2 w')
    (hS : singularChainBoundary X 2 w ∈ singularChainsIn X S 1) :
    relChainClass S 2 w = relChainClass S 2 w' := by
  obtain ⟨t, ht⟩ := (cycleClass_symm_eq_iff (w' - w) 0 (by rw [map_sub, h, sub_self])
    (map_zero _)).1 (Subsingleton.elim _ _)
  exact relChainClass_eq_of_homologousRel hS ⟨t, 0, zero_mem _, ht⟩

namespace OneBoundary

/-- **The intersection form in coordinates.**  If the boundary of the fundamental class is a circle
run once forward, which is the surface relator in a free basis, then the intersection number of two
loops is the symplectic product of their coordinates. -/
theorem exists_isIntersectionForm_coordinates (S : OneBoundary g) {γ : C(Circle, S.carrier)}
    (hγ : Function.Injective γ) (hrange : range γ = S.boundary) (hx : γ 1 = S.basepoint)
    (ε : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (hε : ε (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    {w : singularChain S.carrier 2}
    (hw : singularChainBoundary S.carrier 2 w =
      Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1)
    (hz : relChainClass S.boundary 2 w = S.fundamentalClass) :
    ∃ Q, S.IsIntersectionForm Q ∧ ∀ x y, Q (S.homologyClass x) (S.homologyClass y) =
      symplecticSum (coordinates ε x) (coordinates ε y) := by
  obtain ⟨Q, k, hk, hQ, hval, -, w', hw', hcl⟩ :=
    S.exists_isIntersectionForm_symplectic hγ hrange hx ε hε
  have hS : singularChainBoundary S.carrier 2 w ∈ singularChainsIn S.carrier S.boundary 1 := by
    classical
    rw [hw, ← hrange]
    refine (mem_singularChainsIn_iff _).2 fun s hs t => ?_
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs)]
    exact ⟨_, rfl⟩
  have hw1 : relChainClass S.boundary 2 w = relChainClass S.boundary 2 w' :=
    relChainClass_eq_of_boundary_eq S.subsingleton_homology_two (hw.trans hw'.symm) hS
  rw [← hw1, hz] at hcl
  have hk1 : k = 1 := by
    rcases mul_self_eq_one_iff.1 hk with h | h
    · exact h
    · have h3 : S.fundamentalClass = (3 : ℤ) • S.fundamentalClass := by
        rw [h, neg_one_zsmul] at hcl
        have h2 : S.fundamentalClass + S.fundamentalClass = 0 := by
          nth_rw 2 [hcl]
          exact add_neg_cancel _
        rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul, h2, zero_add]
      exact absurd (S.mul_self_eq_one_of_fundamentalClass_eq_zsmul h3) (by norm_num)
  have hsum : ∀ x, S.homologyClass x = ∑ j, coordinates ε x j •
      S.homologyClass (ε.symm (FreeGroup.of j)) := loopClass_eq_sum_valueHom ε
  refine ⟨Q, hQ, fun x y => ?_⟩
  rw [symplecticSum_eq_sum, hsum x, hsum y, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, LinearMap.smul_apply, hval, hk1, one_mul, smul_eq_mul, smul_eq_mul]
  ring

section Cocycles

variable (S : OneBoundary g) {w : singularChain S.carrier 2}

/-- A chain whose relative class is the fundamental class is a fundamental chain. -/
theorem isFundamentalChain_of_relChainClass
    (hw : singularChainBoundary S.carrier 2 w ∈ singularChainsIn S.carrier S.boundary 1)
    (hz : relChainClass S.boundary 2 w = S.fundamentalClass) : S.IsFundamentalChain w := by
  refine ⟨((singularChainMap ℤ (toUniv S.carrier)).f 2).hom
    ((singularChainLinearEquivFinsupp ℤ S.carrier 2).symm w), isCycle_toRelativeChain hw, hz, ?_⟩
  rw [singularChainMap_symm_apply, LinearEquiv.apply_symm_apply]
  show singularChainPush 2 ((ContinuousMap.id S.carrier).restrict univ)
    (singularChainPush 2 (toUniv S.carrier) w) = w
  rw [← singularChainPush_comp]
  exact Finsupp.mapDomain_id

/-- **Lefschetz duality**: every class is the cap product of a relative cocycle with a fundamental
chain. -/
theorem exists_cycleClass_capChain_eq
    (hw : singularChainBoundary S.carrier 2 w ∈ singularChainsIn S.carrier S.boundary 1)
    (hz : relChainClass S.boundary 2 w = S.fundamentalClass)
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    ∃ α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1,
      a = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α w)) := by
  have := S.isOfType.t2Space
  have := S.isOfType.pathConnectedSpace
  obtain ⟨γ, hx, e, hγ, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨k, A, -, -, hA⟩ := exists_dual_cocycles γ hγ hx S.subsingleton_homology_two e he
    (μ := w) (hrange ▸ hw) fun j v hv hrel => by
      rw [hrange] at hv hrel
      exact S.mul_self_eq_one_of_fundamentalClass_eq_zsmul (hz ▸ hrel)
  obtain ⟨x, rfl⟩ := S.homologyClass_surjective a
  exact ⟨A (coordinates e x), hrange ▸ (hA _).1,
    (loopClass_eq_sum_valueHom e x).trans (hA _).2.1.symm⟩

/-- The intersection form by its values on the classes dual to relative cocycles, for one
fundamental chain. -/
theorem isIntersectionForm_iff_forall_cocycles
    (hw : singularChainBoundary S.carrier 2 w ∈ singularChainsIn S.carrier S.boundary 1)
    (hz : relChainClass S.boundary 2 w = S.fundamentalClass)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) :
    S.IsIntersectionForm ω ↔ ∀ α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1,
      ∀ β ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1,
      ω (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α w)))
        (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β w))) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) w := by
  have hf := S.isFundamentalChain_of_relChainClass hw hz
  refine ⟨fun h α hα β hβ => h.apply_cup hf hα hβ, fun h => ⟨w, hf, fun a b => ?_⟩⟩
  obtain ⟨α, hα, rfl⟩ := S.exists_cycleClass_capChain_eq hw hz a
  obtain ⟨β, hβ, rfl⟩ := S.exists_cycleClass_capChain_eq hw hz b
  exact ⟨α, β, hα, hβ, rfl, rfl, h α hα β hβ⟩

end Cocycles

end OneBoundary

end Surface

end
