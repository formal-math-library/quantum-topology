/-
Massey products on the closure against loops, and the product of two classes in level one.
-/
import Canon.Lemmas.Braid.PlatExterior.Homology
import Canon.Lemmas.AlgebraicTopology.CupIntersection
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.HomologyCylinder.MasseyDetermined
import Canon.Lemmas.HomologyCylinder.PlatRealisation
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Lemmas.SingularCohomology.One

/-!
# Massey products against loops, and the first Johnson homomorphism

The intersection number of an element of a product of length `k + 1` with a loop is minus a corner
value of a system on the surface at the difference of the two images of the loop.  For two classes,
a cylinder `M` in level one, `a ∈ ⟨u, v⟩` and a loop `g` with `τ₁(g) = [x, y]` this makes the
intersection number `a · g` equal to `u(y) v(x) - u(x) v(y)`.

## Main results

* `AlgebraicTopology.Massey.apply_of_mk_eq_commutator`: the corner at a commutator.
* `HomologyCylinder.exists_system_intersection_eq_neg_apply`: the general formula.
* `HomologyCylinder.intersection_masseySet_two`: the formula for two classes.
-/

open CategoryTheory AlgebraicTopology TopManifold Set
open AlgebraicTopology.Massey (IsSystem cupSum)
open scoped commutatorElement TensorProduct

noncomputable section

namespace AlgebraicTopology.Massey

variable {X : Type} [TopologicalSpace X] {x₀ : X} {B : ℕ → ℕ → singularCochain X ℤ 1}

/-- The corner of a complete system of length two at a loop congruent to a commutator. -/
theorem apply_of_mk_eq_commutator (hB : IsSystem 2 2 B) (p q δ : Path x₀ x₀)
    (h : (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) :
        FundamentalGroup X x₀ ⧸ (⊤ : Subgroup (FundamentalGroup X x₀)).lowerCentralSeries 2) =
      QuotientGroup.mk ⁅FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)⁆) :
    B 0 2 (Hurewicz.pathSimplex δ) =
      B 0 1 (Hurewicz.pathSimplex p) * B 1 2 (Hurewicz.pathSimplex q) -
        B 0 1 (Hurewicz.pathSimplex q) * B 1 2 (Hurewicz.pathSimplex p) := by
  set cls : Path x₀ x₀ → FundamentalGroup X x₀ :=
    fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) with hcls
  have htrans : ∀ γ γ' : Path x₀ x₀, cls (γ.trans γ') = cls γ' * cls γ := fun _ _ => rfl
  have htwo : ∀ γ γ' : Path x₀ x₀, B 0 2 (Hurewicz.pathSimplex (γ.trans γ')) =
      B 0 2 (Hurewicz.pathSimplex γ) + B 0 2 (Hurewicz.pathSimplex γ') -
        B 0 1 (Hurewicz.pathSimplex γ) * B 1 2 (Hurewicz.pathSimplex γ') := fun γ γ' => by
    rw [apply_trans hB γ γ' two_pos le_rfl, show Finset.Ioo 0 2 = {1} from rfl,
      Finset.sum_singleton]
  have hmem : cls δ ∈ (⊤ : Subgroup (FundamentalGroup X x₀)).lowerCentralSeries 1 := by
    have h1 := Subgroup.lowerCentralSeries_antitone _ one_le_two (QuotientGroup.eq.1 h)
    refine (Subgroup.inv_mem_iff _).1 ((Subgroup.mul_mem_cancel_right _ ?_).1 h1)
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hzero : B 1 2 (Hurewicz.pathSimplex δ) = 0 :=
    apply_eq_zero_of_mem_lowerCentralSeries hB δ hmem one_lt_two le_rfl le_rfl
  have heq := apply_eq_of_quotient_eq hB ((p.trans q).trans δ) (q.trans p) (by
    change (QuotientGroup.mk (cls ((p.trans q).trans δ)) : _ ⧸ _) =
      QuotientGroup.mk (cls (q.trans p))
    rw [htrans, htrans, htrans, QuotientGroup.mk_mul, h, ← QuotientGroup.mk_mul,
      commutatorElement_def]
    congr 1
    simp only [hcls]
    group) (two_pos) le_rfl
  rw [htwo, htwo, htwo, hzero] at heq
  linarith

end AlgebraicTopology.Massey

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- **The intersection number with a Massey product is a corner value.**  For a product of length
`k + 1` of a cylinder acting trivially on `H`, and a loop `γ` whose two images differ modulo the
term `k + 1` by a loop `δ` in the term `k`, the intersection number is minus the corner value at
`δ` of a complete system on the surface with the given classes next to the diagonal. -/
theorem exists_system_intersection_eq_neg_apply (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (k + 1) → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)}
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet u)
    (γ δ : Path S.basepoint S.basepoint)
    (hδ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (h : (QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (k + 1)))
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ (k + 1))
        (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) :
    ∃ B : ℕ → ℕ → singularCochain S.carrier ℤ 1, IsSystem (k + 1) (k + 1) B ∧
      (∀ (i : Fin (k + 1)) (η : Path S.basepoint S.basepoint),
        B i (i + 1) (Hurewicz.pathSimplex η) =
          u i (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)))) ∧
      ω a (S.homologyClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        -B 0 (k + 1) (Hurewicz.pathSimplex δ) := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨U, m, w, hUu, ⟨A₀, hbase, heq, β, hβ, rfl⟩, hw, hx⟩ := ha
  have hA₀ : IsSystem (k + 1) k A₀ := fun i j hij hj hji => by
    rcases Nat.lt_or_ge (i + 1) j with h' | h'
    · exact heq i j h' hj (by omega)
    · obtain rfl : j = i + 1 := by omega
      obtain ⟨φ, hφ, -⟩ := hbase ⟨i, hj⟩
      rw [← show (φ : singularCochain M.Closure ℤ 1) = A₀ i (i + 1) from hφ,
        mem_singularCocycles_iff.1 φ.2, Massey.cupSum_self_succ]
  obtain ⟨A, hA, hAc, hAa⟩ := exists_completion b.repr.symm hA₀
  refine ⟨_, hA.map M.minus, fun i η => ?_, ?_⟩
  · obtain ⟨φ, hφ, hφU⟩ := hbase i
    rw [hAa _ _ (by have := i.isLt; omega), singularCochainMap_minus_toClosure, ← hφ,
      ← kronecker_closurePlus, hφU]
    exact hUu i _
  obtain ⟨μ, hμ, hform⟩ := hω
  obtain ⟨hμS, hμc⟩ := Surface.OneBoundary.IsFundamentalChain.spec S hμ
  obtain ⟨hcyc, hcl⟩ := M.eq_neg_closurePlus_of_isCapProduct hμS hμc β
    (show _ = singularCochainMap ℤ ℤ 2 M.toClosure (β : singularCochain M.Closure ℤ 2) from
      hAc.trans (congrArg _ hβ.symm)) hw hx
  set ξ := M.endDifference (A 0 (k + 1))
  have hξ : singularCoboundary ℤ S.carrier ℤ 1 ξ = 0 := M.singularCoboundary_endDifference hAc
  have hξrel : ξ ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 :=
    mem_relativeCocycles_iff.2 ⟨M.endDifference_restrict_boundary _, hξ⟩
  obtain ⟨α, η, hα, hη, ha', hb', hab⟩ := hform a (S.homologyClass
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  have hinj := (M.closurePlus_bijective h1).1
  have hneg := hinj (hcl.trans (map_neg M.closurePlus _).symm)
  rw [hab, linearCombination_cochainCup_eq_of_cycleClass_eq hα hη (neg_mem hξrel) hη hμS hμS rfl
    (ha'.symm.trans (hneg.trans ?_)) rfl,
    cochainCup_eq_cochainCupAux, ← linearCombination_capChain_eq_cochainCupAux]
  · obtain ⟨hz, hzc⟩ := Hurewicz.cycleClass_single_pathSimplex γ
    rw [linearCombination_eq_of_cycleClass_eq (c' := Finsupp.single (Hurewicz.pathSimplex γ) 1)
      (by rw [map_neg, hξ, neg_zero]) (singularChainBoundary_capChain_relative hη hμS) hz
      (hb'.symm.trans hzc.symm), Finsupp.linearCombination_single, one_smul, Pi.neg_apply]
    exact congrArg Neg.neg (endDifference_apply_eq hA γ δ hδ h)
  · rw [capChain_neg_left, map_neg,
      cycleClass_neg ℤ 1 _ (isCycle_singularChainLinearEquivFinsupp_symm _ hcyc)]
    rfl

/-- **The product of two classes in level one is the contraction of the Johnson
homomorphism**, with the sign. -/
theorem intersection_masseySet_two (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 1)}
    (hτ : S.IsJohnsonPair M.piMinus M.piPlus 1 τ)
    {u v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ}
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet ![u, v])
    {c x y : FundamentalGroup S.carrier S.basepoint}
    (hc : (τ (S.homologyClass c)).toMul.1 = QuotientGroup.mk ⁅x, y⁆) :
    ω a (S.homologyClass c) = u (S.homologyClass y) * v (S.homologyClass x) -
      u (S.homologyClass x) * v (S.homologyClass y) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective y
  obtain ⟨d, hd, hdc⟩ := (τ (S.homologyClass
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).toMul.2
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  have hτγ := hτ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [← hdc] at hτγ
  obtain ⟨B, hB, hval, hω'⟩ :=
    M.exists_system_intersection_eq_neg_apply h1 hω le_rfl ha γ δ hd hτγ
  rw [hω', Massey.apply_of_mk_eq_commutator hB p q δ (hdc.trans hc), neg_sub]
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (hval 0 q) (hval 1 p))
    (congrArg₂ (· * ·) (hval 0 p) (hval 1 q))

end HomologyCylinder

end
