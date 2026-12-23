/-
The first map of the exact sequence of an equivalence of nilpotent quotients.
-/
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.NilpotentCycles
import Canon.Lemmas.FurtherTheorems.TreeLevel.MagnusLie
import Canon.Lemmas.FurtherTheorems.TreeLevel.MasseyUnique
import Canon.FurtherTheorems.Hurewicz
import Canon.FurtherTheorems.TreeLevel

/-!
# The map from second homology to a piece of the lower central series of a free group

Let `p : F → π = π₁(M)` induce an isomorphism `F / F_n ≅ π / π_n`.  The composite of
`H₂(M) → H₂(π) → H₂(π / π_n) ≅ H₂(F / F_n)` and Stallings' map to `F_n / F_{n+1}` is minus the
homomorphism that is given by labels of the edges of `M`.  For a free group `F` its values after the
cap product are given by Massey products.

## Main results

* `FurtherTheorems.TreeLevel.exists_hom_isHopfImage_iff`: the map `H₂(M) → H₂(π)`.
* `FurtherTheorems.TreeLevel.exists_hom_isStallingsImage_iff`: the map `H₂(F / F_n) → F_n / F_{n+1}`.
* `FurtherTheorems.TreeLevel.isLowerCentralImage_iff`: the composite and labels of the edges.
* `FurtherTheorems.TreeLevel.component_eq_sum_iff_isLowerCentralImage`: the formula by Massey products.
-/

open CategoryTheory Simplicial AlgebraicTopology groupHomology Hurewicz
open FurtherTheorems.EdgeLabel

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k : ℕ}

variable (F k) in
/-- **Stallings**: every class of the second homology of `F / F_n` has exactly one image in
`F_n / F_{n+1}`, and it depends additively on the class. -/
theorem exists_hom_isStallingsImage_iff :
    ∃ S : H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ) →+
        Additive (Group.lowerCentralPiece F k),
      ∀ z a, IsStallingsImage k z a ↔ a = S z := by
  have hs : ∀ g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k, QuotientGroup.mk g.out = g :=
    QuotientGroup.out_eq'
  obtain ⟨K, hK⟩ := exists_hom_of_mem fun t : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
    (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) => mk_defect_mem hs t.1 t.2
  have hπ : ∀ z : H2 (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      ∃ c, H2π _ c = z := fun z => by
    induction z using H2_induction_on with
    | h c => exact ⟨c, rfl⟩
  choose r hr using hπ
  have hval : ∀ c d : cycles₂ (Rep.trivial ℤ (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ℤ),
      H2π _ c = H2π _ d → K c.1 = K d.1 := fun c d h => by
    rw [← sub_eq_zero, ← map_sub]
    exact apply_eq_zero_of_mem_boundaries₂ hs (fun g h => hK (g, h)) ((H2π_eq_iff c d).1 h)
  refine ⟨AddMonoidHom.mk' (fun z => K (r z).1) fun z z' => ?_, fun z a => ⟨?_, ?_⟩⟩
  · refine (hval _ (r z + r z') ?_).trans (map_add K _ _)
    rw [map_add, hr, hr, hr]
  · rintro ⟨c, s, K', rfl, hs', hK', rfl⟩
    exact (apply_eq_of_mem_cycles₂ hs hs' (fun g h => hK (g, h)) hK' c.2).trans
      (hval _ _ (hr _).symm)
  · rintro rfl
    exact ⟨r z, _, K, hr z, hs, fun g h => hK (g, h), rfl⟩

variable (x) in
/-- **Hopf**: every class of the second homology of a path-connected space has exactly one image in
the second homology of the fundamental group, and it depends additively on the class. -/
theorem exists_hom_isHopfImage_iff [PathConnectedSpace M] :
    ∃ H : (singularHomologyB ℤ 2).obj (TopCat.of M) →+
        H2 (Rep.trivial ℤ (FundamentalGroup M x) ℤ),
      ∀ y v, IsHopfImage y v ↔ v = H y := by
  choose r hr hcl using exists_cycleClass_symm_eq (M := M) (d := 2)
  let q := PathConnectedSpace.somePath x
  let φ := singularClass (FundamentalGroup.edgeLabel q) (FundamentalGroup.isEdgeLabel_edgeLabel q)
  refine ⟨AddMonoidHom.mk' (fun y => -φ ⟨r y, hr y⟩) fun y y' => ?_, fun y v => ⟨?_, ?_⟩⟩
  · have h : φ ⟨r (y + y'), hr _⟩ = φ (⟨r y, hr y⟩ + ⟨r y', hr y'⟩) := by
      refine singularClass_eq_of_cycleClass_eq _ ((hcl _).trans ?_)
      change _ = cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm (r y + r y'))
      rw [map_add, cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (hr y))
        (isCycle_singularChainLinearEquivFinsupp_symm _ (hr y')), hcl, hcl]
      rfl
    rw [h, map_add, neg_add]
  · rintro ⟨c, q', rfl, rfl⟩
    exact congrArg Neg.neg ((singularClass_edgeLabel_eq q q' c).trans
      (singularClass_eq_of_cycleClass_eq _ (hcl _).symm))
  · rintro rfl
    exact ⟨⟨r y, hr y⟩, q, hcl y, rfl⟩

/-- **The first map of the exact sequence** is minus the homomorphism that is given by labels of the
edges. -/
theorem isLowerCentralImage_iff [PathConnectedSpace M]
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {θ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k)}
    (hθ : ∀ ℓ, IsLifting p k ℓ → ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
      (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
        QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
        ∀ c, singularChainBoundary M 2 c = 0 →
          θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {y : (singularHomologyB ℤ 2).obj (TopCat.of M)} {a : Additive (Group.lowerCentralPiece F k)} :
    IsLowerCentralImage p k y a ↔ a = -θ y := by
  obtain ⟨S, hS⟩ := exists_hom_isStallingsImage_iff F k
  obtain ⟨H, hH⟩ := exists_hom_isHopfImage_iff x
  have hs : ∀ g : F ⧸ (⊤ : Subgroup F).lowerCentralSeries k, QuotientGroup.mk g.out = g :=
    QuotientGroup.out_eq'
  obtain ⟨K, hK⟩ := exists_hom_of_mem fun t : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) ×
    (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) => mk_defect_mem hs t.1 t.2
  obtain ⟨c, hc, hcy⟩ := exists_cycleClass_symm_eq y
  obtain ⟨d, hd, hKd⟩ :=
    exists_cycle_eq hp hθ hs (fun g h => hK (g, h)) (PathConnectedSpace.somePath x) ⟨c, hc⟩
  have hSd : S (-H2π _ d) = -θ y := by
    rw [map_neg, ← (hS _ _).1 ⟨d, _, K, rfl, hs, fun g h => hK (g, h), rfl⟩, hKd, hcy]
  have hv := (hH y _).1 ⟨⟨c, hc⟩, PathConnectedSpace.somePath x, hcy, rfl⟩
  constructor
  · rintro ⟨v, z, hv', hz, ha⟩
    rw [(hH _ _).1 hv', ← hv, map_neg, hd, ← map_neg] at hz
    rw [(hS _ _).1 ha, ← map_trivialResHom_injective hp 2 hz, hSd]
  · rintro rfl
    exact ⟨_, -H2π _ d, (hH _ _).2 hv, by rw [map_neg, map_neg, hd], (hS _ _).2 hSd.symm⟩

/-- **The formula by Massey products.**  For a free basis of `F`, the dual classes `v_i` and the
Massey products `⟨v_I⟩`, an element of `F_n / F_{n+1}` has the coefficients `⟨u ∪ ⟨v_I⟩, w⟩` exactly
when it is the image of the cap product of `u` with `w`. -/
theorem component_eq_sum_iff_isLowerCentralImage [PathConnectedSpace M] {r : ℕ}
    (b : FreeGroupBasis (Fin r) F) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {v : Fin r → singularCohomologyB ℤ M ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ M ℤ 1 (v i) (hurewicz x (.ofMul (p (b j)))) =
      if i = j then 1 else 0)
    {m : (Fin (k + 1) → Fin r) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun s => v (I s)) (m I))
    {w : (singularHomologyB ℤ (2 + 1)).obj (TopCat.of M)} {u : singularCohomologyB ℤ M ℤ 1}
    {y : (singularHomologyB ℤ 2).obj (TopCat.of M)} (hy : IsCapProduct (p := 2) (q := 1) u w y)
    {a : Additive (Group.lowerCentralPiece F k)} {f : F} (hf : a.toMul.1 = QuotientGroup.mk f) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin r)) (k + 1)
          (FreeGroup.magnusHom r (b.repr f)) =
        ∑ I, singularCohomologyB.kronecker ℤ M ℤ 3
          (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u (m I)) w •
            (List.ofFn fun s => FreeAlgebra.ι ℤ (I s)).prod ↔ IsLowerCentralImage p k y a := by
  obtain ⟨θ, hθ⟩ := exists_classHom hp
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass_symm_eq y
  obtain ⟨ℓ, hℓ⟩ := exists_isLifting hp
  obtain ⟨K, hK⟩ := exists_hom_of_mem (F := F) (n := k)
    fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 σ)
  obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv k
  refine Iff.trans ?_ (isLowerCentralImage_iff hp hθ).symm
  rw [component_magnusHom_eq hΦ hf,
    sum_kronecker_cupProduct_eq b hk hp hΦ hℓ hK
      (fun i j => (congrArg _ (loopHomologyClass_eq_loopClass _).symm).trans
        ((hv i j).trans (if_congr eq_comm rfl rfl))) hm hc hy, ← map_neg, hθ ℓ hℓ K hK c hc]
  constructor
  · intro h
    refine Φ.injective (Subtype.ext (FreeLieAlgebra.eq_of_toFreeAlgebra_eq_of_charZero (Φ _).2
      (Φ _).2 (h.trans ?_)))
    rw [map_neg Φ]
    rfl
  · rintro rfl
    rw [map_neg Φ]
    rfl

end FurtherTheorems.TreeLevel
