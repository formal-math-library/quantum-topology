/-
The homomorphism of an equivalence of nilpotent quotients on second homology, by Massey products.
-/
import Canon.Lemmas.FurtherTheorems.TreeLevel.MagnusLie
import Canon.Lemmas.FurtherTheorems.TreeLevel.MasseyUnique
import Canon.FurtherTheorems.Hurewicz

/-!
# The homomorphism on second homology

Let `p : F → π = π₁(M)` be a homomorphism of a free group that induces an isomorphism
`F / F_n ≅ π / π_n`, where `n ≥ 2`.  The defects of labels of the edges of `M` give a homomorphism
from `H₂(M; ℤ)` onto the kernel of `F_n / F_{n+1} → π_n / π_{n+1}`.  Its negative has the Massey
products of a dual basis of `H¹(M; ℤ)` as coordinates.

## Main results

* `FurtherTheorems.TreeLevel.exists_apply_eq_iff`: the image of the homomorphism.
* `FurtherTheorems.TreeLevel.component_eq_sum_iff`: the coordinates of its negative.
-/

open CategoryTheory AlgebraicTopology Simplicial
open FurtherTheorems.EdgeLabel

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k r : ℕ}
  {θ : (singularHomologyB ℤ 2).obj (TopCat.of M) →+ Additive (Group.lowerCentralPiece F k)}

set_option maxHeartbeats 1000000 in
-- The proof searches the imports for the lemma; replace `exact?` by the term that it reports.
/-- Every class of degree two is the class of a cycle. -/
private theorem exists_chain_two (y : (singularHomologyB ℤ 2).obj (TopCat.of M)) :
    ∃ c : singularChain M 2, singularChainBoundary M 2 c = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c) = y := by
  first
  | exact?
  | (have h : ∃ c : singularChain M 2, singularChainBoundary M 2 c = 0 ∧
        y = cycleClass ℤ (singularChainComplexB ℤ M) 2
          ((singularChainLinearEquivFinsupp ℤ M 2).symm c) := by exact?
     exact h.imp fun _ h => ⟨h.1, h.2.symm⟩)
  | (have h : ∃ z : (singularChainComplexB ℤ M).X 2, (singularChainComplexB ℤ M).d 2 1 z = 0 ∧
        cycleClass ℤ (singularChainComplexB ℤ M) 2 z = y := by exact?
     obtain ⟨z, hz, rfl⟩ := h
     have hd : singularChainBoundary M 2 (singularChainLinearEquivFinsupp ℤ M 2 z) =
        singularChainLinearEquivFinsupp ℤ M 1 ((singularChainComplexB ℤ M).d 2 1 z) := by exact?
     exact ⟨singularChainLinearEquivFinsupp ℤ M 2 z, by rw [hd, hz, map_zero],
       by rw [LinearEquiv.symm_apply_apply]⟩)

/-- The first homology is projective when a free group is equivalent to the fundamental group. -/
theorem projective_homology_one [PathConnectedSpace M] (b : FreeGroupBasis (Fin r) F) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k))) :
    Module.Projective ℤ ((singularChainsOver ℤ M).homology 1) := by
  refine FundamentalGroup.projective_homology_one_of_abelianization x
    (p.comp b.repr.symm.toMonoidHom) ?_
  rw [← Abelianization.map_comp]
  exact (bijective_abelianization hk hp).comp b.repr.symm.abelianizationCongr.bijective

/-- **The exact sequence.**  The homomorphism given by the defects of labels has as its image the
kernel of the map to the piece of the fundamental group. -/
theorem exists_apply_eq_iff [PathConnectedSpace M] (b : FreeGroupBasis (Fin r) F) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    (a : Group.lowerCentralPiece F k) : (∃ y, θ y = .ofMul a) ↔
      QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p (k + 1)) a.1 = 1 := by
  have := projective_homology_one b hk hp
  obtain ⟨ℓ, hℓ⟩ := exists_isLifting hp
  obtain ⟨K, hK⟩ := exists_hom_of_mem (F := F) (n := k)
    fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 σ)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, hc, rfl⟩ := exists_chain_two y
    have h := hℓ.map_apply_eq_one hK hc
    rwa [← hθ ℓ hℓ K hK c hc, hy] at h
  · intro ha
    obtain ⟨a, f, hf, rfl⟩ := a
    obtain ⟨c, hc, hcf⟩ := hℓ.exists_apply_eq hk hp.1 hK hf ((QuotientGroup.eq_one_iff _).1 ha)
    exact ⟨_, (hθ ℓ hℓ K hK c hc).trans (Subtype.ext hcf)⟩

/-- The values of the Massey products on a class determine minus its image, for any basis. -/
theorem component_eq_sum_iff [PathConnectedSpace M] (b : FreeGroupBasis (Fin r) F) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (hθ : ∀ ℓ, IsLifting p k ℓ →
      ∀ K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k),
        (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
          QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
            ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
              (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) →
          ∀ c, singularChainBoundary M 2 c = 0 → θ (cycleClass ℤ (singularChainComplexB ℤ M) 2
            ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) = K c)
    {v : Fin r → singularCohomologyB ℤ M ℤ 1}
    (hv : ∀ i j, singularCohomologyB.kronecker ℤ M ℤ 1 (v i) (hurewicz x (.ofMul (p (b j)))) =
      if i = j then 1 else 0)
    {m : (Fin (k + 1) → Fin r) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun s => v (I s)) (m I))
    {y : (singularHomologyB ℤ 2).obj (TopCat.of M)}
    {a : Additive (Group.lowerCentralPiece F k)} {f : F} (hf : a.toMul.1 = QuotientGroup.mk f) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin r)) (k + 1)
          (FreeGroup.magnusHom r (b.repr f)) =
        ∑ I, singularCohomologyB.kronecker ℤ M ℤ 2 (m I) y •
          (List.ofFn fun s => FreeAlgebra.ι ℤ (I s)).prod ↔ a = -θ y := by
  obtain ⟨c, hc, rfl⟩ := exists_chain_two y
  obtain ⟨ℓ, hℓ⟩ := exists_isLifting hp
  obtain ⟨K, hK⟩ := exists_hom_of_mem (F := F) (n := k)
    fun σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌ =>
      (Group.mk_mem_lowerCentralPiece_iff k _).2 (hℓ.2 σ)
  obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv k
  rw [component_magnusHom_eq hΦ hf, sum_kronecker_eq b hk hp hΦ hℓ hK
    (fun i j => (congrArg _ (loopHomologyClass_eq_loopClass _).symm).trans
      ((hv i j).trans (if_congr eq_comm rfl rfl))) hm hc, ← map_neg, hθ ℓ hℓ K hK c hc]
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
