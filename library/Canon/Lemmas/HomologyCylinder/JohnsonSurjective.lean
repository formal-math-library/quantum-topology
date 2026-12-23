import Canon.Lemmas.HomologyCylinder.BoundaryLoop
import Canon.Lemmas.HomologyCylinder.JohnsonTarget

/-!
# Surjectivity of the Johnson homomorphisms, from the surface and the realisation

Three facts about the surface enter: a symplectic basis of the fundamental group whose product of
commutators is the class of a loop in the boundary circle, the unimodular form that it carries,
and the vanishing of second homology. One fact about cylinders enters: values on that basis which
fix the product modulo the term `k + 2` are realised by a cylinder modulo the term `k + 1`. From
these the Johnson homomorphisms land in `D_k(H)` and are onto it, in the coordinates of every
basis.

## Main results

* `HomologyCylinder.inJohnsonTerm_of_forall_basis`: the Johnson term can be tested on a basis.
* `HomologyCylinder.exists_isLieClassEquiv_onto_bracketKernelB`: both clauses for a basis.
-/

noncomputable section

open AlgebraicTopology
open scoped commutatorElement TensorProduct

namespace HomologyCylinder

open Surface.OneBoundary

variable {g : ℕ} {S : Surface.OneBoundary g} {X : Type}

/-- A cylinder is in the `k`-th term when its embeddings agree modulo the term `k` on a basis. -/
theorem inJohnsonTerm_of_forall_basis (M : HomologyCylinder S)
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) {k : ℕ}
    (h : ∀ x, (QuotientGroup.mk (M.piPlus (b x)) :
        _ ⧸ (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries k) =
      QuotientGroup.mk (M.piMinus (b x))) :
    M.InJohnsonTerm (k + 1) := by
  refine QuotientGroup.monoidHom_ext _ (b.ext_hom _ _ fun x => ?_)
  exact h x

/-- The canonical isomorphism of a basis, with the Johnson homomorphisms landing in `D_k(H)` and
onto it, given a symplectic basis bounded by a loop of the boundary circle, the vanishing of the
second homology of the surface and the realisation of values on that basis. -/
theorem exists_isLieClassEquiv_onto_bracketKernelB
    (h2 : Subsingleton ((singularChainsOver ℤ S.carrier).homology 2))
    {b₀ : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hI : S.IsIntersectionForm ω) {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} (hb : IsSymplecticBasis b₀ ω e ε)
    (γ : Path S.basepoint S.basepoint) (hγ : ∀ t, γ t ∈ S.boundary)
    (hγw : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod)
    {k : ℕ} (hk : 1 ≤ k)
    (hreal : ∀ z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k,
      (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b₀ (e (.inl i)),
            (z (e (.inr i))).1 * b₀ (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2) →
      ∃ M : HomologyCylinder S, ∀ x, (QuotientGroup.mk (M.piMinus (b₀ x)) :
          _ ⧸ (⊤ : Subgroup
            (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (M.piPlus ((z x).1 * b₀ x)))
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) :
    ∃ Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
        FreeLieAlgebra.gradedPart ℤ X (k + 1),
      b.IsLieClassEquiv k Φ ∧
      (∀ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) → ∃ τ t,
        S.IsJohnsonPair M.piPlus M.piMinus k τ ∧ S.IsJohnsonPairTensor b ω Φ τ t ∧
        t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1) ∧
        (∀ τ', S.IsJohnsonPair M.piPlus M.piMinus k τ' → τ' = τ) ∧
        ∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t) ∧
      ∀ t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1),
        ∃ (M : HomologyCylinder S)
          (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
            Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
          M.InJohnsonTerm (k + 1) ∧ S.IsJohnsonPair M.piPlus M.piMinus k τ ∧
          S.IsJohnsonPairTensor b ω Φ τ t := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := b.exists_isLieClassEquiv k
  have hw : ∀ M : HomologyCylinder S,
      M.piMinus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod =
        M.piPlus (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod := fun M =>
    hγw ▸ M.piMinus_eq_piPlus_of_subset_boundary γ hγ
  refine ⟨Φ, hΦ, fun M hM =>
    M.exists_johnsonHom_mem_bracketKernelB h2 hb (hw M) hk hI hΦ hΦ' hM, fun t ht => ?_⟩
  obtain ⟨z, hz, htensor⟩ := hb.exists_values_changeBasis hI hΦ hk hΦ' ht
  obtain ⟨M, hM⟩ := hreal z hz
  have hMk : M.InJohnsonTerm (k + 1) := by
    refine M.inJohnsonTerm_of_forall_basis b₀ fun x => ?_
    have hle := Subgroup.lowerCentralSeries_antitone
      (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))) (Nat.le_succ k)
      (QuotientGroup.eq.1 (hM x))
    have hzx : (QuotientGroup.mk (M.piPlus (z x).1) :
        _ ⧸ (⊤ : Subgroup
          (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries k) = 1 :=
      (QuotientGroup.eq_one_iff _).2
        (Subgroup.map_mem_lowerCentralSeries M.piPlus le_top (z x).2)
    rw [QuotientGroup.eq.2 hle, map_mul, QuotientGroup.mk_mul, hzx, one_mul]
  have hbij := fun j => (M.bijective_piPlus_piMinus b₀.repr.symm h2 j).1
  obtain ⟨τ, hτ⟩ := exists_isJohnsonPair (hbij k).1 (hbij (k + 1)) hMk
  refine ⟨M, τ, hMk, hτ, htensor τ fun x => Additive.toMul.injective (Subtype.ext ?_)⟩
  refine mul_right_cancel ((hbij (k + 1)).1 ((hτ (b₀ x)).trans ?_))
  exact hM x

end HomologyCylinder

end
