/-
The elements of the lower central series that belong to the singular cycles of a space.
-/
import Canon.Lemmas.FurtherTheorems.TreeLevel.MasseyUnique
import Canon.FurtherTheorems.TreeLevel

/-!
# From singular cycles to the lower central series

Let `p : F → π₁(M)` be a homomorphism that is bijective modulo the `n`-th terms of the lower central
series.  Every edge of `M`, closed up by paths from the base point, has a label in `F / F_n`.  When
an element is chosen in every coset, the labels of the edges of a triangle multiply up to an element
of `F_n`, and the sum of these defects along a cycle is, up to the sign, the image of its class.

## Main results

* `FurtherTheorems.TreeLevel.exists_isLifting_isLowerCentralImage`: the image of a class by labels.
* `FurtherTheorems.TreeLevel.isLowerCentralImage_of_repr_eq`: an element of `F_n / F_{n+1}` whose
  coefficients are values of Massey products is the image of a cap product.
-/

open AlgebraicTopology Simplicial groupHomology
open FurtherTheorems.JohnsonMassey (eq_sum_repr_smul_prod)

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] [PathConnectedSpace M] {x : M} {F : Type} [Group F]
  {p : F →* FundamentalGroup M x} {k : ℕ}

/-- **The image of a homology class by labels.**  A class of degree two is the class of a cycle `c`,
and there are labels of the edges such that minus the sum of the defects along `c` is its image. -/
theorem exists_isLifting_isLowerCentralImage
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    (y : (singularHomologyB ℤ 2).obj (TopCat.of M)) :
    ∃ (ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F)
      (K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)) (c : singularChain M 2),
      EdgeLabel.IsLifting p k ℓ ∧
      (∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
        QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) ∧
      singularChainBoundary M 2 c = 0 ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 2
        ((singularChainLinearEquivFinsupp ℤ M 2).symm c) = y ∧
      IsLowerCentralImage p k y (-K c) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : ∀ a, Path x a, q x = Path.refl x :=
    ⟨Function.update (PathConnectedSpace.somePath x) x (Path.refl x), Function.update_self ..⟩
  let f := MulEquiv.ofBijective _ hp
  let ψ := f.symm.toMonoidHom.comp
    (QuotientGroup.mk' ((⊤ : Subgroup (FundamentalGroup M x)).lowerCentralSeries k))
  have hf : ∀ z, f (ψ z) = QuotientGroup.mk z := fun z => f.apply_symm_apply _
  have he := (FundamentalGroup.isEdgeLabel_edgeLabel q).comp ψ
  set e := ψ ∘ FundamentalGroup.edgeLabel q
  choose s hs using QuotientGroup.mk_surjective (s := (⊤ : Subgroup F).lowerCentralSeries k)
  have hd : ∀ r t, s r * s t * (s (r * t))⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries k := fun r t =>
    (QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, hs, hs,
        mul_inv_cancel])
  obtain ⟨D, hD⟩ := EdgeLabel.exists_hom_of_mem
    (c := fun a : (F ⧸ (⊤ : Subgroup F).lowerCentralSeries k) × _ =>
      QuotientGroup.mk (s a.1 * s a.2 * (s (a.1 * a.2))⁻¹))
    fun a => (Group.mk_mem_lowerCentralPiece_iff k _).2 (hd a.1 a.2)
  obtain ⟨c, hc, hy⟩ := EdgeLabel.exists_cycleClass_symm_eq y
  refine ⟨s ∘ e, D.comp (barChain e).toAddMonoidHom, c, ⟨fun γ => ?_, fun τ => ?_⟩, fun σ => ?_, hc,
    hy, _, -singularClass e he ⟨c, hc⟩, ⟨⟨c, hc⟩, q, hy, rfl⟩, ?_, -barCycle e he ⟨c, hc⟩, s, D,
    map_neg (H2π _).hom _, hs, fun r t => hD (r, t), map_neg D _⟩
  · refine (congrArg f (hs _)).trans ((hf _).trans (congrArg _ ?_))
    rw [FundamentalGroup.edgeLabel_pathSimplex, FundamentalGroup.closeUp_loop q hq]
  · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, he τ]
    exact hd _ _
  · change (D (barChain e (Finsupp.single σ 1))).toMul.1 = _
    rw [barChain_single, hD, Function.comp_apply, Function.comp_apply, Function.comp_apply, he σ]
  · rw [map_neg, map_neg, map_singularClass, map_singularClass]
    congr 3
    exact funext fun σ => (hf _).symm

/-- **An image by its coefficients.**  An element of `F_n / F_{n+1}` whose coefficient at every word
`I` is the value of `u ∪ ⟨U_I⟩` on `w`, for the classes `U` dual to a free basis, is the image of
the cap product of `u` and `w`. -/
theorem isLowerCentralImage_of_repr_eq {X : Type} [Fintype X] [DecidableEq X]
    (b : FreeGroupBasis X F) (hk : 1 ≤ k)
    (hp : Function.Bijective (QuotientGroup.map _ _ p (Group.lowerCentralSeries_le_comap p k)))
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {U : X → singularCohomologyB ℤ M ℤ 1}
    (hU : ∀ y z, singularCohomologyB.kronecker ℤ M ℤ 1 (U y)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (p (b z)))) = if z = y then 1 else 0)
    {m : (Fin (k + 1) → X) → singularCohomologyB ℤ M ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun r => U (I r)) (m I))
    {w : (singularHomologyB ℤ (2 + 1)).obj (TopCat.of M)} {u : singularCohomologyB ℤ M ℤ 1}
    {y : (singularHomologyB ℤ 2).obj (TopCat.of M)} (hy : IsCapProduct (p := 2) (q := 1) u w y)
    {a : Additive (Group.lowerCentralPiece F k)}
    (ha : ∀ I : Fin (k + 1) → X,
      (FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ a))
          (FreeMonoid.ofList (List.ofFn I)) =
        singularCohomologyB.kronecker ℤ M ℤ 3
          (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) u (m I)) w) :
    IsLowerCentralImage p k y a := by
  obtain ⟨ℓ, K, c, hℓ, hK, hc, rfl, h⟩ := exists_isLifting_isLowerCentralImage hp y
  suffices e : a = -K c from e ▸ h
  refine Φ.injective (Subtype.ext (FreeLieAlgebra.eq_of_toFreeAlgebra_eq_of_charZero (Φ a).2
    (Φ (-K c)).2 ?_))
  rw [map_neg, NegMemClass.coe_neg, map_neg,
    ← sum_kronecker_cupProduct_eq b hk hp hΦ hℓ hK hU hm hc hy,
    eq_sum_repr_smul_prod (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ a).2)]
  exact Finset.sum_congr rfl fun I _ => congrArg (· • _) (ha I)

end FurtherTheorems.TreeLevel
