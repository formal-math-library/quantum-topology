import Canon.Lemmas.HQFT.Cover.Tensor

/-!
# The homomorphism of a disjoint union of X-cobordisms on lifts

A lift on a disjoint union `W` of two X-cobordisms `W₁` and `W₂` is a pair of lifts on the
pieces, and its restrictions to the two bases of `W` are the pairs of the restrictions of the
two lifts. So the lifts on `W` with a given incoming restriction are the pairs of lifts on the
pieces with the restricted incoming restrictions, and the homomorphism `coverTau` of `W` is the
tensor product of the homomorphisms of the pieces, under the identifications `coverTensorIso` of
the modules of the bases.

## Main results

* `HQFT.Model.liftsProdMap_res₀`, `HQFT.Model.liftsProdMap_res₁`: restriction to a base commutes
  with restriction to the pieces.
* `HQFT.Model.liftsProdEquivCobRes`: the lifts on a disjoint union with a given incoming
  restriction.
* `HQFT.Model.coverTau_disjointUnion`: the homomorphism of a disjoint union is the tensor
  product of the homomorphisms of the pieces.
-/

open scoped TensorProduct

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

/-- The restrictions to the pieces of the incoming restriction of a lift on a disjoint union of
X-cobordisms are the incoming restrictions of its restrictions to the pieces. -/
theorem liftsProdMap_res₀ {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W)
    (G : Lifts p W.charMap) :
    liftsProdMap D.base₀ G.res₀ =
      ((liftsProdMapCob D G).1.res₀, (liftsProdMapCob D G).2.res₀) :=
  Prod.ext (Lifts.ext fun m => congrArg G.1 (D.incl₀_i m).symm)
    (Lifts.ext fun m => congrArg G.1 (D.incl₀_j m).symm)

/-- The restrictions to the pieces of the outgoing restriction of a lift on a disjoint union of
X-cobordisms are the outgoing restrictions of its restrictions to the pieces. -/
theorem liftsProdMap_res₁ {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W)
    (G : Lifts p W.charMap) :
    liftsProdMap D.base₁ G.res₁ =
      ((liftsProdMapCob D G).1.res₁, (liftsProdMapCob D G).2.res₁) :=
  Prod.ext (Lifts.ext fun m => congrArg G.1 (D.incl₁_i m).symm)
    (Lifts.ext fun m => congrArg G.1 (D.incl₁_j m).symm)

/-- A lift on a disjoint union of X-cobordisms has the incoming restriction `a` exactly when the
incoming restrictions of its restrictions to the pieces are the restrictions of `a`. -/
theorem res₀_eq_iff_liftsProdMapCob {W₁ W₂ W : XCobordism.{0} X x n}
    (D : W₁.DisjointUnion W₂ W) (a : Lifts p W.xBase₀.charMap) (G : Lifts p W.charMap) :
    G.res₀ = a ↔ (liftsProdMapCob D G).1.res₀ = (liftsProdMap D.base₀ a).1 ∧
      (liftsProdMapCob D G).2.res₀ = (liftsProdMap D.base₀ a).2 := by
  constructor
  · rintro rfl
    rw [liftsProdMap_res₀]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    apply (bijective_liftsProdMap D.base₀).injective
    rw [liftsProdMap_res₀]
    exact Prod.ext h₁ h₂

/-- The lifts on a disjoint union of X-cobordisms with the incoming restriction `a` are the pairs
of lifts on the pieces whose incoming restrictions are the restrictions of `a`. -/
def liftsProdEquivCobRes {W₁ W₂ W : XCobordism.{0} X x n} (D : W₁.DisjointUnion W₂ W)
    (a : Lifts p W.xBase₀.charMap) :
    {G : Lifts p W.charMap // G.res₀ = a} ≃
      {G : Lifts p W₁.charMap // G.res₀ = (liftsProdMap D.base₀ a).1} ×
        {G : Lifts p W₂.charMap // G.res₀ = (liftsProdMap D.base₀ a).2} :=
  ((liftsProdEquivCob p D).subtypeEquiv
    (q := fun P => P.1.res₀ = (liftsProdMap D.base₀ a).1 ∧
      P.2.res₀ = (liftsProdMap D.base₀ a).2)
    (res₀_eq_iff_liftsProdMapCob D a)).trans
    (Equiv.subtypeProdEquivProd
      (p := fun G : Lifts p W₁.charMap => G.res₀ = (liftsProdMap D.base₀ a).1)
      (q := fun G : Lifts p W₂.charMap => G.res₀ = (liftsProdMap D.base₀ a).2))

/-- The homomorphism `coverTau` of a disjoint union of X-cobordisms is the tensor product of the
homomorphisms of the pieces. -/
theorem coverTau_disjointUnion (K : Type w) [CommRing K] {W₁ W₂ W : XCobordism.{0} X x n}
    (D : W₁.DisjointUnion W₂ W) [Finite (Lifts p W₁.charMap)] [Finite (Lifts p W₂.charMap)] :
    (coverTensorIso p K D.base₁).toLinearMap ∘ₗ coverTau p K W =
      TensorProduct.map (coverTau p K W₁) (coverTau p K W₂) ∘ₗ
        (coverTensorIso p K D.base₀).toLinearMap := by
  have : Finite (Lifts p W.charMap) := Finite.of_equiv _ (liftsProdEquivCob p D).symm
  refine Finsupp.lhom_ext fun a r => ?_
  cases nonempty_fintype {G : Lifts p W.charMap // G.res₀ = a}
  cases nonempty_fintype {G : Lifts p W₁.charMap // G.res₀ = (liftsProdMap D.base₀ a).1}
  cases nonempty_fintype {G : Lifts p W₂.charMap // G.res₀ = (liftsProdMap D.base₀ a).2}
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    coverTensorIso_single, TensorProduct.map_tmul, coverTau_single, coverTau_single,
    coverTau_single, one_smul, map_smul, TensorProduct.tmul_smul]
  congr 1
  rw [coverTauVec, coverTauVec, coverTauVec, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum]
  refine (Fintype.sum_equiv (liftsProdEquivCobRes D a) _
    (fun P => Finsupp.single P.1.1.res₁ (1 : K) ⊗ₜ[K] Finsupp.single P.2.1.res₁ (1 : K))
    fun G => ?_).trans (Fintype.sum_prod_type _)
  rw [coverTensorIso_single, liftsProdMap_res₁]
  rfl

end HQFT.Model
