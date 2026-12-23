/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.SurfaceBases

/-!
# Collections of arcs and bracelets

A collection of arcs and bracelets in which no two curves cross and in which every loop has at most
one bracelet, with at most one copy, amounts to a compatible collection with multiplicities. The
element of the compatible collection is the product over the arcs and bracelets.

## Main result

* `FurtherTheorems.SurfaceBases.exists_equiv_braceletProduct_eq`: the element of a compatible
  collection is the product over the arcs and bracelets of the collection it stands for.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SurfaceBases

open ClusterAlgebra Cluster MarkedSurface

/-- A finite set of pairs with positive second entries, no two of which have the same first entry,
is the graph of a function of finite support. -/
theorem exists_finsupp_graph_eq {β : Type*} {B : Finset (β × ℕ)} (hpos : ∀ b ∈ B, 1 ≤ b.2)
    (hB : Set.InjOn Prod.fst (B : Set (β × ℕ))) : ∃ f : β →₀ ℕ, f.graph = B := by
  classical
  have key : ∀ b ∈ B, (∑ c ∈ B, Finsupp.single c.1 c.2) b.1 = b.2 := fun b hb => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem b hb fun c hc hne =>
      Finsupp.single_eq_of_ne fun h => hne (hB hc hb h.symm), Finsupp.single_eq_same]
  refine ⟨∑ c ∈ B, Finsupp.single c.1 c.2, Finset.ext fun b => ?_⟩
  rw [Finsupp.mem_graph_iff]
  refine ⟨fun ⟨h, h₀⟩ => ?_, fun hb => ⟨key b hb, Nat.one_le_iff_ne_zero.1 (hpos b hb)⟩⟩
  rw [← h, Finsupp.finsetSum_apply] at h₀
  obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₀
  have hcb : c.1 = b.1 := by
    by_contra hn
    exact hne (Finsupp.single_eq_of_ne fun h => hn h.symm)
  have : c = b := Prod.ext hcb ((key c hc).symm.trans (hcb ▸ h))
  exact this ▸ hc

/-- The functions of finite support on `α ⊕ β` correspond to the pairs of such a function on `α` and
of the graph of one on `β`, and the products over them agree. -/
theorem exists_equiv_finsuppProd_eq {α β F : Type*} [CommMonoid F] (r : α ⊕ β → α ⊕ β → Prop)
    (a : α → ℕ → F) (l : β → ℕ → F) :
    ∃ e : {μ : α ⊕ β →₀ ℕ // (μ.support : Set (α ⊕ β)).Pairwise r} ≃
        {C : (α →₀ ℕ) × Finset (β × ℕ) //
          (∀ b ∈ C.2, 1 ≤ b.2) ∧ Set.InjOn Prod.fst (C.2 : Set (β × ℕ)) ∧
            {c | (∃ γ ∈ C.1.support, Sum.inl γ = c) ∨ ∃ b ∈ C.2, Sum.inr b.1 = c}.Pairwise r},
      ∀ μ, (μ.1.prod fun | .inl γ, k => a γ k | .inr ℓ, k => l ℓ k) =
        (e μ).1.1.prod a * ∏ b ∈ (e μ).1.2, l b.1 b.2 := by
  classical
  have key : ∀ (f : α →₀ ℕ) (g : β →₀ ℕ), {c : α ⊕ β | (∃ γ ∈ f.support, Sum.inl γ = c) ∨
      ∃ b ∈ g.graph, Sum.inr b.1 = c} = (Finsupp.sumElim f g).support := fun f g => by
    ext (c | c) <;> simp [Finsupp.mem_graph_iff]
  have hsum : ∀ μ : α ⊕ β →₀ ℕ, Finsupp.sumElim (Finsupp.sumFinsuppEquivProdFinsupp μ).1
      (Finsupp.sumFinsuppEquivProdFinsupp μ).2 = μ :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply
  refine ⟨Equiv.ofBijective (fun μ => ⟨((Finsupp.sumFinsuppEquivProdFinsupp μ.1).1,
    (Finsupp.sumFinsuppEquivProdFinsupp μ.1).2.graph), fun b hb =>
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_graph_iff.1 hb).2, fun b hb c hc h => Prod.ext h
        ((Finsupp.mem_graph_iff.1 hb).1.symm.trans (h ▸ (Finsupp.mem_graph_iff.1 hc).1)), ?_⟩)
    ⟨fun μ ν h => ?_, ?_⟩, fun μ => ?_⟩
  · rw [key, hsum]
    exact μ.2
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (Finsupp.sumFinsuppEquivProdFinsupp.injective
      (Prod.ext h₁ (Finsupp.graph_injective _ _ h₂)))
  · rintro ⟨⟨f, B⟩, hpos, hinj, hr⟩
    obtain ⟨g, rfl⟩ := exists_finsupp_graph_eq hpos hinj
    have := Prod.ext_iff.1 (Finsupp.sumFinsuppEquivProdFinsupp.apply_symm_apply (f, g))
    exact ⟨⟨Finsupp.sumElim f g, by rw [← key]; exact hr⟩,
      Subtype.ext (Prod.ext this.1 (congrArg Finsupp.graph this.2))⟩
  · conv_lhs => rw [← hsum μ.1]
    simp [Finsupp.graph, Finset.prod_map, Finsupp.prod, Finsupp.sumElim]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}
  (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Function.Injective T)
  (hTri : IsIdealTriangulation (Set.range T)) (R : Realisation o T) (hB : S₀.B = R.matrix)

/-- The compatible collections correspond to the collections of arcs, with multiplicity, and of
bracelets in which no two curves cross and every loop has at most one bracelet, with one copy. The
element of a compatible collection is the product over the arcs and bracelets of the collection it
stands for. -/
theorem exists_equiv_braceletProduct_eq :
    ∃ e : CompatibleCollection (𝓡∂ 2) M ≃
        {C : (Arc (𝓡∂ 2) M →₀ ℕ) × Finset (EssentialLoop (𝓡∂ 2) M × ℕ) //
          (∀ b ∈ C.2, 1 ≤ b.2) ∧ Set.InjOn Prod.fst (C.2 : Set (EssentialLoop (𝓡∂ 2) M × ℕ)) ∧
            {c | (∃ γ ∈ C.1.support, Sum.inl γ = c) ∨ ∃ b ∈ C.2, Sum.inr b.1 = c}.Pairwise
              CurveClass.Noncrossing},
      ∀ C, braceletProduct hS hbd hT hTri R hB C =
        ((e C).1.1.prod fun γ k => curveElement hS hbd hT hTri R hB (Sum.inl γ) ^ k) *
          ∏ b ∈ (e C).1.2, curveElement hS hbd hT hTri R hB
            (Sum.inl (Sum.inr (Sum.inr (b.1.bracelet b.2), 0))) := by
  obtain ⟨e, he⟩ := exists_equiv_finsuppProd_eq CurveClass.Noncrossing
    (fun (γ : Arc (𝓡∂ 2) M) k => curveElement hS hbd hT hTri R hB (Sum.inl γ) ^ k)
    fun ℓ k => curveElement hS hbd hT hTri R hB (Sum.inl (Sum.inr (Sum.inr (ℓ.bracelet k), 0)))
  refine ⟨e, fun C => (Finset.prod_congr rfl fun c _ => ?_).trans (he C)⟩
  cases c <;> rfl

end FurtherTheorems.SurfaceBases

end
