import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.SpaceOpens
import Canon.Lemmas.Topology.KrullDimensionCover
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The dimension of a closed part of a variety

A scheme of finite type over a field has finite dimension. So the complement of an open subspace of
a variety has a natural number as its dimension, if it is not empty.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_topologicalKrullDim_le`: the dimension is finite.
* `FurtherNotions.WebsterWilliamson.exists_isComplementDim_of_ne_top`: the dimension of a complement.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology WebsterWilliamson QuotientStack

universe u

namespace FurtherNotions.WebsterWilliamson

/-- A scheme of finite type over a field has finite dimension. -/
theorem exists_topologicalKrullDim_le {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X] :
    ∃ n : ℕ, topologicalKrullDim X ≤ n := by
  let 𝒰 := X.affineCover.finiteSubcover
  have h (i : 𝒰.I₀) : ∃ n : ℕ, topologicalKrullDim (𝒰.X i) ≤ n := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective ((𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ f)
    have hf : LocallyOfFiniteType (Spec.map φ) := hφ ▸ inferInstance
    algebraize [φ.hom]
    have : Algebra.FiniteType k Γ(𝒰.X i, ⊤) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hf
    obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
    refine ⟨n, ?_⟩
    rw [(𝒰.X i).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le
      ((ringKrullDim_le_of_surjective g.toRingHom hg).trans (by simp))
  choose n hn using h
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, topologicalKrullDim_le_of_isOpenEmbedding_cover (fun i ↦ 𝒰.f i)
    (fun i ↦ (𝒰.f i).isOpenEmbedding) (fun x ↦ ⟨_, 𝒰.covers x⟩)
      fun i ↦ (hn i).trans (by exact_mod_cast hN ⟨i, rfl⟩)⟩

/-- The complement of an open subspace of a variety has a dimension, if it is not empty. -/
theorem exists_isComplementDim_of_ne_top {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic]
    {U : OpenPart S} (hU : U.1 ≠ ⊤) : ∃ d, Adic.IsComplementDim U d := by
  obtain ⟨X, hX, hX', -, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
  have : CompactSpace X.left := (quasiCompact_iff_compactSpace X.hom).1 hX'
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_le X.hom
  have h₁ : topologicalKrullDim (Adic.complement U e) ≤ n :=
    IsInducing.subtypeVal.topologicalKrullDim_le.trans hn
  have h₂ : Nonempty (IrreducibleCloseds (Adic.complement U e)) :=
    (Set.nonempty_iff_ne_empty.2 ((openPart_eq_top_iff e).not.1 hU)).to_subtype.map fun z ↦
      ⟨_, isIrreducible_singleton.closure, isClosed_closure (s := {z})⟩
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.1 (Order.krullDim_ne_bot_iff.2 h₂)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (WithBot.coe_le_coe.1 (hc.trans_le h₁)))
  exact ⟨d, X, e, hc.symm.trans (congrArg _ hd.symm)⟩

end FurtherNotions.WebsterWilliamson
