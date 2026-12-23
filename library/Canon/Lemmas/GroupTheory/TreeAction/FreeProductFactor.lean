/-
Indecomposable subgroups of the free product of a group and a free group.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.CoprodTree
import Canon.Lemmas.GroupTheory.TreeSpelling.FreeTreeGraph
import Canon.Lemmas.NormalSurfaces.SeifertBase.FreeTree
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Indecomposable subgroups of free products

A group that fixes a vertex in each tree on whose edges it acts freely, such as the group of a
closed surface, acts so on the tree of a free product into which it is mapped injectively, hence is
conjugate into a factor, and it is trivial when that factor is free.

## Main results

* `TreeAction.IsFreeOnEdges.comap`: restriction along an injective homomorphism.
* `TreeAction.exists_conj_mem_range_inl`: in `B * F` with `F` free it is conjugate into `B`.

This file contains lemmas and auxiliary definitions only.
-/

open Monoid MulAction SimpleGraph TreeSpelling

universe u v

namespace TreeAction

/-- Restriction of a tree with free edges along an injective homomorphism. -/
theorem IsFreeOnEdges.comap {G : Type u} {S : Type v} [Group G] [Group S] {V : Type*}
    [MulAction G V] {T : SimpleGraph V} (hT : IsFreeOnEdges G T) (f : S →* G)
    (hf : Function.Injective f) :
    letI := MulAction.compHom V f
    IsFreeOnEdges S T := by
  let := MulAction.compHom V f
  exact ⟨hT.isTree, fun s => hT.adj (f s),
    fun s x y hxy hs => (map_eq_one_iff f hf).1 (hT.eq_one hxy hs)⟩

/-- A free group acts freely on the edges of its tree. -/
theorem isFreeOnEdges_mulCayley_freeGroup (α : Type u) :
    IsFreeOnEdges (FreeGroup α) (mulCayley (Set.range (FreeGroup.of : α → FreeGroup α))) := by
  classical
  refine ⟨NormalSurfaces.SeifertBase.isTree_mulCayley_freeGroup, fun g x y h => ?_,
    fun g x y _ h => ?_⟩
  · rw [mulCayley_adj] at h ⊢
    simpa [smul_eq_mul, mul_assoc] using h
  · rcases Sym2.eq_iff.1 h with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact mul_eq_right.1 h₁
    · have hg : g * g = 1 := mul_eq_right.1 (by
        rw [mul_assoc, show g * x = y from h₁, show g * y = x from h₂])
      exact (pow_eq_one_iff_left two_ne_zero).1 (by rw [pow_two, hg])

/-- **An indecomposable subgroup of `B * F` is conjugate into `B`.** -/
theorem exists_conj_mem_range_inl {B S α : Type u} [Group B] [Group S]
    (hS : ∀ (Y : Type u) [MulAction S Y] (T : SimpleGraph Y), IsFreeOnEdges S T →
      ∃ y : Y, ∀ s : S, s • y = y)
    (f : S →* Coprod B (FreeGroup α)) (hf : Function.Injective f) :
    ∃ g, ∀ s, g⁻¹ * f s * g ∈ (Coprod.inl : B →* Coprod B (FreeGroup α)).range := by
  have : Nonempty (CoprodTree.Vertex B (FreeGroup α)) :=
    ⟨.inl (QuotientGroup.mk (1 : Coprod B (FreeGroup α)))⟩
  let := MulAction.compHom (CoprodTree.Vertex B (FreeGroup α)) f
  obtain ⟨v, hv⟩ := hS _ _ ((CoprodTree.tree B (FreeGroup α)).isFreeOnEdges_graph.comap f hf)
  rcases v with v | v <;> obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  · exact ⟨g, fun s => by simpa [mul_assoc] using QuotientGroup.eq.1 (Sum.inl.inj (hv s)).symm⟩
  -- conjugate into the free factor: then trivial
  have hmem : ∀ s,
      g⁻¹ * f s * g ∈ (Coprod.inr : FreeGroup α →* Coprod B (FreeGroup α)).range :=
    fun s => by simpa [mul_assoc] using QuotientGroup.eq.1 (Sum.inr.inj (hv s)).symm
  let e := MonoidHom.ofInjective (f := (Coprod.inr : FreeGroup α →* Coprod B (FreeGroup α)))
    Coprod.inr_injective
  let k : S →* FreeGroup α := e.symm.toMonoidHom.comp
    (((MulAut.conj g⁻¹).toMonoidHom.comp f).codRestrict _ fun s => by simpa using hmem s)
  have hk : Function.Injective k := fun a b h => hf (by
    simpa [k] using congrArg Subtype.val (e.symm.injective h))
  let := MulAction.compHom (FreeGroup α) k
  obtain ⟨y, hy⟩ := hS _ _ ((isFreeOnEdges_mulCayley_freeGroup α).comap k hk)
  refine ⟨1, fun s => ?_⟩
  have hs : k s = 1 := mul_eq_right.1 (hy s)
  rw [(map_eq_one_iff k hk).1 hs, map_one, inv_one, one_mul, one_mul]
  exact one_mem _

end TreeAction
