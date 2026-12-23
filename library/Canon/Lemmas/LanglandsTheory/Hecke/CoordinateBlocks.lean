import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Mathlib.LinearAlgebra.Pi

/-!
# Submodules of coordinates with blocks, and closed conditions

Coordinates in `A^(J × ι)` of a family indexed by `J` are the submodules stable under the
projections to the blocks.  A condition on algebras under `A` is closed when it holds exactly
where an ideal vanishes; conditions may be imposed one after another on the closed parts.

## Main definitions

* `LanglandsTheory.Hecke.blockSubmodule`, `LanglandsTheory.Hecke.blockPart`: the submodule of a
  family and the parts of a submodule.
* `LanglandsTheory.Hecke.IsClosedCondition`: closed conditions.

## Main results

* `LanglandsTheory.Hecke.extendSubmodule_blockSubmodule`
* `LanglandsTheory.Hecke.exists_ideal_eq_blockSubmodule`
* `LanglandsTheory.Hecke.IsClosedCondition.inf_of_quotient`
-/

noncomputable section

universe u

open Grassmannian (extendSubmodule vectorMap)
open scoped Matrix

namespace LanglandsTheory.Hecke

section Blocks

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
  {J ι : Type u} [Fintype J] [DecidableEq J] [Fintype ι]

variable (A J ι) in
/-- The vectors supported in one block. -/
def blockIncl (j : J) : (ι → A) →ₗ[A] (J × ι → A) where
  toFun v p := if p.1 = j then v p.2 else 0
  map_add' v w := funext fun p => by
    by_cases h : p.1 = j <;> simp [h]
  map_smul' a v := funext fun p => by
    by_cases h : p.1 = j <;> simp [h]

/-- The submodule with given parts in the blocks. -/
def blockSubmodule (N : J → Submodule A (ι → A)) : Submodule A (J × ι → A) :=
  ⨅ j, (N j).comap (LinearMap.funLeft A A fun i => (j, i))

/-- The part of a submodule in a block. -/
def blockPart (N : Submodule A (J × ι → A)) (j : J) : Submodule A (ι → A) :=
  N.comap (blockIncl A J ι j)

omit [Fintype J] [DecidableEq J] [Fintype ι] in
theorem mem_blockSubmodule {N : J → Submodule A (ι → A)} {v : J × ι → A} :
    v ∈ blockSubmodule N ↔ ∀ j, (fun i => v (j, i)) ∈ N j := by
  simp only [blockSubmodule, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

omit [Fintype J] [Fintype ι] in
theorem blockIncl_mem_blockSubmodule {N : J → Submodule A (ι → A)} {j : J} {v : ι → A} :
    blockIncl A J ι j v ∈ blockSubmodule N ↔ v ∈ N j := by
  rw [mem_blockSubmodule]
  refine ⟨fun h => ?_, fun h l => ?_⟩
  · simpa [blockIncl] using h j
  · by_cases hl : l = j
    · subst hl
      simpa [blockIncl] using h
    · simp [blockIncl, hl]
      exact zero_mem _

omit [Fintype J] [Fintype ι] in
/-- The parts of the submodule of a family are the family. -/
theorem blockPart_blockSubmodule (N : J → Submodule A (ι → A)) (j : J) :
    blockPart (blockSubmodule N) j = N j :=
  Submodule.ext fun _ => blockIncl_mem_blockSubmodule

omit [Fintype ι] in
theorem eq_sum_blockIncl (v : J × ι → A) : v = ∑ j, blockIncl A J ι j fun i => v (j, i) := by
  funext p
  simp [Finset.sum_apply, blockIncl]

omit [Fintype J] [Fintype ι] in
theorem vectorMap_blockIncl (j : J) (v : ι → A) :
    vectorMap B (blockIncl A J ι j v) = blockIncl B J ι j (vectorMap B v) := by
  funext p
  by_cases h : p.1 = j <;> simp [blockIncl, h]

omit [Fintype ι] in
/-- Extension of scalars commutes with the blocks. -/
theorem extendSubmodule_blockSubmodule (N : J → Submodule A (ι → A)) :
    extendSubmodule B (blockSubmodule N) = blockSubmodule fun j => extendSubmodule B (N j) := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_blockSubmodule.2 fun j =>
      Grassmannian.vectorMap_mem_extendSubmodule (mem_blockSubmodule.1 hv j)
  · rw [eq_sum_blockIncl v]
    refine sum_mem fun j _ => ?_
    have h : extendSubmodule B (N j) ≤
        (extendSubmodule B (blockSubmodule N)).comap (blockIncl B J ι j) := Submodule.span_le.2 (by
      rintro _ ⟨w, hw, rfl⟩
      show blockIncl B J ι j (vectorMap B w) ∈ extendSubmodule B (blockSubmodule N)
      rw [← vectorMap_blockIncl]
      exact Grassmannian.vectorMap_mem_extendSubmodule (blockIncl_mem_blockSubmodule.2 hw))
    exact h (mem_blockSubmodule.1 hv j)

omit [DecidableEq J] [Fintype ι] in
/-- Projective quotients in the blocks give a projective quotient. -/
theorem projective_quotient_blockSubmodule (N : J → Submodule A (ι → A))
    (h : ∀ j, Module.Projective A ((ι → A) ⧸ N j)) :
    Module.Projective A ((J × ι → A) ⧸ blockSubmodule N) := by
  classical
  let p : ((J × ι → A) ⧸ blockSubmodule N) →ₗ[A] Π₀ j, (ι → A) ⧸ N j :=
    DFinsupp.linearEquivFunOnFintype.symm.toLinearMap ∘ₗ (blockSubmodule N).liftQ
      (LinearMap.pi fun j => (N j).mkQ ∘ₗ LinearMap.funLeft A A fun i => (j, i))
      (fun v hv => LinearMap.mem_ker.2 (funext fun j =>
        (Submodule.Quotient.mk_eq_zero _).2 (mem_blockSubmodule.1 hv j)))
  let s : (Π₀ j, (ι → A) ⧸ N j) →ₗ[A] (J × ι → A) ⧸ blockSubmodule N :=
    (∑ j, (N j).mapQ (blockSubmodule N) (blockIncl A J ι j)
      (fun v hv => blockIncl_mem_blockSubmodule.2 hv) ∘ₗ LinearMap.proj j) ∘ₗ
        DFinsupp.linearEquivFunOnFintype.toLinearMap
  refine Module.Projective.of_split p s (Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_))
  show (∑ j, (N j).mapQ (blockSubmodule N) (blockIncl A J ι j)
      (fun v hv => blockIncl_mem_blockSubmodule.2 hv) ∘ₗ LinearMap.proj j)
    (DFinsupp.linearEquivFunOnFintype (DFinsupp.linearEquivFunOnFintype.symm
      fun j => (N j).mkQ fun i => v (j, i))) = (blockSubmodule N).mkQ v
  rw [LinearEquiv.apply_symm_apply, LinearMap.sum_apply]
  conv_rhs => rw [eq_sum_blockIncl v, map_sum]
  exact Finset.sum_congr rfl fun j _ => rfl

variable (N : Submodule A (J × ι → A)) [Module.Projective A ((J × ι → A) ⧸ N)]

/-- **An ideal decides when a submodule is that of a family**, the family being its parts. -/
theorem exists_ideal_eq_blockSubmodule : ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra A B],
    ((∃ M, extendSubmodule B N = blockSubmodule M) ↔ 𝔞 ≤ RingHom.ker (algebraMap A B)) := by
  classical
  obtain ⟨𝔞, h⟩ := Grassmannian.exists_ideal_stable_extendSubmodule.{u, u} N
    (Set.range fun j : J => Matrix.diagonal fun p : J × ι => if p.1 = j then (1 : A) else 0)
  refine ⟨𝔞, fun B _ _ => Iff.trans ?_ (h B)⟩
  have hd : ∀ (j : J) (v : J × ι → B), (Matrix.diagonal fun p : J × ι =>
      if p.1 = j then (1 : A) else 0).map (algebraMap A B) *ᵥ v =
        blockIncl B J ι j fun i => v (j, i) := fun j v => funext fun p => by
    rw [Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal]
    obtain ⟨l, i⟩ := p
    by_cases hl : l = j
    · subst hl
      simp [blockIncl]
    · simp [blockIncl, hl]
  constructor
  · rintro ⟨M, hM⟩ _ ⟨j, rfl⟩ v hv
    rw [hd, hM]
    exact blockIncl_mem_blockSubmodule.2 (mem_blockSubmodule.1 (hM ▸ hv) j)
  · intro hst
    refine ⟨blockPart (extendSubmodule B N), le_antisymm (fun v hv => ?_) fun v hv => ?_⟩
    · exact mem_blockSubmodule.2 fun j => Submodule.mem_comap.2 (hd j v ▸ hst _ ⟨j, rfl⟩ v hv)
    · rw [eq_sum_blockIncl v]
      exact sum_mem fun j _ => mem_blockSubmodule.1 hv j

omit [Fintype J] [Fintype ι] [Module.Projective A ((J × ι → A) ⧸ N)] in
/-- The parts of a submodule of a family with projective quotient have projective quotients. -/
theorem projective_quotient_of_blockSubmodule (M : J → Submodule A (ι → A))
    (h : Module.Projective A ((J × ι → A) ⧸ blockSubmodule M)) (j : J) :
    Module.Projective A ((ι → A) ⧸ M j) := by
  refine Module.Projective.of_split
    ((M j).mapQ (blockSubmodule M) (blockIncl A J ι j) fun v hv =>
      blockIncl_mem_blockSubmodule.2 hv)
    ((blockSubmodule M).mapQ (M j) (LinearMap.funLeft A A fun i => (j, i)) fun v hv =>
      mem_blockSubmodule.1 hv j)
    (Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_))
  show (M j).mkQ (fun i => blockIncl A J ι j v (j, i)) = (M j).mkQ v
  simp [blockIncl]

end Blocks

section Closed

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- A condition on algebras under `A` that holds exactly where an ideal vanishes. -/
def IsClosedCondition (S : ∀ (B : Type u) [CommRing B] [Algebra k B], (A →ₐ[k] B) → Prop) : Prop :=
  ∃ 𝔞 : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] (g : A →ₐ[k] B),
    S B g ↔ 𝔞 ≤ RingHom.ker g

/-- A condition equivalent to a closed one is closed. -/
theorem IsClosedCondition.congr
    {S S' : ∀ (B : Type u) [CommRing B] [Algebra k B], (A →ₐ[k] B) → Prop}
    (h : IsClosedCondition S)
    (e : ∀ (B : Type u) [CommRing B] [Algebra k B] (g : A →ₐ[k] B), S B g ↔ S' B g) :
    IsClosedCondition S' :=
  h.imp fun _ h B _ _ g => (e B g).symm.trans (h B g)

/-- All of a family of closed conditions form a closed condition. -/
theorem isClosedCondition_forall {ι : Sort*}
    {S : ι → ∀ (B : Type u) [CommRing B] [Algebra k B], (A →ₐ[k] B) → Prop}
    (h : ∀ i, IsClosedCondition (S i)) : IsClosedCondition fun B _ _ g => ∀ i, S i B g := by
  choose 𝔞 h𝔞 using h
  exact ⟨⨆ i, 𝔞 i, fun B _ _ g => (forall_congr' fun i => h𝔞 i B g).trans iSup_le_iff.symm⟩

/-- **A condition closed on a closed part** is closed together with it. -/
theorem IsClosedCondition.inf_of_quotient
    {S : ∀ (B : Type u) [CommRing B] [Algebra k B], (A →ₐ[k] B) → Prop} {𝔞 : Ideal A}
    (hS : ∀ (B : Type u) [CommRing B] [Algebra k B] (g : A →ₐ[k] B),
      S B g → 𝔞 ≤ RingHom.ker g)
    (h : IsClosedCondition (k := k) (A := A ⧸ 𝔞)
      fun B _ _ g => S B (g.comp (Ideal.Quotient.mkₐ k 𝔞))) :
    IsClosedCondition S := by
  obtain ⟨𝔟, h𝔟⟩ := h
  refine ⟨𝔟.comap (Ideal.Quotient.mk 𝔞), fun B _ _ g => ?_⟩
  have hle : 𝔞 ≤ 𝔟.comap (Ideal.Quotient.mk 𝔞) := fun a ha => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact zero_mem _
  have key : ∀ hg : 𝔞 ≤ RingHom.ker g, S B g ↔ 𝔟.comap (Ideal.Quotient.mk 𝔞) ≤ RingHom.ker g :=
    fun hg => by
      have e : (Ideal.Quotient.liftₐ 𝔞 g fun a ha => hg ha).comp (Ideal.Quotient.mkₐ k 𝔞) = g :=
        AlgHom.ext fun _ => rfl
      refine (iff_of_eq (congrArg (S B) e.symm)).trans ((h𝔟 B _).trans ?_)
      constructor
      · exact fun h' a ha => h' ha
      · intro h' b hb
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        exact h' hb
  exact ⟨fun hs => (key (hS B g hs)).1 hs, fun hb => (key (hle.trans hb)).2 hb⟩

end Closed

end LanglandsTheory.Hecke
