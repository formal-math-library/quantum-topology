/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Extension
import Canon.Lemmas.KTheory.Sections.Exact

/-!
# The groups over a finite disjoint union

When finitely many disjoint open invariant parts cover the base of a twisting, the suspended
groups of the base are the products of those of the parts.

## Main results

* `KTheory.CompactOperatorBundle.suspendedRestrictPi`: restriction to all parts.
* `KTheory.CompactOperatorBundle.bijective_suspendedRestrictPi`: it is bijective.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

/-- An endomorphism that fixes the ideal of an extension fixes the suspended classes that die in
the quotient. -/
theorem AlgAction.IsExtension.k0Map_mapValues_eq_self {G I A B : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [NonUnitalNormedRing I]
    [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalNormedRing B]
    [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace I]
    [CompleteSpace A] [CompleteSpace B] {η : AlgAction G I} {α : AlgAction G A}
    {β : AlgAction G B} {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B}
    (h : AlgAction.IsExtension η α β i p) {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [T2Space Y] [ParacompactSpace Y] {d : A →ₙₐ[ℂ] A} (hdc : Continuous d)
    (hd : α.IsEquivariant α d) (hfix : ∀ a, d (i a) = i a) {x : (α.zeroAtInfty Y).k0}
    (hx : AlgAction.k0Map (mapValues Y p h.continuous_right)
      (h.right_equivariant.mapValues h.continuous_right) x = 0) :
    AlgAction.k0Map (mapValues Y d hdc) (hd.mapValues hdc) x = x := by
  obtain ⟨y, rfl⟩ := (h.zeroAtInfty (X := Y)).exists_k0Map_eq (x := x) hx
  rw [AlgAction.k0Map_k0Map]
  exact AlgAction.k0Map_congr _ _
    (fun φ => ZeroAtInftyContinuousMap.ext fun z => hfix (φ z)) y

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {ι : Type*} [Finite ι] {S : ι → SubMulAction G X} (hopen : ∀ i, IsOpen (S i : Set X))
  (hcover : ⋃ i, (S i : Set X) = Set.univ)
  (hdisj : Pairwise fun i j => Disjoint (S i : Set X) (S j))

omit [T2Space X] [TopologicalSpace G] [ContinuousSMul G X] [Finite ι] in
include hopen hcover hdisj in
/-- The parts of a disjoint open cover are closed. -/
theorem isClosed_of_disjoint_cover (i : ι) : IsClosed (S i : Set X) := by
  rw [← isOpen_compl_iff, show (S i : Set X)ᶜ = ⋃ j, ⋃ (_ : j ≠ i), (S j : Set X) from ?_]
  · exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hopen j
  · ext x
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x : x ∈ ⋃ j, (S j : Set X))
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨j, fun e => h (e ▸ hj), hj⟩,
      fun ⟨k, hk, hxk⟩ h => Set.disjoint_left.1 (hdisj hk) hxk h⟩

/-- Cutting a section off outside a clopen invariant part. -/
def cut {C : SubMulAction G X} (hCo : IsOpen (C : Set X)) (hCc : IsClosed (C : Set X)) :
    τ.Sections →ₙₐ[ℂ] τ.Sections :=
  ((τ.isBundleMap_restrict C).extend hCo.isOpenEmbedding_subtypeVal).comp
    ((τ.isBundleMap_restrict C).pullback hCc.isClosedEmbedding_subtypeVal.isProperMap)

omit [Finite ι] in
/-- Cutting off is continuous. -/
theorem continuous_cut {C : SubMulAction G X} (hCo : IsOpen (C : Set X))
    (hCc : IsClosed (C : Set X)) : Continuous (τ.cut hCo hCc) :=
  ((τ.isBundleMap_restrict C).continuous_extend hCo.isOpenEmbedding_subtypeVal).comp
    ((τ.isBundleMap_restrict C).continuous_pullback
      hCc.isClosedEmbedding_subtypeVal.isProperMap)

omit [Finite ι] in
/-- A cut keeps a zero of a section and vanishes off the part. -/
theorem cut_apply_eq_zero {C : SubMulAction G X} (hCo : IsOpen (C : Set X))
    (hCc : IsClosed (C : Set X)) (s : τ.Sections) {q : P}
    (h : τ.proj q ∈ (C : Set X) → s q = 0) : τ.cut hCo hCc s q = 0 := by
  by_cases hq : τ.proj q ∈ (C : Set X)
  · exact ((τ.isBundleMap_restrict C).extend_apply_map hCo.isOpenEmbedding_subtypeVal
      ((τ.isBundleMap_restrict C).pullback hCc.isClosedEmbedding_subtypeVal.isProperMap s)
      ⟨q, hq⟩).trans (h hq)
  · exact (τ.isBundleMap_restrict C).extend_apply_of_not_mem hCo.isOpenEmbedding_subtypeVal _
      fun ⟨c, hc⟩ => hq (hc ▸ c.2)

variable [IsTopologicalGroup G] [CompactSpace G]

omit [Finite ι] in
/-- Cutting off commutes with the actions. -/
theorem isEquivariant_cut {C : SubMulAction G X} (hCo : IsOpen (C : Set X))
    (hCc : IsClosed (C : Set X)) :
    τ.sectionsAction.IsEquivariant τ.sectionsAction (τ.cut hCo hCc) :=
  AlgAction.IsEquivariant.comp
    ((τ.isBundleMap_restrict C).isEquivariant_extend hCo.isOpenEmbedding_subtypeVal)
    ((τ.isBundleMap_restrict C).isEquivariant_pullback
      hCc.isClosedEmbedding_subtypeVal.isProperMap)

variable (Y : Type*) [TopologicalSpace Y]
  (hclosed : ∀ i, IsClosed (S i : Set X))

/-- **The restriction of the suspended groups to every part.** -/
def suspendedRestrictPi :
    (τ.sectionsAction.zeroAtInfty Y).k0 →+
      ∀ i, ((τ.restrict (S i)).sectionsAction.zeroAtInfty Y).k0 :=
  AddMonoidHom.pi fun i =>
    AlgAction.k0Map
      (mapValues Y ((τ.isBundleMap_restrict (S i)).pullback
        (hclosed i).isClosedEmbedding_subtypeVal.isProperMap)
        ((τ.isBundleMap_restrict (S i)).continuous_pullback _))
      (((τ.isBundleMap_restrict (S i)).isEquivariant_pullback _).mapValues
        ((τ.isBundleMap_restrict (S i)).continuous_pullback _))

variable [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space Y] [ParacompactSpace Y]

include hopen hcover hdisj in
/-- **The suspended groups of a finite disjoint union are the products of those of the parts.** -/
theorem bijective_suspendedRestrictPi :
    Function.Bijective (τ.suspendedRestrictPi Y hclosed) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun f => ?_⟩
  · -- a class killed by a part is fixed by cutting off that part
    suffices ∀ s : Finset ι, ∃ (e : τ.Sections →ₙₐ[ℂ] τ.Sections) (hc : Continuous e)
        (he : τ.sectionsAction.IsEquivariant τ.sectionsAction e),
        AlgAction.k0Map (mapValues Y e hc) (he.mapValues hc) x = x ∧
          ∀ φ q, ∀ i ∈ s, τ.proj q ∈ (S i : Set X) → e φ q = 0 by
      obtain ⟨e, hc, he, hex, h0⟩ := this Finset.univ
      rw [← hex]
      refine AlgAction.k0Map_eq_zero _ (fun φ => ZeroAtInftyContinuousMap.ext fun y =>
        Sections.ext fun q => ?_) x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ (τ.proj q) :
        τ.proj q ∈ ⋃ i, (S i : Set X))
      exact h0 (φ y) q i (Finset.mem_univ i) hi
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨NonUnitalAlgHom.id ℂ τ.Sections, continuous_id, fun _ _ => rfl,
        AlgAction.k0Map_eq_id _ (fun _ => rfl) x, by simp⟩
    | insert a t ha ih =>
      obtain ⟨e, hc, he, hex, h0⟩ := ih
      let C : SubMulAction G X :=
        { carrier := (S a : Set X)ᶜ
          smul_mem' := fun g y hy h => hy (by simpa using (S a).smul_mem g⁻¹ h) }
      have hCc : IsClosed (C : Set X) := (hopen a).isClosed_compl
      have hCo : IsOpen (C : Set X) := (hclosed a).isOpen_compl
      have hdx := (τ.isExtension_restrict (hclosed a) (IsCompl.symm
          (show IsCompl (S a : Set X) (C : Set X) from isCompl_compl))).k0Map_mapValues_eq_self
        (τ.continuous_cut hCo hCc) (τ.isEquivariant_cut hCo hCc)
        (fun s => congrArg ((τ.isBundleMap_restrict C).extend hCo.isOpenEmbedding_subtypeVal)
          (Sections.ext fun p => (τ.isBundleMap_restrict C).extend_apply_map
            hCo.isOpenEmbedding_subtypeVal s p))
        (x := x) (congrFun hx a)
      refine ⟨(τ.cut hCo hCc).comp e, (τ.continuous_cut hCo hCc).comp hc,
        AlgAction.IsEquivariant.comp (τ.isEquivariant_cut hCo hCc) he, ?_, fun φ q i hi hq => ?_⟩
      · conv_rhs => rw [← hdx, ← hex, AlgAction.k0Map_k0Map]
        exact AlgAction.k0Map_congr _ _ (fun φ => ZeroAtInftyContinuousMap.ext fun z => rfl) x
      · refine τ.cut_apply_eq_zero hCo hCc _ fun hqC => ?_
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd hq hqC
        · exact h0 φ q i hi hq
  · let ext (i : ι) := AlgAction.k0Map
      (mapValues Y ((τ.isBundleMap_restrict (S i)).extend (hopen i).isOpenEmbedding_subtypeVal)
        ((τ.isBundleMap_restrict (S i)).continuous_extend _))
      (((τ.isBundleMap_restrict (S i)).isEquivariant_extend _).mapValues
        ((τ.isBundleMap_restrict (S i)).continuous_extend _))
    have hsame : ∀ j, τ.suspendedRestrictPi Y hclosed (ext j (f j)) j = f j := fun j => by
      refine (AlgAction.k0Map_k0Map _ _ (f j)).trans (AlgAction.k0Map_eq_id _ (fun φ => ?_) (f j))
      exact ZeroAtInftyContinuousMap.ext fun z => Sections.ext fun p =>
        (τ.isBundleMap_restrict (S j)).extend_apply_map (hopen j).isOpenEmbedding_subtypeVal (φ z) p
    have hother : ∀ i j, i ≠ j → τ.suspendedRestrictPi Y hclosed (ext i (f i)) j = 0 :=
      fun i j hij => by
      refine (AlgAction.k0Map_k0Map _ _ (f i)).trans (AlgAction.k0Map_eq_zero _ (fun φ => ?_) (f i))
      refine ZeroAtInftyContinuousMap.ext fun z => Sections.ext fun p => ?_
      exact (τ.isBundleMap_restrict (S i)).extend_apply_of_not_mem
        (hopen i).isOpenEmbedding_subtypeVal (φ z) fun ⟨c, hc⟩ =>
          Set.disjoint_left.1 (hdisj hij) c.2 (show c.1 ∈ (S j : Set X) from hc ▸ p.2)
    refine ⟨∑ i, ext i (f i), funext fun j => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij => hother i j hij)
      fun h => absurd (Finset.mem_univ j) h]
    exact hsame j

end CompactOperatorBundle

end KTheory
