/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.KTheory.FHT.TorusPart
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Existence
import Canon.Lemmas.FurtherProofs.PushForward.RepUnits
import Canon.Lemmas.FurtherProofs.PushForward.ThomLines
import Canon.Lemmas.FurtherProofs.PushForward.ThomSubgroup

/-!
# The Thom isomorphism of a power of a simply connected compact group

The factors of a power of a simply connected compact group have coherent states, for which only the
elements of the maximal torus keep the line of the state.  So the Thom isomorphism descends from
the power of the torus to that of the group, one factor after the other.

## Main definitions

* `KTheory.CoherentStates.comap`: coherent states along a surjection.

## Main results

* `KTheory.SpinorModule.thomHom_bijective_of_comap`: the reduction to a subgroup.
* `KTheory.SpinorModule.thomHom_bijective`: the Thom isomorphism.
-/

noncomputable section

open LieAlgebra LieStrata Topology
open FurtherProofs.CoherentStates
open KTheory.ConjugationTwisting
open scoped OnePoint

namespace KTheory

section comap

variable {K G : Type*} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]

/-- The pull-back of coherent states along a surjection. -/
def CoherentStates.comap (C : CoherentStates G) (q : K →* G) (hq : Continuous q)
    (hs : Function.Surjective q) : CoherentStates K where
  dim := C.dim
  rep N := (C.rep N).comp q
  irreducible N := ⟨(C.irreducible N).pos, (C.irreducible N).continuous.comp hq, fun W hW =>
    (C.irreducible N).irreducible W fun g w hw => by
      obtain ⟨k, rfl⟩ := hs g
      exact hW k w hw⟩
  state := C.state
  costate := C.costate
  overlap k := C.overlap (q k)
  overlap_one := by rw [map_one, C.overlap_one]
  overlap_inv k := by rw [map_inv, C.overlap_inv]
  norm_overlap_le k := C.norm_overlap_le (q k)
  costate_dotProduct N k := C.costate_dotProduct N (q k)
  growth := C.growth
  dim_le := C.dim_le

/-- The pulled back representations generate the unit ideal. -/
theorem CoherentStates.GeneratesUnit.comap [IsTopologicalGroup K] [CompactSpace K]
    {C : CoherentStates G} (h : C.GeneratesUnit) {q : K →* G} (hq : Continuous q)
    (hs : Function.Surjective q) : (C.comap q hq hs).GeneratesUnit := fun M => by
  obtain ⟨s, a, hsum⟩ := h M
  have he : ∀ k z, AlgHom.id ℂ ℂ ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) (q k) z) =
      (1 : K →* (ℂ →ₐ[ℂ] ℂ)) k (AlgHom.id ℂ ℂ z) := fun _ _ => rfl
  have hrep : ∀ N k, equivariantK0.character k ((C.comap q hq hs).repClass N) =
      equivariantK0.character (q k) (C.repClass N) := fun N k =>
    (equivariantK0.character_idemClass_one ((C.comap q hq hs).irreducible N).continuous k).trans
      (equivariantK0.character_idemClass_one (C.irreducible N).continuous (q k)).symm
  refine ⟨s, fun j => restrictMap he hq (a j), equivariantK0.eq_of_character_eq fun k => ?_⟩
  have h1 := congrArg (equivariantK0.character (q k)) hsum
  rw [map_sum] at h1 ⊢
  refine Eq.trans ?_ (h1.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := character_k0Product (isCommutingPair_scalars (1 : K →* (ℂ →ₐ[ℂ] ℂ))) k
      (restrictMap he hq (a j)) ((C.comap q hq hs).repClass (M + j))
    have h3 := character_k0Product (isCommutingPair_scalars (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (q k) (a j)
      (C.repClass (M + j))
    refine h2.trans (Eq.trans ?_ h3.symm)
    rw [hrep, character_restrictMap]
  · exact (character_repOne (q k)).trans (character_repOne k).symm

end comap

namespace SpinorModule

section restrict

variable {G K V : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V] [MulAction K V] [ContinuousSMul K V] {q : V → ℝ} (S : SpinorModule G V q)
  (ψ : K →* G) (hψ : Continuous ψ) (hV : ∀ (k : K) (v : V), k • v = ψ k • v)

/-- **The Thom class restricts to that of the restricted spinors.** -/
theorem restrictScalarFun_scalarThomClass :
    restrictScalarFun hψ hV S.scalarThomClass = (S.comap ψ hψ hV).scalarThomClass := by
  rw [scalarThomClass, IsProperSymbol.symbolClass, map_sub, restrictScalarFun,
    restrictMap_idemClass, restrictMap_idemClass]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact idemClass_of_eq _ _ _ _ _ rfl
  · exact idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero _) (map_one _))

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [LocallyCompactSpace V]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [CompleteSpace A] (α : AlgAction G A) {C : CoherentStates G}

/-- **The Thom isomorphism descends** from a subgroup that contains the elements which keep the line
of a coherent state. -/
theorem thomHom_bijective_of_comap (hC : C.GeneratesUnit)
    (hL : ∀ g, ‖C.overlap g‖ = 1 → g ∈ Set.range ψ) (hsum : HasRestrictedSummands ψ)
    (h : Function.Bijective ((S.comap ψ hψ hV).thomHom (α.comap ψ hψ))) :
    Function.Bijective (S.thomHom α) := by
  refine α.thomHom_bijective_of_restrict hψ hV S.map_infty_scalarThomClass hC hL hsum ?_
  have key : ∀ b, b = (S.comap ψ hψ hV).scalarThomClass → ∀ hb : equivariantK0.map
      (evalHom (∞ : OnePoint V)) (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ))
        fun _ => continuous_id) b = 0, Function.Bijective ((α.comap ψ hψ).thomHom hb) := by
    rintro _ rfl hb
    exact h
  exact key _ (S.restrictScalarFun_scalarThomClass ψ hψ hV) _

end restrict

section power

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] {T : Subgroup G} {p : Type*}
  [Fintype p] [DecidableEq p] {ι : G →* Matrix p p ℂ} {C : CoherentStates G} {m : ℕ} {V : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyCompactSpace V] {q : V → ℝ} {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]

/-- **The Thom isomorphism of the subgroups of a power** of the elements with some of their entries
in the torus, by induction on the other entries. -/
theorem thomHom_bijective_of_range (hι : Continuous ι) (hιi : Function.Injective ι)
    (hT : IsClosed (T : Set G)) (hTc : IsPreconnected (T : Set G))
    (hcomm : ∀ s ∈ T, ∀ t ∈ T, s * t = t * s) (hC : C.GeneratesUnit)
    (hL : ∀ g, ‖C.overlap g‖ = 1 → g ∈ T) (s : Finset (Fin m)) :
    ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MulAction K V] [ContinuousSMul K V] (j : K →* (Fin m → G)), Continuous j →
      Function.Injective j → (∀ u, u ∈ Set.range j ↔ ∀ i, i ∉ s → u i ∈ T) →
      ∀ (S : SpinorModule K V q) (α : AlgAction K A), Function.Bijective (S.thomHom α) := by
  induction s using Finset.induction_on with
  | empty =>
    intro K _ _ _ _ _ _ j hj hji hr S α
    let _ : CommGroup K :=
      { ‹Group K› with
        mul_comm := fun a b => hji (by
          rw [map_mul, map_mul]
          exact funext fun i => hcomm _ ((hr _).1 ⟨a, rfl⟩ i (Finset.notMem_empty i)) _
            ((hr _).1 ⟨b, rfl⟩ i (Finset.notMem_empty i))) }
    have : PreconnectedSpace K := ⟨by
      rw [← (hj.isClosedEmbedding hji).isInducing.isPreconnected_image, Set.image_univ,
        show Set.range j = Set.univ.pi fun _ => (T : Set G) from Set.ext fun u => by simp [hr]]
      exact isPreconnected_univ_pi fun _ => hTc⟩
    exact S.thomHom_bijective_of_comm α
  | insert i s hi ih =>
    intro K _ _ _ _ _ _ j hj hji hr S α
    -- the entry `i` and the subgroup where it is in the torus
    let e : K →* G := (Pi.evalMonoidHom (fun _ : Fin m => G) i).comp j
    have he : Continuous e := (continuous_apply i).comp hj
    have hes : Function.Surjective e := fun g => by
      obtain ⟨k, hk⟩ := (hr (Pi.mulSingle i g)).2 fun i' hi' => by
        have h : i' ≠ i := fun h => hi' (by rw [h]; exact Finset.mem_insert_self i s)
        rw [Pi.mulSingle_eq_of_ne h]
        exact one_mem T
      exact ⟨k, (congrFun hk i).trans (by simp)⟩
    let H : Subgroup K := T.comap e
    have hHc : CompactSpace H := isCompact_iff_compactSpace.1 (hT.preimage he).isCompact
    -- a faithful representation of the power
    let R : K →* Matrix (p × Fin m) (p × Fin m) ℂ :=
      (Matrix.blockDiagonalRingHom p (Fin m) ℂ).toMonoidHom.comp
        ((MonoidHom.pi fun i' => ι.comp (Pi.evalMonoidHom (fun _ : Fin m => G) i')).comp j)
    have hR : Continuous R :=
      (continuous_pi fun i' => hι.comp ((continuous_apply i').comp hj)).matrix_blockDiagonal
    have hRi : Function.Injective R := fun a b hab => hji (funext fun i' =>
      hιi (congrFun (Matrix.blockDiagonal_injective hab) i'))
    refine S.thomHom_bijective_of_comap H.subtype continuous_subtype_val (fun _ _ => rfl) α
      (hC.comap he hes) (fun k hk => ⟨⟨k, hL _ hk⟩, rfl⟩)
      (RestrictedRep.hasRestrictedSummands R hR hRi continuous_subtype_val Subtype.val_injective) ?_
    refine ih (j.comp H.subtype) (hj.comp continuous_subtype_val)
      (hji.comp Subtype.val_injective) (fun u => ⟨?_, fun hu => ?_⟩) _ _
    · rintro ⟨k, rfl⟩ i' hi'
      by_cases h : i' = i
      · rw [h]
        exact k.2
      · exact (hr _).1 ⟨k, rfl⟩ i' (by simp [h, hi'])
    · obtain ⟨k, rfl⟩ := (hr u).2 fun i' hi' => hu i' fun h => hi' (Finset.mem_insert_of_mem h)
      exact ⟨⟨k, hu i hi⟩, rfl⟩

end power

section group

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n]
  [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}

/-- **The Thom isomorphism of a power of a simply connected compact group.** -/
theorem thomHom_bijective (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) {k : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyCompactSpace V]
    [MulAction (Fin k → G) V] [ContinuousSMul (Fin k → G) V] {q : V → ℝ}
    (S : SpinorModule (Fin k → G) V q) {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A] (α : AlgAction (Fin k → G) A) :
    Function.Bijective (S.thomHom α) := by
  obtain ⟨C, hC, hL⟩ := hF.exists_coherentStates
  refine thomHom_bijective_of_range (T := hF.torusGroup)
    (ι := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
    (continuous_subtype_val.comp continuous_subtype_val) toMatrix_injective
    hF.isCompact_torusGroup.isClosed (isConnected_range hF.continuous_torusElement).isPreconnected
    (fun s hs t ht => hF.commute_of_mem_torusGroup hs ht) hC (fun g hg => ?_) Finset.univ
    (MonoidHom.id (Fin k → G)) continuous_id Function.injective_id (fun u => by simp) S α
  obtain ⟨x, rfl⟩ := hL g hg
  exact hF.torusElement_mem x

end group

end SpinorModule

end KTheory
