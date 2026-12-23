/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomClass.FibreCoordinates
import Canon.Lemmas.KTheory.ThomClass.GeneratorSpinors
import Canon.Lemmas.KTheory.ThomClass.UnitsConnected

/-!
# Thom classes of bundles with connected stabilisers

If the stabilisers of the points are connected, then the Thom classes of an equivariant vector
bundle are the classes whose restriction to each fibre freely generates the `K`-group of the fibre,
both over the representation ring of the stabiliser and, without the action, over the integers.

## Main results

* `KTheory.EquivariantVectorBundle.isThomClass_iff_isFreeGenerator_of_units`: the criterion, if the
  units of the representation rings of the stabilisers are characters, up to sign.
* `KTheory.EquivariantVectorBundle.isThomClass_iff_isFreeGenerator`: the criterion for connected
  stabilisers.
-/

open Bundle Topology

namespace KTheory.EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)

/-- The stabiliser of a point acts on the fibre by linear maps. -/
theorem exists_linearMap_stabilizer_smul (x : X) (g : MulAction.stabilizer G x) :
    ∃ f : E.Fibre x →ₗ[ℝ] E.Fibre x, ∀ v, f v = g • v := by
  have key : ∀ (y : X) (h : y = x) (L : E.Fibre x →ₗ[ℝ] E.Fibre y),
      ∃ f : E.Fibre x →ₗ[ℝ] E.Fibre x, ∀ v, f v = E.vector ⟨y, L v⟩ h := by
    rintro _ rfl L
    exact ⟨L, fun _ => rfl⟩
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul (g : G) x
  obtain ⟨f, hf⟩ := key _ g.2 L
  refine ⟨f, fun v => TotalSpace.mk_injective (F := ℝ) x ?_⟩
  rw [E.mk_smul, hL, hf]
  exact E.mk_vector _ _

variable {E} [CompactSpace G] [T2Space X]

/-- **Thom classes are free generators on the fibres**, and conversely if the units of the
representation rings of the stabilisers are characters, up to sign: a class on an equivariant vector
bundle is a Thom class if and only if its restriction to the fibre over each point freely generates
the `K`-group of the fibre with compact supports, over the representation ring of the stabiliser
and, without the action, over the integers. -/
theorem isThomClass_iff_isFreeGenerator_of_units
    (hG : ∀ x : X, HasCharacterUnits (MulAction.stabilizer G x)) {u : E.totalK} :
    E.IsThomClass u ↔ ∀ x,
      IsFreeGenerator ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 ∧
      IsFreeGenerator (scalarRestrict (⊥ : Subgroup (MulAction.stabilizer G x))
        ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1) := by
  refine ⟨fun hu x => ⟨hu.isFreeGenerator x, ?_⟩, fun h x => ?_⟩
  · obtain ⟨q, S, hS⟩ := hu x
    rw [hS]
    exact (S.restrictMap_thomClass (⊥ : Subgroup (MulAction.stabilizer G x)).subtype
      continuous_subtype_val fun _ _ => rfl) ▸ SpinorModule.isFreeGenerator_thomClass_of_compact _
  · obtain ⟨n, ⟨e⟩⟩ := E.exists_fibreCoordinates x
    have he : IsInducing e := e.toHomeomorph.isInducing
    have : T2Space (E.Fibre x) := e.toHomeomorph.isEmbedding.t2Space
    have : FiniteDimensional ℝ (E.Fibre x) := e.toLinearEquiv.symm.finiteDimensional
    have : IsTopologicalAddGroup (E.Fibre x) := he.eq_induced ▸ topologicalAddGroup_induced e
    have : ContinuousSMul ℝ (E.Fibre x) := he.continuousSMul continuous_id (map_smul e _ _)
    obtain ⟨q, ⟨S⟩⟩ := exists_spinorModule_of_isFreeGenerator (E.exists_linearMap_stabilizer_smul x)
      (Subtype.prop _) (h x).2
    obtain ⟨S', hS'⟩ := (hG x).exists_eq_thomClass (h x).1 S
    exact ⟨q, S', Subtype.ext hS'⟩

/-- **Thom classes are free generators on the fibres**, and conversely if the stabilisers are
connected: a class on an equivariant vector bundle is a Thom class if and only if its restriction to
the fibre over each point freely generates the `K`-group of the fibre with compact supports, over
the representation ring of the stabiliser and, without the action, over the integers. -/
theorem isThomClass_iff_isFreeGenerator [∀ x : X, ConnectedSpace (MulAction.stabilizer G x)]
    {u : E.totalK} : E.IsThomClass u ↔ ∀ x,
      IsFreeGenerator ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1 ∧
      IsFreeGenerator (scalarRestrict (⊥ : Subgroup (MulAction.stabilizer G x))
        ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1) :=
  isThomClass_iff_isFreeGenerator_of_units fun _ _ _ => exists_eq_charClass_of_repAct_eq_repOne

end KTheory.EquivariantVectorBundle
