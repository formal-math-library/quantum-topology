/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.Blocks
import Canon.Lemmas.FurtherNotions.FusionRing.ClassBasis
import Canon.Lemmas.FurtherNotions.FusionRing.Ring
import Canon.Lemmas.FurtherNotions.FusionRing.Rules
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallFusionLabel

/-!
# The Verlinde algebra is the fusion ring of conformal blocks

## Main results

* `FurtherNotions.FusionRing.exists_basis_mul_eq_finsum`: the structure constants of the Verlinde
  algebra, for the basis of the classes, are the dimensions of the conformal blocks.
* `FurtherNotions.FusionRing.exists_ringEquiv_productRing`: the free abelian group on the
  representations of level `k`, with the dimensions of the conformal blocks as structure constants,
  is the Verlinde algebra.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT LieAlgebra Module QuantumGroup Verlinde FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.FusionRing

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)]

/-- The products of the classes of a product group are those of its factors. -/
theorem productClass_mul_productClass {C : ∀ j, CartanDatum (I j)} {k : J → ℕ} {L : J → Type*}
    [∀ j, Fintype (L j)] {x y : ∀ j, I j → ℤ} {w : ∀ j, L j → I j → ℤ} {n : ∀ j, L j → ℕ}
    (h : ∀ j σ, ∑ z, (n j z : ℂ) * simpleClass (C j) (k j) (w j z) σ =
      simpleClass (C j) (k j) (x j) σ * simpleClass (C j) (k j) (y j) σ) :
    productClass C k x * productClass C k y =
      ∑ z : ∀ j, L j, (∏ j, n j (z j)) • productClass C k fun j => w j (z j) := by
  funext σ
  rw [Finset.sum_apply]
  calc (∏ j, simpleClass (C j) (k j) (x j) (σ j)) * ∏ j, simpleClass (C j) (k j) (y j) (σ j) =
      ∏ j, ∑ z, (n j z : ℂ) * simpleClass (C j) (k j) (w j z) (σ j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => (h j (σ j)).symm
    _ = ∑ z : ∀ j, L j, ∏ j, (n j (z j) : ℂ) * simpleClass (C j) (k j) (w j (z j)) (σ j) :=
        Fintype.prod_sum _
    _ = _ := Finset.sum_congr rfl fun z _ => by
        rw [Finset.prod_mul_distrib, ← Nat.cast_prod, ← nsmul_eq_mul]
        rfl

variable {I g : J → Type} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] [∀ j, LieRing (g j)] [∀ j, LieAlgebra ℂ (g j)]
  [∀ j, FiniteDimensional ℂ (g j)] [∀ j, IsSimple ℂ (g j)] {A : ∀ j, AffineDatum (I j) (g j)}
  {C : ∀ j, CartanDatum (I j)} {k : J → ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

variable (hC : ∀ j, (C j).IsFiniteType) (hI : ∀ j, (C j).IsIndecomposable)
  (hA : ∀ j i i', (A j).gen.A i i' = (C j).cartan i' i) (hcm : ∀ j, (A j).comark = (C j).comark)
  (hX : Surface.IsOfType X 0 0 0) (P : InsertionData X (Fin 3))

include hC hI hA hcm hX

/-- **The structure constants of the Verlinde algebra**, for the basis of the classes, are the
dimensions of the conformal blocks. -/
theorem exists_basis_mul_eq_finsum :
    ∃ b : Basis (∀ j, (A j).Label (k j)) ℤ (productRing C k),
      (∀ x, (b x).1 = productClass C k fun j i => ((x j).1 i : ℤ)) ∧
        ∀ x y, b x * b y = ∑ᶠ z, fusionNumber A k P x y z • b z := by
  have hpos : ∀ j i, 0 < (A j).comark i := fun j i => by
    rw [hcm]
    exact (C j).comark_pos ((hC j).exists_isGreatest_roots (hI j)) i
  let D : J → LevelVacua.LevelData := fun j => (A j).levelData (k j) (hpos j)
  choose ε hε using fun j => exists_labelEquiv (D := D j) (hC j) (hI j) (hcm j)
  obtain ⟨b, hb⟩ := exists_basis_levelClass hC hI k
  let E : (∀ j, (A j).Label (k j)) ≃ ∀ j, {x // x ∈ levelWeights (C j) (k j)} :=
    Equiv.piCongrRight ε
  have hE : ∀ x, (b (E x)).1 = productClass C k fun j i => ((x j).1 i : ℤ) := fun x => by
    rw [hb]
    exact congrArg (productClass C k) (funext fun j => funext (hε j (x j)))
  have : ∀ j, Finite ((A j).Label (k j)) := fun j => (D j).finiteLabel
  have := fun j => Fintype.ofFinite ((A j).Label (k j))
  have hmul (x y : ∀ j, (A j).Label (k j)) (j : J) (σ : {σ // σ ∈ levelWeights (C j) (k j)}) :
      ∑ z : (A j).Label (k j), (finrank ℂ (AffineDatum.fusionForms
        (topAction ((A j).integrableRep (k j) (x j))) (y j) z) : ℂ) *
          simpleClass (C j) (k j) (fun i => (z.1 i : ℤ)) σ =
        simpleClass (C j) (k j) (fun i => ((x j).1 i : ℤ)) σ *
          simpleClass (C j) (k j) (fun i => ((y j).1 i : ℤ)) σ :=
    let : Fintype (D j).Label := this j
    isCharacterProduct_iff.1
      (isCharacterProduct (D := D j) (hC j) (hI j) (hcm j) (hA j) (x j) (y j)) σ
  refine ⟨b.reindex E.symm, fun x => by rw [Basis.reindex_apply, Equiv.symm_symm, hE],
    fun x y => ?_⟩
  rw [finsum_eq_sum_of_fintype]
  refine Subtype.ext ?_
  simp only [Basis.reindex_apply, Equiv.symm_symm, Subring.coe_mul,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, hE,
    fusionNumber_eq_prod P hpos hX]
  exact (productClass_mul_productClass
    (w := fun j (z : (A j).Label (k j)) i => (z.1 i : ℤ)) (hmul x y) :)

/-- **The Verlinde algebra is the fusion ring of conformal blocks.** -/
theorem exists_ringEquiv_productRing :
    ∃ e : FusionRing (fusionNumber A k P) ≃+* productRing C k,
      ∀ x, (e (of _ x)).1 = productClass C k fun j i => ((x j).1 i : ℤ) := by
  have (j : J) : Finite ((A j).Label (k j)) := (A j).finite_label (fun i => by
    rw [hcm]
    exact (C j).comark_pos ((hC j).exists_isGreatest_roots (hI j)) i) (k j)
  obtain ⟨b, hb, hmul⟩ := exists_basis_mul_eq_finsum (k := k) hC hI hA hcm hX P
  obtain ⟨e, he⟩ := exists_ringEquiv b hmul
  exact ⟨e, fun x => by rw [he, hb]⟩

end FurtherNotions.FusionRing
