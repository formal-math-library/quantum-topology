/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.Closure
import Canon.Lemmas.FurtherNotions.FusionRing.Modular
import Canon.Lemmas.RootSystem.Normalization

/-!
# The fusion rules are those of the characters

The numbers of fusion forms are the structure constants of the Verlinde ring, for every simple Lie
algebra, every level and all labels (`FurtherNotions.FusionRing.isCharacterProduct`).  For small weights
this is `FurtherNotions.FusionRing.sum_finrank_fusionForms_smul_simpleClass`.  The difference of the two
modular matrices satisfies linear relations that carry it to all labels.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup LevelVacua Verlinde
  FarTopology.ConformalBlocks

namespace FurtherNotions.FusionRing

variable {D : LevelData} {C : CartanDatum D.index}

/-- The product formula at the points of the torus. -/
theorem isCharacterProduct_iff [Fintype D.Label] {a x : D.Label} :
    IsCharacterProduct C a x ↔ ∀ σ, ∑ y : D.Label,
      (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℂ) *
        simpleClass C D.level (fun i => (y.1 i : ℤ)) σ =
      simpleClass C D.level (fun i => (a.1 i : ℤ)) σ *
        simpleClass C D.level (fun i => (x.1 i : ℤ)) σ := by
  refine funext_iff.trans (forall_congr' fun σ => ?_)
  refine Eq.congr_left ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_))
  exact (zsmul_eq_mul _ _).trans (by rw [Int.cast_natCast])

/-- The fusion rules of a simple Lie algebra, for a normalised symmetrizer. -/
theorem isCharacterProduct_of_isSimple (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark)
    [Fintype D.Label] (a x : D.Label) : IsCharacterProduct C a x := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_deviation hC hA hcm
  have hsmall (a : D.Label) (ha : ∑ i, D.datum.comark i * a.1 i ≤ 2) (x : D.Label) :
      IsCharacterProduct C a x :=
    sum_finrank_fusionForms_smul_simpleClass hC hA hcm
      ((add_le_add ha x.2).trans_eq (Nat.add_comm _ _))
  refine h4 (eq_zero_of_relations hC hA hcm (fun a ha => h1 a (hsmall a ha))
    (fun a x hax => h2 a x (sum_finrank_fusionForms_smul_simpleClass hC hA hcm hax))
    fun a x ha hx => ?_) a x
  simpa only [mul_comm] using h3 a x (hsmall a ha) hx

/-- Multiples of a Cartan datum have the same comarks. -/
theorem comark_eq_of_isMultiple {I : Type*} [Fintype I] [DecidableEq I] {C C' : CartanDatum I}
    {m : ℕ} (h : C.IsMultiple C' m) : C'.comark = C.comark :=
  funext fun i => by
    simp only [CartanDatum.comark, h.corootPairing_eq, h.highestRoot_eq]

variable (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (hcm : D.datum.comark = C.comark)

include hC hI hcm

/-- The labels are the weights of the level. -/
theorem exists_labelEquiv :
    ∃ e : D.Label ≃ {x // x ∈ levelWeights C D.level}, ∀ x i, (e x).1 i = x.1 i := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  obtain ⟨e, he⟩ := LevelData.exists_labelEquiv hs (hcm.trans (comark_eq_of_isMultiple hm).symm)
  exact ⟨e.trans (Equiv.subtypeEquivRight fun x => by rw [hm.levelWeights_eq]), he⟩

/-- **The fusion rules of a simple Lie algebra**: the fusion product of two labels is that of the
classes of their characters. -/
theorem isCharacterProduct (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) [Fintype D.Label]
    (a x : D.Label) : IsCharacterProduct C a x := by
  obtain ⟨C', m, hm, hs⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  have h := isCharacterProduct_of_isSimple hs (fun i j => by rw [hm.cartan_eq, hA])
    (hcm.trans (comark_eq_of_isMultiple hm).symm) a x
  refine isCharacterProduct_iff.2 fun σ => ?_
  have hσ := isCharacterProduct_iff.1 h ⟨σ.1, by rw [hm.levelWeights_eq]; exact σ.2⟩
  simpa only [hm.simpleClass_eq D.level _ σ ⟨σ.1, _⟩ rfl] using hσ

end FurtherNotions.FusionRing
