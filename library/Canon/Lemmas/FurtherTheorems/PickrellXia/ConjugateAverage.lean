/-
Conjugation invariant sets of representations in a compact group made from sets invariant under
inner automorphisms.
-/
import Canon.Lemmas.Goldman.Ergodicity.SlicePieces
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Almost all conjugates of a representation

Let a measurable set `A` of representations in a compact group be invariant under composition with
inner automorphisms.  Composing with an inner automorphism is conjugating by a value of the
representation, so if the values and the centre generate a dense subgroup then almost all
conjugates of the representation lie in `A`, or almost all lie outside.  The representations with
almost all conjugates in `A` form a conjugation invariant measurable set, which is the preimage of
a measurable set of classes.

## Main results

* `FurtherTheorems.PickrellXia.polishSpace_hom`: the representations form a Polish space.
* `FurtherTheorems.PickrellXia.ae_conj_mem_or_notMem`: zero or one.
* `FurtherTheorems.PickrellXia.measurableSet_setOf_ae_conj_mem`: measurability.
* `FurtherTheorems.PickrellXia.measurableSet_classes`: measurable sets of classes.
-/

open Set Filter MeasureTheory Function Goldman TopologicalSpace
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

section Topology

variable {π G : Type*} [Group π] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation of representations is continuous in both arguments. -/
theorem continuous_conjHom_prod :
    letI := homTopology π G
    Continuous fun z : G × (π →* G) => conjHom z.1 z.2 := by
  let _ := homTopology π G
  refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
  have h : Continuous fun z : G × (π →* G) => z.2 γ :=
    ((continuous_apply γ).comp continuous_induced_dom).comp continuous_snd
  exact (continuous_fst.mul h).mul continuous_fst.inv

/-- The representations of a surface group in a compact metrisable group form a Polish space. -/
theorem polishSpace_hom [CompactSpace G] [T2Space G] [SecondCountableTopology G] {g : ℕ}
    (e : π ≃* SurfaceGroup g) : @PolishSpace (π →* G) (homTopology π G) := by
  let _ := homTopology π G
  have hi : Topology.IsInducing fun φ : π →* G => (φ : π → G) := ⟨rfl⟩
  have hcl : IsClosed (range fun φ : π →* G => (φ : π → G)) := by
    have : range (fun φ : π →* G => (φ : π → G)) = ⋂ (a) (b), {f | f (a * b) = f a * f b} :=
      Subset.antisymm
        (range_subset_iff.2 fun φ => mem_iInter₂.2 fun a b => map_mul φ a b)
        fun f hf => ⟨MonoidHom.mk' f fun a b => mem_iInter₂.1 hf a b, rfl⟩
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (continuous_apply _)
      ((continuous_apply a).mul (continuous_apply b))
  have : CompactSpace (π →* G) := ⟨by
    rw [hi.isCompact_iff, image_univ]
    exact hcl.isCompact⟩
  have : T2Space (π →* G) := (Topology.IsEmbedding.mk hi DFunLike.coe_injective).t2Space
  have : SecondCountableTopology (π →* G) := (isInducing_genValues e).secondCountableTopology
  have := metrizableSpace_of_t3_secondCountable (π →* G)
  let _ := metrizableSpaceMetric (π →* G)
  infer_instance

/-- A conjugation invariant measurable set of representations comes from a measurable set of
classes. -/
theorem measurableSet_classes [CompactSpace G] [T2Space G] [SecondCountableTopology G] {g : ℕ}
    (e : π ≃* SurfaceGroup g) {A : Set (π →* G)}
    (hA : MeasurableSet[@borel _ (homTopology π G)] A)
    (hconj : ∀ (k : G), ∀ φ ∈ A, conjHom k φ ∈ A) :
    MeasurableSet[@borel _ (homConjTopology π G)] (HomConj.mk '' A) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  have := polishSpace_hom (G := G) e
  let _ : MeasurableSpace (π →* G) := borel _
  have : BorelSpace (π →* G) := ⟨rfl⟩
  let _ : MeasurableSpace (HomConj π G) := borel _
  have : BorelSpace (HomConj π G) := ⟨rfl⟩
  have := WittenVolume.secondCountableTopology_conjOrbits (G := G) (Fin g × Fin 2)
  have he := (isClosedEmbedding_toOrbit (G := G) e).isEmbedding
  have := he.t2Space
  have := he.secondCountableTopology
  have hc : Continuous (HomConj.mk : (π →* G) → HomConj π G) := continuous_coinduced_rng
  refine (hc.measurable.measurableSet_preimage_iff_of_surjective Quot.mk_surjective).1 ?_
  convert hA
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro φ ⟨ρ, hρ, h⟩
  obtain ⟨k, rfl⟩ := Quotient.exact h
  exact hconj k ρ hρ

section Measure

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

/-- The representations with almost all conjugates in a measurable set form a measurable set. -/
theorem measurableSet_setOf_ae_conj_mem [SFinite μ] [SecondCountableTopology G]
    {A : Set (π →* G)} (hA : MeasurableSet[@borel _ (homTopology π G)] A) :
    MeasurableSet[@borel _ (homTopology π G)] {φ : π →* G | ∀ᵐ k ∂μ, conjHom k φ ∈ A} := by
  let _ := homTopology π G
  let _ : MeasurableSpace (π →* G) := borel _
  have : BorelSpace (π →* G) := ⟨rfl⟩
  have hP : MeasurableSet {z : (π →* G) × G | conjHom z.2 z.1 ∉ A} :=
    (continuous_conjHom_prod.comp continuous_swap).measurable hA.compl
  exact measurable_measure_prodMk_left hP (measurableSet_singleton 0)

/-- **Zero or one.**  For a measurable set of representations invariant under inner automorphisms,
and a representation whose values generate with the centre a dense subgroup, almost all conjugates
lie in the set or almost all lie outside. -/
theorem ae_conj_mem_or_notMem [IsFiniteMeasure μ] [μ.InnerRegular] [μ.IsMulRightInvariant]
    [T2Space G] [SecondCountableTopology G] {φ : π →* G}
    (hφ : ∀ H : Subgroup G, IsClosed (H : Set G) → Subgroup.center G ≤ H → (∀ γ, φ γ ∈ H) → H = ⊤)
    {A : Set (π →* G)} (hA : MeasurableSet[@borel _ (homTopology π G)] A)
    (hinn : ∀ (γ : π), ∀ ρ ∈ A, ρ.comp (MulAut.conj γ).toMonoidHom ∈ A) :
    (∀ᵐ k ∂μ, conjHom k φ ∈ A) ∨ ∀ᵐ k ∂μ, conjHom k φ ∉ A := by
  let _ := homTopology π G
  let _ : MeasurableSpace (π →* G) := borel _
  have : BorelSpace (π →* G) := ⟨rfl⟩
  let S : Set G := {k | conjHom k φ ∈ A}
  have hS : MeasurableSet S :=
    (continuous_conjHom_prod.comp (Continuous.prodMk_left φ)).measurable hA
  -- right translations that keep the set
  let H : Subgroup G :=
    { carrier := {h | ∀ k, k * h ∈ S ↔ k ∈ S}
      one_mem' := fun k => by rw [mul_one]
      mul_mem' := fun {a b} ha hb k => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha k => by rw [← ha, inv_mul_cancel_right] }
  have hZ : Subgroup.center G ≤ H := fun z hz k => by
    have : conjHom (k * z) φ = conjHom k φ := MonoidHom.ext fun δ => by
      have h := Subgroup.mem_center_iff.1 hz (φ δ)
      simp [mul_assoc, ← h]
    show conjHom (k * z) φ ∈ A ↔ conjHom k φ ∈ A
    rw [this]
  have hval : ∀ γ, φ γ ∈ H := fun γ k => by
    have h1 : conjHom (k * φ γ) φ = (conjHom k φ).comp (MulAut.conj γ).toMonoidHom :=
      MonoidHom.ext fun δ => by simp [mul_assoc]
    have h2 : conjHom k φ = (conjHom (k * φ γ) φ).comp (MulAut.conj γ⁻¹).toMonoidHom :=
      MonoidHom.ext fun δ => by simp [mul_assoc]
    show conjHom (k * φ γ) φ ∈ A ↔ conjHom k φ ∈ A
    exact ⟨fun h => h2 ▸ hinn γ⁻¹ _ h, fun h => h1 ▸ hinn γ _ h⟩
  have hd : Dense (H : Set G) := by
    have h := hφ H.topologicalClosure H.isClosed_topologicalClosure
      (hZ.trans H.le_topologicalClosure) fun γ => H.le_topologicalClosure (hval γ)
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, h, Subgroup.coe_top]
  refine eventuallyConst_set.1 (aeconst_of_dense_setOfPred_preimage_smul_eq (M := Gᵐᵒᵖ)
    hS.nullMeasurableSet ?_)
  refine (hd.preimage MulOpposite.opHomeomorph.symm.isOpenMap).mono fun h hh => ?_
  exact Set.ext fun k => hh k

end Measure

end Topology

end FurtherTheorems.PickrellXia
