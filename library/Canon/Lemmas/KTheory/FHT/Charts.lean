/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.GroupChart

/-!
# Charts of the spaces of the push-forwards, and families of open embeddings

The spaces through which the push-forwards on a compact group of matrices are defined are
locally homeomorphic to vector spaces, so a continuous injective map between two of them of the
same dimension is an open embedding, and so is a continuous family of such maps.

## Main results

* `KTheory.HasModel.prod`: charts of a product.
* `KTheory.isOpenEmbedding_family`: a continuous family of injective maps between spaces with
  models of the same dimension.
* `KTheory.ConjugationTwisting.hasModel_conjugation`: charts of the group.
-/

open Topology Module Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

/-- Every point lies in a chart with values in `E`. -/
def HasModel (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] : Prop :=
  ∀ p : X, ∃ φ : OpenPartialHomeomorph X E, p ∈ φ.source

/-- A space homeomorphic to the model has charts. -/
theorem HasModel.of_homeomorph {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (e : X ≃ₜ E) : HasModel X E := fun _ => ⟨e.toOpenPartialHomeomorph, trivial⟩

/-- Charts of a product. -/
theorem HasModel.prod {X Y E F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] [TopologicalSpace F] (hX : HasModel X E) (hY : HasModel Y F) :
    HasModel (X × Y) (E × F) := fun p => by
  obtain ⟨φ, hφ⟩ := hX p.1
  obtain ⟨ψ, hψ⟩ := hY p.2
  exact ⟨φ.prod ψ, hφ, hψ⟩

variable {Y Z E F : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **A continuous family of injective maps between spaces of the same dimension, indexed by the
interval from `0` to `1`, is a family of open embeddings.** -/
theorem isOpenEmbedding_family (hY : HasModel Y E) (hZ : HasModel Z F)
    (hd : finrank ℝ E = finrank ℝ F) (j : ℝ → Y → Z)
    (hc : Continuous fun q : Y × ℝ => j q.2 q.1)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (j t)) :
    IsOpenEmbedding (fun q : Y × Icc (0 : ℝ) 1 => (j q.2 q.1, q.2)) ∧
      ∀ t : Icc (0 : ℝ) 1, IsOpenEmbedding (j t) := by
  let J : Y × ℝ → Z × ℝ := fun q => (j (projIcc 0 1 zero_le_one q.2 : Icc (0 : ℝ) 1) q.1, q.2)
  have hJc : Continuous J := (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd)))).prodMk continuous_snd
  have hJi : Function.Injective J := fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    rw [h2] at h1
    exact Prod.ext (hi _ (projIcc 0 1 zero_le_one q'.2).2 h1) h2
  have hJ : IsOpenMap J := Brouwer.isOpenMap_of_continuous_of_injective
    (E := E × ℝ) (F := F × ℝ) (by rw [finrank_prod, finrank_prod, hd]) (ι := id) continuous_id
    Function.injective_id (hY.prod (HasModel.of_homeomorph (Homeomorph.refl ℝ)))
    (hZ.prod (HasModel.of_homeomorph (Homeomorph.refl ℝ))) hJc hJi
  have hK : IsOpenEmbedding fun q : Y × Icc (0 : ℝ) 1 => (j q.2 q.1, q.2) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
        continuous_snd) (fun q q' h => ?_) fun W hW => ?_
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      rw [h2] at h1
      exact Prod.ext (hi _ q'.2.2 h1) h2
    · have hind : IsInducing fun q : Y × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ)) :=
        IsInducing.id.prodMap IsInducing.subtypeVal
      obtain ⟨V, hV, rfl⟩ := hind.isOpen_iff.1 hW
      have hcont : Continuous fun r : Z × Icc (0 : ℝ) 1 => (r.1, (r.2 : ℝ)) :=
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      refine (congrArg IsOpen (Set.ext fun r => ?_)).mpr ((hJ V hV).preimage hcont)
      simp only [mem_image, mem_preimage, J]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, q.2), hq, by rw [projIcc_of_mem _ q.2.2]⟩
      · rintro ⟨⟨y, s⟩, hys, h⟩
        obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
        obtain ⟨z, t⟩ := r
        change s = (t : ℝ) at h2
        subst h2
        rw [projIcc_of_mem _ t.2] at h1
        exact ⟨(y, t), hys, Prod.ext h1 rfl⟩
  refine ⟨hK, fun t => ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp (continuous_id.prodMk continuous_const)) (hi _ t.2) fun W hW => ?_
  convert (hK.isOpenMap _ (hW.prod isOpen_univ)).preimage
    (continuous_id.prodMk (continuous_const (y := t))) using 1
  ext z
  simp only [mem_image, mem_preimage, mem_prod, mem_univ, and_true, id,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, t, hy, rfl, rfl⟩
  · rintro ⟨y, s, hy, h, rfl⟩
    exact ⟨y, hy, h⟩

namespace ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- Charts of the group, acting on itself by conjugation. -/
theorem hasModel_conjugation [CompactSpace G] : HasModel (Conjugation G) (lieSubmodule G) :=
  exists_groupChart

/-- Charts of the Lie algebra times `ℝ^d`. -/
theorem hasModel_thomSpace (d : ℕ) :
    HasModel (ThomSpace G d) (lieSubmodule G × EuclideanSpace ℝ (Fin d)) :=
  HasModel.of_homeomorph (Homeomorph.refl _)

/-- Charts of the group times `ℝ^d`. -/
theorem hasModel_suspended [CompactSpace G] (d : ℕ) :
    HasModel (Suspended G (Conjugation G) d) (lieSubmodule G × EuclideanSpace ℝ (Fin d)) :=
  hasModel_conjugation.prod (HasModel.of_homeomorph (Homeomorph.refl _))

/-- Charts of the matrices. -/
theorem hasModel_matrixConj : HasModel (MatrixConj G) (Matrix n n ℂ) :=
  HasModel.of_homeomorph (Homeomorph.refl _)

end ConjugationTwisting

end KTheory
