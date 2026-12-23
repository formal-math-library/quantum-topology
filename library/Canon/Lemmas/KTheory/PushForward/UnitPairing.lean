/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting.RepresentationClass
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.PointClasses
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation

/-!
# Products with the complex numbers

Every twisting is its own tensor product with the complex numbers, on which the group acts trivially,
and the algebra of the compact operators of a Hilbert space with trivial action has a twisted
representation of dimension one.

## Main definitions

* `KTheory.CompactOperatorBundle.unitPairing`: the product with the complex numbers.
* `KTheory.CompactOperatorBundle.scalarCharacter`: the representation by scalars.

## Main results

* `KTheory.CompactOperatorBundle.isRepresentationClass_scalarCharacter`: its class is the unit.
* `KTheory.CompactOperatorBundle.exists_isRepresentationClass_trivialTwisting`: the representation of
  dimension one.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G : Type} {X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (σ : CompactOperatorBundle G X H P)

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- The product of a space with a point is the space. -/
theorem isHomeomorph_fst_punit : IsHomeomorph
    (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 :=
  (Homeomorph.prodUnique X (WithTrivialAction G PUnit.{1})).isHomeomorph

/-- The tensor product of a twisting with the complex numbers. -/
def unitPairing :
    Pairing σ (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ) σ EquivariantMap.fst where
  tensor := LinearMap.flip (LinearMap.lsmul ℂ H)
  inner_tensor v v' w w' := by
    simp [inner_smul_left, inner_smul_right, RCLike.inner_apply]
    ring
  dense_tensor := by
    refine top_unique fun v _ => Submodule.le_topologicalClosure _ ?_
    exact Submodule.subset_span ⟨(v, 1), by simp⟩
  left := AlgHom.id ℂ _
  left_tensor T v w := by simp
  right := (Algebra.ofId ℂ (H →L[ℂ] H)).comp scalarOf
  right_tensor T v w := by
    have h : T w = w • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, scalarOf, h, smul_smul]
    rfl
  frame p _ := p
  continuous_frame := continuous_fst
  proj_frame _ _ := rfl
  frame_smul _ _ _ := rfl
  frame_act_left p r u := ⟨u, rfl, rfl⟩
  frame_act_right p r v := by
    have hz : scalarOf (v : ℂ →L[ℂ] ℂ) * star (scalarOf (v : ℂ →L[ℂ] ℂ)) = 1 := by
      have hn := Unitary.norm_map v (1 : ℂ)
      rw [norm_one] at hn
      rw [Complex.star_def, Complex.mul_conj', show ‖scalarOf (v : ℂ →L[ℂ] ℂ)‖ = 1 from hn]
      simp
    refine ⟨⟨algebraMap ℂ (H →L[ℂ] H) (scalarOf (v : ℂ →L[ℂ] ℂ)), ?_⟩, rfl, ?_⟩
    · rw [Unitary.mem_iff]
      simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one, smul_mul_assoc, one_mul,
        smul_smul, mul_comm (star _), hz, one_smul, and_self]
    · refine ((σ.act_eq_self_iff p _).2 ⟨scalarOf (v : ℂ →L[ℂ] ℂ), ?_⟩).symm
      simp [Algebra.algebraMap_eq_smul_one]

/-- The two ways to multiply twice with the complex numbers agree. -/
theorem isAssociated_unitPairing : Pairing.IsAssociated σ.unitPairing σ.unitPairing
    (unitPairing (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ)) σ.unitPairing where
  frame_eq _ _ _ := rfl
  left_eq _ := rfl
  middle_eq _ := rfl
  right_eq T := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [unitPairing]

variable [IsTopologicalGroup G] [CompactSpace G]

section scalar

variable {Y Q : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Q]
  [MulAction G Q] (ρ : CompactOperatorBundle G Y ℂ Q) (p : Q)

/-- The twisted representation by the scalars of a twisting with fibre `ℂ`. -/
def scalarCharacter : ρ.FrameExtension p →* Matrix (Fin 1) (Fin 1) ℂ :=
  (Matrix.scalar (Fin 1)).toMonoidHom.comp (scalarOf.toMonoidHom.comp (ρ.frameRep p))

/-- Its class is that of the section one. -/
theorem isRepresentationClass_scalarCharacter [Unique Y] (h : ρ.IsSection 1) :
    ρ.IsRepresentationClass p (ρ.scalarCharacter p)
      ⟨ρ.oneClass h, of_idempotentOfSection_mem_twistedK _ _ _ _⟩ := by
  have hs : Subsingleton (Fin 1) := inferInstance
  refine ⟨ρ.oneIdempotent h, LinearMap.id, fun i j => ?_, rfl, fun _ _ h => h, ?_, fun z v i => ?_⟩
  · rw [show i = j from hs.elim i j]
    rfl
  · refine Set.range_id.trans (Set.range_eq_univ.2 fun x => ⟨x, funext fun i => ?_⟩).symm
    refine (Fintype.sum_eq_single i fun j hj => absurd (hs.elim j i) hj).trans ?_
    rfl
  · refine Eq.trans ?_ (Fintype.sum_eq_single i fun j hj => absurd (hs.elim j i) hj).symm
    refine .trans ?_ (congrArg (· • ρ.frameRep p z (v i)) (Matrix.one_apply_eq i)).symm
    rw [one_smul, clm_apply_eq_mul]
    exact Matrix.mulVec_diagonal (fun _ => ρ.frameRep p z 1) v i

end scalar

/-- The algebra of the compact operators of a Hilbert space on which the group acts trivially has a
twisted representation of dimension one. -/
theorem exists_isRepresentationClass_trivialTwisting (G K : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] :
    ∃ (p : (trivialProjectiveRep G K).Frames (WithTrivialAction G PUnit.{1}))
      (W : (trivialTwisting G (WithTrivialAction G PUnit.{1}) K).FrameExtension p →*
        Matrix (Fin 1) (Fin 1) ℂ)
      (c : (trivialTwisting G (WithTrivialAction G PUnit.{1}) K).twistedK),
      (trivialTwisting G (WithTrivialAction G PUnit.{1}) K).IsRepresentationClass p W c := by
  obtain ⟨c, hc⟩ := exists_isSplitRepresentationClass
    (σ := trivialTwisting G (WithTrivialAction G PUnit.{1}) K) (p := (default, Frame.one)) (π := 1)
    (fun _ => continuous_const) (fun g => (smul_trivialTwisting g _).trans
      (Prod.ext (Subsingleton.elim _ _) (Frame.act_one _).symm))
    (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨p, π, W, -, -, -, hW⟩ :=
    IsSplitRepresentationClass.exists_isRepresentationClass (c := ⟨c, hc.augmentation_eq_zero⟩) hc
  exact ⟨p, W, _, hW⟩

end KTheory.CompactOperatorBundle
