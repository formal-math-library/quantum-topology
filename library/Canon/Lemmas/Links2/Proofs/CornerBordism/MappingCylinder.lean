/-
Mapping cylinders of diffeomorphisms of bordisms, in the proofs and officially.
-/
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Links2.Proofs.CornerBordism.Structure
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder

/-!
# Mapping cylinders

The mapping cylinder `Canon.CornerBordism.mappingCylinder_o φ` of a diffeomorphism of bordisms
relative to the boundary and the official `BordismB.TwoBordism.mappingCylinder` are the same bordism
with corners, along the bijection `Published2.Links.CornerBordism.officialEquiv`.

## Main results

* `Published2.Links.CornerBordism.official_mappingCylinder_equiv`: the two mapping cylinders are
  equivalent.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published2.Links.CornerBordism

open Published2.Links.Bordism (signed officialPoint)

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} {W W' : Canon.Bordism X Y}

/-- A diffeomorphism of bordisms relative to the boundary, between the official bordisms. -/
def officialIso (φ : Canon.Bordism.Iso W W') :
    (Bordism.official W).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ (Bordism.official W').carrier :=
  ((Bordism.officialDiffeomorph W).symm.trans φ.toDiffeomorph).trans
    (Bordism.officialDiffeomorph W')

/-- It preserves the official orientations. -/
theorem preserves_officialIso (φ : Canon.Bordism.Iso W W') :
    (Bordism.official W).orientation.Preserves (Bordism.official W').orientation
      (officialIso φ) := fun w =>
  (Bordism.preservesAt_officialPoint_iff (W := W) (V := W') (w := (officialPoint W).symm w)
    (φ.toDiffeomorph.mdifferentiable (by simp) _)).2 (φ.isOrientationPreserving _)

/-- It carries the official incoming collar to the official incoming collar near the boundary. -/
theorem officialIso_inCollar (φ : Canon.Bordism.Iso W W') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × X.carrier, p.1.1 0 < ε →
      officialIso φ ((Bordism.official W).inCollar p) = (Bordism.official W').inCollar p := by
  obtain ⟨ε, hε, h⟩ := exists_forall_halfLine_lt φ.inCollar_eq
  exact ⟨ε, hε, fun p hp => congrArg (officialPoint W') (h p.swap hp)⟩

/-- It carries the official outgoing collar to the official outgoing collar near the boundary. -/
theorem officialIso_outCollar (φ : Canon.Bordism.Iso W W') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Y.carrier, p.1.1 0 < ε →
      officialIso φ ((Bordism.official W).outCollar p) = (Bordism.official W').outCollar p := by
  obtain ⟨ε, hε, h⟩ := exists_forall_halfLine_lt φ.outCollar_eq
  exact ⟨ε, hε, fun p hp => congrArg (officialPoint W') (h p.swap hp)⟩

/-- The official mapping cylinder of a diffeomorphism of bordisms of the proofs. -/
abbrev officialMappingCylinder (φ : Canon.Bordism.Iso W W') :
    BordismB.TwoBordism (Bordism.official W) (Bordism.official W') :=
  BordismB.TwoBordism.mappingCylinder (officialIso φ) (preserves_officialIso φ)
    (officialIso_inCollar φ) (officialIso_outCollar φ)

/-- The cylinder `W × [0, 1]` of the proofs as the official cylinder `[0, 1] × W`: the factors are
exchanged and `[0, 1]` gets another parameter near its ends. -/
def cylinderDiffeomorph (W : Canon.Bordism X Y) :
    (W.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮Canon.cornerModel m, officialModel m⟯
      (Icc (0 : ℝ) 1 × (Bordism.official W).carrier) :=
  (Diffeomorph.prodComm (Canon.collarModel m) (𝓡∂ 1) W.carrier (Icc (0 : ℝ) 1) ∞).trans
    (Manifold.prodCongrDiffeomorph BordismB.intervalReparam.symm (Bordism.officialDiffeomorph W))

/-- The identification of the cylinders reverses the product orientations, when the official bordism
carries its official orientation. -/
theorem preserves_cylinderDiffeomorph (W : Canon.Bordism X Y) :
    ((Manifold.Orientation.ofOther W.orientation).prod (Manifold.Orientation.icc 0 1)).Preserves
      (-(Manifold.Orientation.icc 0 1).prod (Bordism.official W).orientation)
      (cylinderDiffeomorph W) := by
  have h₁ : ((Manifold.Orientation.ofOther W.orientation).prod
      (Manifold.Orientation.icc 0 1)).Preserves
      (signed (m + 1) ((Manifold.Orientation.icc 0 1).prod
        (Manifold.Orientation.ofOther W.orientation))) Prod.swap :=
    preserves_swap _ _ (by simp)
  have h₂ : (Manifold.Orientation.ofOther W.orientation).Preserves
      (signed m (Bordism.official W).orientation) (Bordism.officialDiffeomorph W) := by
    have h := (Bordism.preserves_signed_iff m).2
      (Manifold.Orientation.Preserves.diffeomorph_symm (f := (Bordism.officialDiffeomorph W).symm)
        (preserves_officialPoint_symm W))
    rwa [Bordism.signed_signed] at h
  have h₃ := (Bordism.preserves_signed_iff (m + 1)).2 (Manifold.Orientation.Preserves.prodMap
    preserves_intervalReparam.diffeomorph_symm h₂
    (BordismB.intervalReparam.symm.mdifferentiable (by simp))
    ((Bordism.officialDiffeomorph W).mdifferentiable (by simp)))
  rw [prod_signed, signed_succ_signed] at h₃
  exact fun x => (h₃ _).comp (h₁ x)
    ((BordismB.intervalReparam.symm.mdifferentiable (by simp)).prodMap
      ((Bordism.officialDiffeomorph W).mdifferentiable (by simp)) _)
    ((Diffeomorph.prodComm (Canon.collarModel m) (𝓡∂ 1) W.carrier (Icc (0 : ℝ) 1)
      ∞).mdifferentiable (by simp) _)

/-- **Mapping cylinders.**  The mapping cylinder of the proofs of a diffeomorphism of bordisms
relative to the boundary is equivalent to the official mapping cylinder. -/
theorem official_mappingCylinder_equiv (φ : Canon.Bordism.Iso W W') :
    (official (Canon.CornerBordism.mappingCylinder_o φ)).Equiv (officialMappingCylinder φ) := by
  let M := Canon.CornerBordism.mappingCylinder_o φ
  have hs (t : EuclideanHalfSpace 1) (ht : t.1 0 < 1 / 16) :
      BordismB.intervalReparam.symm (Canon.Manifold.intervalCollar t) =
        projIcc 0 1 zero_le_one (BordismB.collarProfile (Manifold.halfLineCoord t)) :=
    BordismB.intervalReparam.symm_apply_eq.2
      (BordismB.exists_intervalReparam.choose_spec.2.1 t ht.le).symm
  have ht (t : EuclideanHalfSpace 1) (ht : t.1 0 < 1 / 16) :
      BordismB.intervalReparam.symm
          (Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar t)) =
        projIcc 0 1 zero_le_one (1 - BordismB.collarProfile (Manifold.halfLineCoord t)) :=
    BordismB.intervalReparam.symm_apply_eq.2
      (BordismB.exists_intervalReparam.choose_spec.2.2 t ht.le).symm
  have ho : Manifold.Orientation.ofOther
      (W.orientation.prod (Canon.ManifoldOrientation.Icc 0 1)) =
      (Manifold.Orientation.ofOther W.orientation).prod (Manifold.Orientation.icc 0 1) := by
    have h := Manifold.Orientation.toOther_prod (Manifold.Orientation.ofOther W.orientation)
      (Manifold.Orientation.icc 0 1)
    rw [Manifold.Orientation.toOther_icc, Manifold.Orientation.toOther_ofOther] at h
    rw [← h, Manifold.Orientation.ofOther_toOther]
  refine ⟨(officialDiffeomorph M).symm.trans (cylinderDiffeomorph W), ?_, 1 / 16, by norm_num,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine (Manifold.ModelChange.preserves_comp_equiv_symm_iff (M := W.carrier × Icc (0 : ℝ) 1)
      (contMDiffOn_cornerHomeomorph m 1 _) (contMDiffOn_cornerHomeomorph_symm m 1 _)
      (h := chartAt_mem_source (W.carrier × Icc (0 : ℝ) 1))
      (o := -Manifold.Orientation.ofOther
        (W.orientation.prod (Canon.ManifoldOrientation.Icc 0 1)))
      ((cylinderDiffeomorph W).mdifferentiable (by simp))).2 ?_
    rw [ho]
    exact Manifold.Orientation.neg_preserves_iff.2 (preserves_cylinderDiffeomorph W)
  · exact congrArg (fun u => (u, p.2)) (hs p.1 hp)
  · exact congrArg (fun u => (u, (officialIso φ).symm p.2)) (ht p.1 hp)
  · exact congrArg (fun u => (u, (Bordism.official W).inCollar
      (p.1, (BordismB.cylinderDiffeomorph _ p.2).2))) (BordismB.intervalReparam.symm_apply_apply _)
  · exact congrArg (fun u => (u, (Bordism.official W).outCollar
      (p.1, (BordismB.cylinderDiffeomorph _ p.2).2))) (BordismB.intervalReparam.symm_apply_apply _)

end Published2.Links.CornerBordism

end
