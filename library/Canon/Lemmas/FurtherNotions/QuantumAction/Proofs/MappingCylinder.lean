/-
Mapping cylinders carry the operators of a surface to those of their images.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CutOperator

/-!
# Mapping cylinders and the action of the thickened surface

Let `f` be an orientation-preserving diffeomorphism from the surface of `S` to that of `S'`.  The
linear map from `V_p(S)` to `V_p(S')` of its mapping cylinder, whatever its weight, carries the
operator of a skein of the thickened surface of `S` to the operator of its image under `f × id`:
both composites are the map of the mapping cylinder with one framed link in it, once near the
incoming and once near the outgoing end.

## Main results

* `FurtherNotions.QuantumAction.mk_of_heights`: a framed link of the thickened surface has the same
  class in the cylinder at whatever heights it is put there.
* `FurtherNotions.QuantumAction.linkMap_mappingCylinder_surfaceMap`: the intertwining property.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

/-- **Links at whatever heights.**  A framed link of the thickened surface put into the cylinder at
increasing heights has the class of the squeezed link. -/
theorem mk_of_heights {S : ClosedOrientedManifold 2} {A : ℂˣ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) (h01 : ∀ t, h t ∈ Ioo (0 : ℝ) 1)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    {L : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S).carrier}
    (hL : (L : Set (BordismB.cylinder S).carrier) = (fun q : S.carrier × ℝ =>
      (cylinderDiffeomorph S).symm (projIcc 0 1 zero_le_one (h q.2), q.1)) ''
        (K : Set (S.carrier × ℝ))) :
    SkeinModule.mk (BordismB.cylinder S).orientation ℂ A L =
      SkeinModule.map (thickenedOrientation S.orientation) (BordismB.cylinder S).orientation ℂ A
        (squeeze S) (SkeinModule.mk _ ℂ A K) := by
  obtain ⟨g, hg, hgd, hgh⟩ := exists_sigmoid_eq hh hd h01
  have hK := FramedLink.coe_map (Height.contMDiff_prodMap_id (IF := 𝓡 2) hg)
    (injective_id.prodMap (Height.injective_of_deriv_pos hgd))
    (thickenedOrientation_preserves_prodMap_id S.orientation (hg.differentiable (by simp)) hgd) K
  rw [← mk_heightChange hg hgd hK]
  refine (SkeinModule.map_mk_of_coe_eq (contMDiff_squeeze S) (injective_squeeze S)
    (preserves_squeeze S) (hL.trans ?_)).symm
  rw [hK, image_image]
  refine image_congr fun q _ => ?_
  rw [← hgh]
  rfl

/-- The profile of the collars of the cylinder after a positive smooth function: a smooth function
with values in the open unit segment and a derivative of the same sign. -/
theorem collarProfile_comp {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h0 : ∀ t, 0 < k t) :
    ContDiff ℝ ∞ (fun t => collarProfile (k t)) ∧
      (∀ t, ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun t => collarProfile (k t)) (a * deriv k t) t) ∧
      ∀ t, collarProfile (k t) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨contDiffOn_collarProfile.comp_contDiff hk fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact lt_trans (by norm_num) (h0 t)
  · obtain ⟨a, ha, h⟩ := exists_hasDerivAt_collarProfile (h0 t).le
    exact ⟨a, ha, h.comp t (hk.differentiable (by simp) t).hasDerivAt⟩
  · exact ⟨(collarProfile_nonneg (h0 t).le).lt_of_ne fun h =>
      (h0 t).ne' ((collarProfile_eq_zero_iff (h0 t).le).1 h.symm),
      (collarProfile_lt_half (h0 t).le).trans (by norm_num)⟩

/-- A framed link of the thickened surface put into the incoming collar of the cylinder at
increasing heights has the class of the squeezed link. -/
theorem mk_inCollar {S : ClosedOrientedManifold 2} {A : ℂˣ} {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hd : ∀ t, 0 < deriv k t) (h0 : ∀ t, 0 < k t)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    {L : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S).carrier}
    (hL : (L : Set (BordismB.cylinder S).carrier) = (fun q : S.carrier × ℝ =>
      (BordismB.cylinder S).inCollar (Manifold.halfLineMk (k q.2), q.1)) ''
        (K : Set (S.carrier × ℝ))) :
    SkeinModule.mk (BordismB.cylinder S).orientation ℂ A L =
      SkeinModule.map (thickenedOrientation S.orientation) (BordismB.cylinder S).orientation ℂ A
        (squeeze S) (SkeinModule.mk _ ℂ A K) := by
  obtain ⟨hs, hd', hv⟩ := collarProfile_comp hk h0
  refine mk_of_heights hs (fun t => ?_) hv (hL.trans (image_congr fun q _ => ?_))
  · obtain ⟨a, ha, h⟩ := hd' t
    exact (mul_pos ha (hd t)).trans_eq h.deriv.symm
  · show (cylinderDiffeomorph S).symm (projIcc 0 1 zero_le_one (collarProfile
      (Manifold.halfLineCoord (Manifold.halfLineMk (k q.2)))), q.1) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg (h0 _).le]

/-- A framed link of the thickened surface put into the outgoing collar of the cylinder at
decreasing depths has the class of the squeezed link. -/
theorem mk_outCollar {S : ClosedOrientedManifold 2} {A : ℂˣ} {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hd : ∀ t, deriv k t < 0) (h0 : ∀ t, 0 < k t)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)}
    {L : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S).carrier}
    (hL : (L : Set (BordismB.cylinder S).carrier) = (fun q : S.carrier × ℝ =>
      (BordismB.cylinder S).outCollar (Manifold.halfLineMk (k q.2), q.1)) ''
        (K : Set (S.carrier × ℝ))) :
    SkeinModule.mk (BordismB.cylinder S).orientation ℂ A L =
      SkeinModule.map (thickenedOrientation S.orientation) (BordismB.cylinder S).orientation ℂ A
        (squeeze S) (SkeinModule.mk _ ℂ A K) := by
  obtain ⟨hs, hd', hv⟩ := collarProfile_comp hk h0
  refine mk_of_heights (contDiff_const.sub hs) (fun t => ?_)
    (fun t => ⟨sub_pos.2 (hv t).2, sub_lt_self _ (hv t).1⟩) (hL.trans (image_congr fun q _ => ?_))
  · obtain ⟨a, ha, h⟩ := hd' t
    exact (neg_pos.2 (mul_neg_of_pos_of_neg ha (hd t))).trans_eq (h.const_sub 1).deriv.symm
  · show (cylinderDiffeomorph S).symm (projIcc 0 1 zero_le_one (1 - collarProfile
      (Manifold.halfLineCoord (Manifold.halfLineMk (k q.2)))), q.1) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg (h0 _).le]

variable {S S' : ExtendedSurface}

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

/-- **Mapping cylinders carry operators to operators.**  The linear map of the mapping cylinder of
`f`, of any weight, carries the operator of a skein of the thickened surface to the operator of its
image under `f × id`. -/
theorem linkMap_mappingCylinder_surfaceMap
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
    (hf : S.surface.orientation.Preserves S'.surface.orientation f) (n : ℤ)
    (x : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A) :
    (theory hp hA).linkMap { ExtendedBordismB.mappingCylinder f hf with weight := n } ∅ ∘ₗ
        surfaceMap hp hA S x =
      surfaceMap hp hA S' (SkeinModule.map _ (thickenedOrientation S'.surface.orientation) ℂ A
        (Prod.map f id) x) ∘ₗ
        (theory hp hA).linkMap { ExtendedBordismB.mappingCylinder f hf with weight := n } ∅ := by
  set W : ExtendedBordismB S S' := { ExtendedBordismB.mappingCylinder f hf with weight := n }
  have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map f (id : ℝ → ℝ)) := f.contMDiff.prodMap contMDiff_id
  have hFi : Injective (Prod.map f (id : ℝ → ℝ)) := f.injective.prodMap injective_id
  have hFo : (thickenedOrientation S.surface.orientation).Preserves
      (thickenedOrientation S'.surface.orientation) (Prod.map f (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap hf (Manifold.Orientation.Preserves.id _)
      (f.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
  induction x using SkeinModule.induction_on with
  | hadd x y hx hy => rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]
  | hmk K =>
    have hKf := FramedLink.coe_map hF hFi hFo K
    rw [SkeinModule.map_mk hF hFi hFo]
    set Kf : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S'.surface.carrier × ℝ) := K.map (Prod.map f id)
    -- the link near the incoming end
    obtain ⟨β, hβ⟩ := exists_isCylinderReparam
    obtain ⟨hκ, hκi, hκo⟩ := collar_embedding W one_pos hβ
    have hJ := FramedLink.coe_map hκ hκi hκo K
    set J : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier := K.map _
    have h1 := linkMap_collar hp hA W one_pos hβ (K := K) (L := ∅) (J := J) (fun q _ h => h)
      (hJ.trans (union_empty _).symm)
    -- the link near the outgoing end
    obtain ⟨σ, β', hβ', hg⟩ := exists_isGluing_cylinder_outCollar W one_pos
    have hL := FramedLink.coe_map (contMDiff_squeeze S'.surface) (injective_squeeze S'.surface)
      (preserves_squeeze S'.surface) Kf
    set L : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S'.surface).carrier :=
      Kf.map (squeeze S'.surface)
    have hJ' := FramedLink.coe_map hg.1.contMDiff_right hg.1.injective_right hg.1.preserves_right L
    set J' : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier := L.map _
    have h2 := (theory hp hA).linkMap_gluing W ∅ (cylinder S') L W J' _ _ hg
      (hJ'.trans (by rw [show ((∅ : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) :
        Set W.toBordismB.carrier) = ∅ from rfl, image_empty, empty_union]))
    rw [surfaceMap_mk hp hA hL, ← h1, ← h2, ← skeinMap_mk, ← skeinMap_mk]
    refine congrArg (skeinMap hp hA W) ?_
    have e1 : SkeinModule.mk W.toBordismB.orientation ℂ A J = _ :=
      mk_inCollar (S := S'.surface) (K := Kf) (contDiff_collarHeight (ε := 1) hβ)
        (deriv_collarHeight_pos one_pos hβ)
        (fun t => (SmoothReparam.shrink_zero one_pos).symm.trans_lt
          (SmoothReparam.strictMono_shrink one_pos (hβ.pos (sigmoid_mem_Ioo t).1)))
        (hJ.trans (by rw [hKf, image_image]; rfl))
    have e2 : SkeinModule.mk W.toBordismB.orientation ℂ A J' = _ :=
      mk_outCollar (S := S'.surface) (K := Kf)
        (k := fun t => SmoothReparam.shrink 1 (1 - β' (Real.sigmoid t)))
        ((SmoothReparam.contDiff_shrink 1).comp
          (contDiff_const.sub (hβ'.contDiff.comp (contDiff_sigmoid.of_le le_top))))
        (fun t => by
          have hσ := (differentiable_sigmoid t).hasDerivAt
          have hβd := (hβ'.contDiff.differentiable (by simp) (Real.sigmoid t)).hasDerivAt
          have hs := ((SmoothReparam.contDiff_shrink 1).differentiable (by simp)
            (1 - β' (Real.sigmoid t))).hasDerivAt
          exact (hs.comp t ((hβd.comp t hσ).const_sub 1)).deriv.trans_lt
            (mul_neg_of_pos_of_neg (SmoothReparam.deriv_shrink_pos one_pos _)
              (neg_neg_of_pos (mul_pos (hβ'.deriv_pos _) (deriv_sigmoid_pos t)))))
        (fun t => (SmoothReparam.shrink_zero one_pos).symm.trans_lt
          (SmoothReparam.strictMono_shrink one_pos (sub_pos.2 (hβ'.lt_one (sigmoid_mem_Ioo t).2))))
        (hJ'.trans ((congrArg _ hL).trans ((image_image _ _ _).trans (image_congr fun q _ => by
          have h : cylinderDiffeomorph S'.surface (squeeze S'.surface q) =
              (projIcc 0 1 zero_le_one (Real.sigmoid q.2), q.1) :=
            (cylinderDiffeomorph S'.surface).apply_symm_apply _
          rw [h, projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _)), Manifold.halfLineMap,
            Manifold.halfLineCoord_mk_of_nonneg
              (sub_nonneg.2 (hβ'.le_one (sigmoid_mem_Ioo _).2.le))]
          rfl))))
    exact e1.trans e2.symm

end FurtherNotions.QuantumAction
