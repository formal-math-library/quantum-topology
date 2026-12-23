/-
Framed links in the collar of a bordism.
-/
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.FurtherNotions.QuantumAction.CylinderGluing
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SkeinMap

/-!
# Framed links in the collar of a bordism

A skein of the thickened surface `Σ × ℝ` acts on the vector space `V_p(Σ)`: it is squeezed into
the cylinder `[0, 1] × Σ`.  A framed link in a low part of the incoming collar of a bordism from
`Σ`, together with a framed link above it, has the composite of the operator of the first link and
of the map of the bordism with the second.

## Main definitions

* `FurtherNotions.QuantumAction.surfaceMap S`: the action of the skeins of the thickened surface.

## Main results

* `FurtherNotions.QuantumAction.isGluing_cylinder_collar`: the cylinder glued in front of a bordism
  fills a low part of the incoming collar.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

/-- The map of the cylinder over the incoming surface onto a part of the incoming collar of a
bordism below the height `ε`. -/
def collarChart {S S' : ClosedOrientedManifold 2} (W : BordismB S S') (ε : ℝ) (β : ℝ → ℝ)
    (w : (BordismB.cylinder S).carrier) : W.carrier :=
  W.inCollar (Manifold.halfLineMap (SmoothReparam.shrink ε)
    (Manifold.halfLineMk (β (cylinderDiffeomorph S w).1)), (cylinderDiffeomorph S w).2)

variable {S S' : ExtendedSurface}

/-- **The cylinder in the collar.**  The cylinder glued in front of a bordism gives the bordism
again: it fills a part of the incoming collar below the height `ε`, and the bordism is pushed out
of this part along the collar. -/
theorem isGluing_cylinder_collar (W : ExtendedBordismB S S') {ε : ℝ} (hε : 0 < ε) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β) (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ)
    (hΦ0 : ∀ t, t ≤ 1 → Φ t = t + 1) (hΦR : ∀ t, 3 ≤ t → Φ t = t) :
    (cylinder S).IsGluing W W (collarChart W.toBordismB ε β)
      (Manifold.collarTwist (Manifold.shrunkCollar W.toBordismB.inCollar ε) Φ) := by
  have hg := isGluing_cylinder_left (W.toBordismB.shrinkInCollar hε) (BordismB.cylinder S.surface)
    (cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0 hΦR
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < δ →
      (W.toBordismB.shrinkInCollar hε).inCollar p = W.toBordismB.inCollar p :=
    ⟨ε / 4, by linarith, fun p hp => Manifold.shrunkCollar_of_lt hε hp⟩
  have hg' := (hg.of_equiv_source (W₂' := W.toBordismB) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target (X' := W.toBordismB)
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
    ⟨1, one_pos, fun _ _ => rfl⟩
  obtain ⟨B, hB, hT⟩ := S.isLagrangian
  refine ⟨hg', B, hB, ?_⟩
  have hpush : (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_inEnd_cylinder _ _
  show W.weight = 0 + W.weight - B.maslovIndexB
    ((BordismB.cylinder S.surface).pushLagrangian S.lagrangian) _ _
  rw [hpush, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B hT.1 fun x hx _ _ _ => hx]
  ring

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

/-- **The action of the thickened surface.**  The linear map from the skein module of the thickened
surface `Σ × ℝ` to the endomorphisms of `V_p(Σ)`: the class of a framed link goes to the map of
the cylinder over the surface with the squeezed link in it. -/
def surfaceMap (S : ExtendedSurface) :
    SkeinModule (thickenedOrientation S.surface.orientation) ℂ A →ₗ[ℂ]
      Module.End ℂ (StateSpace p A S) :=
  (skeinMap hp hA (cylinder S)).comp (SkeinModule.map (thickenedOrientation S.surface.orientation)
    (BordismB.cylinder S.surface).orientation ℂ A (squeeze S.surface))

/-- The value of the action of the thickened surface on the class of a framed link. -/
theorem surfaceMap_mk {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    {L : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier}
    (hL : (L : Set (BordismB.cylinder S.surface).carrier) =
      squeeze S.surface '' (K : Set (S.surface.carrier × ℝ))) :
    surfaceMap hp hA S (SkeinModule.mk _ ℂ A K) = (theory hp hA).linkMap (cylinder S) L :=
  (congrArg (skeinMap hp hA (cylinder S)) (SkeinModule.map_mk_of_coe_eq (contMDiff_squeeze _)
    (injective_squeeze _) (preserves_squeeze _) hL)).trans (skeinMap_mk hp hA (cylinder S) L)

/-- The height in the incoming collar at which the point of height `t` of the thickened surface
lies when the cylinder fills a part of the collar below the height `ε`. -/
def collarHeight (ε : ℝ) (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  SmoothReparam.shrink ε (β (Real.sigmoid t))

section Height

variable {ε : ℝ} {β : ℝ → ℝ}

/-- The height in the collar is a smooth function. -/
theorem contDiff_collarHeight (hβ : IsCylinderReparam β) : ContDiff ℝ ∞ (collarHeight ε β) :=
  (SmoothReparam.contDiff_shrink ε).comp (hβ.contDiff.comp (contDiff_sigmoid.of_le le_top))

/-- The height in the collar increases. -/
theorem deriv_collarHeight_pos (hε : 0 < ε) (hβ : IsCylinderReparam β) (t : ℝ) :
    0 < deriv (collarHeight ε β) t := by
  have h1 : DifferentiableAt ℝ Real.sigmoid t := differentiable_sigmoid t
  have h2 : DifferentiableAt ℝ β (Real.sigmoid t) := hβ.contDiff.differentiable (by simp) _
  have h3 : DifferentiableAt ℝ (SmoothReparam.shrink ε) (β (Real.sigmoid t)) :=
    (SmoothReparam.contDiff_shrink ε).differentiable (by simp) _
  rw [show collarHeight ε β = SmoothReparam.shrink ε ∘ β ∘ Real.sigmoid from rfl,
    deriv_comp t h3 (h2.comp t h1), deriv_comp t h2 h1]
  exact mul_pos (SmoothReparam.deriv_shrink_pos hε _)
    (mul_pos (hβ.deriv_pos _) (deriv_sigmoid_pos t))

/-- The height in the collar is below the bound. -/
theorem collarHeight_lt (hε : 0 < ε) (t : ℝ) : collarHeight ε β t < ε :=
  SmoothReparam.shrink_lt hε _

/-- The height in the collar is not negative. -/
theorem collarHeight_nonneg (hε : 0 < ε) (hβ : IsCylinderReparam β) (t : ℝ) :
    0 ≤ collarHeight ε β t :=
  SmoothReparam.shrink_nonneg hε (hβ.nonneg (sigmoid_mem_Ioo t).1.le)

end Height

/-- The place in the collar of a point of the thickened surface squeezed into the cylinder. -/
theorem collarChart_squeeze {S S' : ClosedOrientedManifold 2} (W : BordismB S S') {ε : ℝ}
    {β : ℝ → ℝ} (hβ : IsCylinderReparam β) (q : S.carrier × ℝ) :
    collarChart W ε β (squeeze S q) =
      W.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1) := by
  have h : cylinderDiffeomorph S (squeeze S q) =
      (projIcc 0 1 zero_le_one (Real.sigmoid q.2), q.1) :=
    (cylinderDiffeomorph S).apply_symm_apply _
  unfold collarChart
  rw [h, projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _))]
  change W.inCollar (Manifold.halfLineMk (SmoothReparam.shrink ε (Manifold.halfLineCoord
    (Manifold.halfLineMk (β (Real.sigmoid q.2))))), q.1) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg (hβ.nonneg (sigmoid_mem_Ioo _).1.le)]
  rfl

/-- The thickened surface in the incoming collar of a bordism, below the height `ε`: this map is a
smooth orientation-preserving embedding. -/
theorem collar_embedding (W : ExtendedBordismB S S') {ε : ℝ} (hε : 0 < ε) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (fun q : S.surface.carrier × ℝ =>
      W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1)) ∧
    Injective (fun q : S.surface.carrier × ℝ =>
      W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1)) ∧
    (thickenedOrientation S.surface.orientation).Preserves W.toBordismB.orientation
      fun q : S.surface.carrier × ℝ =>
        W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1) := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hg : BordismB.IsGluing (BordismB.cylinder S.surface) W.toBordismB W.toBordismB
      (collarChart W.toBordismB ε β) _ :=
    (isGluing_cylinder_collar W hε hβ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)).1
  rw [← show collarChart W.toBordismB ε β ∘ squeeze S.surface = fun q : S.surface.carrier × ℝ =>
      W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1) from
    funext (collarChart_squeeze W.toBordismB hβ)]
  exact ⟨hg.contMDiff_left.comp (contMDiff_squeeze _), hg.injective_left.comp (injective_squeeze _),
    fun q => Manifold.Orientation.PreservesAt.comp (hg.preserves_left _)
      (preserves_squeeze S.surface q) (hg.contMDiff_left.mdifferentiableAt (by simp))
      ((contMDiff_squeeze S.surface).mdifferentiableAt (by simp))⟩

/-- **Framed links in the collar.**  A framed link of the thickened surface put into the incoming
collar of a bordism, below the height `ε`, together with a framed link that misses the collar up
to the height `ε`, has the composite of the operator of the first link with the map of the second
link. -/
theorem linkMap_collar (W : ExtendedBordismB S S') {ε : ℝ} (hε : 0 < ε) {β : ℝ → ℝ}
    (hβ : IsCylinderReparam β)
    {K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    {L J : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    (hL : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < ε →
      W.toBordismB.inCollar q ∉ L)
    (hJ : (J : Set W.toBordismB.carrier) = (fun q : S.surface.carrier × ℝ =>
      W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1)) ''
        (K : Set (S.surface.carrier × ℝ)) ∪ L) :
    (theory hp hA).linkMap W J =
      (theory hp hA).linkMap W L ∘ₗ surfaceMap hp hA S (SkeinModule.mk _ ℂ A K) := by
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hg := isGluing_cylinder_collar W hε hβ Φ hmono hΦ0 fun t ht => hΦR t (by linarith)
  have hK := FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
    (preserves_squeeze S.surface) K
  have h1 : collarChart W.toBordismB ε β '' ((K.map (squeeze S.surface) :
      FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier) :
        Set (BordismB.cylinder S.surface).carrier) = (fun q : S.surface.carrier × ℝ =>
      W.toBordismB.inCollar (Manifold.halfLineMk (collarHeight ε β q.2), q.1)) ''
        (K : Set (S.surface.carrier × ℝ)) := by
    rw [hK, image_image]
    exact image_congr fun q _ => collarChart_squeeze _ hβ q
  have h2 : Manifold.collarTwist (Manifold.shrunkCollar W.toBordismB.inCollar ε) Φ ''
      (L : Set W.toBordismB.carrier) = L := by
    refine (image_congr fun w hw => ?_).trans (image_id _)
    refine Manifold.collarTwist_of_notMem_range ?_ _
    rintro ⟨q, rfl⟩
    obtain ⟨q', hq', h⟩ := Manifold.shrunkCollar_mem_image W.toBordismB.inCollar hε q
    exact hL q' hq' (h ▸ hw)
  rw [surfaceMap_mk hp hA hK]
  exact (theory hp hA).linkMap_gluing _ _ _ _ _ _ _ _ hg (hJ.trans (congrArg₂ _ h1.symm h2.symm))

end FurtherNotions.QuantumAction
