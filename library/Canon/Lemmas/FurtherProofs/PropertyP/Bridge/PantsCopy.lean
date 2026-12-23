/-
The covering of the product of the plane without two points and the surface of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanePieces
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half

/-!
# The plane without two points and the surface of a neck

The product of the plane without two points and a closed surface has a covering with cylindrical
ends.  If the surface is that of a neck, then this is one of the coverings which belong to the neck
and to a part of the plane, with another frame.

## Main definition

* `FurtherProofs.PropertyP.SurfaceNeck.IsCopy`: the surface of a neck with charts in the complex
  plane.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCopy.exists_pantsPiece`: the two coverings.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The surface `R`, with charts in the complex plane, is the surface of the neck `K`. -/
structure SurfaceNeck.IsCopy (K : SurfaceNeck) (α : Fin 2 → C(R, Circle)) (n : Fin 3 → R → ℝ)
    (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) (d : R → K) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d
  bijective : Function.Bijective d
  right_eq (r : R) : K.right (d r) = α 0 r
  left_eq (r : R) : K.left (d r) = α 1 r
  normal_eq (i : Fin 3) (r : R) : K.normal i (d r) = n i r
  mfderiv_eq (i : Fin 3) (r : R) : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d r (u i r) = K.tangent i (d r)

/-- The functions `w` and `1 - w` on the plane without the points `0` and `1`. -/
theorem isPlaneLabelling_id : IsPlaneLabelling ![fun w => w, fun w => 1 - w] pants where
  contDiffOn := Fin.forall_fin_two.2 ⟨contDiffOn_id, (contDiff_const.sub contDiff_id).contDiffOn⟩
  ne_zero := Fin.forall_fin_two.2 ⟨fun _ hw => (mem_pants.1 hw).1, fun _ hw =>
    sub_ne_zero.2 (mem_pants.1 hw).2.symm⟩

namespace SurfaceNeck.IsCopy

variable {K : SurfaceNeck} {d : R → K} (h : K.IsCopy α n u d)

/-- The map to the product of the plane and the surface of the neck. -/
private def toPlane (d : R → K) (w : PantsProduct R) : K.planeRegion pants :=
  ⟨((w.proj.1 : ℂ), d w.proj.2), w.proj.1.2⟩

include h

private theorem contMDiff_toPlane : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ (toPlane d) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (((contMDiff_subtype_val.comp contMDiff_fst).prodMk
    (h.isLocalDiffeomorph.contMDiff.comp contMDiff_snd)).comp PantsProduct.contMDiff_proj)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem normalField_eq (r : R) : normalField K.normal (d r) = normalField n r :=
  Quaternion.ext _ _ rfl (h.normal_eq 0 r) (h.normal_eq 1 r) (h.normal_eq 2 r)

/-- The derivative is planar, and in the plane it is the scaling of the frame. -/
private theorem mfderiv_toPlane (i : Fin 4) (w : PantsProduct R) :
    (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (toPlane d) w (pantsProductFrame n u i w) :
      ℂ × EuclideanSpace ℝ (Fin 2)) =
        ∑ j, planeMatrix (normalField n w.proj.2) (pantsScale w.proj.1 • 1) i j •
          (stableFrame planeFrame K.normal K.tangent j (toPlane d w : ℂ × K) :
            ℂ × EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨z, r⟩ : pants × R := w
  set c := pantsScale z with hc
  have h1 := mfderiv_comp_apply (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ).prod (𝓡 2)) (I'' := 𝓘(ℝ, ℂ).prod (𝓡 2))
    (g := (Subtype.val : K.planeRegion pants → ℂ × K)) (f := toPlane d) (z, r)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (h.contMDiff_toPlane.mdifferentiableAt (by simp)) (pantsProductFrame n u i (z, r))
  rw [mfderiv_opens_subtype_val] at h1
  have h2 := mfderiv_comp_apply (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    (I'' := 𝓘(ℝ, ℂ).prod (𝓡 2)) (g := (Prod.map Subtype.val d : pants × R → ℂ × K))
    (f := PantsProduct.proj) (z, r) ((contMDiff_subtype_val.prodMap
      h.isLocalDiffeomorph.contMDiff).mdifferentiableAt (n := ∞) (by simp))
    (PantsProduct.contMDiff_proj.mdifferentiableAt (by simp)) (pantsProductFrame n u i (z, r))
  have h3 : mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) PantsProduct.proj (z, r)
      (pantsProductFrame n u i (z, r)) = stableFrame pantsFrame n u i (z, r) :=
    mfderiv_mpullback PantsProduct.isLocalDiffeomorph_proj _ _
  rw [h3] at h2
  refine h1.symm.trans (h2.trans ?_)
  have hγ : HasFDerivAt (fun ζ : ℂ => c • ζ) (c • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (z : ℂ)).const_smul c
  have h4 : planeDeriv (fun ζ : ℂ => c • ζ) z = c • 1 := by
    rw [planeDeriv, hγ.fderiv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h5 := (K.isStableFrame.isPlaneAt (γ := fun ζ : ℂ => c • ζ) (w := z)
    (contDiff_id.const_smul c).contDiffAt (d r)).mfderiv_eq i
  rw [h4] at h5
  have h6 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (fun p : ℂ × K => (c • p.1, p.2)) ((z : ℂ), d r) _ :=
    (hγ.hasMFDerivAt.comp ((z : ℂ), d r)
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) ((z : ℂ), d r))).prodMk
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) ((z : ℂ), d r))
  rw [h6.mfderiv] at h5
  rw [h.normalField_eq] at h5
  refine Eq.trans ?_ h5
  rw [mfderiv_prodMap ((contMDiff_subtype_val z).mdifferentiableAt (n := ∞) (by simp))
    ((h.isLocalDiffeomorph.contMDiff r).mdifferentiableAt (by simp)), mfderiv_opens_subtype_val]
  refine Fin.cases ?_ (fun k => ?_) i
  · exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) d r))
  · refine Prod.ext ?_ ((h.mfderiv_eq k r).trans rfl)
    show n k r • c • (Complex.I : ℂ) = c • K.normal k (d r) • (Complex.I : ℂ)
    rw [h.normal_eq, smul_comm]

omit h in
/-- The scaling is smooth. -/
private theorem contMDiff_scale :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun w : PantsProduct R => pantsScale w.proj.1 := fun w =>
  ((contDiffAt_pantsScale w.proj.1.2).contMDiffAt.comp w.proj.1 (contMDiff_subtype_val _)).comp w
    ((contMDiff_fst.comp PantsProduct.contMDiff_proj) w)

variable [T2Space R] [CompactSpace R]

/-- **The covering of the product** of the plane without two points and the surface of the neck is
that with cylindrical ends. -/
theorem exists_pantsPiece (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    ∃ k : K.planePiece isPlaneLabelling_id → pantsPiece α hn, Piece.IsPart k ∧
      Piece.CarriesField k (fun x => normalField K.normal (K.planeBase isPlaneLabelling_id x).2)
        (fun y => normalField n (pantsProj y).2) ∧
      ∀ x, ((pantsProj (k x)).1 : ℂ) = (K.planeBase isPlaneLabelling_id x).1 ∧
        d (pantsProj (k x)).2 = (K.planeBase isPlaneLabelling_id x).2 := by
  have := IsLabelling.sigmaCompactSpace_opens (𝓘(ℝ, ℂ).prod (𝓡 2)) (K.planeRegion pants)
  let a := pantsRoots α
  let b := (K.isLabelling_plane isPlaneLabelling_id).rootData
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have ha := isLocalFrameOn_pantsProductFrame hn
  have hb := IsLabelling.isLocalFrameOn_restrict K.isLocalFrameOn (K.planeRegion pants)
  have hr : ∀ i w, b.toFun i (toPlane d w) = (fun _ _ => 1 : Fin 2 → PantsProduct R → ℂ) i w ^ 2 *
      a.toFun i w := fun i w => by
    rw [one_pow, one_mul]
    fin_cases i
    · exact (mul_comm _ _).trans (congrArg (_ * ·) (h.right_eq w.proj.2))
    · exact (mul_comm _ _).trans (congrArg (_ * ·) (h.left_eq w.proj.2))
  have hrc : ∀ i : Fin 2, Continuous ((fun _ _ => 1 : Fin 2 → PantsProduct R → ℂ) i) := fun _ =>
    continuous_const
  have hfi : Function.Injective (toPlane d) := fun w w' hw => Prod.ext
    (Subtype.ext (congrArg (fun p : K.planeRegion pants => (p : ℂ × K).1) hw))
    (h.bijective.1 (congrArg (fun p : K.planeRegion pants => (p : ℂ × K).2) hw))
  let ρ : ℝ × PantsProduct R → ℝ := fun p =>
    1 - Real.smoothTransition p.1 + Real.smoothTransition p.1 * pantsScale p.2.proj.1
  have hρ : ∀ p, 0 < ρ p := fun p => by
    have h1 := Real.smoothTransition.nonneg p.1
    have h2 := Real.smoothTransition.le_one p.1
    have h3 := pantsScale_pos p.2.proj.1.2
    rcases h1.eq_or_lt with h4 | h4
    · simp [ρ, ← h4]
    · have h5 := mul_pos h4 h3
      simp only [ρ]
      linarith
  have hρ0 : ∀ w, ρ (0, w) = 1 := fun w => by simp [ρ]
  have hρ1 : ∀ w, ρ (1, w) = pantsScale w.proj.1 := fun w => by simp [ρ]
  have hρs : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ ρ := by
    have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞
        fun p : ℝ × PantsProduct R => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst
    exact (contMDiff_const.sub h1).add (h1.mul (contMDiff_scale.comp contMDiff_snd))
  have hdet : ∀ (r : R) {c : ℝ}, 0 < c → 0 < (planeMatrix (normalField n r) (c • 1)).det :=
    fun r c hc => by
      rw [det_planeMatrix (hn.normalField_mul_self r), Matrix.det_smul, Matrix.det_one, mul_one]
      positivity
  have hF := RootData.isPart_pieceMap (hE := hE) (he := ha) (hE' := finrank_neck) (he' := hb) hr
    h.contMDiff_toPlane hrc hfi fun w => ⟨planeMatrix (normalField n w.proj.2)
      (pantsScale w.proj.1 • 1), hdet _ (pantsScale_pos w.proj.1.2), fun i => h.mfderiv_toPlane i w⟩
  have hF' := RootData.carriesField_pieceMap (hE := hE) (he := ha) (hE' := finrank_neck)
    (he' := hb) hr h.contMDiff_toPlane hrc (u := 1) (v := 1)
    (P := fun p => planeMatrix (normalField n p.2.proj.2) (ρ p • 1)) contMDiff_const
    contMDiff_const (fun i j p => contMDiffAt_planeMatrix ((hn.contMDiff_normalField.comp
      (contMDiff_snd.comp (PantsProduct.contMDiff_proj.comp contMDiff_snd))) p)
        (fun i j => (hρs p).mul contMDiffAt_const) i j) (fun _ => norm_one) (fun _ => norm_one)
    (fun p => (hdet _ (hρ p)).ne') (fun w => by
      show planeMatrix _ (ρ (0, w) • 1) = 1
      rw [hρ0, one_smul, planeMatrix_one])
    (fun i w => (h.mfderiv_toPlane i w).trans (by
      simp only [Pi.one_apply, pairTurn_one, mul_one, hρ1]
      rfl))
    (s := fun w => normalField n w.proj.2) (s' := fun w => normalField K.normal (w : ℂ × K).2)
    fun w => (h.normalField_eq w.proj.2).trans (by simp)
  have hd : Piece.IsEmbedding (X := pantsPiece α hn) (Y := a.piece hE ha) (a.toPiece hE ha) :=
    ⟨(a.toPiece hE ha).injective, (a.toPiece hE ha).contMDiff, a.toPiece_smul hE ha,
      a.mfderiv_toPiece hE ha⟩
  have hG := hF.comp hd.isPart
  have hG' := hF'.comp (hd.carriesField (s := fun y => normalField n (pantsProj y).2) fun x =>
    congrArg (fun w : PantsProduct R => normalField n w.proj.2) (RootData.base_toPiece x)) hF
      hd.isPart
  set F : pantsPiece α hn → K.planePiece isPlaneLabelling_id :=
    RootData.pieceMap hE ha finrank_neck hb hr ∘ a.toPiece hE ha
  have hFb : ∀ x, K.planeBase isPlaneLabelling_id (F x) =
      (((pantsProj x).1 : ℂ), d (pantsProj x).2) := fun x =>
    (congrArg Subtype.val (RootData.base_pieceMap hr (a.toPiece hE ha x))).trans
      (congrArg (fun w => (toPlane d w : ℂ × K)) (RootData.base_toPiece x))
  have hFs : Function.Surjective F := fun y => by
    obtain ⟨r, hr'⟩ := h.bijective.2 (K.planeBase isPlaneLabelling_id y).2
    obtain ⟨x, hx⟩ : y ∈ range (RootData.pieceMap hE ha finrank_neck hb hr) :=
      (RootData.range_pieceMap hr).symm.subset ⟨(⟨_, planeBase_mem y⟩, r),
        Subtype.ext (Prod.ext rfl hr')⟩
    exact ⟨(a.toPiece hE ha).symm x, (congrArg _ ((a.toPiece hE ha).apply_symm_apply x)).trans hx⟩
  obtain ⟨k, hk, hkF, hFk⟩ := hG.exists_symm hFs
  refine ⟨k, hk, hG'.symm hG hk hkF hFk, fun y => ?_⟩
  have h1 := (congrArg (K.planeBase isPlaneLabelling_id) (hFk y)).symm.trans (hFb (k y))
  exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩

end SurfaceNeck.IsCopy

end FurtherProofs.PropertyP
