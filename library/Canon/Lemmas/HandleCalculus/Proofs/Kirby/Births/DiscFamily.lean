/-
Adding a disc to spanning discs of dotted circles.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph

/-!
# Adding a disc to a family of spanning discs

A circle of a link on the edge of an embedded disc off the dotted circles may get a dot as well:
a diffeomorphism of the sphere which fixes the dotted circles shrinks the disc into a small ball
off the discs of these, so some discs of theirs miss it.

## Main results

* `HandleCalculus.exists_notMem_discs`: space is not covered by finitely many discs.
* `HandleCalculus.exists_spanningDiscFamily_insert`: the enlarged family.
-/

noncomputable section

open Set Metric Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} {s : Set (Fin n)}

/-- In space some point of a non-empty open set is off the images of finitely many smooth discs
of the sphere. -/
theorem exists_notMem_discs {ι : Type*} [Finite ι] {Δ : ι → ℂ → S3}
    (hΔ : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Δ i)) {U : Set E3} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i, Knot.stereoInv x ∉ Δ i '' closedBall 0 1 := by
  set P : ι → Set E3 := fun i => Knot.stereoInv ⁻¹' (Δ i '' closedBall 0 1)
  have hPc : ∀ i, IsClosed (P i) := fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image (hΔ i).continuous).isClosed.preimage
      Knot.continuous_stereoInv
  have hPd : ∀ i, Dense (P i)ᶜ := fun i => by
    set W : Set ℂ := Δ i ⁻¹' {Knot.spherePole}ᶜ
    have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ ((fun y : S3 => Knot.stereoProj y) ∘ Δ i) W :=
      Knot.contMDiffOn_stereoProj_coe.comp (hΔ i).contMDiffOn fun _ hw => hw
    refine (Manifold.dense_compl_image_of_contMDiffOn
      (isOpen_compl_singleton.preimage (hΔ i).continuous) (hf.of_le (by simp)) ?_).mono
      (compl_subset_compl.2 ?_)
    · simp [Complex.finrank_real_complex]
    · rintro x ⟨w, -, hw⟩
      refine ⟨w, fun h => Knot.stereoInv_ne_spherePole x (hw.symm.trans h), ?_⟩
      show Knot.stereoProj (Δ i w : EuclideanSpace ℝ (Fin 4)) = x
      rw [hw, Knot.stereoProj_stereoInv]
  obtain ⟨x, hx, hxU⟩ := (dense_iInter_of_isOpen (fun i => (hPc i).isOpen_compl)
    hPd).exists_mem_open hU hne
  exact ⟨x, hxU, fun i => mem_iInter.1 hx i⟩

/-- **A circle on the edge of a disc off the dotted circles may get a dot**: the dotted circles
have spanning discs which miss this disc. -/
theorem exists_spanningDiscFamily_insert (hs : ∃ Δ, IsSpanningDiscFamily L s Δ) {a : Fin n}
    (ha : a ∉ s) {d : ℂ → E3} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hedge : ∀ t : ℝ, Knot.stereoInv (d (Complex.exp (t * Complex.I))) = L a t)
    (hmiss : ∀ i ∈ s, ∀ t z, ‖z‖ ≤ 1 → Knot.stereoInv (d z) ≠ L i t) :
    ∃ Δ, IsSpanningDiscFamily L (insert a s) Δ ∧ Δ a = Knot.stereoInv ∘ d := by
  obtain ⟨Δ, hΔ, hdis⟩ := hs
  -- space embedded off the dotted circles, with the disc in a compact part
  set Z : Set E3 := Knot.stereoInv ⁻¹' ⋃ i ∈ s, range (L i)
  have hZ : IsClosed Z := by
    refine (s.toFinite.isClosed_biUnion fun i _ => ?_).preimage Knot.continuous_stereoInv
    exact (Knot.Link.isCompact_range L i).isClosed
  let U : TopologicalSpace.Opens E3 := ⟨Zᶜ, hZ.isOpen_compl⟩
  let l : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hln : ∀ w, ‖l w‖ = ‖w‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map
  set f : EuclideanSpace ℝ (Fin 2) → E3 := d ∘ l
  have hoff : ∀ z, ‖z‖ ≤ 1 → d z ∈ U := fun z hz hm => by
    obtain ⟨i, hi, t, ht⟩ := mem_iUnion₂.1 hm
    exact hmiss i hi t z hz ht.symm
  have hf : ContDiff ℝ ∞ f := hd.comp l.contDiff
  obtain ⟨O, hO, hCO, hinjO, hbij, hOU⟩ := DiscThickening.exists_isOpen_injOn_thicken
    hf (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (fun p hp q hq h => l.injective (hinj (by simpa [hln] using hp) (by simpa [hln] using hq) h))
    (fun w hw => by
      rw [fderiv_comp w (hd.differentiable (by simp) _) l.differentiableAt, l.fderiv]
      exact (himm _ (by simpa [hln] using hw)).comp l.injective)
    U.isOpen fun w hw => hoff _ (by simpa [hln] using hw)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_cthickening_subset_open
    (t := {w | (w, (0 : ℝ)) ∈ O}) (hO.preimage (Continuous.prodMk_left 0)) fun w hw =>
      hCO ⟨hw, rfl⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  set ρ := δ + 1
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 1 < ρ := by simp only [ρ]; linarith
  have hmem : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, (ρ • w, (0 : ℝ)) ∈ O :=
    fun w hw => hδO (by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact mul_le_of_le_one_right hρ0.le hw)
  have hth : ∀ w, DiscThickening.thicken f (w, 0) = f w := fun w => by
    simp [DiscThickening.thicken]
  obtain ⟨φ, hφ, hflat⟩ := DiscThickening.exists_isPositiveEmbedding (f := fun w => f (ρ • w))
    (U := U) (hf.comp (contDiff_id.const_smul ρ))
    (fun p hp q hq h => smul_right_injective _ hρ0.ne' (congrArg Prod.fst
      (hinjO (hmem p hp) (hmem q hq) ((hth _).trans (h.trans (hth _).symm)))))
    (fun w hw => by
      rw [show (fun w => f (ρ • w)) = f ∘ fun v => ρ • v from rfl,
        fderiv_comp (f := fun v => ρ • v) w (hf.differentiable (by simp) _)
          (differentiableAt_id.const_smul ρ)]
      intro p q h
      have e : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => ρ • v) w =
          ρ • ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id w).const_smul ρ).fderiv
      rw [e] at h
      refine smul_right_injective _ hρ0.ne' (congrArg Prod.fst ((hbij _ (hmem w hw)).1
        (show fderiv ℝ (DiscThickening.thicken f) (ρ • w, 0) (ρ • p, 0) =
          fderiv ℝ (DiscThickening.thicken f) (ρ • w, 0) (ρ • q, 0) by
          simpa [DiscThickening.fderiv_thicken hf] using h))))
    fun w hw => by
      show f (ρ • w) ∈ U
      rw [← hth]
      exact hOU (hmem w hw)
  set χ : E3 → S3 := fun x => Knot.stereoInv (φ x)
  have hχo : Topology.IsOpenEmbedding χ :=
    Knot.isOpenEmbedding_stereoInv.comp (U.isOpenEmbedding'.comp hφ.1)
  -- the disc in these coordinates
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ⁻¹).image_of_continuousOn
    (OpenPartialHomeomorph.univUnitBall.symm.continuousOn.mono fun v hv => mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hv).trans_lt (inv_lt_one_of_one_lt₀ hρ1)))
    ).isBounded.exists_norm_le
  have hsub : ∀ z, ‖z‖ ≤ 1 → ∃ x : E3, (φ x : E3) = d z ∧ ‖x‖ ≤ R := fun z hz => by
    set v : EuclideanSpace ℝ (Fin 2) := ρ⁻¹ • l.symm z
    have hv : ‖v‖ ≤ ρ⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
      refine mul_le_of_le_one_right (inv_nonneg.2 hρ0.le) ?_
      rwa [← hln, l.apply_symm_apply]
    have hv1 : v ∈ OpenPartialHomeomorph.univUnitBall.target :=
      mem_ball_zero_iff.2 (hv.trans_lt (inv_lt_one_of_one_lt₀ hρ1))
    set y := OpenPartialHomeomorph.univUnitBall.symm v
    refine ⟨!₂[y 0, y 1, 0], ?_, ?_⟩
    · rw [hflat _ (by simp)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (!₂[y 0, y 1] : EuclideanSpace ℝ (Fin 2)) = y by ext i; fin_cases i <;> simp,
        OpenPartialHomeomorph.univUnitBall.right_inv hv1]
      simp [f, v, smul_smul, hρ0.ne']
    · have hn : ‖(!₂[y 0, y 1, 0] : E3)‖ = ‖y‖ := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      exact hn ▸ hR y (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv))
  -- a ball off the discs
  have hsΔ : ∀ i : s, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Δ i) := fun i => (hΔ i i.2).1
  obtain ⟨y, ⟨x₀, rfl⟩, hx₀⟩ := exists_notMem_discs (Δ := fun i : s => Δ i) hsΔ
    (U := range fun x => (φ x : E3)) ((U.isOpenEmbedding'.comp hφ.1).isOpen_range)
    ⟨_, mem_range_self 0⟩
  set K : Set S3 := ⋃ i : s, Δ i '' closedBall 0 1
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image (hsΔ i).continuous).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage hχo.continuous) x₀
    fun hm => let ⟨i, hi⟩ := mem_iUnion.1 hm; hx₀ i hi
  -- the diffeomorphism
  set c : ℝ := min 1 (r / (|R + ‖x₀‖| + 1))
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  obtain ⟨H, C, hC, hHC, hHc⟩ :=
    Canon.exists_ambientIsotopy_shrinkBall (R + ‖x₀‖) hc0 (min_le_left _ _)
  have hHd : ∀ t p, Bijective (mfderiv (𝓡 3) (𝓡 3) (H.toFun t) p) := fun t p =>
    ((({  toFun := H.toFun t
          invFun := H.invFun t
          left_inv := H.left_inv t
          right_inv := H.right_inv t
          contMDiff_toFun := (H.smooth_at t).contMDiff
          contMDiff_invFun := (H.smooth_inv_at t).contMDiff } :
            E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3).isLocalDiffeomorph p).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have hχs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun p => χ (x₀ + p) :=
    (Knot.contMDiff_stereoInv.comp (contMDiff_subtype_val.comp hφ.2.1)).comp
      (contDiff_const.add contDiff_id).contMDiff
  have hφ' := hφ.comp contMDiff_subtype_val Subtype.val_injective
    ((Canon.standardOrientation 3).isOrientationPreserving_restrict U)
  have hχd : ∀ p, Bijective (mfderiv (𝓡 3) (𝓡 3) (fun p => χ (x₀ + p)) p) := fun p => by
    have hadd : HasMFDerivAt (𝓡 3) (𝓡 3) (fun q : E3 => x₀ + q) p
        (ContinuousLinearMap.id ℝ E3) := ((hasFDerivAt_id p).const_add x₀).hasMFDerivAt
    have hi : Injective (mfderiv (𝓡 3) (𝓡 3) (fun p => χ (x₀ + p)) p) := by
      show Injective (mfderiv (𝓡 3) (𝓡 3)
        (Knot.stereoInv ∘ (Subtype.val ∘ φ) ∘ fun q : E3 => x₀ + q) p)
      rw [((Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        ((hφ'.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hadd)).mfderiv]
      exact (Knot.mfderiv_stereoInv_injective _).comp
        ((hφ'.bijective_mfderiv _).1.comp injective_id)
    have key : ∀ A : E3 →L[ℝ] E3, Injective A → Bijective A := fun A h =>
      ⟨h, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 h⟩
    exact key _ hi
  obtain ⟨Φ, -, hΦχ, -, hΦout⟩ := Canon.exists_diffeomorph_extend (I := 𝓡 3) (J := 𝓡 3)
    (hχo.comp (Homeomorph.addLeft x₀).isOpenEmbedding) hχs hχd (g := H.toFun)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact H.smooth.contMDiff)
    (fun t => ⟨LeftInverse.injective (H.left_inv t), RightInverse.surjective (H.right_inv t)⟩)
    hHd hC hHC
  have hfix : ∀ i ∈ s, ∀ t, Φ 1 (L i t) = L i t := fun i hi t =>
    hΦout 1 _ fun ⟨p, _, hp⟩ => (φ (x₀ + p)).2
      (mem_iUnion₂.2 ⟨i, hi, t, hp.symm⟩)
  have hmove : ∀ z, ‖z‖ ≤ 1 → Φ 1 (Knot.stereoInv (d z)) ∈ Kᶜ := fun z hz => by
    obtain ⟨x, hx, hxR⟩ := hsub z hz
    have he : Knot.stereoInv (d z) = χ (x₀ + (x - x₀)) := by
      simp only [χ, add_sub_cancel, hx]
    rw [he]
    show Φ 1 ((χ ∘ Homeomorph.addLeft x₀) (x - x₀)) ∈ Kᶜ
    rw [hΦχ]
    refine hball ?_
    have hle : ‖x - x₀‖ ≤ R + ‖x₀‖ := (norm_sub_le _ _).trans (by linarith)
    rw [hHc _ hle, mem_ball_iff_norm, Homeomorph.coe_addLeft, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hc0.le]
    calc c * ‖x - x₀‖ ≤ r / (|R + ‖x₀‖| + 1) * |R + ‖x₀‖| :=
          mul_le_mul (min_le_right _ _) (hle.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  classical
  refine ⟨fun i => if i = a then Knot.stereoInv ∘ d else (Φ 1).symm ∘ Δ i, ⟨fun i hi => ?_,
    fun i hi j hj hij => ?_⟩, if_pos rfl⟩
  · rcases hi with rfl | hi
    · simp only [↓reduceIte]
      refine ⟨Knot.contMDiff_stereoInv.comp hd.contMDiff, Knot.stereoInv_injective.comp_injOn hinj,
        fun z hz => ?_, hedge⟩
      rw [mfderiv_comp z (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
        (hd.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (Knot.mfderiv_stereoInv_injective _).comp (himm z (mem_closedBall_zero_iff.1 hz))
    · simp only [if_neg fun h : i = a => ha (h ▸ hi)]
      obtain ⟨h1, h2, h3, h4⟩ := hΔ i hi
      refine ⟨(Φ 1).symm.contMDiff.comp h1, (Φ 1).symm.injective.comp_injOn h2, fun z hz => ?_,
        fun t => ?_⟩
      · rw [mfderiv_comp z ((Φ 1).symm.contMDiff.mdifferentiableAt (by simp))
          (h1.mdifferentiableAt (by simp))]
        exact (((Φ 1).symm.isLocalDiffeomorph (Δ i z)).mfderivToContinuousLinearEquiv
          (by simp)).injective.comp (h3 z hz)
      · show (Φ 1).symm (Δ i _) = _
        rw [h4, ← hfix i hi t, Diffeomorph.symm_apply_apply, hfix i hi t]
  · have key : ∀ k ∈ s, Disjoint ((Knot.stereoInv ∘ d) '' closedBall 0 1)
        (((Φ 1).symm ∘ Δ k) '' closedBall 0 1) := fun k hk => by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
      refine hmove z (mem_closedBall_zero_iff.1 hz) (mem_iUnion.2 ⟨⟨k, hk⟩, w, hw, ?_⟩)
      rw [← Function.comp_apply (f := Knot.stereoInv) (g := d), ← hzw]
      exact ((Φ 1).apply_symm_apply _).symm
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · exact absurd rfl hij
    · simpa [if_neg fun h : j = i => ha (h ▸ hj)] using key j hj
    · simpa [if_neg fun h : i = j => ha (h ▸ hi)] using (key i hi).symm
    · simp only [if_neg fun h : i = a => ha (h ▸ hi), if_neg fun h : j = a => ha (h ▸ hj),
        image_comp]
      exact (hdis i hi j hj hij).image (Φ 1).symm.injective.injOn (subset_univ _) (subset_univ _)

end HandleCalculus

end
