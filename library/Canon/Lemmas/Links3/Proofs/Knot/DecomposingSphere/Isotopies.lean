import Canon.Lemmas.Analysis.SmoothPush
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere

/-!
# Isotopies of the 3-sphere that move the plane

With the point at infinity the plane where the first coordinate vanishes is a 2-sphere in the
3-sphere. By Alexander's theorem an isotopy takes it to any given sphere, and by Cerf's theorem a
diffeomorphism of the space that moves only a bounded part of it is the end of an isotopy.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.DecomposingSphere

open Knot Manifold

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- The last member of an isotopy. -/
theorem exists_isSmoothlyIsotopicRefl {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : Canon.IsIsotopicToIdIn (𝓡 3) U h) :
    ∃ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl P ∧ ⇑P = h := by
  obtain ⟨Φ, hΦ, -, h0, h1, -⟩ := hh
  exact ⟨Φ 1, .of_family hΦ h0 fun _ => rfl, h1⟩

/-- The inverse stereographic projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_stereoInv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ stereoInv := fun x =>
  isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => contMDiff_stereoInv y) (mfderiv_stereoInv_bijective x)

/-- A diffeomorphism of the space that moves only a bounded part of it, on the 3-sphere: it is
isotopic to the identity by Cerf's theorem. -/
theorem exists_isSmoothlyIsotopicRefl_of_compact
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : ContDiff ℝ ∞ T)
    (hTi : Injective T) (hTd : ∀ x, 0 < (fderiv ℝ T x).det)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hTC : ∀ x, x ∉ C → T x = x) :
    ∃ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl P ∧
        (∀ x, P (stereoInv x) = stereoInv (T x)) ∧ P spherePole = spherePole := by
  have hp : IsProperMap T := isProperMap_iff_tendsto_cocompact.2 ⟨hT.continuous,
    tendsto_id.congr' (by filter_upwards [hC.compl_mem_cocompact] with x hx using (hTC x hx).symm)⟩
  have hb : Bijective T := ⟨hTi, range_eq_univ.1 (IsClopen.eq_univ ⟨hp.isClosedMap.isClosed_range,
    (SmoothPush.isOpenMap_of_det_ne_zero hT fun x => (hTd x).ne').isOpen_range⟩
      (range_nonempty T))⟩
  let D : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toEquiv := .ofBijective T hb
      contMDiff_toFun := hT.contMDiff
      contMDiff_invFun := (PlaneIsotopy.contDiff_symm_of_bijective hT hb fun x =>
        ⟨(fderiv ℝ T x).toContinuousLinearEquivOfDetNeZero (hTd x).ne',
          (hT.differentiable (by simp) x).hasFDerivAt⟩).contMDiff }
  obtain ⟨P, hP, h⟩ := exists_isSmoothlyIsotopicRefl
    (HandleCalculus.Gamma4.isIsotopicToIdIn_of_supported_space
      (fun _ hk hb => HandleCalculus.Gamma4.markingEquiv_refl hk hb) isLocalDiffeomorph_stereoInv
      stereoInv_injective hC (stereoExtendDiffeo D hC hTC)
      fun x hx => stereoExtend_of_notMem hTC hx)
  exact ⟨P, hP, fun x => (congrFun h _).trans (stereoExtend_stereoInv T x), (congrFun h _).trans
    (stereoExtend_spherePole T)⟩

/-- A presented sphere is the image of the round sphere under an isotopy of the 3-sphere. -/
theorem exists_image_round (hS : IsPresentedSphere S) :
    ∃ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl P ∧
        P '' (stereoInv '' sphere 0 1) = stereoInv '' S := by
  obtain ⟨O, -, ⟨p₀, hp₀⟩, hH⟩ := hS
  obtain ⟨H, -, hHS, hHs, hHd⟩ := hH p₀ hp₀
  have hne : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x ≠ 0 := fun x hx h => by simp [h] at hx
  obtain ⟨Ψ, hΨ⟩ := Canon.Alexander.exists_isotopy_image_sphere (f := H)
    (fun x hx => hHs.contDiffAt (isOpen_compl_singleton.mem_nhds (hne x hx))) H.injective.injOn
    fun x hx v _ hv => ((fderiv ℝ H x).toContinuousLinearEquivOfDetNeZero
      (hHd x (hne x hx)).ne').injective (hv.trans (map_zero _).symm)
  have hs : ∀ t, ContDiff ℝ ∞ (Ψ.toFun t) := fun t =>
    Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hΨt : ∀ t x, Injective (fderiv ℝ (Ψ.toFun t) x) := fun t x => by
    have h2 : ContDiff ℝ ∞ (Ψ.invFun t) := Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have h3 := fderiv_comp x ((h2.differentiable (by simp)) (Ψ.toFun t x))
      (((hs t).differentiable (by simp)) x)
    rw [show Ψ.invFun t ∘ Ψ.toFun t = id from funext (Ψ.left_inv t), fderiv_id] at h3
    exact LeftInverse.injective (g := fderiv ℝ (Ψ.invFun t) (Ψ.toFun t x)) fun u =>
      (DFunLike.congr_fun h3 u).symm
  obtain ⟨h, hh, hhe⟩ := HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family
    (F := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => stereoInv (Ψ.toFun q.1 q.2)) (N := univ)
    isOpen_univ (contMDiff_stereoInv.comp (Ψ.smooth.contMDiff.comp
      (contMDiff_fst.prodMk_space contMDiff_snd))).contMDiffOn
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (subset_univ _)
    (fun t _ x _ y _ hxy => LeftInverse.injective (Ψ.left_inv t) (stereoInv_injective hxy))
    (fun t _ x _ => by
      rw [show (fun y => stereoInv (Ψ.toFun t y)) = stereoInv ∘ Ψ.toFun t from rfl,
        mfderiv_comp x (contMDiff_stereoInv.mdifferentiable (by simp) _)
          ((hs t).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (mfderiv_stereoInv_bijective _).1.comp (hΨt t x))
    isOpen_univ fun t _ x _ => mem_univ _
  obtain ⟨P, hP, rfl⟩ := exists_isSmoothlyIsotopicRefl hh
  refine ⟨P, hP, ?_⟩
  rw [← hHS, ← hΨ, image_image, image_image]
  exact image_congr fun x hx => by simpa only [Ψ.map_zero] using hhe x hx

/-- The turn in the plane of two coordinates is isotopic to the identity. -/
theorem exists_turn {i j : Fin 4} (hij : i ≠ j) (φ : ℝ) :
    ∃ R : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl R ∧
        ∀ x, (R x : EuclideanSpace ℝ (Fin 4)) =
          InnerProductGeometry.coordRotation i j hij φ (x : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let R : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun u =>
    { toEquiv := sphereEquiv (InnerProductGeometry.coordRotation i j hij (u * φ))
      contMDiff_toFun := (contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (contMDiff_sphereEquiv _).of_le le_top }
  refine ⟨R 1, .of_family (Ψ := R) ?_ (fun x => Subtype.ext ?_) fun _ => rfl, fun x => ?_⟩
  · refine ContMDiff.codRestrict_sphere (((InnerProductGeometry.contDiff_planeRotation
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
      (n := ∞)).comp ((contDiff_fst.mul (contDiff_const (c := φ))).prodMk
        (contDiff_snd (E := ℝ)))).contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))) _
  · change InnerProductGeometry.coordRotation i j hij (0 * φ) _ = _
    ext k
    rw [InnerProductGeometry.coordRotation_apply]
    split_ifs with h h' <;> simp [*]
  · change InnerProductGeometry.coordRotation i j hij (1 * φ) _ = _
    rw [one_mul]

/-- The sphere that an isotopy makes of the plane does not change if the isotopy is preceded by one
that keeps the plane. -/
theorem image_symm_trans {P Q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hQ : ∀ x, (Q x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    Q.symm.trans P '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} =
      P '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} := by
  refine (image_comp P Q.symm _).trans (congrArg _ (Subset.antisymm ?_ fun x hx =>
    ⟨Q x, (hQ x).2 hx, Q.symm_apply_apply x⟩))
  rintro _ ⟨x, hx, rfl⟩
  exact (hQ _).1 ((Q.apply_symm_apply x).symm ▸ hx)

/-- A presented sphere is the image of the plane under an isotopy that does not take the point at
infinity to one of two given points. -/
theorem exists_image_plane (hS : IsPresentedSphere S)
    (a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl P ∧
        P '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = stereoInv '' S ∧
          P spherePole ≠ a ∧ P spherePole ≠ b := by
  obtain ⟨P, hP, hPS⟩ := exists_image_round hS
  obtain ⟨R, hR, hRx⟩ := exists_turn (show (0 : Fin 4) ≠ 3 by decide) (Real.pi / 2)
  have hR3 (x) : (R x : EuclideanSpace ℝ (Fin 4)) 3 = (x : EuclideanSpace ℝ (Fin 4)) 0 := by
    rw [hRx, InnerProductGeometry.coordRotation_apply]
    simp
  have h3 : ∀ x : EuclideanSpace ℝ (Fin 3), (stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ↔
      x ∈ sphere 0 1 := fun x => by
    have h : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
    rw [stereoInv_apply, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg x) zero_le_one, one_pow]
    simp [h, sub_eq_zero]
  have hRS : R '' {x | (x : EuclideanSpace ℝ (Fin 4)) 0 = 0} = stereoInv '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases eq_spherePole_or_exists_stereoInv (R x) with h | ⟨y, hy⟩
      · have h4 := hR3 x
        rw [h, hx] at h4
        simp [spherePole] at h4
      · exact ⟨y, (h3 y).1 (by rw [hy, hR3, hx]), hy⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨R.symm (stereoInv y), ?_, R.apply_symm_apply _⟩
      exact (hR3 _).symm.trans (by rw [R.apply_symm_apply]; exact (h3 y).2 hy)
  -- the turns that keep the plane and move the point at infinity
  have hQ : ∀ i : Fin 4, i ≠ 0 → ∃ Q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsSmoothlyIsotopicRefl Q ∧
        (∀ x, (Q x : EuclideanSpace ℝ (Fin 4)) 0 = (x : EuclideanSpace ℝ (Fin 4)) 0) ∧
          (Q.symm spherePole : EuclideanSpace ℝ (Fin 4)) i = 1 := fun i hi => by
    by_cases h3 : i = 3
    · subst h3
      exact ⟨Diffeomorph.refl _ _ _, .refl, fun _ => rfl, by simp [spherePole]⟩
    · obtain ⟨Q, hQ, hQx⟩ := exists_turn h3 (Real.pi / 2)
      refine ⟨Q, hQ, fun x => ?_, ?_⟩
      · rw [hQx, InnerProductGeometry.coordRotation_apply, if_neg hi.symm, if_neg (by decide)]
      · have h := hQx (Q.symm spherePole)
        rw [Q.apply_symm_apply] at h
        have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
        simp only [InnerProductGeometry.coordRotation_apply, if_neg (Ne.symm h3)] at h'
        simpa [spherePole] using h'.symm
  by_contra hcon
  push Not at hcon
  have key : ∀ i : Fin 4, i ≠ 0 → ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (y : EuclideanSpace ℝ (Fin 4)) i = 1 ∧ (P (R y) = a ∨ P (R y) = b) := fun i hi => by
    obtain ⟨Q, hQr, hQ0, hQi⟩ := hQ i hi
    exact ⟨_, hQi, or_iff_not_imp_left.2 (hcon (Q.symm.trans (R.trans P)) (hQr.symm.trans
      (hR.trans hP)) (by rw [image_symm_trans fun x => by rw [hQ0], ← hPS, ← hRS]
                         exact image_comp P R _))⟩
  have hne : ∀ (y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i l : Fin 4), i ≠ l →
      (y : EuclideanSpace ℝ (Fin 4)) i = 1 → (z : EuclideanSpace ℝ (Fin 4)) l = 1 →
        P (R y) ≠ P (R z) := by
    intro y z i l hil hy hz h
    obtain rfl : y = z := R.injective (P.injective h)
    have h4 : ∑ k, (y : EuclideanSpace ℝ (Fin 4)) k ^ 2 = 1 := by
      simpa using (EuclideanSpace.norm_sq_eq (y : EuclideanSpace ℝ (Fin 4))).symm
    have h5 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, l})
      fun k _ _ => sq_nonneg ((y : EuclideanSpace ℝ (Fin 4)) k)
    rw [Finset.sum_pair hil, h4, hy, hz] at h5
    norm_num at h5
  obtain ⟨y₁, h₁, h₁'⟩ := key 1 (by decide)
  obtain ⟨y₂, h₂, h₂'⟩ := key 2 (by decide)
  obtain ⟨y₃, h₃, h₃'⟩ := key 3 (by decide)
  have n₁ := hne y₁ y₂ 1 2 (by decide) h₁ h₂
  have n₂ := hne y₁ y₃ 1 3 (by decide) h₁ h₃
  have n₃ := hne y₂ y₃ 2 3 (by decide) h₂ h₃
  rcases h₁' with h | h <;> rcases h₂' with h' | h' <;> rcases h₃' with h'' | h'' <;>
    simp_all

end Published3.Links.DecomposingSphere
