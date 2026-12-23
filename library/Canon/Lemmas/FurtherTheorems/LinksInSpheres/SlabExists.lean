/-
Product coordinates exist on a bordism whose manifold is a product with an interval.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductBordism
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabChart
import Canon.Manifold.Orientation.Sphere

/-!
# Existence of product coordinates

Every parametrisation of the incoming end of a bordism on a product of a 3-sphere with an interval
extends to product coordinates of the bordism that are the given collars near both ends.

## Main results

* `FurtherTheorems.LinksInSpheres.isSlabChart_of_inverse`: coordinates with a smooth inverse.
* `FurtherTheorems.LinksInSpheres.exists_isSlabChart_of_cylinder`: coordinates of a cylinder.
* `FurtherTheorems.LinksInSpheres.exists_isSlabChart`: coordinates exist.
-/

open BordismB Set Manifold Function
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M N : ClosedOrientedManifold 3} {W : BordismB M N} {f : S₃ → M.carrier}
  {g : S₃ → N.carrier} {Θ : S₃ × ℝ → W.carrier}

/-- A smooth map of the product onto the bordism with a smooth inverse is a system of product
coordinates. -/
theorem isSlabChart_of_inverse
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1))
    (hsurj : SurjOn Θ (univ ×ˢ Icc 0 1) univ) {Φ : W.carrier → S₃ × ℝ} (hΦ : IsSlabInverse Θ Φ)
    (hbot : ∀ p, Θ (p, 0) = W.inCollar (halfLineMk 0, f p))
    (htop : ∀ p, Θ (p, 1) = W.outCollar (halfLineMk 0, g p)) : IsSlabChart W f g Θ := by
  refine ⟨hΘ, hΦ.leftInvOn.injOn, hsurj, fun q hq => ?_, hbot, htop⟩
  set D : Set (S₃ × ℝ) := univ ×ˢ Icc 0 1
  have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
    (uniqueMDiffOn_univ.prod (uniqueDiffOn_Icc (zero_lt_one' ℝ)).uniqueMDiffOn) q hq
  have hc := ((hΦ.contMDiff (Θ q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
    q ((hΘ q hq).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hid := (hasMFDerivWithinAt_id (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) D q).congr_mono
    (fun r hr => hΦ.leftInvOn hr) (hΦ.leftInvOn hq) subset_rfl
  let A : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ D q
  have h := hc.mfderivWithin hu |>.symm.trans (hid.mfderivWithin hu)
  have hinj : Injective A := fun v w hvw =>
    (DFunLike.congr_fun h v).symm.trans
      ((congrArg (mfderiv (𝓡∂ 4) ((𝓡 3).prod 𝓘(ℝ, ℝ)) Φ (Θ q)) hvw).trans (DFunLike.congr_fun h w))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp)).1 hinj⟩

/-- A bordism that is a cylinder with the standard collars, the outgoing end read through a
diffeomorphism, has product coordinates that are its collars near both ends and follow the
segments of the cylinder. -/
theorem exists_isSlabChart_of_cylinder
    (e' : W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × M.carrier))
    (ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      e' (W.inCollar p) = cylinderInCollar M.carrier p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      e' (W.outCollar p) = cylinderOutCollar M.carrier (p.1, ψ.symm p.2))
    (f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) :
    ∃ (Θ : S₃ × ℝ → W.carrier) (Φ : W.carrier → S₃ × ℝ), IsSlabChart W f (f.trans ψ) Θ ∧
      IsCollaredChart W f (f.trans ψ) Θ ∧ IsSlabInverse Θ Φ ∧ ∀ q, (e' (Θ q)).2 = f q.1 := by
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  obtain ⟨ε₂, hε₂, hout⟩ := hout
  obtain ⟨Λ, hΛ, ⟨η₁, hη₁, hΛ0⟩, η₂, hη₂, hΛ1⟩ := exists_levelReparam (zero_lt_one' ℝ)
  have h0 : Λ 0 = 0 := by simpa [collarProfile_zero] using hΛ0 0 le_rfl hη₁
  have h1 : Λ 1 = 1 := by simpa [collarProfile_zero] using hΛ1 0 le_rfl hη₂
  have hI : MapsTo Λ (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨h0 ▸ hΛ.monotone ht.1, h1 ▸ hΛ.monotone ht.2⟩
  let g := f.trans ψ
  let Θ : S₃ × ℝ → W.carrier := fun q => e'.symm (projIcc 0 1 zero_le_one (Λ q.2), f q.1)
  let Φ : W.carrier → S₃ × ℝ := fun w => (f.symm (e' w).2, Λ.symm (e' w).1)
  have hcol : IsCollaredChart W f g Θ := by
    refine ⟨min (min ε₁ η₁) (min ε₂ η₂), by positivity, fun p t ht => ⟨?_, ?_⟩⟩
    · have hc : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht.1
      have h := hin (halfLineMk t, f p) (show halfLineCoord (halfLineMk t) < ε₁ from
        hc.symm ▸ ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      refine (congrArg e'.symm (Eq.trans ?_ h.symm)).trans (e'.symm_apply_apply _)
      rw [cylinderInCollar, hc, ← hΛ0 t ht.1 (ht.2.trans_le ((min_le_left _ _).trans
        (min_le_right _ _))), zero_add]
    · have hc : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht.1
      have h := hout (halfLineMk t, g p) (show halfLineCoord (halfLineMk t) < ε₂ from
        hc.symm ▸ ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      refine (congrArg e'.symm (Eq.trans ?_ h.symm)).trans (e'.symm_apply_apply _)
      rw [cylinderOutCollar, hc, ← hΛ1 t ht.1 (ht.2.trans_le ((min_le_right _ _).trans
        (min_le_right _ _)))]
      exact Prod.ext rfl (ψ.symm_apply_apply (f p)).symm
  obtain ⟨ε, hε, hc⟩ := id hcol
  have hΛs : ∀ t ∈ Icc (0 : ℝ) 1, Λ.symm t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hΛ.le_iff_le.1 (by rw [h0, Λ.apply_symm_apply]; exact ht.1),
      hΛ.le_iff_le.1 (by rw [h1, Λ.apply_symm_apply]; exact ht.2)⟩
  have hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1) :=
    e'.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_projIcc.comp
      (Λ.contMDiff.comp contMDiff_snd).contMDiffOn fun q hq => hI hq.2).prodMk
        (f.contMDiff.comp contMDiff_fst).contMDiffOn)
  have hsurj : SurjOn Θ (univ ×ˢ Icc 0 1) univ := fun w _ => by
    refine ⟨Φ w, ⟨mem_univ _, hΛs _ (e' w).1.2⟩, ?_⟩
    refine (congrArg e'.symm (Prod.ext ?_ (f.apply_symm_apply _))).trans (e'.symm_apply_apply w)
    exact (congrArg (projIcc 0 1 zero_le_one) (Λ.apply_symm_apply _)).trans (projIcc_val _ _)
  have hΦ : IsSlabInverse Θ Φ := by
    refine ⟨(f.symm.contMDiff.comp (contMDiff_snd.comp e'.contMDiff)).prodMk
      (Λ.symm.contMDiff.comp (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp e'.contMDiff))),
      fun q hq => ?_⟩
    have h := e'.apply_symm_apply (projIcc 0 1 zero_le_one (Λ q.2), f q.1)
    refine Prod.ext ((congrArg (fun z => f.symm z.2) h).trans (f.symm_apply_apply _))
      ((congrArg (fun z : Icc (0 : ℝ) 1 × M.carrier => Λ.symm z.1) h).trans ?_)
    rw [projIcc_of_mem _ (hI hq.2)]
    exact Λ.symm_apply_apply _
  exact ⟨Θ, Φ, isSlabChart_of_inverse hΘ hsurj hΦ (fun p => (hc p 0 ⟨le_rfl, hε⟩).1)
    (fun p => by have h := (hc p 0 ⟨le_rfl, hε⟩).2; rwa [sub_zero] at h), hcol, hΦ,
    fun q => congrArg Prod.snd (e'.apply_symm_apply _)⟩

/-- **Product coordinates exist.**  Every positive parametrisation of the incoming end extends to
product coordinates that are the collars near both ends. -/
theorem exists_isSlabChart {Q : Type} [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [PreconnectedSpace M.carrier]
    [PreconnectedSpace N.carrier]
    (e : W.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × Q))
    (f : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (hf : (sphereOrientation 3).Preserves M.orientation f) :
    ∃ (g : S₃ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) (Θ : S₃ × ℝ → W.carrier) (Φ : W.carrier → S₃ × ℝ),
      (sphereOrientation 3).Preserves N.orientation g ∧ IsSlabChart W f g Θ ∧
        IsCollaredChart W f g Θ ∧ IsSlabInverse Θ Φ := by
  have : Nonempty M.carrier := ⟨f ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨e', ψ, hin, hout⟩ := exists_cylinder_of_product e
  obtain ⟨hψ, -⟩ := W.exists_equiv_ofDiffeo_of_diffeomorph e' ψ hin hout
  obtain ⟨Θ, Φ, hΘ, hcol, hΦ, -⟩ := exists_isSlabChart_of_cylinder e' ψ hin hout f
  exact ⟨f.trans ψ, Θ, Φ, hf.diffeomorph_trans hψ, hΘ, hcol, hΦ⟩

end FurtherTheorems.LinksInSpheres

end
