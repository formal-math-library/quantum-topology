/-
Isotopies of a manifold fix its Spin^c structures.
-/
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Isotopies fix the classes of fields without zeros

The images of a field without zeros under the stages of an isotopy from the identity are a
homotopy of fields without zeros, so an end of such an isotopy carries every `Spin^c` structure
to itself.

## Main results

* `FloerAnalysis.isCarriedBy_self_of_isotopic`: the structure is carried to itself.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The images of a field along a smooth family of diffeomorphisms of a compact manifold are
continuous in both variables. -/
theorem continuousOn_pushField_family [T2Space Y] [CompactSpace Y]
    {Ψ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
    {u : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hu : Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) Y)) :
    ContinuousOn (fun p : ℝ × Y =>
      (⟨p.2, pushField (𝓡 3) (𝓡 3) (Ψ p.1) u p.2⟩ : TangentBundle (𝓡 3) Y))
      (Icc 0 1 ×ˢ univ) := by
  -- the inverse of the track of the family
  let Θ : Icc (0 : ℝ) 1 × Y ≃ₜ Icc (0 : ℝ) 1 × Y := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.prodShear (Equiv.refl _) fun t : Icc (0 : ℝ) 1 => (Ψ t).toEquiv)
    (continuous_fst.prodMk (hΨ.continuous.comp (f := fun p : Icc (0 : ℝ) 1 × Y => ((p.1 : ℝ), p.2))
      (by fun_prop)))
  have hsec : Continuous fun p : ℝ × Y =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) Y).symm
        ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ), (⟨p.2, u p.2⟩ : TangentBundle (𝓡 3) Y)) :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
      ((((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_fst.prodMk continuous_const))).prodMk (hu.comp continuous_snd))
  have hG : Continuous fun p : Icc (0 : ℝ) 1 × Y =>
      tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × Y => Ψ p.1 p.2)
        ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 3) Y).symm
          ((⟨p.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
            (⟨(Θ.symm p).2, u (Θ.symm p).2⟩ : TangentBundle (𝓡 3) Y))) :=
    (hΨ.continuous_tangentMap (by simp)).comp (hsec.comp
      (f := fun p : Icc (0 : ℝ) 1 × Y => ((p.1 : ℝ), (Θ.symm p).2)) (by fun_prop))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (hG.comp (f := fun p : (Icc (0 : ℝ) 1 ×ˢ (univ : Set Y) : Set (ℝ × Y)) =>
    ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) 1), p.1.2)) (by fun_prop)).congr ?_
  rintro ⟨⟨t, y⟩, ht, -⟩
  obtain ⟨q, rfl⟩ := surjective_coe (Ψ t) y
  have hq : ∀ h, (Θ.symm (⟨t, h⟩, Ψ t q)).2 = q := fun h =>
    congrArg Prod.snd (Θ.symm_apply_apply (⟨t, h⟩, q))
  have hd : mfderiv (𝓡 3) (𝓡 3) (Ψ t) q (u q) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × Y => Ψ p.1 p.2) (t, q) (0, u q) := by
    have h1 : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q' : Y => (t, q')) q _ :=
      (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) t q).prodMk (hasMFDerivAt_id (I := 𝓡 3) q)
    exact DFunLike.congr_fun
      (((hΨ.mdifferentiable (by simp) (t, q)).hasMFDerivAt).comp q h1).mfderiv (u q)
  simp only [Function.comp_apply, Set.domRestrict_apply]
  rw [hq]
  rw [pushField_diffeomorph_apply, hd]
  rfl

/-- **An end of an isotopy from the identity carries every structure to itself.** -/
theorem isCarriedBy_self_of_isotopic [T2Space Y] [CompactSpace Y]
    {F : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (hF : IsSmoothlyIsotopicRefl F)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : IsCarriedBy F s s := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hF.exists_family
  induction s using Quotient.ind with
  | _ u =>
    refine ⟨u.1, u.2, _, isRelativeVectorField_pushField F u.2, rfl, (Quotient.sound ?_).symm,
      pushField_diffeomorph_apply F u.1⟩
    intro x
    refine ⟨fun t => pushField (𝓡 3) (𝓡 3) (Ψ t) u.1,
      (continuousOn_pushField_family hΨ u.2.1).mono (prod_mono_right (subset_univ _)),
      fun t _ y _ => ⟨(isRelativeVectorField_pushField (Ψ t) u.2).2.1 y,
        fun hb => (isRelativeVectorField_pushField (Ψ t) u.2).2.2 y hb⟩, fun y _ => ?_⟩
    refine ⟨?_, ?_⟩
    · show pushField (𝓡 3) (𝓡 3) (Ψ 0) u.1 y = u.1 y
      conv_lhs => rw [← h0 y, pushField_diffeomorph_apply]
      rw [show (Ψ 0 : Y → Y) = id from funext h0, mfderiv_id]
      rfl
    · show pushField (𝓡 3) (𝓡 3) (Ψ 1) u.1 y = pushField (𝓡 3) (𝓡 3) F u.1 y
      rw [show Ψ 1 = F from Diffeomorph.ext h1]

end FloerAnalysis

end
