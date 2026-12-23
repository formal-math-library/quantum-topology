/-
Transversality of the strips between the real axis and the circle in the first symmetric product.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerTheory.StripExamples.SymBigon
import Canon.Lemmas.HeegaardFloer.Conjugation.StripTransversality

/-!
# Transversality in the first symmetric product of the plane

Two conjugations, the second followed by the quotient map, carry the family of the plane to that of
the first symmetric product and the pairs of sets to each other, so transversality is inherited.

## Main results

* `FloerTheory.StripExamples.isTransverseStripFamily_symBigon`: the family is transverse.
-/

noncomputable section

open Set HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff

namespace FloerTheory.StripExamples

/-- Conjugation of the plane. -/
abbrev conjPlane : (Fin 1 → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ (Fin 1 → ℂ) :=
  (ContinuousLinearEquiv.piCongrRight fun _ : Fin 1 => Complex.conjCLE).toDiffeomorph

/-- **Between the real axis and the circle the complex structure of the first symmetric product
has transversally cut out strips.** -/
theorem isTransverseStripFamily_symBigon :
    IsTransverseStripFamily symFamily (torus axis) (torus arc) := by
  set K : ℝ → ℝ → ∀ x : Fin 1 → ℂ,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
    fun s _ => standardStructure s
  have hK : IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) K :=
    ⟨fun s hs _ => isAlmostComplexPath_standardStructure.1 s hs,
      isAlmostComplexPath_standardStructure.2.comp
        (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          (f := fun c : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) => (c.1.1, c.2)))
        fun c hc => ⟨hc.1.1, mem_univ _⟩⟩
  have hd : ∀ (p v : Fin 1 → ℂ), mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) conjPlane p v =
      fun k => (starRingEnd ℂ) (v k) := fun p v => by
    rw [mfderiv_eq_fderiv]
    exact DFunLike.congr_fun
      (ContinuousLinearEquiv.piCongrRight fun _ : Fin 1 => Complex.conjCLE).fderiv v
  have hanti : ∀ v : Fin 1 → ℂ, (fun k => (starRingEnd ℂ) (Complex.I * v k)) =
      -(Complex.I • fun k => (starRingEnd ℂ) (v k)) := fun v => by
    funext k
    simp
  have h₁ : Conjugation.IntertwinesConjugateFamily conjPlane K K := fun t s _ p v => by
    refine (hd p _).trans ((hanti v).trans ?_)
    exact congrArg (fun w : Fin 1 → ℂ => -(Complex.I • w)) (hd p v).symm
  set Φ := conjPlane.trans (ModuliTransport.realDiffeomorph symPlane)
  have h₂ : Conjugation.IntertwinesConjugateFamily Φ K symFamily := fun t s hs p v => by
    have hchain : ∀ w : Fin 1 → ℂ, mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) Φ p w =
        mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (ModuliTransport.realDiffeomorph symPlane)
          (conjPlane p) (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) conjPlane p w) := fun w => by
      show mfderiv _ _ ((ModuliTransport.realDiffeomorph symPlane) ∘ conjPlane) p w = _
      rw [mfderiv_comp p ((ModuliTransport.realDiffeomorph symPlane).contMDiff.mdifferentiable
        (by simp) _) (conjPlane.contMDiff.mdifferentiable (by simp) _)]
      rfl
    refine (hchain _).trans (Eq.trans ?_
      (congrArg (fun w : Fin 1 → ℂ => -(Complex.I • w)) (hchain v)).symm)
    exact (congrArg _ (h₁ t s hs p v)).trans ((map_neg _ _).trans
      (congrArg Neg.neg (ModuliTransport.mfderiv_real_smul_I
        (symPlane.mdifferentiable (by simp) _) _)))
  have hinv : ∀ A : Set (Fin 1 → ℂ), conjPlane.toHomeomorph '' (conjPlane.toHomeomorph '' A) = A :=
    fun A => by
    rw [← image_comp]
    refine (image_congr fun p _ => ?_).trans (image_id A)
    funext k
    exact Complex.conj_conj (p k)
  have htor : ∀ a : Fin 1 → Set ℂ, Φ.toHomeomorph ''
      (conjPlane.toHomeomorph '' torus.model (fun p : Fin 1 → ℂ => p) a) = torus a := fun a => by
    have h : Φ.toHomeomorph '' (conjPlane.toHomeomorph '' torus.model (fun p : Fin 1 → ℂ => p) a) =
        symPlane '' (conjPlane.toHomeomorph ''
          (conjPlane.toHomeomorph '' torus.model (fun p : Fin 1 → ℂ => p) a)) := by
      rw [← image_comp symPlane]
      rfl
    rw [h, hinv]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact MaslovTransport.mapsTo_torus symPlane.toHomeomorph (fun _ => rfl) a hp
    · intro hz
      exact ⟨symPlane.symm z, MaslovTransport.mapsTo_symm_torus symPlane.toHomeomorph
        (fun _ => rfl) a hz, symPlane.apply_symm_apply z⟩
  have ht : IsTransverseStripFamily K realAxisTorus puncturedCircleTorus := fun x hx y hy φ u hu =>
    isTransverseClass_bigon hx hy φ u ⟨isAlmostComplexPath_standardStructure, hu.2⟩
  exact Conjugation.isTransverseStripFamily_of_intertwines h₂ hK isAlmostComplexFamily_symFamily
    (htor axis) (htor arc) (Conjugation.isTransverseStripFamily_of_intertwines h₁ hK hK rfl rfl ht)

end FloerTheory.StripExamples

end
