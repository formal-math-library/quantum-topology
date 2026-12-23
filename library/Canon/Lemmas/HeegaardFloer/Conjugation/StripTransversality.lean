/-
Transversality of families over the strip is preserved by conjugation.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CONT.FamilyPullback
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.HeegaardFloer.Conjugation.ChartDerivatives
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateLinearisation
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.StripReflection

/-!
# Transversality under conjugation

Let `Φ` exchange two pairs of subsets and carry the family `K` to the conjugate of the family
`K'`.  A representative over a class of disks, reflected in `s`, pushed by `Φ` and with the
opposite potential, is one over the conjugate class, whose operator is minus the reflection of
the first.  At a disk holomorphic for `K` it is the linearised equation again, the second
derivatives of `Φ` cancelling by the equation.  So conjugation preserves transversality.

## Main results

* `HeegaardFloer.Conjugation.isOver_conjRep`: the representative lies over the conjugate class.
* `HeegaardFloer.Conjugation.isFamilyLinearization_conjRep`: it is a linearisation again.
* `HeegaardFloer.Conjugation.isTransverseStripFamily_of_intertwines`: transversality is preserved.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace HeegaardFloer
namespace Conjugation

open FloerAnalysis PathCoefficients

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')

variable {Φ} {r : StripRep d X}
  {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K' : ℝ → ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- **The conjugate representative has an onto operator** when the representative has. -/
theorem surjOn_familyOperator_conjRep (h : IntertwinesConjugateFamily Φ K K')
    (hs : SurjOn (familyOperator r K) (stripSections d) (stripTargets d)) :
    SurjOn (familyOperator (conjRep Φ r) K') (stripSections d) (stripTargets d) := by
  intro f hf
  obtain ⟨ξ, hξ, he⟩ := hs (reflectSection_mem_stripTargets (-1) hf)
  refine ⟨reflectSection 1 ξ, reflectSection_mem_stripSections 1 hξ, funext fun p => ?_⟩
  rw [familyOperator_conjRep h hξ.1, he]
  simp [reflectSection]

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- A disk is holomorphic for a family when its conjugate is so for the conjugate family. -/
private theorem mem_continuationModuli_of_diskEquiv_mem (h : IntertwinesConjugateFamily Φ K K')
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (ha : Φ.toHomeomorph '' Tβ = Tα')
    (hb : Φ.toHomeomorph '' Tα = Tβ') {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : diskEquiv Φ.toHomeomorph u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K' Tα' Tβ'
      (Φ.toHomeomorph x) (Φ.toHomeomorph y) (classEquiv Φ.toHomeomorph ha hb x y φ)) :
    u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ := by
  obtain ⟨-, hw', hcls, hsm', heq'⟩ := hu
  have hmb : MapsTo Φ.toHomeomorph.symm Tβ' Tα := by
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := hb.ge hz'
    rw [Φ.toHomeomorph.symm_apply_apply]
    exact hz
  have hma : MapsTo Φ.toHomeomorph.symm Tα' Tβ := by
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := ha.ge hz'
    rw [Φ.toHomeomorph.symm_apply_apply]
    exact hz
  have hw : IsWhitneyDisk Tα Tβ x y u := by
    have h2 : IsWhitneyDisk Tα Tβ x y
        ((diskEquiv Φ.toHomeomorph).symm (diskEquiv Φ.toHomeomorph u)) :=
      isWhitneyDisk_conjDisk (Φ.toHomeomorph.symm : C(X', X)) hmb hma
        (Φ.toHomeomorph.symm_apply_apply x) (Φ.toHomeomorph.symm_apply_apply y) hw'
    rwa [(diskEquiv Φ.toHomeomorph).symm_apply_apply] at h2
  set L : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
  have hLz : ∀ z, L z = -conj z := fun z => rfl
  have hLL : ∀ z, L (L z) = z := fun z => by simp [hLz]
  have hLI : L Complex.I = Complex.I := by simp [hLz]
  have hL1 : L 1 = -1 := by simp [hLz]
  have hmaps : MapsTo L (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by simpa [hLz] using hz
  have hext : diskExtension (diskEquiv Φ.toHomeomorph u) = Φ ∘ (diskExtension u ∘ L) :=
    funext fun z => (diskExtension_conjDisk _ u z).trans (by simp [hLz])
  have hext' : diskExtension u =
      Φ.symm ∘ (diskExtension (diskEquiv Φ.toHomeomorph u) ∘ L) := by
    funext z
    rw [hext]
    show _ = Φ.symm (Φ (diskExtension u (L (L z))))
    rw [hLL, Φ.symm_apply_apply]
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) := by
    rw [hext']
    exact Φ.symm.contMDiff.comp_contMDiffOn (hsm'.comp L.contMDiff.contMDiffOn hmaps)
  refine ⟨hK, hw, (classEquiv Φ.toHomeomorph ha hb x y).injective
    ((classEquiv_mk _ ha hb hw hw').trans hcls), hsm, fun z hz => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, L w = z := ⟨L z, hLL z⟩
  have hwb : w ∈ ball (0 : ℂ) 1 := by simpa [hLz] using hz
  have hs : 1 - stripCoordinate (L w) = stripCoordinate w := by
    rw [hLz, stripCoordinate_reflect (mem_ball_zero_iff.1 hwb), sub_sub_cancel]
  have ht : stripTime (L w) = stripTime w := by
    have h3 : Complex.I * (1 + Complex.I * -conj w) / (1 - Complex.I * -conj w) =
        -conj (Complex.I * (1 + Complex.I * w) / (1 - Complex.I * w)) := by
      simp only [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I]
      ring
    rw [hLz, stripTime, stripTime, h3, norm_neg, Complex.norm_conj]
  have alg : ∀ (F A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (G : ℂ →L[ℝ] (Fin d → ℂ)),
      Function.Injective F → F (G (L Complex.I)) = A (F (G (L 1))) →
      F (B (G 1)) = -A (F (G 1)) → G Complex.I = B (G 1) := by
    intro F A B G hF h1 h2
    rw [hLI, hL1, map_neg, map_neg, map_neg] at h1
    exact hF (h1.trans h2.symm)
  have h1 := heq' w hwb
  rw [hext] at h1
  set g := diskExtension u
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g (L w) :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [((Φ.contMDiff.mdifferentiable (by simp) (g (L w))).hasMFDerivAt.comp w
    (hd.hasMFDerivAt.comp w L.hasMFDerivAt)).mfderiv] at h1
  let G : ℂ →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) g (L w)
  let F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (g (L w))
  have hinj : Function.Injective F :=
    (Φ.mfderivToContinuousLinearEquiv (by simp) (g (L w))).injective
  have h2 : F (G (L Complex.I)) =
      K' (stripCoordinate w) (stripTime w) (Φ (g (L w))) (F (G (L 1))) := h1
  rw [← hs, ← ht] at h2
  have hint : F (K (stripCoordinate (L w)) (stripTime (L w)) (g (L w)) (G 1)) =
      -(K' (1 - stripCoordinate (L w)) (stripTime (L w)) (Φ (g (L w))) (F (G 1)) :
        Fin d → ℂ) :=
    h _ _ (stripCoordinate_mem_Icc (mem_ball_zero_iff.1 hz)) (g (L w)) (G 1)
  exact alg F (K' (1 - stripCoordinate (L w)) (stripTime (L w)) (Φ (g (L w))))
    (K (stripCoordinate (L w)) (stripTime (L w)) (g (L w))) G hinj h2 hint

/-- **Conjugation preserves transversality** of families over the strip. -/
theorem isTransverseStripFamily_of_intertwines (h : IntertwinesConjugateFamily Φ K K')
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hK' : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K') (ha : Φ.toHomeomorph '' Tβ = Tα')
    (hb : Φ.toHomeomorph '' Tα = Tβ') (ht : IsTransverseStripFamily K Tα Tβ) :
    IsTransverseStripFamily K' Tα' Tβ' := by
  intro x' hx' y' hy' φ' u' hu'
  obtain ⟨x, rfl⟩ := Φ.toHomeomorph.surjective x'
  obtain ⟨y, rfl⟩ := Φ.toHomeomorph.surjective y'
  obtain ⟨φ, rfl⟩ := (classEquiv Φ.toHomeomorph ha hb x y).surjective φ'
  have hmem : ∀ z : X, Φ.toHomeomorph z ∈ Tα' ∩ Tβ' → z ∈ Tα ∩ Tβ := fun z hz => by
    rw [← ha, ← hb] at hz
    exact ⟨Φ.toHomeomorph.injective.mem_set_image.1 hz.2,
      Φ.toHomeomorph.injective.mem_set_image.1 hz.1⟩
  obtain ⟨u, rfl⟩ := (diskEquiv Φ.toHomeomorph).surjective u'
  have hu := mem_continuationModuli_of_diskEquiv_mem h hK ha hb hu'
  obtain ⟨r, hr, hmap, hlin, hs⟩ := ht x (hmem x hx') y (hmem y hy') φ u hu
  refine ⟨conjRep Φ r, isOver_conjRep ha hb hr, fun p hp => ?_,
    isFamilyLinearization_conjRep h hK' hu hr hmap hlin, surjOn_familyOperator_conjRep h hs⟩
  show Φ (r.map (reflectStrip p)) = _
  rw [diskEquiv_apply, diskExtension_conjDisk, hmap _ (reflectStrip_mem_strip_iff.2 hp),
    stripPoint_reflectStrip]
  rfl

end Conjugation
end HeegaardFloer
