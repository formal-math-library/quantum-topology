import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.HeegaardFloer.Conjugation.Moduli
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Continuation moduli spaces under conjugation

Let a diffeomorphism `Φ` carry the family `K_{s,t}` to the conjugate of the family `K'_{s,t}`,
that is `dΦ ∘ K_{s,t} = -K'_{1-s,t} ∘ dΦ`.  The reflection `z ↦ -z̄` of the disk keeps the time
`t` of the strip, so `u ↦ Φ ∘ u ∘ (z ↦ -z̄)` is a bijection of the disks holomorphic for the two
families, and the counts that define continuation maps agree.
-/

open Metric Set Complex

open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace Conjugation

open _root_.HeegaardFloer.Conjugation

open FloerAnalysis

/-- The time of the strip is unchanged by the reflection. -/
theorem stripTime_reflect (z : ℂ) : stripTime (-conj z) = stripTime z := by
  have hw : I * (1 + I * -conj z) / (1 - I * -conj z) = -conj (I * (1 + I * z) / (1 - I * z)) := by
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, conj_I]
    ring
  rw [stripTime, stripTime, hw, norm_neg, Complex.norm_conj]

section Disks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X']

/-- The diffeomorphism `Φ` carries the family `K` to the conjugate of the family `K'`. -/
def IntertwinesConjugateFamily (Φ : X ≃ₘ^∞⟮I, I⟯ X')
    (K : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (K' : ℝ → ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p) : Prop :=
  ∀ t : ℝ, IntertwinesConjugate Φ (fun s => K s t) fun s => K' s t

variable {Φ : X ≃ₘ^∞⟮I, I⟯ X'}
  {K : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {K' : ℝ → ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p}
  [IsManifold I ∞ X] [IsManifold I ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- The conjugate of a disk holomorphic for a family is holomorphic for the conjugate family. -/
theorem conjDisk_mem_continuationModuli (h : IntertwinesConjugateFamily Φ K K')
    (hK' : IsAlmostComplexFamily I K') (ha : Φ.toHomeomorph '' Tβ = Tα')
    (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X} {φ : WhitneyClass Tα Tβ x y}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : u ∈ continuationModuli I K Tα Tβ x y φ) :
    diskEquiv Φ.toHomeomorph u ∈ continuationModuli I K' Tα' Tβ' (Φ.toHomeomorph x)
      (Φ.toHomeomorph y) (classEquiv Φ.toHomeomorph ha hb x y φ) := by
  obtain ⟨-, hw, rfl, hsm, heq⟩ := hu
  have hw' : IsWhitneyDisk Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
      (diskEquiv Φ.toHomeomorph u) :=
    isWhitneyDisk_conjDisk _ (mapsTo_iff_image_subset.2 ha.le) (mapsTo_iff_image_subset.2 hb.le)
      rfl rfl hw
  refine ⟨hK', hw', (classEquiv_mk _ ha hb hw hw').symm, ?_⟩
  set L : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
  have hLz : ∀ z, L z = -conj z := fun z => rfl
  have hext : diskExtension (diskEquiv Φ.toHomeomorph u) = Φ ∘ (diskExtension u ∘ L) :=
    funext fun z => (diskExtension_conjDisk _ u z).trans (by simp [hLz])
  have hmaps : MapsTo L (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by simpa [hLz] using hz
  rw [hext]
  refine ⟨Φ.contMDiff.comp_contMDiffOn (hsm.comp L.contMDiff.contMDiffOn hmaps), fun z hz => ?_⟩
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set g := diskExtension u
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I g (L z) :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
  rw [((Φ.contMDiff.mdifferentiable (by simp) (g (L z))).hasMFDerivAt.comp z
    (hd.hasMFDerivAt.comp z L.hasMFDerivAt)).mfderiv]
  set G : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I g (L z)
  set F : E →L[ℝ] E := mfderiv I I Φ (g (L z))
  show F (G (L Complex.I)) =
    K' (stripCoordinate z) (stripTime z) (Φ (g (L z))) (F (G (L 1)))
  have hLI : L Complex.I = Complex.I := by simp [hLz]
  have hL1 : L 1 = -1 := by simp [hLz]
  have hs : 1 - stripCoordinate (L z) = stripCoordinate z := by
    rw [hLz, stripCoordinate_reflect hz', sub_sub_cancel]
  have ht : stripTime (L z) = stripTime z := by rw [hLz, stripTime_reflect]
  have hhol : G Complex.I =
      K (stripCoordinate (L z)) (stripTime (L z)) (g (L z)) (G 1) := heq (L z) (hmaps hz)
  have hint : F (K (stripCoordinate (L z)) (stripTime (L z)) (g (L z)) (G 1)) =
      -(K' (1 - stripCoordinate (L z)) (stripTime (L z)) (Φ (g (L z))) (F (G 1)) : E) :=
    h _ _ (stripCoordinate_mem_Icc (mem_ball_zero_iff.1 (hmaps hz))) (g (L z)) (G 1)
  rw [hLI, hL1, hhol, hint, hs, ht, map_neg, map_neg]
  exact (map_neg _ _).symm

end Disks

end Conjugation

end FurtherProofs.DInvariant.HeegaardFloer
