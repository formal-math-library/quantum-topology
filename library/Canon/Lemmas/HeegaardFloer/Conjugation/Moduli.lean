/-
Holomorphic disks under conjugation of the disk and of the path of almost complex structures.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Disk
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# Moduli spaces of conjugate disks

Let a diffeomorphism `Φ` carry the path `J` to the conjugate of the path `J'`, that is
`dΦ ∘ J_s = -J'_{1-s} ∘ dΦ` for `0 ≤ s ≤ 1`.  Then `u ↦ Φ ∘ u ∘ (z ↦ -z̄)` is a bijection of
holomorphic disks that respects translates, so the moduli spaces of matching classes have the
same number of points.

## Main results

* `HeegaardFloer.Conjugation.isHolomorphicDisk_conjDisk_iff`: holomorphic disks correspond.
* `HeegaardFloer.Conjugation.ncard_unparametrizedModuli_eq`: so do the moduli spaces.
-/

open Metric Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace X'] [ChartedSpace H X']

/-- The diffeomorphism `Φ` carries the path `J` to the conjugate of the path `J'`. -/
def IntertwinesConjugate (Φ : X ≃ₘ^∞⟮I, I⟯ X')
    (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p),
    mfderiv I I Φ p (J s p v) = -J' (1 - s) (Φ p) (mfderiv I I Φ p v)

variable {Φ : X ≃ₘ^∞⟮I, I⟯ X'} {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {J' : ℝ → ∀ p : X', TangentSpace I p →L[ℝ] TangentSpace I p}

/-- The inverse carries `J'` to the conjugate of `J`. -/
theorem IntertwinesConjugate.symm (h : IntertwinesConjugate Φ J J') :
    IntertwinesConjugate Φ.symm J' J := by
  intro s hs p' v'
  apply ModuliTransport.mfderiv_injective Φ (Φ.symm p')
  rw [map_neg, h (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_neg, sub_sub_cancel,
    ModuliTransport.mfderiv_mfderiv_symm, ModuliTransport.mfderiv_mfderiv_symm]
  have key : ∀ (a b : X') (_ : a = b) (w : E), J' s a w = J' s b w := by
    rintro a b rfl w
    rfl
  exact (key _ _ (Φ.apply_symm_apply p') v').symm

/-- The strip coordinate of a point of the open disk lies between `0` and `1`. -/
theorem stripCoordinate_mem_Icc {z : ℂ} (hz : ‖z‖ < 1) :
    stripCoordinate z ∈ Icc (0 : ℝ) 1 := by
  have hbound : ∀ w, stripCoordinate w ≤ 1 := fun w => by
    unfold stripCoordinate
    rw [div_le_one Real.pi_pos]
    exact Complex.arg_le_pi _
  refine ⟨?_, hbound z⟩
  have h1 := stripCoordinate_reflect hz
  have h2 := hbound (-conj z)
  linarith

/-- The conjugate of a holomorphic disk is holomorphic. -/
theorem isHolomorphicDisk_conjDisk (h : IntertwinesConjugate Φ J J')
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk I J u) :
    IsHolomorphicDisk I J' (conjDisk (Φ.toHomeomorph : C(X, X')) u) := by
  set L : ℂ →L[ℝ] ℂ := -(Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
  have hLz : ∀ z, L z = -conj z := fun z => rfl
  have hext : diskExtension (conjDisk (Φ.toHomeomorph : C(X, X')) u) =
      Φ ∘ (diskExtension u ∘ L) :=
    funext fun z => (diskExtension_conjDisk _ u z).trans (by simp [hLz])
  have hmaps : MapsTo L (ball (0 : ℂ) 1) (ball 0 1) := fun z hz => by
    simpa [hLz] using hz
  rw [IsHolomorphicDisk, hext]
  refine ⟨Φ.contMDiff.comp_contMDiffOn (hu.1.comp L.contMDiff.contMDiffOn hmaps), fun z hz => ?_⟩
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set g := diskExtension u
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I g (L z) :=
    (hu.1.contMDiffAt (isOpen_ball.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
  have hcomp := (Φ.contMDiff.mdifferentiable (by simp) (g (L z))).hasMFDerivAt.comp z
    (hd.hasMFDerivAt.comp z L.hasMFDerivAt)
  rw [hcomp.mfderiv]
  set G : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I g (L z)
  set F : E →L[ℝ] E := mfderiv I I Φ (g (L z))
  show F (G (L Complex.I)) = J' (stripCoordinate z) (Φ (g (L z))) (F (G (L 1)))
  have hLI : L Complex.I = Complex.I := by simp [hLz]
  have hL1 : L 1 = -1 := by simp [hLz]
  have hstrip : 1 - stripCoordinate (L z) = stripCoordinate z := by
    rw [hLz, stripCoordinate_reflect hz', sub_sub_cancel]
  have hhol : G Complex.I = J (stripCoordinate (L z)) (g (L z)) (G 1) := hu.2 (L z) (hmaps hz)
  have hint : F (J (stripCoordinate (L z)) (g (L z)) (G 1)) =
      -(J' (1 - stripCoordinate (L z)) (Φ (g (L z))) (F (G 1)) : E) :=
    h _ (stripCoordinate_mem_Icc (mem_ball_zero_iff.1 (hmaps hz))) (g (L z)) (G 1)
  rw [hLI, hL1, hhol, hint, hstrip, map_neg, map_neg]
  exact (map_neg _ _).symm

/-- Holomorphic disks correspond under conjugation. -/
theorem isHolomorphicDisk_conjDisk_iff (h : IntertwinesConjugate Φ J J')
    {u : C(closedBall (0 : ℂ) 1, X)} :
    IsHolomorphicDisk I J' (conjDisk (Φ.toHomeomorph : C(X, X')) u) ↔
      IsHolomorphicDisk I J u := by
  refine ⟨fun hu => ?_, isHolomorphicDisk_conjDisk h⟩
  have h2 := isHolomorphicDisk_conjDisk h.symm hu
  rwa [show (Φ.symm.toHomeomorph : C(X', X)) = (Φ.toHomeomorph.symm : C(X', X)) from rfl,
    conjDisk_conjDisk] at h2

/-- The translates of a conjugate disk are the conjugates of the translates. -/
theorem image_setOf_isTranslate (e : X ≃ₜ X') (u : C(closedBall (0 : ℂ) 1, X)) :
    diskEquiv e '' {v | IsTranslate u v} = {v' | IsTranslate (diskEquiv e u) v'} := by
  ext v'
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (isTranslate_conjDisk_iff e).2 hv
  · intro hv'
    refine ⟨(diskEquiv e).symm v', ?_, (diskEquiv e).apply_symm_apply v'⟩
    refine (isTranslate_conjDisk_iff e).1 ?_
    rw [← diskEquiv_apply, ← diskEquiv_apply, Equiv.apply_symm_apply]
    exact hv'

variable [IsManifold I ∞ X] [IsManifold I ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}

/-- A disk lies in the moduli space of a class exactly when its conjugate lies in that of the
conjugate class, for smooth paths of almost complex structures that correspond. -/
theorem diskEquiv_mem_moduliSpace_iff (h : IntertwinesConjugate Φ J J')
    (hJ : IsAlmostComplexPath I J) (hJ' : IsAlmostComplexPath I J')
    (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X}
    (φ : WhitneyClass Tα Tβ x y) (u : C(closedBall (0 : ℂ) 1, X)) :
    diskEquiv Φ.toHomeomorph u ∈ moduliSpace I J' Tα' Tβ' (Φ.toHomeomorph x)
        (Φ.toHomeomorph y) (classEquiv Φ.toHomeomorph ha hb x y φ) ↔
      u ∈ moduliSpace I J Tα Tβ x y φ := by
  constructor
  · rintro ⟨-, hu', hq, hh⟩
    have hu : IsWhitneyDisk Tα Tβ x y u := by
      have h2 := isWhitneyDisk_conjDisk (Φ.toHomeomorph.symm : C(X', X))
        (mapsTo_symm _ hb) (mapsTo_symm _ ha) (Φ.toHomeomorph.symm_apply_apply x)
        (Φ.toHomeomorph.symm_apply_apply y) hu'
      rwa [diskEquiv_apply, conjDisk_conjDisk] at h2
    refine ⟨hJ, hu, ?_, (isHolomorphicDisk_conjDisk_iff h).1 hh⟩
    exact (classEquiv Φ.toHomeomorph ha hb x y).injective
      ((classEquiv_mk _ ha hb hu hu').trans hq)
  · rintro ⟨-, hu, rfl, hh⟩
    exact ⟨hJ', _, (classEquiv_mk _ ha hb hu (isWhitneyDisk_conjDisk _
      (mapsTo_iff_image_subset.2 ha.le) (mapsTo_iff_image_subset.2 hb.le) rfl rfl hu)).symm,
      (isHolomorphicDisk_conjDisk_iff h).2 hh⟩

/-- The orbits of translates in the conjugate class are the images of those in the class. -/
theorem image_unparametrizedModuli (h : IntertwinesConjugate Φ J J')
    (hJ : IsAlmostComplexPath I J) (hJ' : IsAlmostComplexPath I J')
    (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X}
    (φ : WhitneyClass Tα Tβ x y) :
    (fun O => diskEquiv Φ.toHomeomorph '' O) '' unparametrizedModuli I J Tα Tβ x y φ =
      unparametrizedModuli I J' Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
        (classEquiv Φ.toHomeomorph ha hb x y φ) := by
  ext O'
  constructor
  · rintro ⟨O, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨_, (diskEquiv_mem_moduliSpace_iff h hJ hJ' ha hb φ u).2 hu, image_setOf_isTranslate _ u⟩
  · rintro ⟨u', hu', rfl⟩
    obtain ⟨u, rfl⟩ := (diskEquiv Φ.toHomeomorph).surjective u'
    exact ⟨_, ⟨u, (diskEquiv_mem_moduliSpace_iff h hJ hJ' ha hb φ u).1 hu', rfl⟩,
      image_setOf_isTranslate _ u⟩

/-- **The moduli spaces of a class and of its conjugate have the same number of points**, for
smooth paths of almost complex structures that correspond under conjugation. -/
theorem ncard_unparametrizedModuli_eq (h : IntertwinesConjugate Φ J J')
    (hJ : IsAlmostComplexPath I J) (hJ' : IsAlmostComplexPath I J')
    (ha : Φ.toHomeomorph '' Tβ = Tα') (hb : Φ.toHomeomorph '' Tα = Tβ') {x y : X}
    (φ : WhitneyClass Tα Tβ x y) :
    (unparametrizedModuli I J' Tα' Tβ' (Φ.toHomeomorph x) (Φ.toHomeomorph y)
      (classEquiv Φ.toHomeomorph ha hb x y φ)).ncard =
      (unparametrizedModuli I J Tα Tβ x y φ).ncard := by
  rw [← image_unparametrizedModuli h hJ hJ' ha hb φ]
  exact ncard_image_of_injective _ (image_injective.2 (diskEquiv Φ.toHomeomorph).injective)

end Conjugation
end HeegaardFloer
