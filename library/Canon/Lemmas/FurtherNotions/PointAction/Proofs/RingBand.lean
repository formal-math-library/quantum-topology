/-
A closed band round the second axis of coordinates.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.MeridianBands

/-!
# A band round an axis

In coordinates of a 3-manifold the circle of radius three quarters round the second axis carries a
band of any width along the axis, and the radial vectors make a field along it.

## Main results

* `FurtherNotions.PointAction.isBandFamily_ringBand`
* `FurtherNotions.PointAction.exists_ringField`
-/

noncomputable section

open Set Function Bundle
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (meridianAt circlePt)
open Canon.Skein.BoxAlgebra (IsFieldAlong coreSet)
open GilmerMasbaum
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ψ : Space → M} {η : ℝ}

/-- The band of half width `η` round the second axis of the coordinates `ψ`. -/
def ringBand (ψ : Space → M) (η : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : M := ψ (axialPt 0 η p)

/-- The derivative of the band. -/
theorem mfderiv_ringBand (hψ : ContMDiff (𝓡 3) I ∞ ψ) (j : Fin 1) (p v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (ringBand ψ η j) p v : E) =
      mfderiv (𝓡 3) I ψ (axialPt 0 η p) (fderiv ℝ (axialPt 0 η) p v) := by
  have h := mfderiv_comp p (hψ.mdifferentiableAt (by simp))
    ((contDiff_axialPt 0 η).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun A : ℝ × ℝ →L[ℝ] E => A v) h

/-- The band is a closed band. -/
theorem isBandFamily_ringBand (hψ : ContMDiff (𝓡 3) I ∞ ψ) (hinj : Injective ψ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I ψ p)) (hI : ∀ p, I.IsInteriorPoint (ψ p))
    (hη : 0 < η) : Skein.IsBandFamily I (ringBand ψ η) := by
  refine ⟨fun j => hψ.comp (contDiff_axialPt _ _).contMDiff, fun j u w => ?_, fun j u w _ => ?_,
    fun j j' u w u' w' hw hw' heq => ?_, fun j u w _ => hI _⟩
  · simp [ringBand, axialPt, mul_add, Canon.Skein.Encircling.polarPt_add_two_pi]
  · rw [injective_iff_map_eq_zero]
    intro (v : ℝ × ℝ) hv
    have h0 : fderiv ℝ (axialPt 0 η) (u, w) v = 0 :=
      (injective_iff_map_eq_zero _).1 (himm (axialPt 0 η (u, w))) _
        ((mfderiv_ringBand hψ j (u, w) v).symm.trans hv)
    rw [fderiv_axialPt] at h0
    have e0 := congrArg (fun p : Space => p 0) h0
    have e1 := congrArg (fun p : Space => p 1) h0
    have e2 := congrArg (fun p : Space => p 2) h0
    simp [hη.ne'] at e0 e1 e2
    refine Prod.ext ?_ e1
    by_contra hne
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
    simp [e0.resolve_right hne, e2.resolve_right hne] at this
  · obtain ⟨hl, hk⟩ := axialPt_inj (hinj heq)
    exact ⟨Subsingleton.elim _ _, mul_left_cancel₀ hη.ne' (by simpa using hl), hk⟩

variable [IsManifold I ∞ M]

/-- A field along the band which frames its middle line outwards. -/
theorem exists_ringField (hψ : ContMDiff (𝓡 3) I ∞ ψ) (hinj : Injective ψ)
    (himm : ∀ p, Injective (mfderiv (𝓡 3) I ψ p)) (hη : 0 < η) :
    ∃ W : M → E, (∀ j u, IsFieldAlong I (ringBand ψ η j) u W) ∧
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) '' coreSet (ringBand ψ η) =
        framed I ψ '' meridianAt 0 := by
  classical
  let W : M → E := fun x => if hx : ∃ q : Space, ψ q = x then
    mfderiv (𝓡 3) I ψ hx.choose (radialVec hx.choose) else 0
  have hW : ∀ q, W (ψ q) = mfderiv (𝓡 3) I ψ q (radialVec q) := by
    intro q
    have hex : ∃ p : Space, ψ p = ψ q := ⟨q, rfl⟩
    refine (dif_pos hex).trans ?_
    rw [hinj hex.choose_spec]
  have hcore : ∀ j u, (⟨ringBand ψ η j (u, 0), W (ringBand ψ η j (u, 0))⟩ : TangentBundle I M) =
      framed I ψ (axialPt 0 η (u, 0), circlePt 1 (2 * Real.pi * u)) := fun j u => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show W (ψ (axialPt 0 η (u, 0))) = _
    rw [hW, radialVec_axialPt]
    rfl
  refine ⟨W, fun j u => ⟨(hψ.comp (contDiff_axialPt _ _).contMDiff) _, ?_, ?_⟩, ?_⟩
  · simp only [funext (hcore j)]
    refine ((Canon.Skein.LineKink.contMDiff_framed hψ).comp (ContDiff.contMDiff ?_)) _
    exact ((contDiff_axialPt _ _).comp (contDiff_id.prodMk contDiff_const)).prodMk
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [circlePt] <;> fun_prop)
  · let L : Space →L[ℝ] E := mfderiv (𝓡 3) I ψ (axialPt 0 η (u, 0))
    show LinearIndependent ℝ (M := E) ![Canon.Skein.BoxAlgebra.pieceVel I (ringBand ψ η j) u,
      Canon.Skein.BoxAlgebra.pieceWidth I (ringBand ψ η j) u, W (ringBand ψ η j (u, 0))]
    rw [show Canon.Skein.BoxAlgebra.pieceVel I (ringBand ψ η j) u =
        L (fderiv ℝ (axialPt 0 η) (u, 0) (1, 0)) from mfderiv_ringBand hψ j (u, 0) (1, 0),
      show Canon.Skein.BoxAlgebra.pieceWidth I (ringBand ψ η j) u =
        L (fderiv ℝ (axialPt 0 η) (u, 0) (0, 1)) from mfderiv_ringBand hψ j (u, 0) (0, 1),
      show W (ringBand ψ η j (u, 0)) = L (circlePt 1 (2 * Real.pi * u)) by
        show W (ψ (axialPt 0 η (u, 0))) = _
        rw [hW, radialVec_axialPt]
        rfl]
    have hcomp : (![L (fderiv ℝ (axialPt 0 η) (u, 0) (1, 0)),
        L (fderiv ℝ (axialPt 0 η) (u, 0) (0, 1)),
        L (circlePt 1 (2 * Real.pi * u))] : Fin 3 → E) = L.toLinearMap ∘
          ![fderiv ℝ (axialPt 0 η) (u, 0) (1, 0),
            fderiv ℝ (axialPt 0 η) (u, 0) (0, 1), circlePt 1 (2 * Real.pi * u)] := by
      funext i
      fin_cases i <;> rfl
    rw [hcomp]
    exact (linearIndependent_axialPt (t := 0) hη.ne' u).map' L.toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _))
  · have hrange : (range fun u => framed I ψ
        (axialPt 0 η (u, 0), circlePt 1 (2 * Real.pi * u))) = framed I ψ '' meridianAt 0 := by
      rw [meridianAt, ← range_comp]
      refine Eq.trans (congrArg range (funext fun u => ?_))
        (Surjective.range_comp (f := fun u : ℝ => 2 * Real.pi * u)
          (fun t => ⟨t / (2 * Real.pi), mul_div_cancel₀ t Real.two_pi_pos.ne'⟩) _)
      simp only [comp_apply, axialPt, mul_zero, add_zero]
      rfl
    rw [← hrange]
    ext z
    constructor
    · rintro ⟨_, ⟨j, u, rfl⟩, rfl⟩
      exact ⟨u, (hcore j u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨0, u, rfl⟩, hcore 0 u⟩

end FurtherNotions.PointAction

end
