/-
Local diffeomorphisms from which the pieces of a closure are glued.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.ElbowMap
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLineDeriv
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph

/-!
# Maps between the pieces of a closure

## Main definitions

* `GaugeAnalysis.Closure.planarLift F`: a plane map, applied to `(r, θ)` beside a circle.
* `GaugeAnalysis.Closure.bandPolar`: the punctured plane as a band, the radius being `1 - 2 r`.
* `GaugeAnalysis.Closure.depth`: the coordinate of the half line beside a manifold.

## Main results

* `GaugeAnalysis.Closure.isLocalDiffeomorphAt_planarLift`,
  `GaugeAnalysis.Closure.isLocalDiffeomorphAt_bandPolar`: local diffeomorphisms.
* `GaugeAnalysis.Closure.bijective_mfderiv_depth`: the differential of `depth` is bijective.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk)

noncomputable section

namespace GaugeAnalysis.Closure

/-- A smooth map of finite-dimensional spaces with injective differential, of equal dimensions,
is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_injective_fderiv {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {p : ℝ × ℝ} (h : Injective (fderiv ℝ F p)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ F p := by
  have hb : Bijective (fderiv ℝ F p) :=
    ⟨h, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F p).toLinearMap)).1 h⟩
  have := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun q => hF.contDiffAt) (hF.differentiable (by simp) p).hasFDerivAt hb
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this

/-- A plane map applied to the coordinates `(r, θ)` beside a circle. -/
def planarLift (F : ℝ × ℝ → ℝ × ℝ) (p : (Circle × ℝ) × ℝ) : ℝ × (Circle × ℝ) :=
  ((F (p.1.2, p.2)).1, (p.1.1, (F (p.1.2, p.2)).2))

/-- The lift of a plane map is a local diffeomorphism where the map has injective differential. -/
theorem isLocalDiffeomorphAt_planarLift {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    {p : (Circle × ℝ) × ℝ} (h : Injective (fderiv ℝ F (p.1.2, p.2))) :
    IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ∞ (planarLift F) p := by
  let assoc : Diffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ((Circle × ℝ) × ℝ) (Circle × (ℝ × ℝ)) ∞ :=
    { toEquiv := Equiv.prodAssoc Circle ℝ ℝ
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  let shuffle : Diffeomorph ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (Circle × (ℝ × ℝ)) (ℝ × (Circle × ℝ)) ∞ :=
    { toEquiv := ⟨fun q => (q.2.1, (q.1, q.2.2)), fun q => (q.2.1, (q.1, q.2.2)),
        fun _ => rfl, fun _ => rfl⟩
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
        (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)) }
  have hid : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle) p.1.1 :=
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _
  have h2 : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))
      ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞ (Prod.map id F) (assoc p) :=
    hid.prodMap (isLocalDiffeomorphAt_of_injective_fderiv hF h)
  exact ((assoc.isLocalDiffeomorph p).comp _ _ h2).comp _ _ (shuffle.isLocalDiffeomorph _)

/-- The punctured plane as a band: the circle is the direction and the radius is `1 - 2 r`. -/
def bandPolar (p : Circle × ℝ) : ℂ := ((1 - 2 * p.2 : ℝ) : ℂ) * (p.1 : ℂ)

/-- The radius of a band point. -/
theorem norm_bandPolar (p : Circle × ℝ) : ‖bandPolar p‖ = |1 - 2 * p.2| := by
  rw [bandPolar, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]

/-- The band is smooth. -/
theorem contMDiff_bandPolar : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ bandPolar := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => ((1 - 2 * q.2 : ℝ) : ℂ) * q.1 :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))).mul
      contDiff_fst
  exact hF.contMDiff.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The band is injective below its middle. -/
theorem injOn_bandPolar : InjOn bandPolar {p | p.2 < 1 / 2} := by
  intro p hp q hq e
  have hp' : 0 < 1 - 2 * p.2 := by simp only [mem_ofPred_eq] at hp; linarith
  have hq' : 0 < 1 - 2 * q.2 := by simp only [mem_ofPred_eq] at hq; linarith
  have h := congrArg norm e
  rw [norm_bandPolar, norm_bandPolar, abs_of_pos hp', abs_of_pos hq'] at h
  have h2 : p.2 = q.2 := by linarith
  refine Prod.ext (Circle.ext ?_) h2
  simp only [bandPolar, h2] at e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq'.ne') e

/-- The band is a local diffeomorphism below its middle. -/
theorem isLocalDiffeomorphAt_bandPolar {p : Circle × ℝ} (hp : p.2 < 1 / 2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ bandPolar p := by
  obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = p.1 := ⟨_, Circle.exp_arg p.1⟩
  let L : ℝ × ℝ → ℝ × ℝ := fun q => (1 - 2 * q.2, q.1)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_const.sub (contDiff_const.mul contDiff_snd)).prodMk contDiff_fst
  have hLd : Injective (fderiv ℝ L (s, p.2)) :=
    injective_fderiv_of_partials (hL.differentiable (by simp) _) (a := (0, 1)) (b := (-2, 0))
      (show HasDerivAt (fun u : ℝ => (1 - 2 * p.2, u)) _ s from
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
      (by
        have h := ((hasDerivAt_id' p.2).const_mul 2).const_sub 1
        simpa using h.prodMk (hasDerivAt_const p.2 s))
      (by norm_num)
  have hpolar : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (Manifold.polar 1)
      (L (s, p.2)) := by
    have h := Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun q => (Manifold.contDiff_polar 1).contDiffAt)
      (Manifold.hasFDerivAt_polar 1 (L (s, p.2)))
      (Manifold.bijective_polarFDeriv one_ne_zero (show (1 - 2 * p.2 : ℝ) ≠ 0 by linarith))
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Circle.exp id) (s, p.2) :=
    (Manifold.isLocalDiffeomorph_circleExp s).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _)
  have := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hj
    ((isLocalDiffeomorphAt_of_injective_fderiv hL hLd).comp _ _ hpolar) (ψ := bandPolar)
    (Eventually.of_forall fun u => by
      simp [bandPolar, L, Manifold.polar, Circle.coe_exp])
  simpa [hs] using this

/-- The coordinate of the half line beside a manifold. -/
def depth {B : Type*} (q : EuclideanHalfSpace 1 × B) : ℝ × B := (halfLineCoord q.1, q.2)

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]

/-- The depth coordinate is smooth. -/
theorem contMDiff_depth :
    ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (depth (B := B)) :=
  (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd

/-- The differential of the coordinate of the half line is bijective. -/
theorem bijective_mfderiv_halfLineCoord (p : EuclideanHalfSpace 1) :
    Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p) := by
  have hd : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    refine ⟨Manifold.continuous_halfLineCoord.continuousAt, ?_⟩
    refine ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).hasFDerivAt.hasFDerivWithinAt.congr ?_ ?_
    · rintro _ ⟨q, rfl⟩
      simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      rfl
    · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      rfl
  rw [hd.mfderiv]
  show Bijective fun v : EuclideanSpace ℝ (Fin 1) => v 0
  refine ⟨fun a b h => ?_, fun x => ⟨EuclideanSpace.single 0 x, by simp⟩⟩
  ext i
  rw [Subsingleton.elim i 0]
  exact h

/-- The differential of the depth coordinate is bijective, at the edge too. -/
theorem bijective_mfderiv_depth (q : EuclideanHalfSpace 1 × B) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (depth (B := B)) q) := by
  change Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
    (Prod.map halfLineCoord (id : B → B)) q)
  rw [mfderiv_prodMap (Manifold.contMDiff_halfLineCoord.mdifferentiableAt (n := ∞) (by simp))
    mdifferentiableAt_id, mfderiv_id]
  exact (bijective_mfderiv_halfLineCoord q.1).prodMap bijective_id

end GaugeAnalysis.Closure
