/-
Curves with boundary on an exact Lagrangian.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactArea

/-!
# Curves with boundary on an exact Lagrangian

When the symplectic form is `dθ` for a one-form `θ` that vanishes on `L`, a curve with boundary on
`L` has area zero by Stokes' theorem, and the area of a holomorphic curve is positive.  So there are
no such curves.

## Main results

* `SkeinCount.integral_pos_of_isHolomorphic`: holomorphic curves have positive area.
* `SkeinCount.isEmpty_of_isHolomorphic`: curves with boundary on an exact Lagrangian are empty.
-/

open Filter Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A structure close to a compatible almost complex structure `J` is tamed. -/
theorem pos_of_isWithin {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {ε : ℝ} (hε : ε ^ 2 < 1) {x : X}
    {A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hA : IsWithin σ J ε x A (J x))
    {w : TangentSpace 𝓘(ℝ, E) x} (hw : w ≠ 0) : 0 < σ.toFun x ![w, A w] := by
  let B : TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x → ℝ := fun v w => σ.toFun x ![v, w]
  have hswap : ∀ v w, B v w = -B w v := fun v w => by
    have h := (σ.toFun x).toAlternatingMap.map_swap ![w, v] (i := 0) (j := 1) (by decide)
    refine Eq.trans (congrArg (σ.toFun x) (funext fun i => ?_)) h
    fin_cases i <;> rfl
  have hadd : ∀ u v w, B (u + v) w = B u w + B v w := fun u v w =>
    (σ.toFun x).vecCons_add ![w] u v
  have hadd' : ∀ u v w, B u (v + w) = B u v + B u w := fun u v w => by
    rw [hswap, hadd, hswap u v, hswap u w]; ring
  set d := (A - J x) w with hd
  have hA' : A w = J x w + d := by simp [hd]
  have hJJ : J x (J x w) = -w := DFunLike.congr_fun (hJ.comp_self x) w
  have hzero : ∀ v, B v 0 = 0 := fun v => (σ.toFun x).map_coord_zero 1 rfl
  have h0 : B d (J x d) ≤ ε ^ 2 * B w (J x w) := hA w
  have hpos : 0 < B w (J x w) := ht x w hw
  have h1 : 0 ≤ B (J x w + d) (J x (J x w + d)) := by
    rcases eq_or_ne (J x w + d) 0 with h | h
    · rw [h, map_zero, hzero]
    · exact (ht x _ h).le
  have h2 : B (J x w) (J x d) = B w d := hc x w d
  have h3 : B (J x w) (J x (J x w)) = B w (J x w) := hc x w (J x w)
  have h4 : B d (J x (J x w)) = B w d := by
    have h := hadd' d w (-w)
    rw [add_neg_cancel, hzero] at h
    rw [hJJ, hswap w d]
    linarith
  rw [map_add, hadd, hadd', hadd', h2, h3, h4] at h1
  show 0 < B w (A w)
  rw [hA', hadd']
  nlinarith

/-- **Holomorphic curves have positive area**, for almost complex structures close to a compatible
one, at different points of the curve different ones. -/
theorem integral_pos_of_isHolomorphic {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {ε : ℝ} (hε : ε ^ 2 < 1)
    {u : BareMap L} {J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ' : ∀ p x, IsWithin σ J ε x (J' p x) (J x)) (h : u.IsHolomorphic J') (p : u.carrier) :
    0 < integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      (pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) := by
  have he := h.2
  refine integral_pos_of_forall_pos h.1 (fun q hq => ?_)
    (fun q hq => (he q).trans ((congrArg (J' q (u.toFun q)) hq).trans (map_zero _))) p
  rw [he]
  exact pos_of_isWithin hJ ht hc hε (hJ' q (u.toFun q)) hq

/-- **Curves with boundary on an exact Lagrangian are empty.**  The symplectic form is `dθ`, with
`θ` zero on `L`, and the curve is holomorphic for structures close to a compatible one. -/
theorem isEmpty_of_isHolomorphic {σ : SymplecticForm 𝓘(ℝ, E) X}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm 𝓘(ℝ, E) θ)
    (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ) {L : Set X} (hL : VanishesOn θ L)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {ε : ℝ} (hε : ε ^ 2 < 1)
    {u : BareMap L} {J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ' : ∀ p x, IsWithin σ J ε x (J' p x) (J x)) (h : u.IsHolomorphic J') :
    IsEmpty u.carrier :=
  ⟨fun p => (integral_pos_of_isHolomorphic hJ ht hc hε hJ' h p).ne' <| by
    rw [hσ]
    exact integral_pullback_extDeriv_eq_zero _ hθ hL h.1 u.mapsTo_boundary⟩

end SkeinCount
