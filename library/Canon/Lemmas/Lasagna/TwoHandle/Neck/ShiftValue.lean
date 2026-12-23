/-
Values at two positions of the cocores, given the dotted sphere centred on a cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Shift
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Crossing
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Main

/-!
# Values at every position of the cocores

Values are unique and carried across the box of one fold, so they do not depend on the position
of the cocores, as soon as a dotted sphere centred on a cocore counts like one off the cocores.

## Main results

* `Lasagna.HandleChart.hasValue_shift_iff_of_lens`: values at two positions.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

open FoldModel

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {A : Theory.{v} R N} {d : ι → ℤ × ℤ}
  {v : ∀ j, A.space (Ls j) (d j)} {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
  {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w} {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

/-- **Values do not depend on the position of the cocores**, given the values of fillings with a
dotted sphere centred on a cocore. -/
theorem hasValue_shift_iff_of_lens (hm : IsHandleMaps o T g η) (hA : A.IsNeckCutting)
    (hT : TwistModel.TwistInvariant A T)
    (hlens : ∀ (H : HandleChart o g η T) (i : Fin m) (q : FoldModel.Space → W)
      (F₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls))
      (F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        (Sum.elim (fun _ : Unit => sideLink false) Ls)),
      IsDottedSphere q tipCentre (1 / 2) tipRadius F₂ →
      (∀ y ∈ ball tipCentre tipRadius,
        (∃ z : ℂ, ‖z‖ < 1 ∧ q y = H i (0, z)) ↔ y 0 = tipCentre 0 ∧ y 1 = tipCentre 1) →
      (∀ l ≠ i, ∀ z : ℂ, ‖z‖ < 1 → H l (0, z) ∉ q '' ball tipCentre tipRadius) →
      H.IsTransverse (fun j => (F₂.ball j).image) F₂.surface.frames →
      (∀ j, EqOn (F₀.ball j).toFun (F₂.ball (some j)).toFun (closedBall 0 1)) →
      F₀.surface.carrier = F₂.surface.carrier \ q '' ball tipCentre tipRadius →
      F₀.surface.frames =
        {p | p ∈ F₂.surface.frames ∧ p.1.proj ∉ q '' ball tipCentre tipRadius} →
      F₀.surface.normal =
        {u | u ∈ F₂.surface.normal ∧ u.proj ∉ q '' ball tipCentre tipRadius} →
      ∀ (d₀ : Unit ⊕ ι → ℤ × ℤ)
        (u : ∀ j, A.space (Sum.elim (fun _ : Unit => sideLink false) Ls j) (d₀ j))
        (x : ⨁ α : Fin m → ℤ, CabledHomology A T α),
        letI := sumOrder Unit ι
        H.HasValue A F₀ d₀ u x →
        letI := optionOrder (Unit ⊕ ι)
        (∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
          H.HasValue A F₂ (fun j => j.elim (0, (N : ℤ) - 1) d₀) (insertLabel u e) x) ∧
        ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < (N : ℤ) - 1 →
          H.HasValue A F₂ (fun j => j.elim p d₀) (insertLabel u y) 0)
    (hFP : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hFP' : (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) :
    (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x :=
  hasValue_shift_iff (c₀ := 36 / 25) (c₁ := 3) (r₀ := 60)
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun H i _ _ _ _ P₀ _ hP₀ _ hbox hR hi₀ hi₁ hne hF₀ hF₁ =>
      hbox.hasValue_shift_iff_of_lens hm hA
        (fun _ {_} _ _ {_ _ _ _ _ _} hx hy => hx.eq hm hT hy)
        (hlens (H.shift P₀ hP₀) i) hR.le hi₀ hi₁ hne hF₀ hF₁)
    hFP hFP'

end HandleChart

end Lasagna

end
