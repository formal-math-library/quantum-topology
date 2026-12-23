/-
Cables of model tubes.
-/
import Canon.Lasagna.Cable
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.CableBraid.Model.Tube
import Canon.Lemmas.Lasagna.CableBraid.Slide.Parallels

/-!
# Cables of model tubes

A cable of a model tube is the vertically framed mirror image of parallels of the winding link
seen from below, so it stands for a diagram in which the parallels lie beside each other.

## Main definitions and results

* `Lasagna.CableBraid.Winding.cableParallels`: the parallels of a cable.
* `Lasagna.CableBraid.Winding.IsModelTube.isVerticalMirror_cable`: the cable is the vertical
  mirror of their mirror image.
-/

open scoped Manifold ContDiff
open Metric Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {m : ℕ} (W : Winding m) {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {ε : ℝ}

/-- The parallels of a cable at width `ε`, numbered as its strands. -/
def cableParallels (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) :
    Parallels W (Fintype.card (Strand k)) where
  comp a := ((Fintype.equivFin (Strand k)).symm a).1
  dir a := Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) ((Fintype.equivFin (Strand k)).symm a).2
  offset a _ := tubeOffset ε ((Fintype.equivFin (Strand k)).symm a).point
  contDiff_offset _ := contDiff_const
  periodic_offset _ _ := rfl
  radius_pos a τ := by
    set z := ((Fintype.equivFin (Strand k)).symm a).point
    have h : |ε * Real.arctan z.re| ≤ |ε| * (Real.pi / 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2
        ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)
    show 0 < _ + ε * Real.arctan z.re
    linarith [neg_abs_le (ε * Real.arctan z.re), hpos ((Fintype.equivFin (Strand k)).symm a).1 τ]

/-- The direction of a parallel is that of its strand. -/
theorem sign_cableParallels (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) (a : Fin (Fintype.card (Strand k))) :
    (W.cableParallels k hpos).sign a = ((Fintype.equivFin (Strand k)).symm a).direction := by
  show ((Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1)
    ((Fintype.equivFin (Strand k)).symm a).2 : ℤˣ) : ℤ) = (_ : ℝ)
  generalize (Fintype.equivFin (Strand k)).symm a = b
  rcases b with ⟨i, x | x⟩ <;> simp [Strand.direction]

variable {W}

/-- The point of a parallel is that of the model tube. -/
theorem curve_cableParallels (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) (a : Fin (Fintype.card (Strand k)))
    (t : ℝ) : (W.cableParallels k hpos).winding.curve a t =
      W.tubePoint ε ((Fintype.equivFin (Strand k)).symm a).1
        (((Fintype.equivFin (Strand k)).symm a).direction * t,
          ((Fintype.equivFin (Strand k)).symm a).point) := by
  rw [← W.sign_cableParallels k hpos a]
  show cyl _ _ = cyl _ _
  congr 1
  show (((W.cableParallels k hpos).dir a * W.turns _ : ℤ) : ℝ) * t = _
  push_cast
  show _ * (W.turns ((Fintype.equivFin (Strand k)).symm a).1 : ℝ) * t = _
  simp only [Parallels.sign]
  ring

theorem contDiff_tubePoint (W : Winding m) (ε : ℝ) (i : Fin m) :
    ContDiff ℝ ∞ (W.tubePoint ε i) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      ((W.radius i p.1 + (tubeOffset ε p.2).re, W.height i p.1 + (tubeOffset ε p.2).im) : ℝ × ℝ) :=
    (((W.contDiff_radius i).comp contDiff_fst).add (contDiff_const.mul
      (Real.contDiff_arctan.comp (Complex.reCLM.contDiff.comp contDiff_snd)))).prodMk
    (((W.contDiff_height i).comp contDiff_fst).add (contDiff_const.mul
      (Real.contDiff_arctan.comp ((Complex.imCLM.contDiff.comp contDiff_snd).div_const ε))))
  exact contDiff_cyl h (contDiff_const.mul contDiff_fst)

/-- The vector `I` at a real point of a model tube is the vertical unit vector. -/
theorem IsModelTube.parallelField_eq {T : Knot.Tube L} (hT : W.IsModelTube ε T) {p : ℂ}
    (hp : p.im = 0) (i : Fin m) (t : ℝ) :
    T.parallelField p Complex.I i t = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
      ⟨W.tubePoint ε i (t, p), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := by
  set f := W.tubePoint ε i with hf
  have hd : HasFDerivAt f (fderiv ℝ f (t, p)) (t, p) :=
    ((contDiff_tubePoint W ε i).differentiable (by simp) _).hasFDerivAt
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (t, p) (fderiv ℝ f (t, p)) := by
    have := hd.hasMFDerivAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact this
  have hs := (Knot.contMDiff_stereoInv.mdifferentiable (by simp) (f (t, p))).hasMFDerivAt
  have he : fderiv ℝ f (t, p) ((0 : ℝ), Complex.I) = EuclideanSpace.single 2 1 := by
    have hline : HasDerivAt (fun y : ℝ => ((t, ⟨p.re, y⟩) : ℝ × ℂ)) (((0 : ℝ), Complex.I)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add (p.re : ℂ)
      have e : (fun y : ℝ => ((t, ⟨p.re, y⟩) : ℝ × ℂ)) =
          fun y : ℝ => (t, (p.re : ℂ) + (y : ℂ) * Complex.I) :=
        funext fun y => Prod.ext rfl (Complex.ext (by simp) (by simp))
      rw [e]
      simpa using (hasDerivAt_const (0 : ℝ) t).prodMk h
    have hp' : ((t, ⟨p.re, 0⟩) : ℝ × ℂ) = (t, p) :=
      Prod.ext rfl (Complex.ext rfl hp.symm)
    exact (HasFDerivAt.comp_hasDerivAt (l := f) (0 : ℝ) (hp'.symm ▸ hd) hline).unique
      (W.hasDerivAt_tubePoint hT.1.ne' i t p.re)
  unfold Knot.Tube.parallelField
  rw [show T i = Knot.stereoInv ∘ f from funext (hT.2 i)]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  refine (DFunLike.congr_fun (hs.comp (t, p) hm).mfderiv _).trans ?_
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (f (t, p))) he

/-- **A cable of a model tube is the vertical mirror** of any link whose mirror image is the
parallels. -/
theorem IsModelTube.isVerticalMirror_cable {T : Knot.Tube L} (hT : W.IsModelTube ε T)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ)
    {n : ℕ} (e : Fin n ≃ Fin (Fintype.card (Strand k)))
    (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hM : ∀ a t, M.mirror a t = (W.cableParallels k hpos).winding.curve (e a) t) :
    IsVerticalMirror (cable T k) M := by
  let ψ := fun a => (Fintype.equivFin (Strand k)).symm (e a)
  have hcurve : ∀ a, (M.mirror.toSphere a : ℝ → _) = strandCurve T (ψ a) := fun a =>
    funext fun t => by
      rw [Knot.Link.toSphere_apply, hM, curve_cableParallels, ← hT.2]
      rfl
  have him : ∀ b : Strand k, b.point.im = 0 := by
    rintro ⟨i, x | x⟩ <;> simp [Strand.point]
  constructor
  · ext v
    constructor
    · rintro ⟨b, t, c, hc, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a, ψ a = b := ⟨e.symm (Fintype.equivFin _ b), by simp [ψ]⟩
      exact ⟨a, t, c, hc, by rw [hcurve a]⟩
    · rintro ⟨a, t, c, hc, rfl⟩
      exact ⟨ψ a, t, c, hc, by rw [hcurve a]⟩
  · have key : ∀ a t, T.parallelField (ψ a).point Complex.I (ψ a).1 ((ψ a).direction * t) =
        tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
          ⟨M.mirror a t, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := fun a t => by
      rw [hT.parallelField_eq (him _), hM, curve_cableParallels]
    ext v
    constructor
    · rintro ⟨b, t, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a, ψ a = b := ⟨e.symm (Fintype.equivFin _ b), by simp [ψ]⟩
      refine ⟨a, (ψ a).direction * t, ?_⟩
      rw [← key]
      rcases (ψ a).direction_eq with h | h <;> simp [h]
    · rintro ⟨a, t, rfl⟩
      exact ⟨ψ a, _, (key a t).symm⟩

end Lasagna.CableBraid.Winding

end
