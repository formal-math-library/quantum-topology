/-
The signs of framings along strips between submanifolds with spin structures.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Exists
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.TwoFrames

/-!
# Signs from spin structures

Along a strip between two submanifolds with spin structures a framing of the operator for the
complex structure, read in a spin frame, is a framing of a normal form.  So signs of the normal
forms give it a sign, which does not depend on the spin frame.

## Main definition

* `SpinFloer.spinSign`: the sign.

## Main results

* `SpinFloer.spinSign_eq`: every spin frame computes it.
* `SpinFloer.spinSign_eq_one_or`
* `SpinFloer.spinSign_mul_relSign`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open Links5 (regauge)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁}

open Classical in
/-- The sign that the signs `sgn` of the normal forms give to a border along the strip `r`, read in
a spin frame; zero if there is none. -/
def spinSign (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (x y : ↥(T₀ ∩ T₁))
    (r : StripRep d M) (b : StripBorder d) : ℤ :=
  if h : ∃ G k, IsSpinFrame c r x y k G then
    sgn (gaugePotential r h.choose) (changeBorder h.choose (fun p => Ring.inverse (h.choose p)) b)
  else 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {c : Caps A₀ A₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r : StripRep d M} {b b' : StripBorder d} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hI : IsTamedPath T₀ T₁ (complexPath d M))
  (hr : r.IsOver φ)
include hI hr

/-- A strip written in a spin frame has a normal form. -/
theorem IsSpinFrame.isNormalStrip (hG : IsSpinFrame c r x y k G) :
    IsNormalStrip φ (c.angle x) (shiftEnd k (c.angle y)) (regauge r G) :=
  isNormalStrip_regauge hI.1 hr (hG.isStripGauge hr) (isEndBasis_base hI c x)
    (c.isEndBasis y ⟨_, _, isEndBasis_base hI c y⟩ k)

/-- **A framing read in a spin frame** is a framing of the normal form. -/
theorem IsSpinFrame.isModelFraming (hG : IsSpinFrame c r x y k G)
    (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    IsModelFraming (changeBorder G (fun p => Ring.inverse (G p)) b) (gaugePotential r G) := by
  have hi := fun (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) => complexPath_apply (d := d) (X := M) s
  have hn := hG.isNormalStrip hI hr
  have h := isFraming_changeBorder hi hr hn.isOver hG.contDiffOn (hG.isStripGauge hr).isUnit
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hb hI.1
  rwa [hn.operator_eq hi] at h

variable (hs : IsSignSystem fun _ _ => sgn)
include hs

/-- **Every spin frame computes the sign.** -/
theorem spinSign_eq (hG : IsSpinFrame c r x y k G)
    (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    spinSign c sgn x y r b =
      sgn (gaugePotential r G) (changeBorder G (fun p => Ring.inverse (G p)) b) := by
  have h : ∃ G k, IsSpinFrame c r x y k G := ⟨G, k, hG⟩
  rw [spinSign, dif_pos h]
  exact hG.sign_eq h.choose_spec.choose_spec hr ⟨_, _, isEndBasis_base hI c x⟩
    ⟨_, _, isEndBasis_base hI c y⟩ hI.1
    (hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k)) hb

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] (hd : 2 ≤ d)
  (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
    (stripForms d))
include hd hb

/-- The sign of a framing is `1` or `-1`. -/
theorem spinSign_eq_one_or : spinSign c sgn x y r b = 1 ∨ spinSign c sgn x y r b = -1 := by
  obtain ⟨k, G, hG, -⟩ := exists_isSpinFrame hI c hd hr
  rw [spinSign_eq hI hr hs hG hb]
  exact (hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k)).eq_one_or _ _
    (hG.isNormalStrip hI hr).isPotential (hG.isModelFraming hI hr hb)

/-- **Two framings differ by their relative sign.** -/
theorem spinSign_mul_relSign
    (hb' : b'.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d)) :
    spinSign c sgn x y r b' = spinSign c sgn x y r b *
      relSign (r.operator (complexPath d M)) (stripSections d) (stripTargets d) (stripForms d)
        b b' := by
  have hi := fun (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) => complexPath_apply (d := d) (X := M) s
  obtain ⟨k, G, hG, -⟩ := exists_isSpinFrame hI c hd hr
  have hn := hG.isNormalStrip hI hr
  have h := relSign_changeBorder hi hr hn.isOver hG.contDiffOn (hG.isStripGauge hr).isUnit
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hb hI.1 hb'
  rw [hn.operator_eq hi] at h
  rw [spinSign_eq hI hr hs hG hb, spinSign_eq hI hr hs hG hb', ← h]
  exact (hs.isModelSign _ _ (c.isGeneric x) ((c.isGeneric y).shiftEnd k)).mul_relSign _ _ _
    hn.isPotential (hG.isModelFraming hI hr hb) (hG.isModelFraming hI hr hb')

end SpinFloer
