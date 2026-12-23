/-
The signs of framed links in a connected spin 3-manifold.
-/
import Canon.Lemmas.Links2.SpinSign.LinkSign
import Canon.Lemmas.Manifold.RigidSpinClasses

/-!
# The signs of framed links in a connected spin 3-manifold

On a connected oriented Hausdorff 3-manifold a spin structure gives each framed link exactly one
sign, whatever bands sweep out the link (`Published2.IsSpinSign`).  It is the sign for each spin
structure in rigid form that has the given class.

## Main definitions

* `Published2.Links.FrameSign.spinSign`: the sign of a framed link.

## Main results

* `Published2.Links.FrameSign.isSpinSign_iff_eq_spinSign`: it is the only one.
* `Published2.Links.FrameSign.spinSign_spinStructure`: spin structures in rigid form.
-/

open Module Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FrameSign

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [ConnectedSpace M] {o : Manifold.Orientation I M}
  {p₀ : OrientedFrameBundle o} {σ : SpinStructureB o p₀}

variable (σ) in
/-- The **sign of a framed link** for the spin structure `σ`. -/
def spinSign (L : FramedLink I M) : ℤˣ :=
  (RigidSpinStructure.exists_eq_spinStructure σ).choose.sign L

variable [T2Space M]

/-- The sign of a framed link for a spin structure is the only one, whatever bands sweep out the
link. -/
theorem isSpinSign_iff_eq_spinSign (h : 3 = finrank ℝ E) {L : FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) (ε : ℤˣ) :
    IsSpinSign σ b ε ↔ ε = spinSign σ L := by
  rw [spinSign, ← RigidSpinStructure.isLinkSign_iff_eq_sign h hb hL,
    RigidSpinStructure.isLinkSign_iff_isSpinSign p₀,
    (RigidSpinStructure.exists_eq_spinStructure σ).choose_spec]

/-- The sign of a family of bands is that of the link which it sweeps out. -/
theorem isSpinSign_spinSign (h : 3 = finrank ℝ E) {L : FramedLink I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) :
    IsSpinSign σ b (spinSign σ L) :=
  (isSpinSign_iff_eq_spinSign h hb hL _).2 rfl

/-- The signs for the class of a spin structure in rigid form are those for the spin structure. -/
theorem spinSign_spinStructure (h : 3 = finrank ℝ E) (q : RigidSpinStructure o) :
    spinSign (q.spinStructure p₀) = (q.sign : FramedLink I M → ℤˣ) := funext fun L => by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  rw [← RigidSpinStructure.isLinkSign_iff_eq_sign h hb hL,
    RigidSpinStructure.isLinkSign_iff_isSpinSign p₀]
  exact isSpinSign_spinSign h hb hL

end Published2.Links.FrameSign
