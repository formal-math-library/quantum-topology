/-
The sign of a framed link for a spin structure of an oriented 3-manifold, connected or not.
-/
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.SpinTQFT.Rigid.Transport
import Canon.Published2.SpinSign

/-!
# The sign of a framed link for a spin structure in rigid form

A spin structure in rigid form says for each closed curve of frames whether it lifts to a closed
curve of the double covering of the frame bundle.  So it gives the framed links of an oriented
3-manifold their signs, also when the manifold is not connected.  On a connected manifold they are
the signs for the class of the spin structure (`Published2.IsSpinSign`).

## Main definitions

* `Manifold.RigidSpinStructure.IsLinkSign σ b ε`: the sign of the framed link of a family of bands.
* `Manifold.RigidSpinStructure.sign σ L`: the sign of a framed link.

## Main results

* `Manifold.RigidSpinStructure.isLinkSign_iff_isSpinSign`: connected manifolds.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.RigidSpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ}

/-- `ε` is the **sign** of a framed link of the oriented 3-manifold `M` for the spin structure `σ`.
The components of the link are given by bands: the `i`-th knot is `t ↦ b i (t, 0)`, of period `1`,
and its framing is the derivative of `b i` across the band.  Along this knot runs a closed curve
`φ i` of positively oriented frames, with the velocity as first and the framing vector as second
vector.  The sign of the knot is `-1` if this curve lifts to a closed curve in the double covering
of the frame bundle that `σ` is, which means that the transport of `σ` around it is `1`; otherwise
the sign is `1`.  The sign of the link is the product of the signs of its components. -/
def IsLinkSign (σ : RigidSpinStructure o) (b : Fin n → ℝ × ℝ → M) (ε : ℤˣ) : Prop :=
  Skein.IsBandFamily I b ∧
    ∃ (h : 3 = finrank ℝ E) (φ : Fin n → C(Circle, OrientedFrameBundle o)),
      (∀ i (t : ℝ),
        (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 0) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (1, 0)⟩ ∧
          (φ i (Circle.exp (2 * Real.pi * t))).1.2 (Fin.cast h 1) =
            ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (0, 1)⟩) ∧
      ε = ∏ i, -σ.toFun (FundamentalGroup.circleLoop (φ i))

open Classical in
/-- The **sign** of the framed link `L` of an oriented 3-manifold for the spin structure `σ`: it is
`1` if `L` is swept out by bands of sign `1` (`Manifold.RigidSpinStructure.IsLinkSign`), and `-1`
otherwise. -/
def sign (σ : RigidSpinStructure o) (L : Skein.FramedLink I M) : ℤˣ :=
  if ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), (L : Set M) = Skein.bandSet b ∧ σ.IsLinkSign b 1 then 1
  else -1

variable {σ : RigidSpinStructure o} {b : Fin n → ℝ × ℝ → M} {ε : ℤˣ}

open CategoryTheory FundamentalGroup in
/-- The class of a spin structure in rigid form has on a free loop the transport around it. -/
theorem spinStructure_apply_of_representsLoop [ConnectedSpace M] {p₀ : OrientedFrameBundle o}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} {φ : C(Circle, OrientedFrameBundle o)}
    (h : RepresentsLoop g φ) : (σ.spinStructure p₀).1 g = σ.toFun (circleLoop φ) := by
  obtain ⟨u, hu⟩ := representsLoop_iff_exists_hom.1 h
  have h1 : σ.onClasses (Groupoid.inv u) * σ.onClasses u = 1 := by
    rw [← σ.onClasses_trans]
    exact (congrArg σ.onClasses (Groupoid.inv_comp u)).trans (σ.map_refl _)
  have h2 : σ.toFun (circleLoop φ) =
      σ.onClasses (Groupoid.inv u) * ((σ.spinStructure p₀).1 g * σ.onClasses u) :=
    (congrArg σ.onClasses hu).symm.trans ((σ.onClasses_trans _ _).trans
      (congrArg _ (σ.onClasses_trans _ _)))
  rw [h2, mul_left_comm, h1, mul_one]

/-- **The sign on a connected manifold** is the sign for the class of the spin structure. -/
theorem isLinkSign_iff_isSpinSign [ConnectedSpace M] (p₀ : OrientedFrameBundle o) :
    σ.IsLinkSign b ε ↔ Published2.IsSpinSign (σ.spinStructure p₀) b ε := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  refine and_congr_right fun _ => exists_congr fun h => exists_congr fun φ => ⟨?_, ?_⟩
  · rintro ⟨hφ, rfl⟩
    choose g hg using fun i => FundamentalGroup.exists_representsLoop p₀ (φ i)
    exact ⟨g, hφ, hg, Finset.prod_congr rfl fun i _ =>
      congrArg _ (spinStructure_apply_of_representsLoop (hg i)).symm⟩
  · rintro ⟨g, hφ, hg, rfl⟩
    exact ⟨hφ, Finset.prod_congr rfl fun i _ =>
      congrArg _ (spinStructure_apply_of_representsLoop (hg i))⟩

end Manifold.RigidSpinStructure
