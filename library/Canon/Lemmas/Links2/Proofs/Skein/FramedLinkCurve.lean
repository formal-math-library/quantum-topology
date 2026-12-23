/-
The curves of framed links given by vector fields and the cores of framed links given by annuli.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Canon.Skein.Cores

/-!
# The curves of the components of a framed link

In the proofs a framed link consists of closed curves with vector fields along them, and
`Port.FramedLink.curve` is the curve of a component with the framing forgotten.  Officially a framed
link is a union of annuli, and `Skein.FramedLink.HasCores` says that given loops are its components
with the framing forgotten.  Every framed link of the first kind in the interior is thickened to one
of the second, and the cores of an official framed link are the curves of the framed links that it
thickens.

## Main definitions and results

* `Published2.Links.FramedLinkCurve.Thickens`: a union of annuli thickens curves with vector fields.
* `Published2.Links.FramedLinkCurve.exists_thickens`: every link in the interior is thickened.
* `Published2.Links.FramedLinkCurve.hasCores_iff`: the cores are the curves.
-/

noncomputable section

open scoped Manifold ContDiff Real

namespace Published2.Links.FramedLinkCurve

open Skein Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The official framed link `K` thickens the framed link `L`: there are maps `b i` of the plane
whose centre lines are the curves of `L` and whose derivatives across the centre lines are its
vector fields, and `K` is the union of the annuli `b i (s, t)` with `|t| ≤ w`, for a width `w`. -/
def Thickens (K : Skein.FramedLink I M) (L : Port.FramedLink I M) : Prop :=
  ∃ (b : Fin L.numComponents → ℝ × ℝ → M) (w : ℝ), 0 < w ∧ IsBandFamily I (thinBand w b) ∧
    (K : Set M) = bandSet (thinBand w b) ∧ ∀ i t,
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t

/-- Every framed link in the interior of a Hausdorff manifold is thickened to an official one. -/
theorem exists_thickens [T2Space M] [FiniteDimensional ℝ E] {L : Port.FramedLink I M}
    (hL : ∀ i t, I.IsInteriorPoint (L.curve i t)) : ∃ K : Skein.FramedLink I M, Thickens K L := by
  obtain ⟨b, hb, hbL⟩ := exists_isGermOf (L := ⟨L.numComponents, L.band,
    ⟨L.isFramedLinkBand.smooth, L.isFramedLinkBand.periodic, L.isFramedLinkBand.injective,
      L.isFramedLinkBand.independent⟩⟩) fun x hx => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact hL i t
  obtain ⟨w, hw, hfam⟩ := exists_pos_forall_isBandFamily hb
  exact ⟨⟨_, _, _, hfam w hw le_rfl, rfl⟩, b, w, hw, hfam w hw le_rfl, rfl, hbL⟩

/-- **The cores of a framed link are the curves of its components.**  Loops are the cores of an
official framed link exactly if they are the curves of a framed link that it thickens. -/
theorem hasCores_iff {n : ℕ} {K : Skein.FramedLink I M} {c : Fin n → C(Circle, M)} :
    K.HasCores c ↔ ∃ (L : Port.FramedLink I M) (h : L.numComponents = n), Thickens K L ∧
      ∀ i t, L.curve i t = c (Fin.cast h i) (Circle.exp (2 * π * t)) := by
  constructor
  · rintro ⟨b, hb, hK, hc⟩
    obtain ⟨h, -⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
    refine ⟨⟨n, _, h.smooth, h.periodic, h.injective, h.independent⟩, rfl, ⟨b, 1, one_pos, ?_, ?_,
      fun _ _ => rfl⟩, fun i t => (hc i t).symm⟩
    · rwa [thinBand_one]
    · rwa [thinBand_one]
  · rintro ⟨L, rfl, ⟨b, w, -, hb, hK, hL⟩, hc⟩
    refine ⟨_, hb, hK, fun i s => (hc i s).symm.trans ?_⟩
    rw [thinBand_apply, mul_zero, Port.FramedLink.curve, ← hL]
    rfl

end Published2.Links.FramedLinkCurve
