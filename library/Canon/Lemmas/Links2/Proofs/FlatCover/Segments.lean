/-
Natural parameters and segments of the flat structures of the proofs and of the official ones.
-/
import Canon.Lemmas.Links2.Proofs.FlatCover.Structure
import Canon.Published2.HalfTranslation.Trajectory

/-!
# Natural parameters, horizontal and vertical segments

The proofs describe the flat structure on the universal covering of a surface by a set of natural
charts. Their natural parameters and their horizontal and vertical segments are the official ones
for the half-translation structure with these charts.

## Main results

* `Published2.Links.FlatCover.isNatural_iff`
* `Published2.Links.FlatCover.isHSeg_iff`, `Published2.Links.FlatCover.isVSeg_iff`
-/

open Complex Filter Set Topology
open Published2.HalfTranslation

namespace Published2.Links.FlatCover

variable {X : Type*} [TopologicalSpace X] {F : FlatStructure X}

/-- **Natural parameters agree**, for every half-translation structure, every map and every part of
the plane. -/
theorem isNatural_iff {f : ℂ → X} {D : Set ℂ} :
    Surface.IsNatural F.charts f D ↔ F.IsNaturalParameter D f := by
  refine forall₂_congr fun z hz => exists_congr fun e => and_congr_right fun _ =>
    exists_congr fun σ => exists_congr fun c => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  exact (h.self_of_nhdsWithin hz).1

/-- A curve on a set of reals, read along a line of the plane, is a natural parameter exactly when
it is one near every point of the set. -/
theorem isNatural_line_iff {g : ℝ → X} {s : Set ℝ} {u : ℂ} {p : ℂ → ℝ} (hp : Continuous p)
    (hu : ∀ t : ℝ, p (t * u) = t) :
    Surface.IsNatural F.charts (fun z => g (p z)) ((fun t : ℝ => (t : ℂ) * u) '' s) ↔
      ∀ t ∈ s, ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ),
        ∀ᶠ r in 𝓝[s] t, g r ∈ e.source ∧ e (g r) = ((σ : ℤ) : ℂ) * (r * u) + c := by
  have hmap : ∀ t : ℝ, map (fun t : ℝ => (t : ℂ) * u) (𝓝[s] t) =
      𝓝[(fun t : ℝ => (t : ℂ) * u) '' s] (t * u) := fun t => by
    have h : IsEmbedding fun t : ℝ => (t : ℂ) * u :=
      .of_leftInverse (f := p) hu hp (by fun_prop)
    exact h.map_nhdsWithin_eq s t
  rw [isNatural_iff, FlatStructure.IsNaturalParameter, forall_mem_image]
  refine forall₂_congr fun t ht => exists_congr fun e => and_congr_right fun _ =>
    exists_congr fun σ => exists_congr fun c => ?_
  rw [← hmap, eventually_map]
  simp only [hu]

/-- A curve is a natural parameter along the real line exactly when it is a horizontal segment, for
every half-translation structure. -/
theorem isNatural_re_iff {g : ℝ → X} {s : Set ℝ} :
    Surface.IsNatural F.charts (fun z => g z.re) (ofReal '' s) ↔ F.IsHorizontal s g := by
  have h := isNatural_line_iff (F := F) (g := g) (s := s) (u := 1) continuous_re (by simp)
  simp only [mul_one] at h
  exact h

variable {G : Type*} [Group G] [MulAction G X] [T2Space X] (D : Surface.FlatCover G X)

/-- **Horizontal segments agree**, for every flat structure of the proofs and every curve. -/
theorem isHSeg_iff {g : ℝ → X} {s : Set ℝ} :
    D.IsHSeg g s ↔ (toFlatStructure D).IsHorizontal s g :=
  isNatural_re_iff (F := toFlatStructure D)

/-- **Vertical segments agree**, for every flat structure of the proofs and every curve. -/
theorem isVSeg_iff {g : ℝ → X} {s : Set ℝ} :
    D.IsVSeg g s ↔ (toFlatStructure D).IsVertical s g :=
  isNatural_line_iff (F := toFlatStructure D) continuous_im (by simp)

end Published2.Links.FlatCover
