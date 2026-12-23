/-
Moving framed points of the plane, and the morphisms they trace.
-/
import Canon.Lemmas.Links2.SkeinCategory.FramePath

/-!
# Framed braids in the plane

The proofs give framed braids in the plane by paths of points with vectors,
`RibbonGraphB.IsFramePath`, and their ribbon tangles by `RibbonGraphB.SkeinCat.frameTrack`.  They
are the framed braids `Published2.SkeinCategory.FramedMotion` in the surface `ℝ²` and their ribbon
tangles `Published2.SkeinCategory.FramedMotion.tangle`, with all strands directed upwards.

## Main results

* `Published2.Links.SkeinCategory.exists_isFramePath_iff`: the moving framed points are the same.
* `Published2.Links.SkeinCategory.frameTrack_eq_tangle`: so are the morphisms.
-/

open Bundle CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Published2.Links.SkeinCategory

open Published2.SkeinCategory

variable {n : ℕ} {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}

/-- Every framed braid in `ℝ²` is, during the time from `0` to `1`, a path of points with vectors as
in the proofs. -/
theorem exists_isFramePath (β : FramedMotion (⊤ : Opens (ℝ × ℝ)) n) :
    ∃ (x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (hx : IsFramePath x), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (framedMotion hx).point i t = β.point i t := by
  let y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i t => ((β.point i t).proj, (β.point i t).snd)
  have hy : ∀ i, ContDiff ℝ ∞ (y i) := fun i =>
    have h := contMDiff_tangent_plane_iff.1 (β.contMDiff_point i)
    h.1.prodMk h.2
  let x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i t =>
    if t ≤ 0 then y i 0 else if 1 ≤ t then y i 1 else y i t
  have hxy : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i t = y i t := fun i t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact if_pos le_rfl
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact (if_neg h0.not_ge).trans (if_pos le_rfl)
    · exact (if_neg h0.not_ge).trans (if_neg h1.not_ge)
  have h0 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), x i t = y i 0 := fun i => by
    filter_upwards [eventually_nhdsWithin_iff.1 (β.eventually_eq_start i),
      eventually_lt_nhds (zero_lt_one' ℝ)] with t ht ht1
    by_cases h : t ≤ 0
    · exact if_pos h
    · refine (if_neg h).trans ((if_neg ht1.not_ge).trans ?_)
      exact congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) => ((z.proj, z.snd) :
        (ℝ × ℝ) × (ℝ × ℝ))) (ht ⟨(not_le.1 h).le, ht1.le⟩)
  have h1 : ∀ i, ∀ᶠ t in 𝓝 (1 : ℝ), x i t = y i 1 := fun i => by
    filter_upwards [eventually_nhdsWithin_iff.1 (β.eventually_eq_end i),
      eventually_gt_nhds (zero_lt_one' ℝ)] with t ht ht0
    refine (if_neg ht0.not_ge).trans ?_
    by_cases h : 1 ≤ t
    · exact if_pos h
    · refine (if_neg h).trans ?_
      exact congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) => ((z.proj, z.snd) :
        (ℝ × ℝ) × (ℝ × ℝ))) (ht ⟨ht0.le, (not_le.1 h).le⟩)
  have hx : IsFramePath x := by
    refine ⟨fun i => contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht i => ?_, fun t ht i j h => ?_,
      fun i => ?_, fun i => ?_⟩
    · rcases lt_trichotomy t 0 with h | rfl | h
      · exact (contDiffAt_const (c := y i 0)).congr_of_eventuallyEq
          ((eventually_lt_nhds h).mono fun s hs => if_pos hs.le)
      · exact contDiffAt_const.congr_of_eventuallyEq (h0 i)
      rcases lt_trichotomy t 1 with h' | rfl | h'
      · refine (hy i).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds h, eventually_lt_nhds h'] with s hs hs'
        exact hxy i s ⟨hs.le, hs'.le⟩
      · exact contDiffAt_const.congr_of_eventuallyEq (h1 i)
      · refine (contDiffAt_const (c := y i 1)).congr_of_eventuallyEq
          ((eventually_gt_nhds h').mono fun s hs => ?_)
        exact (if_neg (zero_lt_one.trans hs).not_ge).trans (if_pos hs.le)
    · rw [hxy i t ht]
      exact β.framing_ne_zero i t ht
    · simp only [hxy _ t ht] at h
      exact β.proj_injective t ht h
    · rw [hxy i 0 (left_mem_Icc.2 zero_le_one)]
      exact h0 i
    · rw [hxy i 1 (right_mem_Icc.2 zero_le_one)]
      exact h1 i
  exact ⟨x, hx, fun i t ht => congrArg (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) (hxy i t ht)⟩

/-- **Framed braids in the plane.** The paths of points with vectors of the proofs and the framed
braids in the surface `ℝ²` are the same motions of framed points during the time from `0` to `1`. -/
theorem exists_isFramePath_iff (y : Fin n → ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    (∃ x, IsFramePath x ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, y i t = ⟨(x i t).1, (x i t).2⟩) ↔
      ∃ β : FramedMotion (⊤ : Opens (ℝ × ℝ)) n, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, y i t = β.point i t := by
  refine ⟨fun ⟨x, hx, h⟩ => ⟨framedMotion hx, h⟩, fun ⟨β, h⟩ => ?_⟩
  obtain ⟨x, hx, h'⟩ := exists_isFramePath β
  exact ⟨x, hx, fun i t ht => (h i t ht).trans (h' i t ht).symm⟩

/-! ### Ribbon tangles -/

variable {C : Type u} [Category.{v} C] (a : Fin n → C) [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}

/-- **Ribbon tangles of framed braids in the plane.** The morphism traced by moving framed points of
the plane is the ribbon tangle of their framed braid, with all strands directed upwards. -/
theorem frameTrack_eq_tangle (hx : IsFramePath x) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) :
    Arrow.mk (SkeinCat.frameTrack k θ hx hA hB) =
      Arrow.mk ((framedMotion hx).tangle a (fun _ => true) k θ) := by
  obtain rfl : A = (framedMotion hx).object a (fun _ => true) 0 (left_mem_Icc.2 zero_le_one) :=
    SurfaceBoundary.ext_pts hA
  obtain rfl : B = (framedMotion hx).object a (fun _ => true) 1 (right_mem_Icc.2 zero_le_one) :=
    SurfaceBoundary.ext_pts hB
  exact congrArg Arrow.mk
    (SkeinCat.homMk_eq_frameTrack k θ hx hA hB (figure_diagram_framedMotion a hx)).symm

end Published2.Links.SkeinCategory

end
