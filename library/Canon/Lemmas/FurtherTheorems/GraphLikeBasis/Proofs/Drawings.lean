/-
Drawings of planar matchings in the strip over a banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripPictures

/-!
# Drawings of matchings

A planar matching of the strands of two cables is drawn by smooth arcs at the levels from `-2` to
`9` of the strip, perhaps with circles beside them.  Drawings are put on top of each other, and
drawings at all banded points make a tangle of the cylinder.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsDrawing`: the drawings of a matching with circles.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isDrawing`: every matching has a drawing.
* `FurtherTheorems.GraphLikeBasis.IsDrawing.stack`: drawings on top of each other.
* `FurtherTheorems.GraphLikeBasis.exists_isDrawnTangle`: the tangle of drawings at all points.
-/

noncomputable section

open Function Set BordismB GilmerMasbaum FurtherNotions.PointAction
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)
open WRT (BandedPoints)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

variable {m n k c c' : ℕ}

/-- The set `T` is a *drawing* of the matching `D` of the strands of a cable of `m`, below, and of
a cable of `n`, above, with `c` circles: arcs over the interval at the levels from `-2` to `9`. -/
structure IsDrawing (D : PlanarMatching m n) (c : ℕ) (T : Set (ℝ × ℝ)) : Prop where
  /-- The drawing consists of smooth arcs. -/
  hasWeb : HasWeb (range fun r => strandPlace m r 0) (range fun r => strandPlace n r 0) (-2) 9 T
  /-- The arcs join the strands as the matching does. -/
  isPlanarTangle :
    IsPlanarTangle (fun r => strandPlace m r 0) (fun r => strandPlace n r 0) (-2) 9 T D c
  /-- The drawing lies over the interval. -/
  over_interval : ∀ z ∈ T, |z.1 - 3| < 3 / 2

/-- No level of a drawing is an edge of the strip. -/
theorem abs_ne_of_mem_levels {lo hi : ℝ} (hlo : -24 < lo) (hhi : hi < 24) {v : ℝ}
    (hv : v ∈ Icc lo hi) : |v| ≠ 24 := fun e => by
  rcases eq_or_eq_neg_of_abs_eq e with e | e <;> linarith [hv.1, hv.2]

/-- **Every matching has a drawing** without circles. -/
theorem exists_isDrawing (D : PlanarMatching m n) : ∃ T, IsDrawing D 0 T := by
  obtain ⟨γ, hγ⟩ := Canon.Skein.exists_isArcSystem (strandPlace_spec m).1 (strandPlace_spec n).1
    (lo := -2) (hi := 9) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 2) (strandPlace_spec m).2
    (strandPlace_spec n).2 D
  refine ⟨_, hasWeb_arcs hγ (by norm_num) fun v => abs_ne_of_mem_levels (by norm_num) (by norm_num),
    hγ.isPlanarTangle (by norm_num), fun z hz => ?_⟩
  obtain ⟨q, t, -, rfl⟩ := mem_iUnion.1 hz
  exact hγ.abs_fst_lt q t

/-- The lines of a cable make a web at all levels inside the strip. -/
theorem hasWeb_strandLines (n : ℕ) {lo hi : ℝ} (hlo : -24 < lo) (hlh : lo < hi) (hhi : hi < 24) :
    HasWeb (range fun r => strandPlace n r 0) (range fun r => strandPlace n r 0) lo hi
      (strandLines n (Icc lo hi)) :=
  hasWeb_lines (strandPlace_spec n).1.injective hlh fun _ hv e =>
    absurd e (abs_ne_of_mem_levels hlo hhi hv)

/-- The lines of a cable are a tangle of the straight matching. -/
theorem isPlanarTangle_strandLines (n : ℕ) {lo hi : ℝ} (hlh : lo < hi) :
    IsPlanarTangle (fun r => strandPlace n r 0) (fun r => strandPlace n r 0) lo hi
      (strandLines n (Icc lo hi)) (PlanarMatching.id n) 0 :=
  isPlanarTangle_segments (strandPlace_spec n).1.injective hlh

/-- The lines of a cable are a drawing of the straight matching. -/
theorem isDrawing_strandLines (n : ℕ) :
    IsDrawing (PlanarMatching.id n) 0 (strandLines n (Icc (-2) 9)) :=
  ⟨hasWeb_strandLines n (by norm_num) (by norm_num) (by norm_num),
    isPlanarTangle_strandLines n (by norm_num), fun _ ⟨_, r, hr⟩ => hr ▸ (strandPlace_spec n).2 r⟩

/-- **A drawing on top of another** is a drawing of the composite. -/
theorem IsDrawing.stack {D : PlanarMatching m k} {D' : PlanarMatching k n} {T T' : Set (ℝ × ℝ)}
    (h : IsDrawing D c T) (h' : IsDrawing D' c' T') :
    IsDrawing (D.comp D') (c + c' + PlanarMatching.loopCount D D') (stackDrawing k T T') := by
  have hψ : ∀ u : ℝ, ContDiff ℝ ∞ (fun v : ℝ => u + 5 / 11 * (v + 2)) ∧
      (∀ v, 0 < deriv (fun v : ℝ => u + 5 / 11 * (v + 2)) v) ∧
        StrictMono fun v : ℝ => u + 5 / 11 * (v + 2) := fun u => by
    refine ⟨by fun_prop, fun v => ?_, fun v w h => by linarith⟩
    have : HasDerivAt (fun v : ℝ => u + 5 / 11 * (v + 2)) (5 / 11 * 1) v :=
      (((hasDerivAt_id v).add_const 2).const_mul _).const_add _
    rw [this.deriv]
    norm_num
  have hweb : ∀ {a b : ℕ} {E : PlanarMatching a b} {q : ℕ} {W : Set (ℝ × ℝ)} {u : ℝ},
      IsDrawing E q W → u ∈ Icc (-2 : ℝ) 4 →
      HasWeb (range fun r => strandPlace a r 0) (range fun r => strandPlace b r 0) u (u + 5)
          ((fun p : ℝ × ℝ => (p.1, u + 5 / 11 * (p.2 + 2))) '' W) ∧
        IsPlanarTangle (fun r => strandPlace a r 0) (fun r => strandPlace b r 0) u (u + 5)
          ((fun p : ℝ × ℝ => (p.1, u + 5 / 11 * (p.2 + 2))) '' W) E q := by
    intro a b E q W u hE hu
    have e₁ : u + 5 / 11 * (-2 + 2) = u := by ring
    have e₂ : u + 5 / 11 * (9 + 2) = u + 5 := by ring
    constructor
    · have := hE.hasWeb.image (by norm_num) (α := 1) (β := 0) one_ne_zero (hψ u).1 (hψ u).2.1 e₁ e₂
        fun v => abs_ne_of_mem_levels (by linarith [hu.1]) (by linarith [hu.2])
      simpa using this
    · have := tangle_levels hE.isPlanarTangle (hψ u).1.continuous (hψ u).2.2
      rwa [e₁, e₂] at this
  obtain ⟨w₁, t₁⟩ := hweb h (u := -2) (by norm_num)
  obtain ⟨w₂, t₂⟩ := hweb h' (u := 4) (by norm_num)
  norm_num at w₁ t₁ w₂ t₂
  refine ⟨(w₁.stack (hasWeb_strandLines k (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)).stack w₂ (by norm_num) (by norm_num), ?_, ?_⟩
  · have := tangle_stack (by norm_num) (by norm_num) (strandPlace_spec k).1.injective
      (tangle_stack (by norm_num) (by norm_num) (strandPlace_spec k).1.injective t₁
        (isPlanarTangle_strandLines k (lo := 3) (hi := 4) (by norm_num))) t₂
    rwa [matching_comp_id, loopCount_id_right, add_zero, add_zero] at this
  · rintro _ ((⟨z, hz, rfl⟩ | ⟨-, r, hr⟩) | ⟨z, hz, rfl⟩)
    exacts [h.over_interval z hz, hr ▸ (strandPlace_spec k).2 r, h'.over_interval z hz]

/-- **Drawings at all points make a tangle.** -/
theorem exists_isDrawnTangle {S : ExtendedSurface} (B : BandedPoints S) {c c' q : Fin B.count → ℕ}
    {D : ∀ l, PlanarMatching (c l) (c' l)} {T : Fin B.count → Set (ℝ × ℝ)}
    (h : ∀ l, IsDrawing (D l) (q l) (T l)) : ∃ V, IsDrawnTangle B c c' T V := by
  choose N M b a hp _ using fun l => exists_flatPicture (even_add (D l))
    (h l).hasWeb (h l).over_interval isOpen_univ (subset_univ _)
  exact ⟨_, N, M, b, a, hp, rfl⟩

end FurtherTheorems.GraphLikeBasis
