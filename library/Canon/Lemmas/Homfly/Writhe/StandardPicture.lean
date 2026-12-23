/-
Pictures given by sets of framed points as pictures of arcs with side normals.
-/
import Canon.Lemmas.Homfly.Writhe.Chart
import Canon.Lemmas.Homfly.Writhe.Normal
import Canon.Lemmas.Homfly.Writhe.Picture
import Canon.Lemmas.Analysis.NormalBand

/-!
# Pictures of framed points in the standard cube

A framed link that shows two framed arcs in the standard cube, as sets of framed points, shows
them with the unit side normal as side vector, and agreement of framed points outside the cube is
agreement with the side normals. The small pushes to the two sides of an embedded pair of arcs
with a transverse field are disjoint.

## Main results

* `Homfly.shows_of_showsPicture`, `Homfly.agree_of_agreeOff`: the translations.
* `Homfly.Writhe.IsPicture.eventually_push_ne`: the pushes to the two sides are disjoint.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace Writhe

/-- The unit normals of framed arcs. -/
def normalField (β f : Fin 2 → ℝ → R3) (r : Fin 2) (x : ℝ) : R3 :=
  unitNormal (deriv (β r) x) (f r x)

/-- The small pushes to the two sides of the arcs of a picture do not meet. -/
theorem IsPicture.eventually_push_ne {β M : Fin 2 → ℝ → R3} (hβ : IsPicture β M)
    (hM : ∀ r, ContDiff ℝ ∞ (M r))
    (hind : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, LinearIndependent ℝ ![deriv (β r) x, M r x]) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r r', ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3,
      β r x + (-ε) • M r x ≠ β r' y + ε • M r' y := by
  have h1 : ∀ r, ContDiff ℝ 1 (β r) := fun r => (hβ.contDiff r).of_le (by norm_cast)
  have h2 : ∀ r, ContDiff ℝ 1 (M r) := fun r => (hM r).of_le (by norm_cast)
  obtain ⟨δ, hδ, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift
    (Φ := fun r => NormalBand.bandMap (β r) (M r))
    (fun r => NormalBand.continuous_bandMap (h1 r).continuous (h2 r).continuous)
    (τ := fun _ => id) (fun _ => continuous_id)
    (K := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc)
    (h := fun p => |p.2|) (by fun_prop) (by
      rintro r r' ⟨x, a⟩ hx ⟨y, b⟩ hy ha hb e
      obtain rfl : a = 0 := abs_nonpos_iff.1 ha
      obtain rfl : b = 0 := abs_nonpos_iff.1 hb
      simp only [NormalBand.bandMap, zero_smul, add_zero] at e
      obtain ⟨rfl, rfl⟩ := hβ.inj r r' x hx.1 y hy.1 e
      obtain ⟨U, hU, hm, hi⟩ :=
        NormalBand.exists_isOpen_injOn_bandMap (h1 r) (h2 r) (hind r x hx.1)
      exact ⟨rfl, 0, U, hU, hi, hm, hm⟩)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε r r' x hx y hy e
  have h3 : ε ≤ δ := hε.2.le.trans (min_le_left _ _)
  have h4 : ε ≤ 1 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨rfl, k, U, -, hi, hU, hU'⟩ := hmain r r' (x, -ε) ⟨hx, by constructor <;> linarith [hε.1]⟩
    (y, ε) ⟨hy, by constructor <;> linarith [hε.1]⟩ (by simpa [abs_of_pos hε.1] using h3)
    (by simpa [abs_of_pos hε.1] using h3) e
  have := (Prod.ext_iff.1 (hi hU hU' e)).2
  simp only [id_eq] at this
  linarith [hε.1]

end Writhe

variable {F F' : Set ℂ} {L L' : FramedCurves}

/-- A framed link showing two framed arcs in the standard cube shows them with their unit
normals. -/
theorem shows_of_showsPicture (hL : IsSurfaceTangle F ∅ ∅ L) {β f : Fin 2 → ℝ → R3}
    (hmem : ∀ r x, β r x ∈ standardBall ↔ x ∈ Icc (-3 : ℝ) 3)
    (h : ShowsPicture id (framedPointsOn (β 0) (f 0) univ ∪ framedPointsOn (β 1) (f 1) univ) L) :
    Writhe.Shows β (Writhe.normalField β f) (fun j => (L.2.2.2 j).1)
      (Writhe.sideNormal (fun j => (L.2.2.2 j).1) fun j => (L.2.2.2 j).2) := by
  have hP : L.points ∩ Prod.fst ⁻¹' standardBall =
      (framedPointsOn (β 0) (f 0) univ ∪ framedPointsOn (β 1) (f 1) univ) ∩
        Prod.fst ⁻¹' standardBall := by
    simpa [ShowsPicture] using h
  constructor
  · intro j u hu
    have hq : ((L.2.2.2 j).1 u, deriv (L.2.2.2 j).1 u, (L.2.2.2 j).2 u) ∈
        L.points ∩ Prod.fst ⁻¹' standardBall :=
      ⟨hL.mem_points_iff.2 ⟨j, u, 1, 1, 0, one_pos, one_pos, by simp⟩, hu⟩
    rw [hP] at hq
    rcases hq.1 with ⟨x, -, a, e, b, -, -, hx⟩ | ⟨x, -, a, e, b, -, -, hx⟩
    · have hx' : (L.2.2.2 j).1 u = β 0 x := congrArg Prod.fst hx
      exact ⟨0, x, (hmem 0 x).1 (hx' ▸ hu), hx'⟩
    · have hx' : (L.2.2.2 j).1 u = β 1 x := congrArg Prod.fst hx
      exact ⟨1, x, (hmem 1 x).1 (hx' ▸ hu), hx'⟩
  · intro r x hx
    have hq : (β r x, deriv (β r) x, f r x) ∈ L.points ∩ Prod.fst ⁻¹' standardBall := by
      rw [hP]
      refine ⟨?_, (hmem r x).2 hx⟩
      fin_cases r
      · exact Or.inl ⟨x, mem_univ x, 1, 1, 0, one_pos, one_pos, by simp⟩
      · exact Or.inr ⟨x, mem_univ x, 1, 1, 0, one_pos, one_pos, by simp⟩
    obtain ⟨j, u, a, e, b, ha, he, hju⟩ := hL.mem_points_iff.1 hq.1
    simp only [Prod.mk.injEq] at hju
    refine ⟨j, u, hju.1.symm, ⟨a⁻¹, inv_pos.2 ha, ?_⟩, ?_⟩
    · rw [hju.2.1, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    · rw [Writhe.normalField, hju.2.1, hju.2.2, Writhe.unitNormal_smul _ _ ha he]
      rfl

/-- Agreement of framed points outside the standard cube is agreement with the side normals. -/
theorem agree_of_agreeOff (hL : IsSurfaceTangle F ∅ ∅ L) (hL' : IsSurfaceTangle F' ∅ ∅ L')
    (h : AgreeOff id L L') :
    Writhe.Agree (fun j => (L.2.2.2 j).1)
      (Writhe.sideNormal (fun j => (L.2.2.2 j).1) fun j => (L.2.2.2 j).2)
      (fun j => (L'.2.2.2 j).1)
      (Writhe.sideNormal (fun j => (L'.2.2.2 j).1) fun j => (L'.2.2.2 j).2) := by
  intro j u hu
  have hq : ((L.2.2.2 j).1 u, deriv (L.2.2.2 j).1 u, (L.2.2.2 j).2 u) ∈
      L'.points \ Prod.fst ⁻¹' (id '' standardBall) := by
    rw [← h]
    exact ⟨hL.mem_points_iff.2 ⟨j, u, 1, 1, 0, one_pos, one_pos, by simp⟩, by simpa using hu⟩
  obtain ⟨j', u', a, e, b, ha, he, hju⟩ := hL'.mem_points_iff.1 hq.1
  simp only [Prod.mk.injEq] at hju
  exact ⟨j', u', hju.1, ⟨a, ha, hju.2.1⟩, by
    rw [Writhe.sideNormal, hju.2.1, hju.2.2, Writhe.unitNormal_smul _ _ ha he]; rfl⟩

end Homfly
