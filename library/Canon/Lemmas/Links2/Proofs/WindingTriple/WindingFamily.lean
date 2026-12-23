/-
The winding curves and winding families of the proofs are the official ones.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingGenerators
import Canon.Lemmas.Links2.Proofs.DehnTwist.BandShift
import Canon.Lemmas.Links2.WindingTriple.Turns
import Canon.Published2.WindingTriple

/-!
# Winding curves and winding families

The proofs wind the longitude of a knot `k + l + 1` times around the meridian by a twist in the
coordinates of a band about the meridian.  When the official winding region is a closed part of
this band, the curve is an official winding curve, and its number of turns is `-(k + l + 1)`.  So
replacing the longitude by it makes official winding families with this number of turns from those
with none.

## Main results

* `Published2.Links.WindingTriple.isWindingCurve_windingCurve_iff`: the winding curve.
* `Published2.Links.WindingTriple.range_eq_range_windingCurve_iff`: its points.
* `Published2.Links.WindingTriple.isWindingFamily_windingFamily_iff`: the winding families.
-/

open Set FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand)
open Published2.WindingTriple Published2.Links.DehnTwist
open scoped Manifold ContDiff Real

namespace Published2.Links.WindingTriple

attribute [local instance] SmoothEmbedding.isManifold_real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {R : WindingRegion a b}

variable {G : ℝ × ℝ → S} (hG : IsBand G) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
  (hR : R.band = partOfBand hG hr hr1) {s₀ : ℝ} (hs : IsBandRadius G R.longitude s₀) {δ ε : ℝ}
  (h : IsMiddle δ ε) (hδ : δ ≤ r) (k l : ℕ)

include hs hR in
/-- The longitude crosses the winding region at the angle of the radius. -/
theorem angle_eq : R.angle = Circle.exp s₀ := by
  obtain ⟨u, hu, hGu⟩ := exists_partOfBand_eq hG hr hr1 (t := 0) (by simpa using hr.le)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective R.angle
  obtain ⟨v, hv⟩ := (R.longitude_inter_band.superset ⟨(R.angle, u), ⟨rfl, mem_univ _⟩, rfl⟩).1
  rw [hR, ← hθ, hGu] at hv
  obtain ⟨φ, hφ, rfl⟩ := hs.eq_exp v (θ, 0) (by simp) hv
  obtain ⟨-, m, hm⟩ := hG.injective _ _ hφ (by simp) ((hs.apply_exp φ hφ).symm.trans hv)
  exact hθ.symm.trans (Circle.exp_eq_exp.2 ⟨-m, by simp at hm ⊢; linarith⟩)

include hs hR h hδ in
/-- **The points of the winding curve of the proofs.** A closed curve runs through the same points
exactly when it agrees with the longitude off the official winding region, a closed part of the
band, and in the region is the curve that turns by `-2π (k + l + 1) f(t)` on its way up to the
height `t`, for the function `f` with which the turns of the proofs increase. -/
theorem range_eq_range_windingCurve_iff {c : Circle → S} :
    range c = range (windingCurve G R.longitude δ ε k l) ↔
      range c \ range R.band = range R.longitude \ range R.band ∧
        range c ∩ range R.band = range fun t : Icc (0 : ℝ) 1 =>
          R.band (R.angle * Circle.exp (2 * π * (-(k + l + 1) : ℤ) *
            (windingTurns δ ε k l (r * (2 * t - 1)) / (k + l + 1))), t) := by
  have hδ1 : δ < 1 := hδ.trans_lt hr1
  have hkl : (0 : ℝ) < k + l + 1 := by positivity
  have hcurve : ∀ t : Icc (0 : ℝ) 1, ∀ θ : ℝ, (t : ℝ) = (θ / r + 1) / 2 → |θ| ≤ r →
      R.band (R.angle * Circle.exp (2 * π * (-(k + l + 1) : ℤ) *
        (windingTurns δ ε k l (r * (2 * t - 1)) / (k + l + 1))), t) =
      windingCurve G R.longitude δ ε k l (Circle.exp θ) := fun t θ ht hθ => by
    have e : r * (2 * (t : ℝ) - 1) = θ := by
      rw [ht]
      field_simp
      ring
    rw [hs.windingCurve_exp hG k l (hθ.trans_lt hr1), angle_eq hG hr hr1 hR hs, ← Circle.exp_add,
      hR, partOfBand_exp, e, windingShift]
    refine congrArg G (Prod.ext ?_ rfl)
    push_cast
    field_simp
  have hmem : ∀ θ : ℝ, |θ| ≤ r → ∃ t : Icc (0 : ℝ) 1, (t : ℝ) = (θ / r + 1) / 2 := fun θ hθ =>
    let ⟨t, ht, _⟩ := exists_partOfBand_eq hG hr hr1 hθ
    ⟨t, ht⟩
  have hlong : ∀ θ : ℝ, |θ| ≤ r → R.longitude (Circle.exp θ) ∈ range R.band := fun θ hθ => by
    obtain ⟨t, -, ht⟩ := exists_partOfBand_eq hG hr hr1 hθ
    rw [hs.apply_exp θ (hθ.trans_lt hr1), ← ht, hR]
    exact mem_range_self _
  have hcase : ∀ u : Circle, (∃ θ : ℝ, |θ| ≤ r ∧ u = Circle.exp θ) ∨
      (windingCurve G R.longitude δ ε k l u = R.longitude u ∧ R.longitude u ∉ range R.band) := by
    intro u
    by_cases hu : R.longitude u ∈ range R.band
    · rw [hR] at hu
      obtain ⟨p, hp⟩ := hu
      obtain ⟨q, hq, hqp⟩ := exists_eq_partOfBand hG hr hr1 p
      obtain ⟨θ, hθ, rfl⟩ := hs.eq_exp u q (hq.trans_lt hr1) (hqp.trans hp).symm
      have hθq := (hG.injective (s₀, θ) q hθ (hq.trans_lt hr1)
        ((hs.apply_exp θ hθ).symm.trans (hqp.trans hp).symm)).1
      exact Or.inl ⟨θ, (congrArg abs hθq).trans_le hq, rfl⟩
    · exact Or.inr ⟨hs.windingCurve_eq hG k l h hδ1 fun θ hθ hu' =>
        hu (hu' ▸ hlong θ (hθ.le.trans hδ)), hu⟩
  have h1 : range (windingCurve G R.longitude δ ε k l) \ range R.band =
      range R.longitude \ range R.band := by
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩, hx⟩
      rcases hcase u with ⟨θ, hθ, rfl⟩ | ⟨hu, -⟩
      · obtain ⟨t, ht⟩ := hmem θ hθ
        exact absurd (hcurve t θ ht hθ ▸ mem_range_self _) hx
      · exact ⟨⟨u, hu.symm⟩, hx⟩
    · rintro ⟨⟨u, rfl⟩, hx⟩
      rcases hcase u with ⟨θ, hθ, rfl⟩ | ⟨hu, -⟩
      · exact absurd (hlong θ hθ) hx
      · exact ⟨⟨u, hu⟩, hx⟩
  have h2 : range (windingCurve G R.longitude δ ε k l) ∩ range R.band =
      range fun t : Icc (0 : ℝ) 1 => R.band (R.angle * Circle.exp (2 * π * (-(k + l + 1) : ℤ) *
        (windingTurns δ ε k l (r * (2 * t - 1)) / (k + l + 1))), t) := by
    ext x
    constructor
    · rintro ⟨⟨u, rfl⟩, hx⟩
      rcases hcase u with ⟨θ, hθ, rfl⟩ | ⟨hu, hu'⟩
      · obtain ⟨t, ht⟩ := hmem θ hθ
        exact ⟨t, hcurve t θ ht hθ⟩
      · exact absurd (hu ▸ hx) hu'
    · rintro ⟨t, rfl⟩
      refine ⟨⟨Circle.exp (r * (2 * t - 1)), (hcurve t _ ?_ ?_).symm⟩, mem_range_self _⟩
      · field_simp
        ring
      · rw [abs_le]
        constructor <;> nlinarith [t.2.1, t.2.2]
  rw [← h1, ← h2]
  exact ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨e1, e2⟩ => by
    rw [← sdiff_union_inter (range c) (range R.band), e1, e2, sdiff_union_inter]⟩

include hs hR h hδ in
/-- **The winding curve of the proofs is an official winding curve**, when the official winding
region is a closed part of the band.  It winds exactly `-(k + l + 1)` times. -/
theorem isWindingCurve_windingCurve_iff {n : ℤ} :
    R.IsWindingCurve n (windingCurve G R.longitude δ ε k l) ↔ n = -(k + l + 1) := by
  suffices H : R.IsWindingCurve (-(k + l + 1)) (windingCurve G R.longitude δ ε k l) from
    ⟨fun hn => hn.unique H, fun hn => hn ▸ H⟩
  have hδ1 : δ < 1 := hδ.trans_lt hr1
  have hkl : (0 : ℝ) < k + l + 1 := by positivity
  have hmono : Monotone (windingTurns δ ε k l) := by
    have h1 := h.pos
    have h2 := h.lt
    exact (((Real.monotone_smoothStep (by linarith)).const_mul (Nat.cast_nonneg k)).add
      (Real.monotone_smoothStep (by linarith))).add
        ((Real.monotone_smoothStep h2).const_mul (Nat.cast_nonneg l))
  obtain ⟨h1, h2⟩ := (range_eq_range_windingCurve_iff hG hr hr1 hR hs h hδ k l).1 rfl
  refine ⟨hs.isSmoothEmbedding_windingCurve hG k l h hδ1, h1,
    fun t => windingTurns δ ε k l (r * (2 * t - 1)) / (k + l + 1), ?_, fun t t' ht => ?_, ?_, ?_,
    h2⟩
  · exact ((contDiff_windingTurns δ ε k l).continuous.comp (by fun_prop)).div_const _
  · exact div_le_div_of_nonneg_right (hmono (by nlinarith)) hkl.le
  · simp [h.windingTurns_of_le k l (θ := -r) (by linarith)]
  · dsimp only
    rw [show r * (2 * 1 - 1 : ℝ) = r by ring, h.windingTurns_of_ge k l hδ, div_self hkl.ne']

/-- The longitude itself winds `0` times. -/
theorem isWindingCurve_zero : R.IsWindingCurve 0 R.longitude :=
  ⟨R.isSmoothEmbedding_longitude, rfl, id, continuous_id, monotone_id, rfl, rfl, by
    rw [R.longitude_inter_band]
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
      obtain rfl : z = R.angle := hz
      exact ⟨t, by simp⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(R.angle, t), ⟨rfl, mem_univ _⟩, by simp⟩⟩

include hs hR h hδ in
/-- **The winding families of the proofs are the official ones.**  Let the family `γ` have the
longitude in the place of the meridian, and let the official winding region be a closed part of the
band.  The family in which the longitude is replaced by the winding curve is an official winding
family with `n` turns, away from a set that contains the region, exactly when `n` is `-(k + l + 1)`
and `γ` is an official winding family with `0` turns. -/
theorem isWindingFamily_windingFamily_iff {γ : Fin d → Circle → S}
    (hγ : γ R.meridian = R.longitude) {avoid : Set S} (ha : range R.band ⊆ avoid) {n : ℤ} :
    R.IsWindingFamily avoid n (windingFamily G γ R.meridian δ ε k l) ↔
      n = -(k + l + 1) ∧ R.IsWindingFamily avoid 0 γ := by
  have hW := isWindingCurve_windingCurve_iff hG hr hr1 hR hs h hδ k l (n := n)
  have h0 : windingFamily G γ R.meridian δ ε k l R.meridian =
      windingCurve G R.longitude δ ε k l := by
    rw [windingFamily, Function.update_self, hγ]
  have h1 : ∀ j ≠ R.meridian, windingFamily G γ R.meridian δ ε k l j = γ j := fun j hj =>
    Function.update_of_ne hj _ _
  have hr : ∀ x ∉ avoid, ∀ i,
      x ∈ range (windingFamily G γ R.meridian δ ε k l i) ↔ x ∈ range (γ i) := fun x hx i => by
    rcases eq_or_ne i R.meridian with rfl | hi
    · have hoff := ((isWindingCurve_windingCurve_iff hG hr hr1 hR hs h hδ k l).2 rfl).2.1
      have hxR : x ∉ range R.band := fun hx' => hx (ha hx')
      rw [h0, hγ]
      exact ⟨fun h => (hoff.subset ⟨h, hxR⟩).1, fun h => (hoff.superset ⟨h, hxR⟩).1⟩
    · rw [h1 i hi]
  have hav : ∀ j, avoid ∪ ⋃ i ≠ j, (range (b i) ∪
      range (windingFamily G γ R.meridian δ ε k l i)) =
        avoid ∪ ⋃ i ≠ j, (range (b i) ∪ range (γ i)) := fun j => by
    ext x
    by_cases hx : x ∈ avoid
    · simp [hx]
    · simp only [mem_union, mem_iUnion, hr x hx]
  rw [WindingRegion.IsWindingFamily, WindingRegion.IsWindingFamily, h0, hW, hγ,
    and_iff_right isWindingCurve_zero]
  exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [hav, h1 j hj]

end Published2.Links.WindingTriple
