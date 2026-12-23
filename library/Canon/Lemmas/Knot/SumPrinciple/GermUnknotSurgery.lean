/-
A trivial knot through the germs of a knot at a sphere and at a free disc of a level plane: the
forms used by the odd step of the refinement lemma.
-/
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtLocal
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.GermUnknot
import Canon.Lemmas.Knot.SumPrinciple.SurgerySides

/-!
# A trivial knot through three germs, for a framed chart and for a surgery

Let `S` be a smooth sphere, `a` a regular level, and `γ` a Jordan curve of the cut of `S` by the
plane `x₀ = a` whose inside is free of `S`.  Let the knot `j` have a framed chart at `S`
(`Knot.IsFramedChart`) and cross the open disc bounded by `γ` exactly at the translates of a
parameter `ta`, transversally to the plane.  `Knot.IsSmoothSphere.exists_unknot_through_germs`
gives a trivial knot with the germs of `j` at its two crossings of `S` and at the disc, meeting
`S` and the disc nowhere else, when the two pieces of `S` minus the curve are given by open sets.
Here this is restated

* for a framed chart, with the conclusion in the form `j₀ t = j t` for `|cos t| < η`
  (`Knot.IsSmoothSphere.exists_unknot_of_isFramedChart`);
* with the two pieces read off from a surgery of `S` along the disc
  (`Knot.IsSmoothSphere.exists_unknot_of_surgery`, through `Knot.exists_sidePieces_of_surgery`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- Two `2π`-periodic curves that agree near `π / 2` and near `3π / 2` agree at all parameters
with `|cos t| < η`, for some `η > 0`. -/
theorem exists_pos_forall_abs_cos_lt_eq_of_eventually {X : Type*} {f g : ℝ → X}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (h₁ : ∀ᶠ t in 𝓝 (Real.pi / 2), f t = g t) (h₂ : ∀ᶠ t in 𝓝 (3 * Real.pi / 2), f t = g t) :
    ∃ η > 0, ∀ t, |Real.cos t| < η → f t = g t := by
  have hshift : ∀ (c : ℝ) (m : ℤ) (t : ℝ), (∀ᶠ s in 𝓝 c, f s = g s) →
      t - m * (2 * Real.pi) = c → ∀ᶠ s in 𝓝 t, f s = g s := by
    intro c m t hc htc
    have hcont : Filter.Tendsto (fun s : ℝ => s - m * (2 * Real.pi)) (𝓝 t) (𝓝 c) := by
      rw [← htc]
      exact (continuous_id.sub continuous_const).continuousAt
    filter_upwards [hcont.eventually hc] with s hs
    rwa [hf.sub_int_mul_eq, hg.sub_int_mul_eq] at hs
  refine exists_pos_forall_abs_cos_lt (p := fun t => f t = g t)
    (fun t => by simp only [hf t, hg t]) fun t ht => ?_
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ht
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · refine hshift (Real.pi / 2) m t h₁ ?_
    rw [hk]
    push_cast
    ring
  · refine hshift (3 * Real.pi / 2) m t h₂ ?_
    rw [hk]
    push_cast
    ring

/-- **A trivial knot through the germs of a knot with a framed chart.**  Let `S` be a smooth
sphere, `a` a regular level, `γ` a Jordan curve of the cut of `S` by the plane `x₀ = a` whose
inside is free of `S`.  Let the knot `j` have a framed chart at `S` and cross the open disc
bounded by `γ` exactly at the translates of the parameter `ta`, transversally to the plane; and
let `O₁`, `O₂` be open sets whose traces on `S` are connected, disjoint and off the curve, contain
the two points of `j` on `S`, and contain the two half collars of `S` at a point `g` of the curve,
on the sides prescribed by the direction in which `j` crosses the disc.  Then some trivial knot
`j₀` agrees with `j` near its crossings of `S` and near `ta`, meets `S` only where `j` does, and
meets the open disc exactly at the translates of `ta`. -/
theorem IsSmoothSphere.exists_unknot_of_isFramedChart
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsSmoothSphere S) {a : ℝ}
    (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ)
    {ta : ℝ}
    (hja : ∀ t, j 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hjt : deriv (fun t => j 0 t 0) ta ≠ 0)
    {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hc₁ : IsPreconnected (S ∩ O₁)) (hc₂ : IsPreconnected (S ∩ O₂))
    (hd : Disjoint (S ∩ O₁) (S ∩ O₂)) (hγO : ∀ z ∈ range γ, levelPoint a z ∉ O₁ ∪ O₂)
    (hp : j 0 (Real.pi / 2) ∈ O₁) (hq : j 0 (3 * Real.pi / 2) ∈ O₂)
    {g : ℂ} (hg : g ∈ range γ) {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : W ∈ 𝓝 (levelPoint a g))
    (hW₁ : ∀ y ∈ W ∩ S, 0 < (y 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta → y ∈ O₁)
    (hW₂ : ∀ y ∈ W ∩ S, (y 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta < 0 → y ∈ O₂) :
    ∃ j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, j₀.IsotopicB unknot ∧
      (∃ η > 0, ∀ t, |Real.cos t| < η → j₀ 0 t = j 0 t) ∧
      (∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) ∧
      (∀ t, j₀ 0 t ∈ S → Real.cos t = 0) ∧
      ∀ t, j₀ 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
        ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
  have hjS : ∀ t, j 0 t ∈ S ↔ Real.cos t = 0 := by
    obtain ⟨-, -, -, hτS, ⟨η, hη, hjτ⟩, hjS⟩ := hτ
    refine fun t => ⟨hjS t, fun ht => ?_⟩
    rw [hjτ t (by rw [ht, abs_zero]; exact hη), hτS, unknotCurve_apply_zero, ht]
  obtain ⟨j₀, hj₀, hg₁, hg₂, hga, hj₀S, hj₀a⟩ :=
    hS.exists_unknot_through_germs hreg hγ hinj hγS hcl hin j hjS hτ.crossesAt.1
      hτ.crossesAt.2 hja hjt hO₁ hO₂ hc₁ hc₂ hd hγO hp hq hg hW hW₁ hW₂
  exact ⟨j₀, hj₀,
    exists_pos_forall_abs_cos_lt_eq_of_eventually (j₀.periodic 0) (j.periodic 0) hg₁ hg₂, hga,
    fun t => (hj₀S t).1, hj₀a⟩

/-- **A trivial knot through the germs of a knot at a surgered sphere.**  Let `S` be a smooth
sphere, `a` a regular level, `γ` a Jordan curve of the cut of `S` by the plane `x₀ = a` whose
inside is free of `S`, and let `S` be surgered along the disc into closed disjoint sets `S₁`
(below the plane near the disc) and `S₂` (above), which agree with `S` off a compact set `N` that
contains `S` near the curve.  Let the knot `j` have a framed chart at `S`, with its two points on
`S` off `N`, one on `S₁` and one on `S₂`, and let it cross the open disc exactly at the
translates of the parameter `ta`, transversally to the plane, in the direction that leads from
the piece of its point at `π / 2` to the piece of its point at `3π / 2`.  Then some trivial knot
`j₀` agrees with `j` near its crossings of `S` and near `ta`, meets `S` only where `j` does, and
meets the open disc exactly at the translates of `ta`. -/
theorem IsSmoothSphere.exists_unknot_of_surgery
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsSmoothSphere S) {a : ℝ}
    (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S (j 0) τ)
    {ta : ℝ}
    (hja : ∀ t, j 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hjt : deriv (fun t => j 0 t 0) ta ≠ 0)
    {S₁ S₂ N V : Set (EuclideanSpace ℝ (Fin 3))} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    (hN : IsCompact N) (hd : Disjoint S₁ S₂) (hNS : ∀ p, p ∉ N → (p ∈ S₁ ∪ S₂ ↔ p ∈ S))
    (h₁ : ∀ p ∈ N, p ∈ S₁ → p 0 < a) (h₂ : ∀ p ∈ N, p ∈ S₂ → a < p 0)
    (hc₁ : IsConnected (S \ (S₂ ∪ N ∩ {p | a ≤ p 0})))
    (hc₂ : IsConnected (S \ (S₁ ∪ N ∩ {p | p 0 ≤ a})))
    (hV : IsOpen V) (hγV : levelPoint a '' range γ ⊆ V) (hSV : S ∩ V ⊆ N)
    (hpN : j 0 (Real.pi / 2) ∉ N) (hqN : j 0 (3 * Real.pi / 2) ∉ N)
    (hpos : (j 0 (Real.pi / 2) ∈ S₁ ∧ j 0 (3 * Real.pi / 2) ∈ S₂ ∧
        deriv (fun t => j 0 t 0) ta * Real.cos ta < 0) ∨
      (j 0 (Real.pi / 2) ∈ S₂ ∧ j 0 (3 * Real.pi / 2) ∈ S₁ ∧
        0 < deriv (fun t => j 0 t 0) ta * Real.cos ta)) :
    ∃ j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, j₀.IsotopicB unknot ∧
      (∃ η > 0, ∀ t, |Real.cos t| < η → j₀ 0 t = j 0 t) ∧
      (∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) ∧
      (∀ t, j₀ 0 t ∈ S → Real.cos t = 0) ∧
      ∀ t, j₀ 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
        ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
  obtain ⟨O₁, O₂, hO₁, hO₂, hcO₁, hcO₂, hdO, hγO, hp, hq, hW₁, hW₂⟩ :=
    exists_sidePieces_of_surgery hS₁ hS₂ hN hd hNS h₁ h₂ hc₁ hc₂ hγS hγV hSV hpN hqN hpos
  have hg : γ 1 ∈ range γ := mem_range_self 1
  refine hS.exists_unknot_of_isFramedChart hreg hγ hinj hγS hcl hin j hτ hja hjt hO₁ hO₂ hcO₁
    hcO₂ hdO hγO hp hq hg (hV.mem_nhds (hγV (mem_image_of_mem _ hg)))
    (fun y hy h => hW₁ y hy ?_) fun y hy h => hW₂ y hy ?_
  · rwa [mul_assoc] at h
  · rwa [mul_assoc] at h

end Knot
