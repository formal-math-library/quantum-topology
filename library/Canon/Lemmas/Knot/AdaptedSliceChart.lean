/-
Charts of four-space adapted to a region and to a surface in it.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adapted charts from local coordinates

Charts of `ℝ⁴` adapted to a region `B` and to a surface `S` inside it, as they are asked of a
slice surface in the four-ball, from a parametrization of the surface that extends to local
coordinates of `ℝ⁴`, by the inverse function theorem.

* `Knot.Capping.exists_chart_of_coords`: the chart from local coordinates `Γ` that carry a
  half-space onto `B` and a half-plane onto `S`.
* `Knot.Capping.exists_chart_of_param`: the same along a parametrized surface `G` that the
  coordinates extend.
-/

open scoped ContDiff Topology

namespace Knot

namespace Capping

/-- **Adapted charts from coordinates.**  Let `Γ` be a smooth map of `ℝ⁴` near `y₀` whose
derivative at `y₀` is invertible, and let `S ⊆ B` be subsets of `ℝ⁴` such that, near `y₀`, the
point `Γ y` lies in `B` exactly when `0 ≤ y₀`, the map `Γ` carries the half-plane `0 ≤ y₀`,
`y₂ = y₃ = 0` into `S`, and every point of `S` near `Γ y₀` is the image of a point of the plane
`y₂ = y₃ = 0` near `y₀`.  Then the local inverse of `Γ` restricts to a chart of `ℝ⁴` at `Γ y₀`,
smooth in both directions, that carries `B` onto the half-space `0 ≤ y₀` and `S` onto the
half-plane `0 ≤ y₀`, `y₂ = y₃ = 0`. -/
theorem exists_chart_of_coords {Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V) {y₀ : EuclideanSpace ℝ (Fin 4)}
    (hy₀ : y₀ ∈ V) (hΓ : ContDiffOn ℝ ∞ Γ V)
    {A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : HasFDerivAt Γ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) y₀)
    {S B : Set (EuclideanSpace ℝ (Fin 4))} (hSB : S ⊆ B)
    (h₁ : ∀ᶠ y in 𝓝 y₀, (Γ y ∈ B ↔ 0 ≤ y 0))
    (h₂ : ∀ᶠ y in 𝓝 y₀, 0 ≤ y 0 → y 2 = 0 → y 3 = 0 → Γ y ∈ S)
    (h₃ : ∀ N ∈ 𝓝 y₀, ∃ W ∈ 𝓝 (Γ y₀), ∀ x ∈ S ∩ W, ∃ y ∈ N, y 2 = 0 ∧ y 3 = 0 ∧ Γ y = x) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      Γ y₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨Γ', hy₀', -, hcoe, hsm, hsm'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hV hy₀ hΓ hA
  have hN : ∀ᶠ y in 𝓝 y₀, y ∈ Γ'.source ∧ (Γ y ∈ B ↔ 0 ≤ y 0) ∧
      (0 ≤ y 0 → y 2 = 0 → y 3 = 0 → Γ y ∈ S) :=
    (Γ'.open_source.eventually_mem hy₀').and (h₁.and h₂)
  obtain ⟨N₀, hN₀, hN₀open, hy₀N⟩ := _root_.eventually_nhds_iff.1 hN
  obtain ⟨W, hW, hWS⟩ := h₃ N₀ (hN₀open.mem_nhds hy₀N)
  obtain ⟨W₀, hW₀sub, hW₀open, hW₀mem⟩ := _root_.mem_nhds_iff.1 hW
  set Ψ₁ := (Γ'.restrOpen N₀ hN₀open).symm with hΨ₁
  set Ψ := Ψ₁.restrOpen W₀ hW₀open with hΨ
  -- the chart inverts `Γ` and takes its values in `N₀`
  have hval : ∀ x ∈ Ψ.source, Ψ x ∈ Γ'.source ∧ Ψ x ∈ N₀ ∧ Γ (Ψ x) = x ∧ x ∈ W₀ := by
    intro x hx
    have hx1 : x ∈ Ψ₁.source := hx.1
    have hx2 : Ψ₁ x ∈ Ψ₁.target := Ψ₁.map_source hx1
    have hx3 : Ψ₁ x ∈ Γ'.source ∩ N₀ := hx2
    refine ⟨hx3.1, hx3.2, ?_, hx.2⟩
    rw [← hcoe]
    exact (Γ'.restrOpen N₀ hN₀open).right_inv hx1
  refine ⟨Ψ, ?_, ?_, ?_, OpenPartialHomeomorph.IsImage.image_eq ?_,
    OpenPartialHomeomorph.IsImage.image_eq ?_⟩
  · refine ⟨?_, hW₀mem⟩
    rw [← hcoe]
    exact (Γ'.restrOpen N₀ hN₀open).map_source ⟨hy₀', hy₀N⟩
  · exact hsm'.mono fun x hx => hx.1.1
  · exact hsm.mono fun y hy => hy.1.1
  · intro x hx
    obtain ⟨h1, h2, h3, -⟩ := hval x hx
    have := (hN₀ _ h2).2.1
    rw [h3] at this
    exact this.symm
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hval x hx
    constructor
    · rintro ⟨h0, h2', h3'⟩
      have := (hN₀ _ h2).2.2 h0 h2' h3'
      rwa [h3] at this
    · intro hxS
      obtain ⟨y, hy, hy2, hy3, hyx⟩ := hWS x ⟨hxS, hW₀sub h4⟩
      have hyeq : y = Ψ x := by
        apply Γ'.injOn (hN₀ y hy).1 h1
        rw [hcoe, hcoe, hyx, h3]
      subst hyeq
      have h0 : 0 ≤ (Ψ x) 0 := by
        have := (hN₀ _ h2).2.1
        rw [h3] at this
        exact this.1 (hSB hxS)
      exact ⟨h0, hy2, hy3⟩

/-- **Adapted charts along a parametrized surface.**  Let `G` be a map of the plane into `ℝ⁴`
and `Γ` a smooth map of `ℝ⁴` near the point `y₀ = (u₀, t₀, 0, 0)`, with invertible derivative at
`y₀`, that extends `G` from the plane `y₂ = y₃ = 0`: `Γ (u, t, 0, 0) = G (t, u)` near `y₀`.  Let
`S ⊆ B` be subsets of `ℝ⁴` such that, near `y₀`, the point `Γ y` lies in `B` exactly when
`0 ≤ y₀`; near `(t₀, u₀)` the map `G` carries the half-plane `0 ≤ u` into `S`; and every point of
`S` near `G (t₀, u₀)` is the image under `G` of a point near `(t₀, u₀)`.  Then there is a chart of
`ℝ⁴` at `G (t₀, u₀)`, smooth in both directions, that carries `B` onto the half-space `0 ≤ y₀`
and `S` onto the half-plane `0 ≤ y₀`, `y₂ = y₃ = 0`. -/
theorem exists_chart_of_param {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} {p₀ : ℝ × ℝ}
    {Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V)
    (hy₀ : (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ V) (hΓ : ContDiffOn ℝ ∞ Γ V)
    {A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hA : HasFDerivAt Γ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      !₂[p₀.2, p₀.1, 0, 0])
    {S B : Set (EuclideanSpace ℝ (Fin 4))} (hSB : S ⊆ B)
    (c1 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)),
      y 2 = 0 → y 3 = 0 → Γ y = G (y 1, y 0))
    (c2 : ∀ᶠ y in 𝓝 (!₂[p₀.2, p₀.1, 0, 0] : EuclideanSpace ℝ (Fin 4)), (Γ y ∈ B ↔ 0 ≤ y 0))
    (c3 : ∀ᶠ q in 𝓝 p₀, 0 ≤ q.2 → G q ∈ S)
    (c4 : ∀ V' ∈ 𝓝 p₀, ∃ W ∈ 𝓝 (G p₀), ∀ x ∈ S ∩ W, ∃ q ∈ V', G q = x) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      G p₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ B) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  set y₀ : EuclideanSpace ℝ (Fin 4) := !₂[p₀.2, p₀.1, 0, 0] with hy₀def
  have hΓy₀ : Γ y₀ = G p₀ := c1.self_of_nhds rfl rfl
  have hπ : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 4) => ((y 1, y 0) : ℝ × ℝ)) (𝓝 y₀)
      (𝓝 p₀) := by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => ((y 1, y 0) : ℝ × ℝ) := by fun_prop
    exact hc.continuousAt (x := y₀)
  have hι : Filter.Tendsto (fun q : ℝ × ℝ => (!₂[q.2, q.1, 0, 0] : EuclideanSpace ℝ (Fin 4)))
      (𝓝 p₀) (𝓝 y₀) := by
    have hc : Continuous fun q : ℝ × ℝ => (!₂[q.2, q.1, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
      fun_prop
    exact hc.continuousAt (x := p₀)
  have h₂ : ∀ᶠ y in 𝓝 y₀, 0 ≤ y 0 → y 2 = 0 → y 3 = 0 → Γ y ∈ S := by
    filter_upwards [c1, hπ.eventually c3] with y hy1 hy3 h0 h2 h3
    rw [hy1 h2 h3]
    exact hy3 h0
  have h₃ : ∀ N ∈ 𝓝 y₀, ∃ W ∈ 𝓝 (Γ y₀), ∀ x ∈ S ∩ W, ∃ y ∈ N, y 2 = 0 ∧ y 3 = 0 ∧ Γ y = x := by
    intro N hN
    have hV' : ∀ᶠ q in 𝓝 p₀, (!₂[q.2, q.1, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈ N ∧
        Γ !₂[q.2, q.1, 0, 0] = G q := by
      filter_upwards [hι.eventually hN, hι.eventually c1] with q hq1 hq2
      exact ⟨hq1, hq2 rfl rfl⟩
    obtain ⟨W, hW, hWS⟩ := c4 _ hV'
    refine ⟨W, by rwa [hΓy₀], fun x hx => ?_⟩
    obtain ⟨q, ⟨hqN, hqΓ⟩, hqx⟩ := hWS x hx
    exact ⟨!₂[q.2, q.1, 0, 0], hqN, rfl, rfl, hqΓ.trans hqx⟩
  rw [← hΓy₀]
  exact exists_chart_of_coords hV hy₀ hΓ hA hSB c2 h₂ h₃

end Capping

end Knot
