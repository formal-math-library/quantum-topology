/-
The rigid triangles near a split family at given ends.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleCount

/-!
# Counts at given ends near a split family

Where the triangles avoiding the basepoints from given starts to given ends avoid further points
`w`, the stability of the classes avoiding `w` makes the rigid triangles avoiding the basepoints of
families tending to a split one eventually as many, between these ends, as those of the limit
avoiding `w`; at the other ends nothing is asked.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq_at`: the counts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : ℕ} {w : Fin m → D.Surface}

/-- Triangles avoiding the basepoints that all avoid further points are the same as those
avoiding these. -/
theorem rigidTriangles_eq_of_free (hbase : range D.w ⊆ range w)
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (h : ∀ c : D.TriClass x y v, IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c).Nonempty → IsWFreeTriangle w c) :
    rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K x.1 y.1 v.1 =
      rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w K
        x.1 y.1 v.1 := by
  refine Subset.antisymm (fun u ⟨c, hc, hμ, hu⟩ => ⟨c, h c hc ((hμ 0).2 rfl) ⟨u, hu⟩, hμ, hu⟩)
    fun u ⟨c, hc, hμ, hu⟩ => ⟨c, D.isWFreeTriangle_of_zero fun o => ?_, hμ, hu⟩
  obtain ⟨o', ho'⟩ := hbase (mem_range_self o)
  exact ho' ▸ (hc o' 0).2 rfl

variable (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ν)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ ν)
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hstart₁ : ∀ (g g' : D.Generator i j) (h : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : D.Generator i j) (h h' : D.Generator j l) (φ : D.DiscClass h h'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle w c →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
  (hFlim : Tendsto F atTop (𝓝 F₀))
  (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)))

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim
  hJlim in
/-- **Counts at given ends.**  Where the triangles from a start to an end avoiding the basepoints
avoid `w`, eventually the rigid ones are as many as those of `F₀` avoiding `w`. -/
theorem eventually_ncard_rigidTriangles_eq_at
    {End : D.Generator i j → D.Generator j l → D.Generator i l → Prop}
    (hfree : ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → End x y v → IsWFreeTriangle D.w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Nonempty → IsWFreeTriangle w c) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l),
      Start x y → End x y v →
      (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (F n)
          x.1 y.1 v.1).ncard =
        (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) w F₀
          x.1 y.1 v.1).ncard := by
  filter_upwards [hfree, eventually_forall_triangle_ncard_eq Δ hij hjl hil hp hp' hadm hw hbase
    hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim hJlim,
    eventually_forall_triangle_ncard_eq Δ hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃
      hstart₁ hstart₂ hreg (J := fun _ => P₀) (F := fun _ => F₀) (fun _ => hP₀) (fun _ => hF₀)
      tendsto_const_nhds tendsto_const_nhds] with n hnf hn hn₀ x y v hs he
  rw [rigidTriangles_eq_of_free hbase fun c hc => hnf x y v c hs he hc]
  exact ncard_rigidTriangles_eq_of_classes hij hjl hil fun c hc hμ =>
    ⟨(hn x y v c hs hc hμ).1, (hn₀ x y v c hs hc hμ).1, (hn x y v c hs hc hμ).2⟩

end FloerTheory.BorderedUniqueness

end
