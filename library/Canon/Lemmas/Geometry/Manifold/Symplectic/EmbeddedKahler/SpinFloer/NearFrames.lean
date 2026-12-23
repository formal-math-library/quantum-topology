/-
Spin frames of the neighbours of a strip in a continuous family.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.NearGauges
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.SteadyGauges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SteadyEdges
import Canon.Lemmas.HeegaardFloer.Orientation.LineSections

/-!
# Spin frames along a continuous family of strips

A spin frame of one member of a continuous family of strips deforms to spin frames of the nearby
members, with the same number of full turns and uniformly close to it.

## Main results

* `SpinFloer.IsSpinFrame.eventually_exists`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SeidelSmith.StripIndex (IsEndBasis)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r : ℝ → StripRep d M} {τ₀ : ℝ} {k : ℤ}
  {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Spin frames of nearby members** of a continuous family, uniformly close to a given one. -/
theorem IsSpinFrame.eventually_exists (h₀ : GLUB.IsFlattened (d := d) T₀)
    (h₁ : GLUB.IsFlattened (d := d) T₁) (hx : ∃ B θ, IsEndBasis (d := d) T₀ T₁ x B θ)
    (hy : ∃ B θ, IsEndBasis (d := d) T₀ T₁ y B θ)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).IsOver φ) (hc : StripRep.IsContinuousFamily r (x : M) y)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (h : IsSpinFrame c (r τ₀) x y k G₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∃ G, IsSpinFrame c (r τ) x y k G ∧
      ∀ p ∈ strip, ‖G p - G₀ p‖ ≤ δ := by
  have hx' : IsEndBasis (d := d) T₀ T₁ x (c.base x) (c.angle x) := by
    simpa [shiftEnd_zero] using c.isEndBasis x hx 0
  have hy' := c.isEndBasis y hy k
  obtain ⟨G, K, hK, hKI, hGc, hG0, hG⟩ :=
    (h.isStripGauge (hr τ₀ hτ₀)).exists_family h₀ h₁ hr hc hτ₀ hx' hy'
  have hτK : τ₀ ∈ K := mem_of_mem_nhdsWithin hτ₀ hK
  obtain ⟨η, hη, hηK⟩ := Metric.mem_nhdsWithin_iff.1 hK
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hη),
    (hGc τ₀ hτK δ hδ).filter_mono (nhdsWithin_le_iff.2 hK)] with τ hτ hτη hclose
  have hτ' : τ ∈ K := hηK ⟨hτη, hτ⟩
  refine ⟨G τ, ?_, fun p hp => hG0 hp ▸ hclose p hp⟩
  -- the members between the two
  let a : ℝ → ℝ := AffineMap.lineMap τ₀ τ
  have ha : Continuous a := AffineMap.lineMap_continuous
  have haK : MapsTo a (Icc 0 1) K := fun σ hσ => hηK
    ⟨(convex_ball τ₀ η).lineMap_mem (Metric.mem_ball_self hη) hτη hσ,
      (convex_Icc (0 : ℝ) 1).lineMap_mem hτ₀ hτ hσ⟩
  have ha0 : a 0 = τ₀ := AffineMap.lineMap_apply_zero _ _
  have ha1 : a 1 = τ := AffineMap.lineMap_apply_one _ _
  have haI : MapsTo a (Icc 0 1) (Icc 0 1) := fun σ hσ => hKI (haK hσ)
  obtain ⟨S, hS, -⟩ := exists_static_potential (c.angle x) (shiftEnd k (c.angle y))
  let q (σ : ℝ) : StripRep d M := FarFloer.Signs.withFrame (r (a σ)) (G (a σ)) S
  have hq : IsSteadyRepFamily φ q := isSteadyRepFamily_withFrame (r := fun σ => r (a σ))
    (fun σ hσ => hr _ (haI hσ)) (isContinuousFamily_comp hc ha.continuousOn haI) hx' hy'
    (hGc.comp ha.continuousOn haK) (fun σ hσ => hG _ (haK hσ)) hS
  have hedge {T : Set M} {A : SpinSubmanifold d T} {f g : A.Frame} {s : ℝ}
      (hs : s ∈ Icc (0 : ℝ) 1) (hT : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t, (q σ).map (s, t) ∈ T ∧
        (q σ).frame (s, t) '' realVectors d = tangentVectors T ((q σ).map (s, t)))
      (hf : A.incl f.1.1 = x) (hg : A.incl g.1.1 = y)
      (h : A.IsSpinEdge f g (fun t => (r τ₀).map (s, t))
        fun t v => (r τ₀).frame (s, t) (G₀ (s, t) v)) :
      A.IsSpinEdge f g (fun t => (r τ).map (s, t))
        fun t v => (r τ).frame (s, t) (G τ (s, t) v) := by
    have h1 := SpinSubmanifold.IsSpinEdge.of_isSteadyRepFamily (f := f) (g := g) hq
      (fun σ hσ p hp => (hG _ (haK hσ)).commute p hp) hs hT hf hg
    simp only [q, FarFloer.Signs.withFrame, StripRep.map, StripRep.frame, ha0, ha1] at h1
    have e (t : ℝ) : G τ₀ (s, t) = G₀ (s, t) := hG0 (x := (s, t)) ⟨hs, mem_univ _⟩
    simp only [e] at h1
    exact h1 h
  have hGτ := hG τ hτ'
  exact
    { contDiffOn := hGτ.contDiffOn
      bijective := fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 (hGτ.isUnit p hp)
      map_smul_I := fun p hp v => DFunLike.congr_fun (hGτ.commute p hp).eq v
      edge_fst := hedge (right_mem_Icc.2 zero_le_one) (fun σ hσ t =>
        ⟨(map_edge_mem (hq.isOver σ hσ) t).1, ((hq.isOver σ hσ).2.2.2.2.1 t).1⟩)
        (c.incl_fst x) (c.incl_fst y) h.edge_fst
      edge_snd := hedge (left_mem_Icc.2 zero_le_one) (fun σ hσ t =>
        ⟨(map_edge_mem (hq.isOver σ hσ) t).2, ((hq.isOver σ hσ).2.2.2.2.1 t).2⟩)
        (c.incl_snd x) (c.incl_snd y) h.edge_snd
      left := hGτ.left.convergesAtEnd
      right := hGτ.right.convergesAtEnd }

end SpinFloer
