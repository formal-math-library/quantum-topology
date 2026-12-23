import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.OrbitSigns

/-!
# Local constancy of signed counts

For the tori of two crossing families of smooth circles the signed count of a class is, for every
system for all tamed paths at once, the same at nearby tamed paths that have as many orbits: two
systems differ by one sign over the class.  On a pointed diagram this holds near a path of the data
at which the discs of a class of index one are regular.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_straight`:
  crossing curve families. -/

open scoped Manifold ContDiff Topology ENNReal

open Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily

open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR

open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs

open _root_.FarFloer.Signs

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}
  {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Every system at once.**  Along tamed paths tending to a straight path with regular discs of
index one, with as many orbits of the class, the signed count of the class is eventually, where
finite, that of the limit for every system. -/
theorem eventually_forall_finsum_diskSign_eq_of_straight (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hab : Crosses a b) (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hJ₀ : IsStraightJoining (torus (range ∘ a)) (torus (range ∘ b)) (fun _ => J₀) 0)
    (hclass : ∀ u, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 u →
      ∀ᶠ v in 𝓝 u, ∀ (hv : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 v)
        (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 u),
        (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1) =
          Quot.mk _ ⟨u, hu⟩)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ᶠ i in l, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) (J i))
    (ht : Tendsto J l (𝓝 J₀))
    (hdiscs₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
        x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x.1 y.1)
    (hdiscs : ∀ᶠ i in l, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
        (torus (range ∘ b)) x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x.1 y.1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
        x.1 y.1 φ,
      (∃ z z', u z ≠ u z') ∧ ∃ Φ Ψ V W ρ R r,
        IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1 Φ Ψ V W ρ R ∧
        2 * r < ρ ∧ ∃ ξ : StripSections d 4, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
          Function.Surjective (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ) ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := (4 : ℝ≥0∞)) Φ fun _ => J₀) ξ).ker = 1)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
      x.1 y.1 φ).Finite)
    (hcard : ∀ᶠ i in l,
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ).ncard) :
    ∀ᶠ i in l, (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
        (torus (range ∘ b)) x.1 y.1 φ).Finite →
      ∀ o : CoherentOrientation
          {K | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) K} (torus (range ∘ a))
          (torus (range ∘ b)),
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a)) (torus (range ∘ b))
            x.1 y.1 φ, o.diskSign (J i) φ O =
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J₀ (torus (range ∘ a)) (torus (range ∘ b))
            x.1 y.1 φ, o.diskSign J₀ φ O := by
  obtain hno | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (CoherentOrientation
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) K}
    (torus (range ∘ a)) (torus (range ∘ b)))
  · exact Eventually.of_forall fun i _ o => hno.elim o
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori ha hb hab has hbs
  have hfl := Orientation.hasFlatCharts_tori ha hb hab has hbs
  have key := eventually_finsum_diskSign_eq o hF (fun z hz => hJ₀.straightα 0 z hz)
    (fun z hz => hJ₀.straightβ 0 z hz) hclass (hJ₀.tamed 0)
    (l := l ⊓ 𝓟 {i | (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) (J i) (torus (range ∘ a))
      (torus (range ∘ b)) x.1 y.1 φ).Finite})
    (hJ.filter_mono inf_le_left) (ht.mono_left inf_le_left) hdiscs₀
    (hdiscs.filter_mono inf_le_left) hreg hfin
    ((eventually_inf_principal.2 (hcard.mono fun i hi hi' => ⟨hi', hi⟩)))
  filter_upwards [eventually_inf_principal.1 key] with i hi hifin o'
  obtain ⟨ε, hε⟩ := exists_diskSign_eq_unit_mul hfl hF o o' φ
  simp only [hε, ← mul_finsum_mem, hi hifin]

end Curves

end FurtherProofs.DInvariant.FarFloer.Signs

end
