/-
The discs of index one persist near a path whose discs have positive index.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NearbyCounts

/-!
# The discs near a path whose discs have positive index

Where the discs of index one of a path between two generators are regular and non-constant discs
have positive index, the discs of index one of every nearby path correspond to its own, class by
class.

## Main results

* `FurtherProofs.FloerNaturality.IsPositivePath.eventually_exists_equiv`: the correspondence.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Degeneration

noncomputable section

namespace FurtherProofs.FloerNaturality.IsPositivePath

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ι : Type*}
  {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  [l.IsCountablyGenerated]

/-- **The discs of nearby paths** correspond to those of the path, class by class. -/
theorem eventually_exists_equiv (h : IsPositivePath S J₀) (hJ₀ : A.IsPath J₀)
    (hF : Tendsto F l (𝓝 J₀)) (hpath : ∀ᶠ i in l, A.IsPath (F i)) (hk : D.k = 1) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator} (hx : x ∈ S) {b : ℕ}
    (hb : HasLowDiscBound A x y b)
    (hreg : ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 u) :
    ∀ᶠ i in l, ∃ e : Disc D.lower D.upper (F i) x y ≃ Disc D.lower D.upper J₀ x y,
      ∀ t, (e t).1 = t.1 := by
  rcases l.eq_or_neBot with hl | hl
  · simp [hl]
  have hfin := fun (φ : Cls D.lower D.upper x y) hφ => (h.eventually_ncard_eq_of_class hJ₀ hF hpath
    hk hp hp' hx hb hφ (hreg φ hφ)).exists.choose_spec.1
  have hne : ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (F i) φ).Nonempty → (Orbits D.lower D.upper J₀ φ).Nonempty := by
    by_contra hnot
    obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    push Not at hbad
    choose φ hμ hO hempty using hbad
    choose O u hu _ using hO
    obtain ⟨σ, ψ, -, v, -, hψ, hv, -⟩ := h.exists_tendsto_translate hJ₀ hF hpath hk hx hb hi hμ
      (fun _ => le_rfl) hu fun n => CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (TR.existsUnique_isMaslovIndex (φ n)).unique hν (hμ n)) (hu n).2.choose
        (hu n).2.choose_spec.1
    exact (hψ 0 ▸ hempty (σ 0)).subset ⟨v, hv, rfl⟩
  filter_upwards [hne, h.eventually_ncard_eq hJ₀ hF hpath hk hp hp' hx hb hreg] with i h1 h2
  have e : ∀ φ : {φ : Cls D.lower D.upper x y //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1},
      Nonempty (Orbits D.lower D.upper (F i) φ.1 ≃ Orbits D.lower D.upper J₀ φ.1) := by
    intro ⟨φ, hφ⟩
    have := (hfin φ hφ).to_subtype
    have hi : (Orbits D.lower D.upper (F i) φ).Finite := by
      rcases (Orbits D.lower D.upper (F i) φ).eq_empty_or_nonempty with h0 | h0
      · exact h0 ▸ finite_empty
      · exact finite_of_ncard_pos (h2 φ hφ ▸ (ncard_pos (hfin φ hφ)).2 (h1 φ hφ h0))
    have := hi.to_subtype
    exact Finite.card_eq.1 (h2 φ hφ)
  exact ⟨Equiv.sigmaCongrRight fun φ => (e φ).some, fun _ => rfl⟩

end FurtherProofs.FloerNaturality.IsPositivePath

end
