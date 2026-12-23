/-
The phases of maps whose slices classify a path of flat connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Families
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatInterpolation

/-!
# Phases along paths of flat connections

The phase of a segment of a map of `ℝ × P`, seen between vectors of the lines at its two ends,
depends only on the form that the map pulls the universal connection back to.  For a path of flat
connections it depends only on the slices: a component of the pulled back form along the path does
not change it.

## Main results

* `ChernSimons.segmentPhase_eq_of_pullback`
* `ChernSimons.segmentPhase_eq_of_flat`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {K J : ℝ × P.bundle.E → D.bundle.E}
  {k j : ℝ × P.surface.carrier → D.B} {a b : ℝ}

/-- Two maps that pull the universal connection back to one form give the segment one phase. -/
theorem segmentPhase_eq_of_pullback {A B : P.Connection}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ J)
    (hJg : ∀ (g : G) t q, J (t, op g • q) = op g • J (t, q))
    (e : ∀ z, D.connection (J z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP J z =
      D.connection (K z) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K z)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ j)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, P.bundle.proj q) = D.bundle.proj (J (t, q)))
    {Ka Ja : PrincipalBundle.connectionMaps D.connection A.1}
    {Kb Jb : PrincipalBundle.connectionMaps D.connection B.1}
    (hKa : ∀ q, Ka.1 q = K (a, q)) (hKb : ∀ q, Kb.1 q = K (b, q))
    (hJa : ∀ q, Ja.1 q = J (a, q)) (hJb : ∀ q, Jb.1 q = J (b, q))
    (σ : D.line (P.field A).surface.orientation (P.field A).connection) (τ : D.line
        (P.field B).surface.orientation (P.field B).connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 Jb y * (D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Ka y) =
      τ.1 Kb y * (D.productPhase hj (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Ja y) := by
  obtain ⟨T, g, hT, hT0, hT1, hg, hg0, hgT⟩ :=
    SurfaceBundle.exists_homotopy_of_pullback_eq hK hKg hJ hJg e
  refine segmentPhase_mul_of_homotopy hg hg0 hk hj (fun p => ?_) (fun p => ?_)
    (hT a A.1 ((funext hKa : Ka.1 = fun q => K (a, q)) ▸ Ka.2))
    (hT b B.1 ((funext hKb : Kb.1 = fun q => K (b, q)) ▸ Kb.2))
    (fun s q => hgT s a q) (fun s q => hgT s b q)
    (fun q => (hT0 _).trans (hKa q).symm) (fun q => (hT1 _).trans (hJa q).symm)
    (fun q => (hT0 _).trans (hKb q).symm) (fun q => (hT1 _).trans (hJb q).symm) σ τ y
  all_goals
    obtain ⟨t, x⟩ := p
    obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
    simp only [hgT, hT0, hT1, hkK, hjJ]

/-- The comparisons of the phases of three maps compose. -/
private theorem phase_trans {B : P.Connection} {τ : D.line (P.field B).surface.orientation
    (P.field B).connection}
    {F₀ F₁ F₂ : PrincipalBundle.connectionMaps D.connection B.1}
    {y : SmoothFundamentalCycle P.surface.orientation 2} {c₀ c₁ c₂ : ℂ}
    (h₁ : τ.1 F₁ y * c₀ = τ.1 F₀ y * c₁) (h₂ : τ.1 F₂ y * c₁ = τ.1 F₁ y * c₂) :
    τ.1 F₂ y * c₀ = τ.1 F₀ y * c₂ := by
  by_cases h : τ.1 F₁ y = 0
  · rw [D.apply_eq_zero (F' := F₂) (y' := y) h, D.apply_eq_zero (F' := F₀) (y' := y) h, zero_mul,
      zero_mul]
  · refine mul_left_cancel₀ h ?_
    linear_combination τ.1 F₂ y * h₁ + τ.1 F₀ y * h₂

/-- **The phase along a path of flat connections depends only on the slices.** -/
theorem segmentPhase_eq_of_flat {γ : ℝ → P.Connection}
    (hflat : ∀ t, (γ t).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) D.IP ∞ J)
    (hJg : ∀ (g : G) t q, J (t, op g • q) = op g • J (t, q))
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ j)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, P.bundle.proj q) = D.bundle.proj (J (t, q)))
    {Ka Ja : PrincipalBundle.connectionMaps D.connection (γ a).1}
    {Kb Jb : PrincipalBundle.connectionMaps D.connection (γ b).1}
    (hKa : ∀ q, Ka.1 q = K (a, q)) (hKb : ∀ q, Kb.1 q = K (b, q))
    (hJa : ∀ q, Ja.1 q = J (a, q)) (hJb : ∀ q, Jb.1 q = J (b, q))
    (σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection) (τ : D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 Jb y * (D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Ka y) =
      τ.1 Kb y * (D.productPhase hj (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Ja y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨W, w, hW, hWg, hw, hwW, hw0, hWt, hW0, hW1⟩ :=
    SurfaceBundle.exists_flatInterpolation hflat hK hKg hKs hJ hJg hJs
  have hι : ∀ s : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod P.IQ)) ∞
      fun z : ℝ × P.bundle.E => (s, z) := fun s => contMDiff_const.prodMk contMDiff_id
  have hι' : ∀ s : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
      fun z : ℝ × P.surface.carrier => (s, z) := fun s => contMDiff_const.prodMk contMDiff_id
  have hmem : ∀ s t, (fun q => W (s, (t, q))) ∈
      PrincipalBundle.connectionMaps D.connection (γ t).1 := fun s t =>
    PrincipalBundle.PullsBackToProd.slice (hWt t) s
  refine phase_trans (F₁ := ⟨_, hmem 1 b⟩) (phase_trans (F₁ := ⟨_, hmem 0 b⟩)
    (c₁ := D.productPhase (hw.comp (hι' 0)) (Finsupp.single (segmentPath a b) 1) y.chain *
      σ.1 ⟨_, hmem 0 a⟩ y)
    (c₂ := D.productPhase (hw.comp (hι' 1)) (Finsupp.single (segmentPath a b) 1) y.chain *
      σ.1 ⟨_, hmem 1 a⟩ y) ?_ ?_) ?_
  · exact segmentPhase_eq_of_pullback hK hKg (hW.comp (hι 0)) (fun g t q => hWg g 0 t q) hW0 hk
      (hw.comp (hι' 0)) hkK (fun t q => hwW 0 t q) hKa hKb (fun _ => rfl) (fun _ => rfl) σ τ y
  · exact segmentPhase_mul_of_homotopy hw hw0 (hw.comp (hι' 0)) (hw.comp (hι' 1)) (fun _ => rfl)
      (fun _ => rfl) (hWt a) (hWt b) (fun s q => hwW s a q) (fun s q => hwW s b q) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) σ τ y
  · exact segmentPhase_eq_of_pullback (hW.comp (hι 1)) (fun g t q => hWg g 1 t q) hJ hJg
      (fun z => (hW1 z).symm) (hw.comp (hι' 1)) hj (fun t q => hwW 1 t q) hjJ (fun _ => rfl)
      (fun _ => rfl) hJa hJb σ τ y

end ChernSimons

end
