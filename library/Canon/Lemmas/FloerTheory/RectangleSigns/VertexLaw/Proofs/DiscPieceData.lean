/-
The piece of a disc at an infinite end with its fields and its sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockSignSystem
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.DiscData
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.Proofs.DiscEndSign

/-!
# The disc piece at an infinite end with its sign

The disc at an infinite end cut off late has, in every gauge that stands still late, bounded
fields, operators along the scaling and an orientation along it that starts from the sign system.
At the end the form of the data read in the gauge has the sign of the orbit, with a minus at the
lower end (Ozsváth and Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_discPieceData`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR FloerAnalysis.Orientation
open FarFloer.Signs
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **The disc piece at an infinite end with its sign.** -/
theorem exists_discPieceData {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i k : Fin N} (hik : i ≠ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
    (hsys : IsSignSystem sgn) (hins : IsNormalised sgn)
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k))} (hG : G.ExtendsLocally)
    {K : D.PathOn} (hK : (Δ.pairData i k hik).IsPath K) {v' w' : D.Generator i k}
    {φ : D.DiscClass v' w'}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve k) φ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k)) v'.1 w'.1 φ)
    (hreg : IsRegularDisc p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 u)
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve k)) v'.1 w'.1 φ) (huO : u ∈ O)
    {E : Type*} [MetricSpace E] {f₀ : SymmetricProductSpace D.Surface D.d → E}
    (hemb : Topology.IsEmbedding f₀) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
    ∀ {j : Bool} {Ta Tb Tc Td : Set (SymmetricProductSpace D.Surface D.d)}
      {x y z v w : SymmetricProductSpace D.Surface D.d}
      {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {J : RectangleFields D.Surface D.d} {h c₀ ρ R : ℝ}
      {Φ : Bool → (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
      {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
      {V : Bool → Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
      {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
      {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {m : Bool → ℕ}
      {P : ∀ k, Punctured.PuncturedPiece (CR.realSubspace D.d) (hC k) p (Fin (m k) → ℝ)}
      {p₀ : ℝ × ℝ} {ℓ : (Fin D.d → ℂ) →L[ℝ] ℝ},
      IsVertexData j Ta Tb Tc Td x y z v w q u J K h c₀ ρ R Φ Ψ V W P p₀ ℓ →
      IsDiscChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k)) v'.1 w'.1 (Φ !j) (Ψ !j)
        (V !j) (W !j) ρ R →
      ∃ N₀ : ℝ, ∀ n ≥ N₀, ∀ f : ℝ × ℝ → Fin D.d → ℂ,
        EqOn f (fun a => middleCutoff n a.2 • Punctured.rep (P !j).sol a) HeegaardFloer.strip →
        ∀ R', n + 1 < R' → R + 1 ≤ R' →
        ∀ (k₁ k₂ : ℤ) (Γ : ℝ × ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) (M : ℝ),
        let r := stillRep (memberRep (Φ !j) (fun _ => K) f) R'
        IsGauge (shiftAngle G k₁) r v'.1 w'.1 k₂ Γ →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → M ≤ |t| → M ≤ |t'| → Γ (s, t) = Γ (s, t')) →
        ∃ (L₂ : ℝ → Punctured.PuncturedSections D.d
            (Punctured.isSpaced_empty : IsSpaced (∅ : Finset ℝ)) 4 →L[ℝ]
            Lp (Fin D.d → ℂ) 4 (puncturedMeasure (∅ : Finset ℝ)))
          (o₂ : ℝ → HeegaardFloer.StripBorder D.d → ℤ),
          ((∃ Mb, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ interior HeegaardFloer.strip,
              ‖lead (gaugedRep r K Γ) (Scaling.scaledPath (fun _ _ => τ) K) a‖ ≤ Mb) ∧
            (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn
              (lead (gaugedRep r K Γ) (Scaling.scaledPath (fun _ _ => τ) K))
              (interior HeegaardFloer.strip)) ∧
            ContinuousOn (gaugedRep r K Γ).potential (interior HeegaardFloer.strip)) ∧
          (∀ τ ∈ Icc (0 : ℝ) 1, IsLeadMap (lead (gaugedRep r K Γ)
            (Scaling.scaledPath (fun _ _ => τ) K)) (gaugedRep r K Γ).potential (L₂ τ)) ∧
          (∀ τ ∈ Icc (0 : ℝ) 1, (spacedStripRealisation two_lt_four four_ne_top).Realises
            (scalingOperator (gaugedRep r K Γ) K τ) (L₂ τ) ∧ IsFredholm (L₂ τ)) ∧
          ContinuousOn L₂ (Icc 0 1) ∧ L₂ 0 = spacedStripMap (gaugedRep r K Γ).potential ∧
          IsPotential (shiftEnd k₁ (G.angle v'.1)) (shiftEnd k₂ (shiftEnd k₁ (G.angle w'.1)))
            (gaugedRep r K Γ).potential ∧
          IsPathSign (sectionSubmodule D.d) (targetSubmodule D.d) (stripForms D.d)
            (scalingOperator (gaugedRep r K Γ) K) o₂ ∧
          (∀ g : HeegaardFloer.StripBorder D.d,
            g.IsFraming (scalingOperator (gaugedRep r K Γ) K 0)
              (sectionSubmodule D.d : Set (ℝ × ℝ → Fin D.d → ℂ)) (targetSubmodule D.d)
              (stripForms D.d) →
            IsModelFraming g (gaugedRep r K Γ).potential ∧ o₂ 0 g =
              sgn (shiftEnd k₁ (G.angle v'.1)) (shiftEnd k₂ (shiftEnd k₁ (G.angle w'.1)))
                (gaugedRep r K Γ).potential g) ∧
          (evalBorder p₀ (ℓ.comp (Γ p₀))).IsFraming (scalingOperator (gaugedRep r K Γ) K 1)
            (sectionSubmodule D.d : Set (ℝ × ℝ → Fin D.d → ℂ)) (targetSubmodule D.d)
            (stripForms D.d) ∧
          o₂ 1 (evalBorder p₀ (ℓ.comp (Γ p₀))) =
            (bif j then -1 else 1) * (orientationOfSigns hsys hins hG
              fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i k hik) hJ :
              CoherentOrientation {Q : D.PathOn | (Δ.pairData i k hik).IsPath Q}
                (torus (range ∘ D.curve i)) (torus (range ∘ D.curve k))).diskSign
              (x := v') (y := w') K φ O := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace f₀
  intro j Ta Tb Tc Td x y z v w q J h c₀ ρ R Φ Ψ V W C hC m P p₀ ℓ H hc
  obtain ⟨N₀, hN₀⟩ := exists_cut_disc_sign_of_isRegularDisc Δ hik hp hp'
    (𝒥 := {Q : D.PathOn | (Δ.pairData i k hik).IsPath Q}) (fun _ h => h) hG
    (orientationOfSigns hsys hins hG
      fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i k hik) hJ)
    hK hμ hu hreg hO huO hemb H hc 1 one_pos
  refine ⟨N₀, fun n hn f hf R' h₁ h₂ k₁ k₂ Γ M => ?_⟩
  intro r hΓ hst
  obtain ⟨-, -, -, -, -, -, -, hat⟩ := hN₀ n hn f hf
  obtain ⟨hover, hfr, hsign⟩ := hat R' h₁ h₂
  obtain ⟨L₂, o₂, h₁', h₂', h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := exists_discData k₁ hG hover
    (FarFloer.Signs.isTamedPath_of_isPath (A := Δ.pairData i k hik) hK) hsys hΓ hst
    ⟨Ioo_subset_Icc_self H.point, mem_univ _⟩ hfr
  exact ⟨L₂, o₂, h₁', h₂', h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀.trans hsign⟩

end FloerTheory.RectangleSigns

end
