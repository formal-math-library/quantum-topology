/-
The twisted surgery triangle in the order of levels and sorts.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCornerLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLeadFirst
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLeadSecond
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallZero
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieConditions
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangleExists

/-!
# The twisted triangle over a far picture

Over a far picture and inside a far gap the quadruple of a twisted system is admissible, and with
levels that have the weights of all domain relations its middle generators are ordered by level
and sort.  When each generator of the first family has its small triangle, there are generic sets
of paths near the complex structure such that prescribed paths in them, at which the corners are
cycles and their products vanish, give a twisted triangle below every bound in this order: the
small triangles and the spirals give its leading entries.  For small translations there are the
small triangles.

## Main results

* `KnotFloer.SurgeryFormula.exists_width_isSmallTriangle`: the small triangles for small
  translations.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_generic_isTwistedTriangle`:
  the triangle.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

/-- **The small triangles for small translations**: the products of small regions are counted
oddly at the complex structure. -/
theorem exists_width_isSmallTriangle [PreconnectedSpace S] {ρ : ℝ} {Gb : ℝ × ℝ → S}
    {Pl : Type*} [Finite Pl] {cP : Pl → Fin (t + 1)} {X : Pl → ℝ → ℝ}
    (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η (fun j θ => b + turnLevel q n ε j θ) γ)
    (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ Gb)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
    (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) :
    ∃ c₁ > 0, ∀ (m a : ℕ) [NeZero m] (c φ : ℝ) (δ : Circle → S)
      (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ), -c < c₁ →
      ∀ (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G)))
        (wt : Gen F.lower F.core × Fin q → ZMod m) (x : Gen F.lower (shiftedFamily F φ γ)),
        IsSmallTriangle (M := D.quadruple p (D.base_notMem Pf G)) Δ 0 1 2 x.1
          (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
          (D.generators hX hη wt (.inl x)).1 z := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨c₁, hc₁, h⟩ := exists_isSmallTriangle_far hγ hε hεq hG hX hη Pf G
  refine ⟨c₁, hc₁, fun m a _ c φ δ D hc Δ => h m a c φ δ D hc Δ ?_⟩
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) 1
  exact hasTranslateCounts_of_fredholm (by norm_num) ENNReal.ofNat_ne_top Δ (by decide) (by decide)
    (by decide) hfred hindex

/-- **The twisted triangle over a far picture at prescribed paths**, in the order of levels and
sorts, once each generator of the first family has a small triangle at its first corner: for paths
near the complex structure in some generic sets, below each bound at which the corners are cycles
and have products zero there are families and a homotopy with a twisted triangle. -/
theorem IsTwistedSystem.exists_generic_isTwistedTriangle [Fact (1 ≤ (3 : ℝ≥0∞))] [NeZero m]
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
    (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hι : Topology.IsEmbedding ι)
    (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G)))
    (I : MinusParity.SystemInputs) (hfacts : Plus.HasPlusTriangleFacts)
    {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (wt : Gen F.lower F.core × Fin q → ZMod m)
    (hsmall : ∀ x : Gen F.lower (shiftedFamily F φ γ),
      IsSmallTriangle (M := D.quadruple p (D.base_notMem Pf G)) Δ 0 1 2 x.1
        (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
        (D.generators hX hη wt (.inl x)).1 z)
    (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
    (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun i =>
      fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i)) :
    ∃ A : ∀ i j, (D.quadruple p (D.base_notMem Pf G)).Generator i j → ℚ,
      (D.quadruple p (D.base_notMem Pf G)).IsLevelSystem z A ∧
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
    ∃ R : ∀ i j : Fin 4, i < j → (D.quadruple p (D.base_notMem Pf G)).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h)) ∧
      ∀ J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x,
        (∀ i j (h : i < j),
          J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ R i j h (J i j)) →
      ∀ N : ℕ, 0 < N →
      (∀ (k : Fin q) y, discSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
        (twistedPoints F p) (J 1 2) (D.firstCorner ((k : ℕ) : ℤ)) y = 0) →
      (∀ k y, discSum (twistedValue N m) (fractionalFamily F δ) F.core (twistedPoints F p) (J 2 3)
        (θ' k) y = 0) →
      ∀ O' : Set (EndomorphismPath 𝓘(ℝ, Fin (t + 1) → ℂ) (SymmetricProductSpace S (t + 1))),
      (∀ i j, i < j → J i j ∈ O') →
      Plus.MeetsGeneric Δ O' 1 2 3 (by decide) (by decide) (by decide) (fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) => ∀ k v,
        ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
          F.core (twistedPoints F p) L' (D.firstCorner ((i : ℕ) : ℤ)) (θ' k) v = 0) →
      ∀ F₂, HoldsForGenericTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 0)
        (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 2)
        (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 3) Δ.marked Δ.nearDiagonal Δ.metric
        (J 0 2) (J 2 3) (J 0 3) F₂ →
      ∃ (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
        (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x),
        F₂ (L 0 2 3) ∧
        (∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily
          (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve i)
          (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve j)
          (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve l) Δ.marked Δ.nearDiagonal Δ.metric
          (J i j) (J j l) (J i l) τ (L i j l)) ∧
        TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
          (L 0 1 3) Jr (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) θ' ∧
        IsTwistedTriangle {j : ℤ | j < N} (D.generators hX hη wt)
          (DiscLevels.count F.lower (shiftedFamily F φ γ) p (J 0 1))
          (coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ) (twistedPoints F p)
            (J 0 2)))
          (coefficientsBetween (labelledDifferential N m F.lower F.core (twistedPoints F p) (J 0 3)
            (ι := Fin q)) wt wt)
          (coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
            (twistedPoints F p) (L 0 1 2) fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)))
          (coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core (twistedPoints F p)
            (L 0 2 3) θ') wt)
          (coefficientsInto (nullHomotopy N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
            F.core (twistedPoints F p) Jr (fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ)) θ') wt)
          (tieLevel (D.generators hX hη wt) n (A 0 2)) := by
  obtain ⟨A, hA, hrel⟩ := D.exists_levels Pf G
  obtain ⟨O₁, hO₁, h₁⟩ :=
    D.exists_meetsGeneric_first (D.base_notMem Pf G) Δ hX hη wt hsmall
  obtain ⟨O₂, hO₂, h₂⟩ := D.exists_nhds_meetsGeneric_second Pf G hX hη wt θ' hθ' Δ
  obtain ⟨R, hR, h⟩ := D.exists_generic_twistedInputs (D.base_notMem Pf G) Δ I
    (D.isAdmissible_quadruple Pf G _) hfacts
  refine ⟨A, hA, O₁ ∩ O₂, inter_mem hO₁ hO₂, R, hR,
    fun J hJ N hN hc hc' O' hO' h₃ F₂ hF₂ => ?_⟩
  obtain ⟨L, Jr, hL, hQ₁, ⟨hQ₂, hF⟩, hnn, hin⟩ := h (O' ∩ (O₁ ∩ O₂)) J
    (fun i j h => ⟨⟨hO' i j h, (hJ i j h).1⟩, (hJ i j h).2⟩) N _ θ' hc hc'
    (fun J₁ a₁ J₂ a₂ J₃ a₃ => h₁ J₁ a₁.2.1 J₂ a₂.2.1 J₃ a₃.2.1)
    (fun J₁ a₁ J₂ a₂ J₃ a₃ => h₂.and_generic Δ hF₂ J₁ a₁.2.2 J₂ a₂.2.2 J₃ a₃.2.2)
    (fun J₁ a₁ J₂ a₂ J₃ a₃ => h₃ J₁ a₁.1 J₂ a₂.1 J₃ a₃.1)
  have hlevel : ∀ x, A 0 2 (D.generators hX hη wt (.inl x)) =
      A 0 1 x + A 1 2 (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)) := fun x =>
    (hsmall x).level_eq (by decide) (by decide) hA
  have hlevel₁ : ∀ x, ∃ i : Fin q, A 0 2 (D.generators hX hη wt (.inl x)) =
      A 0 1 x + A 1 2 (D.firstCorner ((i : ℕ) : ℤ)) := fun x => ⟨_, hlevel x⟩
  have hcorner := fun i j : Fin q =>
    D.level_firstCorner_eq Pf G hι hA ((i : ℕ) : ℤ) ((j : ℕ) : ℤ)
  have hlevel₂ := D.level_spiral Pf G hX hη wt θ' hθ' hA
  obtain ⟨τ, hτ⟩ := hL 0 1 2 (by decide) (by decide)
  exact ⟨L, Jr, hF rfl rfl rfl, hL, hin, D.isTwistedTriangle_of_inputs (D.base_notMem Pf G) N hN hX
    hη wt hin hQ₂
    (D.coefficientsAt_firstMap_eq_one _ Δ hX hη wt Pf G hA hτ hι hN (fun _ => rfl) hin hQ₁ hlevel
      hcorner)
    (D.lower_first Pf G hι hX hη wt _ Δ hL hN hin hA (fun i => ⟨_, rfl⟩) hcorner hlevel₁)
    (D.first_le Pf G hι hX hη wt _ Δ hL hN hin hA (fun i => ⟨_, rfl⟩) hcorner hlevel₁)
    (D.lower_second Pf G hι hX hη wt _ Δ hL hN hin hA hθ' hlevel₂)
    (D.lower_middle Pf G hX hη wt _ Δ (fun i j h => (hJ i j h).2.1) hN hin hA hι)
    (D.middle_le Pf G hX hη wt _ Δ (fun i j h => (hJ i j h).2.1) hN hin hA)
    (D.null_le Pf G hι hX hη wt _ hnn hN hin hrel (fun i => ⟨_, rfl⟩) hθ' hcorner hlevel₁
      hlevel₂)⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
