/-
The corners of the product of the twisted surgery triangle are cycles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FlatPairCycles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallZero

/-!
# The corners are cycles

The pairs of the upper families of a twisted system are flat outside the tunnels, where the
basepoint and the two points beside the meridian lie.  So each is a flat table of lenses, and a
tuple of tops is a cycle of the twisted sums for generic paths.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.twistedPoints_mem_tunnelOutside`: the three points.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.cycle_first_second`, `cycle_second_core`: the cycles.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave topPoint)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable (IsLensPair)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [Nonempty S] [RiemannSurface S] in
/-- **The three points are marked** for two upper families: they lie off both and outside the
bands of the tunnels. -/
theorem twistedPoints_mem_tunnelOutside (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
    (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (k : Fin 3) :
    twistedPoints F p k ∈ tunnelOutside F (families F φ γ δ i) (families F φ γ δ j) := by
  have hband : ∀ x : ℝ, |x| = 1 / 4 → ∀ l : Fin 4, l ≠ 0 →
      F.band F.μ (F.s₀, x) ∉ circleSet (families F φ γ δ l) := by
    intro x hx l hl h
    fin_cases l
    · exact hl rfl
    · exact D.segment_notMem hx.le (Or.inl (Or.inr h))
    · exact D.segment_notMem hx.le (Or.inr h)
    · exact F.band_notMem_core (j := F.μ) (p := (F.s₀, x)) (hx.trans_lt (by norm_num))
        (fun h0 => by simp only at h0; rw [h0] at hx; norm_num at hx) h
  have hoff : ∀ k, ∀ l : Fin 4, l ≠ 0 → twistedPoints F p k ∉ circleSet (families F φ γ δ l) := by
    intro k l hl
    fin_cases k
    exacts [D.base_notMem Pf G l, hband _ (by norm_num) l hl, hband _ (by norm_num) l hl]
  refine ⟨fun h => h.elim (hoff k i hi) (hoff k j hj), fun r hr x hx he => ?_⟩
  have hx' : |x.2 / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have key : ∀ y : ℝ, |y| = 1 / 4 → tunnelBand F r x ≠ F.band F.μ (F.s₀, y) := fun y hy e =>
    hr (F.band_disjoint r F.μ (x.1, x.2 / 2) (F.s₀, y) (hx'.trans_lt (by norm_num))
      (hy.trans_lt (by norm_num)) e)
  fin_cases k
  exacts [Pf.strip r (x.1, x.2 / 2) (hx'.trans (by norm_num)) (Or.inl (by
      rw [show F.band r (x.1, x.2 / 2) = p from he]
      exact Pf.far.subset Pf.base_mem)),
    key _ (by norm_num) he, key _ (by norm_num) he]

section Pair

variable (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  (I : MinusParity.SystemInputs) (hadm : (D.quadruple p hp).IsAdmissible) {i j : Fin 4}
  (hij : i ≠ j) {v v' : ℝ × ℝ}
  (hW : IsWavePair F v v' (families F φ γ δ i) (families F φ γ δ j))
  (hmem : ∀ k, twistedPoints F p k ∈ tunnelOutside F (families F φ γ δ i) (families F φ γ δ j))
  (hflat : ∀ {x y : SymmetricProductSpace S (t + 1)}
    {ψ : WhitneyClass (torus (range ∘ families F φ γ δ i)) (torus (range ∘ families F φ γ δ j))
      x y} {g : S → ℤ},
    IsDomain (range ∘ families F φ γ δ i) (range ∘ families F φ γ δ j) ψ g →
    ∀ {u u' : S}, u ∈ tunnelOutside F (families F φ γ δ i) (families F φ γ δ j) →
      u' ∈ tunnelOutside F (families F φ γ δ i) (families F φ γ δ j) → g u = g u')

include hW hmem hflat I hadm

/-- **Lens paths are generic** in a flat pair of waves, in every multiplicity. -/
theorem holdsForGenericPath_isLensPair [Fact (1 ≤ (3 : ℝ≥0∞))] :
    (Δ.pairData i j hij).HoldsForGenericPath fun (J : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) => ∀ N : ℕ,
      ∃ Tb, IsWaveTable F v v' (families F φ γ δ i) (families F φ γ δ j) Tb ∧
        IsLensPair (D := (D.quadruple p hp).pair i j hij) Tb Sum.inl (baseValue N)
          (twistedPoints F p : Fin 3 → S) 0 J := by
  obtain ⟨Tb, hT⟩ := hW.exists_table
  obtain ⟨U, hU, hd, hz⟩ := holdsForGenericPath_isLensPair_of_flat Δ I rfl hadm
    (i := i) (j := j) hij (T := Tb) (e := Sum.inl) (m₀ := (0 : Fin 1))
    (w := (twistedPoints F p : Fin 3 → S))
    Sum.inl_injective hT.quarter hT.quarter_other hT.closed (fun x => hT.choice hW.family x.2)
    IsWaveTable.two_le rfl hmem (fun k => (hmem k).1)
    fun x y ψ g hg u hu u' hu' => hflat hg hu hu'
  exact ⟨U, hU, hd, fun J hJ N => ⟨Tb, hT, hz J hJ N⟩⟩

/-- **A tuple of tops of a flat pair of waves is a cycle** of the twisted sums for generic
paths. -/
theorem holdsForGenericPath_discSum_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] (N : ℕ) {κ : Type}
    (θ : κ → Gen (families F φ γ δ i) (families F φ γ δ j))
    (htop : ∀ k, ∃ f : Fin (t + 1) → S, (∀ r, f r ∈ range (families F φ γ δ i r)) ∧
      (∀ r, r ≠ F.μ → f r = topPoint (tunnelBand F) v v' r) ∧
      (θ k).1 = SymmetricProductSpace.mk f) :
    (Δ.pairData i j hij).HoldsForGenericPath fun (J' : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ k y, discSum (twistedValue N m) (families F φ γ δ i) (families F φ γ δ j)
        (twistedPoints F p) J' (θ k) y = 0 := by
  obtain ⟨Tb, hT⟩ := hW.exists_table
  obtain ⟨G₁, hG₁, hd₁, hz⟩ := holdsForGenericPath_discSum_eq_zero_of_flat Δ I rfl hadm
    (i := i) (j := j) hij (T := Tb) (e := Sum.inl) (m₀ := (0 : Fin 1))
    (w := (twistedPoints F p : Fin 3 → S))
    Sum.inl_injective hT.quarter hT.quarter_other hT.closed (fun x => hT.choice hW.family x.2)
    IsWaveTable.two_le rfl hmem (fun k => (hmem k).1)
    (fun x y ψ g hg u hu u' hu' => hflat hg hu hu') N m
  refine ⟨G₁, hG₁, hd₁, fun J hJ k y => ?_⟩
  obtain ⟨f, hf, hftop, hθ⟩ := htop k
  exact hz J hJ (θ k) (by rw [hθ]; exact hT.lowerCount_top hW.family hf hftop) y

end Pair

variable (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hι : Topology.IsEmbedding ι) (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G)))
  (I : MinusParity.SystemInputs)

include hη hι I

/-- **The first corners are cycles.** -/
theorem cycle_first_second [Fact (1 ≤ (3 : ℝ≥0∞))] (N : ℕ) :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun (J' : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ (k : Fin q) y, discSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
        (twistedPoints F p) J' (D.firstCorner ((k : ℕ) : ℤ)) y = 0 := by
  refine D.holdsForGenericPath_discSum_eq_zero (D.base_notMem Pf G) Δ I
    (D.isAdmissible_quadruple Pf G _) (i := 1) (j := 2) (by decide) D.isWavePair_first_second
    (D.twistedPoints_mem_tunnelOutside Pf G (by decide) (by decide))
    (fun hg _ _ hu hu' => D.first_second_flat hη hι hg hu hu') N
    (fun k : Fin q => D.firstCorner ((k : ℕ) : ℤ))
    fun k => ⟨_, fun r => ?_, fun r hr => update_of_ne hr _ _, D.firstCorner_eq _⟩
  rcases eq_or_ne r F.μ with rfl | hr
  · rw [update_self]
    exact ⟨cornerParam a₀ δ₀ q n m a c (k : ℕ), by
      rw [show families F φ γ δ 1 F.μ = γ from shiftedFamily_self φ γ, (D.corner_apply _).1]⟩
  · rw [update_of_ne hr]
    exact ⟨_, D.isWavePair_first_second.apply_tunnel r hr _⟩

/-- **The second corners are cycles.** -/
theorem cycle_second_core [Fact (1 ≤ (3 : ℝ≥0∞))] (N : ℕ)
    (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
    (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun i =>
      fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i)) :
    (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J' : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ k y, discSum (twistedValue N m) (fractionalFamily F δ) F.core
        (twistedPoints F p) J' (θ' k) y = 0 := by
  refine D.holdsForGenericPath_discSum_eq_zero (D.base_notMem Pf G) Δ I
    (D.isAdmissible_quadruple Pf G _) (i := 2) (j := 3) (by decide) D.isWavePair_second_core
    (D.twistedPoints_mem_tunnelOutside Pf G (by decide) (by decide))
    (fun hg _ _ hu hu' => D.second_core_flat hη hι hg hu hu') N θ'
    fun k => ⟨_, fun r => mem_range_self _, fun r hr => ?_, hθ' k⟩
  show fractionalFamily F δ r _ = _
  rw [spiralCorner, update_of_ne hr, (families_eq_wave (φ := φ) (γ := γ) hr π).2.1]
  exact tunnelBand_eq_top (by simp [wave, secondWave]) (by simp [wave, secondWave])

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

end
