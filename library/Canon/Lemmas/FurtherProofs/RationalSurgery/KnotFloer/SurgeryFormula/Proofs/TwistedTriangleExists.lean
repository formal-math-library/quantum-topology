/-
Generic paths and families with the inputs of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# The inputs of the twisted triangle exist

In an admissible quadruple of a twisted system there are generic sets of paths of the pairs such
that, at prescribed paths in them where the corners are cycles and near which some families in
every generic set give their products zero, families and a homotopy can be chosen with all
weighted ends, so with the inputs of the twisted counts below a bound.  Conditions on the families
of the two maps that every generic set meets, as the odd counts of the leading triangles, can be
kept.  With these inputs the leading entries and an order of the entries of multiplicity zero give
the twisted triangle whose first differential is the count of the discs of each multiplicity.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_generic_twistedInputs`: the choice.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isTwistedTriangle_of_inputs`: the triangle, from
  the leading entries and the order of the entries of multiplicity zero.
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

/-- **The inputs of the twisted triangle exist at prescribed paths**: there are generic sets of
paths of the pairs such that at paths in them where the corners are cycles some families, with the
properties `Q₁` and `Q₂` on the triples of the two maps, and some homotopy give the twisted counts
below `N` their inputs. -/
theorem IsTwistedSystem.exists_generic_twistedInputs [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
    (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
    (I : MinusParity.SystemInputs) (hadm : (D.quadruple p hp).IsAdmissible)
    (hfacts : Plus.HasPlusTriangleFacts) :
    ∃ R : ∀ i j : Fin 4, i < j → (D.quadruple p hp).PathOn → Prop,
      (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (R i j h)) ∧
      ∀ (O : Set (EndomorphismPath 𝓘(ℝ, Fin (t + 1) → ℂ) (SymmetricProductSpace S (t + 1))))
        (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x),
        (∀ i j (h : i < j),
          J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ R i j h (J i j)) →
      ∀ (N : ℕ) (θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ))
        (θ' : Fin q → Gen (fractionalFamily F δ) F.core),
      (∀ k y, discSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
        (twistedPoints F p) (J 1 2) (θ k) y = 0) →
      (∀ k y, discSum (twistedValue N m) (fractionalFamily F δ) F.core (twistedPoints F p) (J 2 3)
        (θ' k) y = 0) →
      ∀ {Q₁ Q₂ : (D.quadruple p hp).PathOn → (D.quadruple p hp).PathOn →
        (D.quadruple p hp).PathOn → (D.quadruple p hp).FamilyOn → Prop},
      Plus.MeetsGeneric Δ O 0 1 2 (by decide) (by decide) (by decide) Q₁ →
      Plus.MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide) Q₂ →
      Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) (fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) => ∀ k v,
        ∑ i, triangleSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) L' (θ i) (θ' k) v = 0) →
      ∃ (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
        (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x),
        (∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ (D.quadruple p hp).curve i)
          (range ∘ (D.quadruple p hp).curve j) (range ∘ (D.quadruple p hp).curve l) Δ.marked
          Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l)) ∧
        Q₁ (J 0 1) (J 1 2) (J 0 2) (L 0 1 2) ∧ Q₂ (J 0 2) (J 2 3) (J 0 3) (L 0 2 3) ∧
        (∀ x y u v (r : Weighted.Rectangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
            F.core Jr x y u v),
          ∀ p' : S, p' ∉ ⋃ i, ⋃ k, range (families F φ γ δ i k) →
            ∀ k, HasRectangleWinding p' r.1.1 k → 0 ≤ k) ∧
        TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
          (twistedPoints F p) (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
          (L 0 1 3) Jr θ θ' := by
  obtain ⟨R, hR, h⟩ := Plus.exists_generic_ends Δ I rfl hadm (hfacts _ Δ rfl hadm) (0 : Fin 1)
  refine ⟨R, hR, fun O J hJ N θ θ' hθ hθ' Q₁ Q₂ h₁ h₂ h₃ => ?_⟩
  obtain ⟨L, hL, ⟨hQ₁, hQ₂, hQ₃⟩, hd, ht₁, ht₂, hrects⟩ := h O J hJ h₁ h₂ h₃
  obtain ⟨Jr, hrec, hnn⟩ := hrects N
  exact ⟨L, Jr, hL, hQ₁, hQ₂, hnn, D.twistedInputs hp Δ (fun i j h => (hJ i j h).2.1) hL
    (fun j hj => hd N j hj) (ht₁ N) (ht₂ N) hrec hnn θ θ' hθ hθ' hQ₃⟩

/-- **The twisted triangle from its inputs**: an odd number of leading triangles of the second
map, a first leading entry one and entries of multiplicity zero that respect the order `A` give a
twisted triangle below `N` whose first differential is the count of the discs of each multiplicity
at the basepoint. -/
theorem IsTwistedSystem.isTwistedTriangle_of_inputs
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
    (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (N : ℕ) (hN : 0 < N)
    {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
    {θ' : Fin q → Gen (fractionalFamily F δ) F.core}
    [NeZero m] {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (wt : Gen F.lower F.core × Fin q → ZMod m)
    {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hin : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
      (twistedPoints F p) (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
      (L 0 1 3) Jr θ θ')
    (lead₂ :
      ∀ k : (Gen F.lower F.core × Fin q) × ZMod m,
        (Nat.card {r : Weighted.Triangle F.lower (fractionalFamily F δ) F.core (L 0 2 3)
            (D.generators hX hη wt (Sum.inr k)) (θ' k.1.2) k.1.1 //
          IsTriangleMultiplicity (twistedPoints F p 0) r.1.1 0 ∧ ∃ r₁ r₂,
            IsTriangleMultiplicity (twistedPoints F p 1) r.1.1 r₁ ∧
              IsTriangleMultiplicity (twistedPoints F p 2) r.1.1 r₂ ∧
                (r₂ : ZMod m) - (r₁ : ZMod m) = k.2 - wt k.1} : ZMod 2) = 1)
    {P' : Type*} [LinearOrder P'] {A : Gen F.lower (fractionalFamily F δ) → P'}
    (lead₁ : ∀ x, coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ)
          (fractionalFamily F δ) (twistedPoints F p) (L 0 1 2) θ) x
          (D.generators hX hη wt (Sum.inl x)) 0 = 1)
    (lo₁ : ∀ x x', x' ≠ x → coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ)
          (fractionalFamily F δ) (twistedPoints F p) (L 0 1 2) θ) x
          (D.generators hX hη wt (Sum.inl x')) 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inl x')) < A (D.generators hX hη wt (Sum.inl x)))
    (le₁ : ∀ x k, coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ)
          (fractionalFamily F δ) (twistedPoints F p) (L 0 1 2) θ) x
          (D.generators hX hη wt (Sum.inr k)) 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inr k)) ≤ A (D.generators hX hη wt (Sum.inl x)))
    (lo₂ : ∀ k k', k' ≠ k → coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
          (twistedPoints F p) (L 0 2 3) θ') wt (D.generators hX hη wt (Sum.inr k)) k' 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inr k')) < A (D.generators hX hη wt (Sum.inr k)))
    (lom : ∀ k x, coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ)
          (twistedPoints F p) (J 0 2)) (D.generators hX hη wt (Sum.inr k))
          (D.generators hX hη wt (Sum.inl x)) 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inl x)) < A (D.generators hX hη wt (Sum.inr k)))
    (lem : ∀ k k', coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ)
          (twistedPoints F p) (J 0 2)) (D.generators hX hη wt (Sum.inr k))
          (D.generators hX hη wt (Sum.inr k')) 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inr k')) ≤ A (D.generators hX hη wt (Sum.inr k)))
    (len : ∀ x k, coefficientsInto (nullHomotopy N m F.lower (shiftedFamily F φ γ)
          (fractionalFamily F δ) F.core (twistedPoints F p) Jr θ θ') wt x k 0 ≠ 0 →
        A (D.generators hX hη wt (Sum.inr k)) ≤ A (D.generators hX hη wt (Sum.inl x))) :
    IsTwistedTriangle {j : ℤ | j < N} (D.generators hX hη wt)
      (DiscLevels.count F.lower (shiftedFamily F φ γ) p (J 0 1))
      (coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ) (twistedPoints F p)
        (J 0 2)))
      (coefficientsBetween (labelledDifferential N m F.lower F.core (twistedPoints F p) (J 0 3)
        (ι := Fin q)) wt wt)
      (coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
        (twistedPoints F p) (L 0 1 2) θ))
      (coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core (twistedPoints F p)
        (L 0 2 3) θ') wt)
      (coefficientsInto (nullHomotopy N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
        F.core (twistedPoints F p) Jr θ θ') wt) A := by
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have hfin : ∀ i j (h : i ≠ j), Finite (Gen (families F φ γ δ i) (families F φ γ δ j)) :=
    fun i j h => ((D.quadruple p hp).pair i j h).finite_generator
  have : Fintype (Gen F.lower (shiftedFamily F φ γ)) := @Fintype.ofFinite _ (hfin 0 1 (by decide))
  have : Fintype (Gen F.lower (fractionalFamily F δ)) := @Fintype.ofFinite _ (hfin 0 2 (by decide))
  have : Fintype (Gen F.lower F.core) := @Fintype.ofFinite _ (hfin 0 3 (by decide))
  have : Fintype (Gen (shiftedFamily F φ γ) (fractionalFamily F δ)) :=
    @Fintype.ofFinite _ (hfin 1 2 (by decide))
  have : Fintype (Gen (shiftedFamily F φ γ) F.core) := @Fintype.ofFinite _ (hfin 1 3 (by decide))
  have : Fintype (Gen (fractionalFamily F δ) F.core) := @Fintype.ofFinite _ (hfin 2 3 (by decide))
  refine (hin.isTwistedTriangle lead₁ lo₁ le₁ (fun k => ?_) lo₂ lom lem len).congr_first
    (fun n hn k hk => lt_of_le_of_lt hk hn) (fun x y n hn => DiscLevels.count_of_neg x y hn)
    fun x y n hn => (hin.coefficientsAt_firstDifferential x y hn).symm
  rw [hin.coefficientsInto_secondMap wt _ k h0]
  exact lead₂ k

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
