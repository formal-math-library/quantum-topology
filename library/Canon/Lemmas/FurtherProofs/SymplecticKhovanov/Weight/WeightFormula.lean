/-
The weight of the dots from regular discs over the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlainCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.WeightMatrices

/-!
# The weight from regular discs

The discs over the bigon with one pole and a residue larger than `δ`, and the turns along the discs
without pole, have the same boundary if the discs with the residue `δ` are as many as the zeros
along the discs without pole.  With a dot there is one more term, the discs over the bigon
themselves.  So the difference of the two numbers is a weight.

## Main results

* `SeidelSmith.IsComparison.exists_weight_of_regular`: the weight.
-/

open Set Metric HeegaardFloer Function FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open EmbeddedKahler (rigidStrips)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [T2Space X] [SecondCountableTopology X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : M → ℤ} {D : X × PlanePair → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}

/-- **The weight from regular discs.**  Let the discs over the bigon with one pole, without pole,
and with a dot be regular, and let those with the residue `δ` be as many as the zeros along those
without pole, also with a dot. -/
theorem IsComparison.exists_weight_of_regular
    (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j)
    (hD : ∀ x ζ, D (j x, ζ) = suspendedDegree (fun _ => deg) (x, ζ))
    (hrange : ∀ x y u, D x - D y = 1 →
      IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u →
        {v | IsTranslate u v} ∈ rigidStrips A (restingSet (j '' L))
          (movingSet (fun _ => id) (j '' V)) x y → ∀ z, (u z).1 ∈ range j)
    (h𝒥 : ∀ K, IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) K → K ∈ 𝒥)
    {o : CoherentOrientation 𝒥 (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
    {o' : CoherentOrientation {restrictPath (Prod.map j id) A} (restingSet L)
      (movingSet (fun _ => id) V)} {i : C(M × PlanePair, X × PlanePair)} (hij : ⇑i = Prod.map j id)
    {h : IsCrossedSection (trivialSplitting _) 0 i (fun _ => 0) (restrictPath (Prod.map j id) A) A
      (restingSet L) (movingSet (fun _ => id) V) (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V))} (ho : h.IsRestriction o o') [Finite ↥(L ∩ V)] (R : Type*)
    [CommRing R] [Fintype ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))]
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {o₀ : CoherentOrientation {J₀} L V} {o₁ : CoherentOrientation {J₁} L V}
    (h₀ : IsCornerSystem o' (restrictPath (Prod.map j id) A) (true, true) o₀)
    (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) (true, false) o₁)
    {S : Type*} [PartialOrder S]
    {st : M → S} (hst : ∀ x y u, IsDiscBetween (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)) A (j x, corners (true, false)) (j y, corners (true, true))
        u → st y ≤ st x)
    -- the suspension and the poles
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O' : Set (X × PlanePair)} {O : Set X} {f : X → ℂ}
    (hAs : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hL : ∀ q ∈ restingSet (j '' L) ∪ movingSet (fun _ => id) (j '' V), ¬(q.1 ∈ O ∧ f q.1 = 0))
    -- regularity
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed (restingSet (j '' L)))
    (hβ : IsClosed (movingSet (fun _ => id) (j '' V)))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)))
    (hJ : IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A)
    {Φ : FramedTori (d := d + (1 + 1)) (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))}
    (hF : Φ.ExtendsLocally) {τ δ s₀ s₁ : ℝ} {E : X × PlanePair → ℂ} {β β' : ℂ} {κ : Type*}
    {H : κ → PointCondition (d + (1 + 1)) (X × PlanePair)} {c : κ → ℂ}
    (hs : HasRegularSections p A (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) D O f τ δ
      s₀ s₁)
    (ht : HasRegularTurns p o A D O f E s₀ s₁ τ β β')
    (hsH : ∀ q, HasRegularDots p A (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) D O f τ
      δ s₀ s₁ (H q) (c q))
    (htH : ∀ q, HasRegularDotTurns p o A D O f E s₀ s₁ τ β β' (H q) (c q))
    -- compactness
    {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
    (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (h0' : s₀ < 1 / 2)
    (h1' : 1 / 2 < s₁) (h1 : s₁ < 1)
    (hc : ∀ x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V),
      ∀ z ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V),
        HasChains (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A e x z
          ((movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ movedPlainSections O f) ∩
            {u | IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x z u}))
    (hdot : ∀ q x y, Finite (SignedDiscs o A (H q).conditions
      ((H q).discs (c q) ∩ cornerDiscs O f) x y))
    -- the discs with the residue `δ` are the zeros along the discs without pole
    (hδ : ∀ x z, x.1.2 = corners (true, false) → z.1.2 = corners (true, true) →
      cutCount o A (fun u => Fin.append (sectionConditions O f τ u)
        fun _ : Fin 1 => sectionResidue O f u) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z =
      hitCount o A (fun u => ![bigonTime u]) (plainSections O f) E (Icc s₀ s₁ ×ℂ {τ}) x z)
    (hδH : ∀ q x z, x.1.2 = corners (true, false) → z.1.2 = corners (true, true) →
      cutCount o A (fun u => Fin.append (dotConditions (H q) O f τ u)
        fun _ : Fin 1 => sectionResidue O f u)
          ((H q).discs (c q) ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ {δ})) x z =
      movingHitCount o A (H q).conditions bigonTime ((H q).discs (c q) ∩ movedPlainSections O f) E
        (Icc s₀ s₁ ×ℂ {τ}) x z) :
    ∃ B : Module.End R (↥(L ∩ V) →₀ R),
      signedDifferential R o₁ J₁ ∘ₗ B + B ∘ₗ signedDifferential R o₀ J₀ = 0 ∧
      (∀ x y, B (Finsupp.single y 1) x ≠ 0 → st y ≤ st x ∧ deg x = deg y) ∧
      ∀ q, ∃ G : Module.End R (↥(L ∩ V) →₀ R),
        (∀ x y, G (Finsupp.single y 1) x ≠ 0 → st y ≤ st x ∧ deg x = deg y + 1) ∧
        B ∘ₗ cornerMap j L V R (true, true) (true, true)
              (cutCount o A (H q).conditions ((H q).discs (c q) ∩ cornerDiscs O f)) -
            cornerMap j L V R (true, false) (true, false)
              (cutCount o A (H q).conditions ((H q).discs (c q) ∩ cornerDiscs O f)) ∘ₗ B -
            (-1 : R) • cornerMap j L V R (true, false) (true, true)
                (fun x y => o.signedCount A x y fun _ => D x - D y = 1) ∘ₗ
              cornerMap j L V R (true, true) (true, true)
                (cutCount o A (H q).conditions ((H q).discs (c q) ∩ cornerDiscs O f)) =
          signedDifferential R o₁ J₁ ∘ₗ G - G ∘ₗ signedDifferential R o₀ J₀ := by
  have hor := hA.finite_signedOrbits hJ.1 hj hD hrange o
  have hc₁ (x) (hx : x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) (z)
      (hz : z ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) {S}
      (hS : S ⊆ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ movedPlainSections O f) :
      HasChains (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A e x z (S ∩
        {u | IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x z u}) :=
    fun u hu => hc x hx z hz u fun n => ⟨hS (hu n).1, (hu n).2⟩
  have h3 : bigonSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ⊆ movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) :=
    fun u hu => ⟨hu.1.1, 0, hu.2⟩
  have h4 : plainSections O f ⊆ movedPlainSections O f := fun u hu => ⟨⟨0, hu.1⟩, hu.2⟩
  have h5 (x z) (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :=
    hs.sum_signedCount_mul_add hAs hf hO hL hp hp' hα hβ hT hJ hF he h𝒥 h0 h1
      (fun x hx z hz => hc₁ x hx z hz (h3.trans subset_union_left)) hor (x := x) (z := z) hx hz
  have h6 (x z) (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :=
    ht.sum_signedCount_mul_add hAs hf hO hL hp hp' hα hβ hT hJ hF he h𝒥 hE h0 (h0'.trans h1') h1
      (fun x hx z hz => hc₁ x hx z hz (h4.trans subset_union_right)) hor (x := x) (z := z) hx hz
  have h7 (q x z) (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :=
    HasRegularDots.sum_signedCount_mul_sub hAs hf hO hL hs (hsH q) hp hp' hα hβ hT hJ hF he h𝒥 h0 h1
      (fun x hx z hz => hc₁ x hx z hz subset_union_left) hor (hdot q) (x := x) (z := z) hx hz
  have h8 (q x z) (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :=
    HasRegularDotTurns.sum_signedCount_mul_sub hAs hf hO hL ht (htH q) hp hp' hα hβ hT hJ hF he h𝒥
      hE h0 h0' h1' h1 (fun x hx z hz => hc₁ x hx z hz subset_union_right) hor (hdot q) (x := x)
      (z := z) hx hz
  have hφ (x z) (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :=
    ht.cutCount_eq_signedCount hAs hp hp' hα hβ hT hJ hF h𝒥 (x := x) (z := z) hx hz
  have hw {m : ℕ} (G : C(closedBall (0 : ℂ) 1, X × PlanePair) → Fin m → ℝ)
      (S : Set C(closedBall (0 : ℂ) 1, X × PlanePair)) :
      cutCount o A G S = weightedCount o A G S 1 :=
    funext₂ fun x z => cutCount_eq_weightedCount
  have key := hA.exists_weight hJ.1 hj hD hrange (h𝒥 A hJ) hij ho R h₀ h₁ hst
    (b := cutCount o A (sectionConditions O f τ) (bigonSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)))
    (t := turnCount o A (fun u => ![bigonTime u]) (plainSections O f) E s₀ s₁ τ β β')
    (φ := cutCount o A (fun u => ![bigonTime u]) (plainSections O f))
    (by
      rw [hw]
      refine countsOverBigon_weightedCount (fun u hu => ⟨0, hu.2⟩) (fun x y φ u hu h => ?_) 1
      have h9 := hs.add_two_eq hp hp' hT hJ (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self) hu h
      push_cast at h9
      linarith)
    (countsOverBigon_weightedCount (fun u hu => ⟨0, hu.1⟩)
      (fun x y φ u hu h => ht.sub_eq_one hp hp' hT hJ hu h) _)
    (by
      rw [hw]
      exact countsOverBigon_weightedCount (fun u hu => ⟨0, hu.1⟩)
        (fun x y φ u hu h => ht.sub_eq_one hp hp' hT hJ hu h) 1)
    (fun x z hx hz => by rw [h5 x z hx hz, h6 x z hx hz, hδ x z hx hz])
    (b' := fun q => cutCount o A (dotConditions (H q) O f τ)
      ((H q).discs (c q) ∩ movedSections O f τ (Ioo s₀ s₁ ×ˢ Ioi δ)))
    (t' := fun q => weightedCount o A (H q).conditions ((H q).discs (c q) ∩ movedPlainSections O f)
      (movingTurns E bigonTime s₀ s₁ τ β β'))
    (χ := fun q => cutCount o A (H q).conditions ((H q).discs (c q) ∩ cornerDiscs O f))
    (fun q => by
      rw [hw]
      refine countsOverBigon_weightedCount (fun u hu => hu.2.2) (fun x y φ u hu h => ?_) 1
      have h9 := (hsH q).add_two_eq hp hp' hT hJ
        (prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self) hu h
      push_cast at h9
      linarith)
    (fun q => countsOverBigon_weightedCount (fun u hu => hu.2.1) (fun x y φ u hu h =>
      (htH q).sub_eq hp hp' hT hJ ⟨⟨hu.1.1, .inl hu.1.2⟩, hu.2⟩ h) _)
    (fun q x z hx hz => by rw [h7 q x z hx hz, h8 q x z hx hz, hδH q x z hx hz])
  rwa [cornerMap_congr hφ] at key

end SeidelSmith
