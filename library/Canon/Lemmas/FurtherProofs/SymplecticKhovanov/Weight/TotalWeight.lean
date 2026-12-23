/-
The weight of a pair from regular discs in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CornerFinite
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedFrames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.StillComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.WeightFormula

/-!
# The weight of a pair

The systems of orientations over the corners of the bigon and the map of the rigid discs over it
come from one system of orientations on the total space.  With the map of `WeightFormula` they make
up a weight, if the dots on the total space are those of the manifold over the corners.

## Main results

* `SeidelSmith.IsComparison.exists_isWeight`: the weight.
-/

open Set Metric HeegaardFloer Function FloerAnalysis MeasureTheory SymplecticKhovanov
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

/-- **The weight of a pair** from regular discs in the total space. -/
theorem IsComparison.exists_isWeight (F : Type*) [Field F]
    (hA : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j)
    (hD : ∀ x ζ, D (j x, ζ) = suspendedDegree (fun _ => deg) (x, ζ))
    (hrange : ∀ x y u, D x - D y = 1 →
      IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u →
        {v | IsTranslate u v} ∈ rigidStrips A (restingSet (j '' L))
          (movingSet (fun _ => id) (j '' V)) x y → ∀ z, (u z).1 ∈ range j)
    {A₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ0 : J 0 = A₀) (hJ1 : J 1 = A₀)
    {Φ : FramedTori (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V)}
    (hΦ : Φ.ExtendsLocally)
    {o : CoherentOrientation
      {K | IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) K}
      (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V))} [Finite ↥(L ∩ V)]
    {S : Type*} [PartialOrder S] {st : M → S}
    (hst : ∀ x y u, IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A
      (Prod.map j id x) (Prod.map j id y) u → st y.1 ≤ st x.1) {I : S → Type*}
    {e : (Σ s, I s) ≃ ↥(L ∩ V)} (he : ∀ x, st (e x).1 = x.1)
    -- the suspension and the poles
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O' : Set (X × PlanePair)} {O : Set X} {f : X → ℂ}
    (hAs : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O') (hOj : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∉ range j)
    -- regularity
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed (restingSet (j '' L)))
    (hβ : IsClosed (movingSet (fun _ => id) (j '' V)))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)))
    (hJ : IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A)
    {τ δ s₀ s₁ : ℝ} {E : X × PlanePair → ℂ} {β β' : ℂ} {κ : Type*}
    {H : κ → PointCondition (d + (1 + 1)) (X × PlanePair)} {c : κ → ℂ}
    (hs : HasRegularSections p A (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) D O f τ δ
      s₀ s₁)
    (ht : HasRegularTurns p o A D O f E s₀ s₁ τ β β')
    (hsH : ∀ q, HasRegularDots p A (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) D O f τ
      δ s₀ s₁ (H q) (c q))
    (htH : ∀ q, HasRegularDotTurns p o A D O f E s₀ s₁ τ β β' (H q) (c q))
    -- the dots of the manifold
    {H₀ : κ → PointCondition d M} {c₀ : κ → ℂ} (hH₀ : ∀ q, IsClosed ((H₀ q).fibre (c₀ q)))
    (hc₀ : ∀ q, ((H₀ q).comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue p
      (restingSet L) (movingSet (fun _ => id) V) (restrictPath (Prod.map j id) A) (c₀ q))
    (hH : ∀ q b m, (j m, corners (true, b)) ∈ (H q).source ↔ m ∈ (H₀ q).source)
    (hHc : ∀ q b, ∀ m ∈ (H₀ q).source,
      (H q).toFun (j m, corners (true, b)) - c q = (H₀ q).toFun m - c₀ q)
    -- compactness
    {W : Type*} [MetricSpace W] {g : X × PlanePair → W} (hg : Topology.IsEmbedding g)
    (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (h0' : s₀ < 1 / 2)
    (h1' : 1 / 2 < s₁) (h1 : s₁ < 1)
    (hc : ∀ x ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V),
      ∀ z ∈ restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V),
        HasChains (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A g x z
          ((movedSections O f τ (Icc s₀ s₁ ×ˢ Ici δ) ∪ movedPlainSections O f) ∩
            {u | IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x z u}))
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
    ∃ (o₀ o₁ : CoherentOrientation {A₀} L V) (φ b : Module.End F (↥(L ∩ V) →₀ F)) (w : F), w ≠ 0 ∧
      IsWeight e (fun x => deg x) (signedDifferential F o₀ A₀) (signedDifferential F o₁ A₀)
        (fun q => (H₀ q).dot F o₀ A₀ (c₀ q)) (fun q => (H₀ q).dot F o₁ A₀ (c₀ q)) φ b w := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hi := hj.isOpenEmbedding.injective
  let i : C(M × PlanePair, X × PlanePair) := ⟨Prod.map j id, hj'.isOpenEmbedding.continuous⟩
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ : FramedTori (d := d + (1 + 1)) (restingSet (j '' L))
      (movingSet (fun _ => id) (j '' V)), Φ.ExtendsLocally := by
    rw [← image_restingSet, ← image_movingSet]
    exact IsChartExtension.exists_framedTori (j := i) hj' hΦ
  have hX := IsChartExtension.isCrossedSection (j := i) (J := A) hj'
    hj'.intertwinesPaths_restrictPath (image_restingSet (j := j) (L := L))
      (image_movingSet (V := V))
  obtain ⟨o', ho⟩ := hX.exists_isRestriction hJ hJ.1 o
  obtain ⟨U, hBs, hU⟩ := hA.exists_isSuspension
  obtain ⟨W', _, _, _, g', θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  have hstrips := fun p hp q hq => hconf.finite_rigidStrips_of_hasIndices hA.hasIndices
    hconf.tamedPath.complex.1 (x := p) (y := q) hp hq
  have hend (r : ℝ) : (fun _ : ℝ => (id : M → M)) r '' V = V := image_id _
  obtain ⟨o₀, ho₀⟩ := hBs.exists_isCornerSystem hU hA.hasIndices hstrips (mem_singleton _) o'
    (b := (true, true)) (r := 0) (by simp [bend_corners]) hJ0 (hend 0)
      (hend 0 ▸ hJ0 ▸ hA.hasIndices_start)
  obtain ⟨o₁, ho₁⟩ := hBs.exists_isCornerSystem hU hA.hasIndices hstrips (mem_singleton _) o'
    (b := (true, false)) (r := 1) (by simp [bend_corners]) hJ1 (hend 1)
      (hend 1 ▸ hJ1 ▸ hA.hasIndices_end)
  let φ : Module.End F (↥(L ∩ V) →₀ F) := cornerMap j L V F (true, false) (true, true)
    fun x y => o.signedCount A x y fun _ => D x - D y = 1
  have hφ : IsEdgeMap o' (restrictPath (Prod.map j id) A) φ := fun x y hx hy =>
    (countMap_single_apply _ _ _).trans (congrArg Int.cast
      (hA.signedCount_cornerPoint hJ.1 hj hD hrange hJ (i := i) rfl ho _ _ x y hx hy))
  have hfin : Finite ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V)) :=
    Finite.of_surjective (fun t : (Bool × Bool) × ↥(L ∩ V) => cornerPoint j L V t.1 t.2) fun p => by
      obtain ⟨b, x, rfl⟩ := exists_cornerPoint hi p
      exact ⟨(b, x), rfl⟩
  have := Fintype.ofFinite ↥(restingSet (j '' L) ∩ movingSet (fun _ => id) (j '' V))
  have hL : ∀ q ∈ restingSet (j '' L) ∪ movingSet (fun _ => id) (j '' V),
      ¬(q.1 ∈ O ∧ f q.1 = 0) := by
    refine fun q hq h => (hOj _).1 h ?_
    obtain h | ⟨-, -, h⟩ := hq
    · exact image_subset_range _ _ h.1
    · exact image_subset_range _ _ (image_id (j '' V) ▸ h)
  have hdot (q x y) := hA.finite_signedDiscs_cornerDiscs hj hp hp' hJ.1 o (fun x hx => (hOj x).2 hx)
    (hH₀ q) (hc₀ q) (hHc q) (hH q) x y
  have hχ (q : κ) {b : Bool} {o₁ : CoherentOrientation {A₀} L V}
      (h₁ : IsCornerSystem o' (restrictPath (Prod.map j id) A) (true, b) o₁) :
      cornerMap j L V F (true, b) (true, b)
        (cutCount o A (H q).conditions ((H q).discs (c q) ∩ cornerDiscs O f)) =
          (H₀ q).dot F o₁ A₀ (c₀ q) := by
    refine hA.cornerMap_cutCount hj hJ hp hp' hα hβ hT hJ hΦ' (i := i) rfl ho F h₁ (hH₀ q) (hc₀ q)
      (hH q b) (hHc q b) (fun x y u hu => ?_) fun x y φ u hu => .of_forall fun v => rfl
    obtain ⟨w, v₀, v₁, rfl, h₂, h₃⟩ := hAs.exists_prodMk hu
    obtain rfl := disc_corner_self (c := true) h₂
    obtain rfl := disc_corner_self (c := b) h₃
    exact ⟨fun h => ⟨fun z => not_not.1 fun hz => h.2.2 z ((hOj _).2 hz), h.1⟩,
      fun h => ⟨h.2, ⟨b, fun _ => rfl⟩, fun z hz => (hOj _).1 hz (h.1 z)⟩⟩
  obtain ⟨B, hB, hBe, hBH⟩ := hA.exists_weight_of_regular hj hD hrange (fun _ => id) (i := i) rfl ho
    F ho₀ ho₁ (st := st) (fun x y u hu => hst (x, _) (y, _) u hu) hAs hf hO hL hp hp' hα hβ hT hJ
      hΦ' hs ht hsH htH hg hE h0 h0' h1' h1 hc hdot hδ hδH
  exact ⟨o₀, o₁, φ, B, -1, neg_ne_zero.2 one_ne_zero, hφ.isWeight hA (mem_singleton _) hΦ ho₀ ho₁
    (fun x y u hu => hst x y _ (hX.isDiscBetween_comp hu)) he hH₀ hp hp' hc₀ hB hBe fun q => by
      rw [← hχ q ho₀, ← hχ q ho₁]
      exact hBH q⟩

end SeidelSmith
