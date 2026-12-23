/-
The sum formula for turns in the total space with a dot.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootMarks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DottedJets
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Conjugation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CornerDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotHeights
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalTurns

/-!
# Turns over the bigon with a dot in the total space

The discs of the total space over translates of the bigon without pole and with a dot lie over the
manifold, and so they are regular.  The resultant of the first row has simple zeros along them, for
generic structures.  So almost every height of the segment is regular.

## Main results

* `SymplecticKhovanov.eventually_totalDot_iff`: near the corners the dot is a slope of the manifold.
* `SymplecticKhovanov.IsPoleTarget.ae_hasRegularDotTurns`: **almost every height is regular**.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer MeasureTheory Metric SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open FurtherProofs.SeidelSmith
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- The regularity of the discs with a dot depends on the poles only, not on their function. -/
theorem SeidelSmith.HasRegularDotTurns.congr_poles {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ENNReal} [Fact (1 ≤ p)]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
    {Tα Tβ : Set (X × PlanePair)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {deg : X × PlanePair → ℤ}
    {O : Set X} {f g : X → ℂ} {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
    {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
    (h : HasRegularDotTurns p o A deg O f E s₀ s₁ τ b b' H c)
    (hfg : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∈ O ∧ g x = 0) :
    HasRegularDotTurns p o A deg O g E s₀ s₁ τ b b' H c := by
  have h1 : movedPlainSections O g = movedPlainSections O f := by
    simp only [movedPlainSections, hfg]
  have h2 : cornerDiscs O g = cornerDiscs O f := by
    simp only [cornerDiscs, hfg]
  exact {
    mem_fibre := fun q hq hq' => h.mem_fibre q hq (mt (hfg _).1 hq')
    surjective_form := h.surjective_form
    isRegularAt := h1 ▸ h2 ▸ h.isRegularAt
    re_pos := h1 ▸ h.re_pos
    ne_zero := h1 ▸ h.ne_zero
    exists_hasMovingHitSign := h1 ▸ h.exists_hasMovingHitSign
    eq_zero := h.eq_zero }

namespace SymplecticKhovanov

/-- **Near the corners of the bigon** the dot is a condition on the slopes of the manifold. -/
theorem eventually_totalDot_iff {d N : ℕ} {M X : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X}
    {v : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ a b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a b)
    (hj : IsChartExtension (Fin d → ℂ) j) (c : ℂ) (b : Bool × Bool) :
    ∀ᶠ ζ in 𝓝 (corners b), ∀ m : M × (Fin N → ℂ),
      ((Prod.map j id m, ζ) ∈ (totalDot hv hj N c).source ↔ m.1 ∈ (lineCondition v hv).source) ∧
        (m.1 ∈ (lineCondition v hv).source → (totalDot hv hj N c).toFun (Prod.map j id m, ζ) - 0 =
          (lineCondition v hv).toFun m.1 - c) := by
  have hi := (isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) (isChartExtension_prodMap
    (n := N) (B := Fin N → ℂ) hj)).isOpenEmbedding.injective
  filter_upwards [eventually_dotAngle_eq_zero b] with ζ hζ m
  exact ⟨(hi.mem_set_image (a := (m, ζ))).trans
    (mem_source_turningLine_iff (v := fun p : M × (Fin N → ℂ) => v p.1) _ hζ), fun hm =>
      (sub_zero _).trans ((hi.extend_apply _ _ (m, ζ)).trans
        (toFun_turningLine (v := fun p : M × (Fin N → ℂ) => v p.1) _ hζ hm))⟩

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X] [T2Space X]
  [SecondCountableTopology X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
  {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
  (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg) (hμ : Injective μ)
  {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
  (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
    (restrictPath (Prod.map (Prod.map j id) id) A))
include h hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD hα hβ hA hAC

/-- **Almost every height of the segment is regular** for the discs without pole and with a dot, if
the slope of the dot is regular over the corners of the bigon, the dot is cut out transversally at
the discs that leave the region of rest, and the zeros of the resultant along them are simple. -/
theorem ae_hasRegularDotTurns {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r)
    {E : (X × (Fin N → ℂ)) × PlanePair → ℂ} (hE : E = fun q => coeffResultant (r q.1.1))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair))}
    (h𝒥 : ∀ B, IsTamedPath Tα Tβ B → B ∈ 𝒥) {o : CoherentOrientation 𝒥 Tα Tβ} {s₀ s₁ : ℝ}
    (h0 : 0 < s₀) (h1 : s₁ < 1) {I : Set ℝ} (hI : IsOpen I)
    (hI' : ∀ τ ∈ I, |τ| ≤ 1 / 8 ∧ ∀ s ∈ Icc s₀ s₁, s + τ * Complex.I ∈ middleStrip)
    {a : Fin (2 * n)} (hv : ∀ b b', ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue μ (ι x) a b b') {z : ℂ}
    {H : PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hH : H = totalDot hv h.isChartExtension N z)
    (hz : (((lineCondition _ hv).comap (d := 2 * n + N) (contMDiff_fst.comp
      contMDiff_ofJoined)).comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue 4
        (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
          (restrictPath (Prod.map (Prod.map j id) id) A) z)
    (hreg : ∀ x y w, IsDiscBetween Tα Tβ A x y w → (∃ ζ, (w ζ).2 ∉ restRegion) → w ∈ H.discs 0 →
      H.IsRegularAt 4 Tα Tβ A x y w)
    (hsimple : HasSimpleDottedHits (d := 2 * n + N) A Tα Tβ (hitRegion N j) E H) {b b' : ℂ} :
    ∀ᵐ τ : ℝ, τ ∈ I → ∀ c : ℂ, c ≠ 0 →
      (∀ x y w, IsDiscBetween Tα Tβ A x y w → w ∈ H.discs 0 ∩ movedPlainSections U (c • f) →
        D x - D y ≤ 3 → 0 < (planeForm E (stripForm w) ⟨s₀, τ - bigonTime w⟩ / b).re ∧
          0 < (planeForm E (stripForm w) ⟨s₁, τ - bigonTime w⟩ / b').re) →
      HasRegularDotTurns 4 o A D U (c • f) E s₀ s₁ τ b b' H 0 := by
  have hj := h.isChartExtension
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have hp : (2 : ENNReal) < 4 := by norm_num
  have hp' : (4 : ENNReal) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath hj (fun ζ => hJ (bend ζ)) hA
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image hj.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image hj
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  have hX : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N) → ℂ)
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath (h.isAlmostComplexPath_complexStructurePath hι hκ)
      ComplexStructurePath.isAlmostComplexPath_smul_I
  have hS (x) : rootValue μ (ι x) a ∈ singularMatrices :=
    rootValue_mem hμ (hY ▸ mem_range_self x) a
  have hconj := fun x T => (exists_derivAt_rootValue_eq (Nat.one_le_iff_ne_zero.2 hn) hι hμ hY x
    T).imp fun v hv => hv a
  have hpole {c : ℂ} (hc : c ≠ 0) := h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc
  have hpole' (p) : p ∈ U ∧ f p = 0 ↔ p.1 ∉ range j := one_smul ℂ f ▸ hpole one_ne_zero p
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ (hjN.isStraightPair_image hP.isStraightPair)
    hcl hcl' (by
      rw [← image_inter hjN.isOpenEmbedding.injective]
      exact hP.finite_inter.image _)
  subst hα hβ
  have : Finite ↥(restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)) ∩
      movingSet (fun _ => id) (Prod.map j id '' V)) := inter_comm _ _ ▸ T.finite_inter
  have hindex {x y w} (hw : IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y w)
      (hw0 : ∀ ζ, ¬((w ζ).1 ∈ U ∧ f (w ζ).1 = 0)) := h.exists_index_of_forall_notMem hn hY hZ hf hU
    hκ hJ hP hD rfl rfl hA hw one_ne_zero hAC ((one_smul ℂ f).symm ▸ hw0)
  refine (SeidelSmith.ae_hasRegularDotTurns (o := o) (H := H) (c := 0) (E := E) (b := b) (b' := b')
    (deg := D) hA hpf hUO ?_ hp hp' T.isClosed_one T.isClosed_zero hT hAt hF h𝒥
      (hE ▸ hr.contMDiff_coeffResultant hn) h0 h1 ?_ ?_ ?_ hI ?_).mono fun τ hτ hτI c hc hre =>
        (hτ hτI (fun {x y w} hw hwH hxy => hre x y w hw ⟨hwH.1, hwH.2.1, fun ζ hζ =>
          hwH.2.2 ζ ((hpole' _).2 ((hpole hc _).1 hζ))⟩ hxy) ?_).congr_poles fun x =>
            (hpole' x).trans (hpole hc x).symm
  · exact one_smul ℂ f ▸ h.notMem_zeros_of_mem_union hn hY hZ hf hU one_ne_zero
  · exact fun q hq hq' => hH ▸ mem_fibre_totalDot_of_mem_closure hv hj hS (hH ▸ hq)
      (not_not.1 (mt (hpole' q.1).2 hq'))
  · subst hH
    exact fun q hq w => (exists_form_totalDot_eq hv hj hS hconj hq w).elim fun v hv => ⟨_, hv⟩
  · rintro x y w hw ⟨hwH, hwP⟩
    have hw0 : ∀ ζ, ¬((w ζ).1 ∈ U ∧ f (w ζ).1 = 0) := hwP.elim And.right fun h => h.2
    refine ⟨(hindex hw hw0).imp fun m hm => ⟨hm.1, hm.2.1⟩, ?_⟩
    obtain ⟨⟨θ, hθ⟩, -⟩ | hwP := hwP
    · exact hreg x y w hw hθ.exists_notMem_restRegion hwH
    · subst hH
      exact (hAC.isRegularAt_corner hjN hP.isStraightPair hAt hX hp hp' (O := U) (f := f)
        (fun x hx => (hpole' x).2 fun ⟨m, hm⟩ => hx ⟨(m, x.2), Prod.ext hm rfl⟩) hz
          (fun b => eventually_totalDot_iff hv hj z (true, b)) hw ⟨hwH, hwP⟩).2
  · rintro x y w hw ⟨hwH, ⟨θ, hθ⟩, hwP⟩ hxy q hq hqI hq0
    obtain ⟨m, hm, hr, -⟩ := hindex hw hwP
    have hq1 : q.re ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_le hq.1, hq.2.trans_lt h1⟩
    refine hsimple.deriv_ne_zero hw hθ.exists_notMem_restRegion hwH m (by omega) hr q hq1
      (mem_hitRegion hθ hq1 ?_ (not_not.1 (mt (hpole' _).2 ?_))) hq0
    · convert (hI' _ (hθ.bigonTime_eq ▸ hqI)).2 q.re hq using 1
      apply Complex.ext <;> simp
    · exact StripPath.stripArc_eq_stripForm w q.im ⟨q.re, Ioo_subset_Icc_self hq1⟩ ▸ hwP _
  · intro q hq hq'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    subst hH hE
    exact hr.derivAt_eq_zero_of_form_totalDot hv hj hι hS hq ⟨by norm_num, mem_univ _⟩ (hI' τ hτI).1
      hq'

end IsPoleTarget

end SymplecticKhovanov
