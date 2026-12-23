/-
The sum formula for the discs with one pole and a dot in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDotTurns

/-!
# Discs over the bigon with one pole and a dot in the total space

In the total space of the discs with poles the discs over translates of the bigon with one pole and
a dot are regular for almost every phase and height of the pole and almost every residue, if the
dots and their limits at the poles are cut out transversally at the discs that leave the region of
rest.

## Main results

* `SymplecticKhovanov.IsPoleTarget.ae_hasRegularDots`: **all discs of the sum formula are regular.**
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer MeasureTheory Metric SeidelSmith Set
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)
open FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov.IsPoleTarget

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

/-- **The discs over translates of the bigon with one pole and a dot are regular** for almost every
phase and height of the pole and almost every residue, if all discs that leave the region of rest
are regular, the dot and its limits at the poles are cut out transversally there, and the discs that
lower the degree by at most three have no pole at the ends of the segment. -/
theorem ae_hasRegularDots (hreg : ∀ x y w, IsDiscBetween Tα Tβ A x y w →
      (∃ ζ, (w ζ).2 ∉ restRegion) → IsRegularDisc 4 A Tα Tβ x y w)
    {a : Fin (2 * n)} (hv : ∀ b b', ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue μ (ι x) a b b') {z : ℂ}
    {H : PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hH : H = totalDot hv h.isChartExtension N z)
    (hz : (((lineCondition _ hv).comap (d := 2 * n + N) (contMDiff_fst.comp
      contMDiff_ofJoined)).comap (contMDiff_fst.comp contMDiff_ofJoined)).IsRegularValue 4
        (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
          (restrictPath (Prod.map (Prod.map j id) id) A) z)
    (hHr : ∀ x y w, IsDiscBetween Tα Tβ A x y w → (∃ ζ, (w ζ).2 ∉ restRegion) → w ∈ H.discs 0 →
      H.IsRegularAt 4 Tα Tβ A x y w) {ν : Type*} [Countable ν]
    {G : ν → Fin 2 → PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hG : ∀ p ∈ closure (H.fibre 0), p.1.1 ∉ range j → ∀ q ∈ HeegaardFloer.strip, |q.2| ≤ 1 / 8 →
      p.2 = (rightCorner, stripForm planeBigon q) → ∃ k, ∀ b, p ∈ (G k b).fibre 0)
    (hGr : ∀ k x y w, IsDiscBetween Tα Tβ A x y w → (∃ ζ, (w ζ).2 ∉ restRegion) →
      (∀ b, stripForm w PointCondition.centre ∈ (G k b).fibre 0) →
        PointCondition.AreRegularAt (G k) 4 Tα Tβ A x y w) :
    ∀ᵐ c : Fin 2 → ℝ, |c 1| ≤ 1 / 8 → ∀ᵐ δ : ℝ, ∀ s₀ s₁ : ℝ,
      (∀ x y w, IsDiscBetween Tα Tβ A x y w → D x - D y ≤ 3 → w ∈ H.discs 0 ∩
        movedSections U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Icc s₀ s₁ ×ˢ Ici δ) →
          w ∈ movedSections U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Ioo s₀ s₁ ×ˢ Ici δ)) →
      HasRegularDots 4 A Tα Tβ D U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) δ s₀ s₁ H 0 := by
  have hj := h.isChartExtension
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have hp : (2 : ENNReal) < 4 := by norm_num
  have hp' : (4 : ENNReal) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath hj (fun ζ => hJ (bend ζ)) hA
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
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
  have hpole (p) : p ∈ U ∧ f p = 0 ↔ p.1 ∉ range j :=
    one_smul ℂ f ▸ h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU one_ne_zero p
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ (hjN.isStraightPair_image hP.isStraightPair)
    hcl hcl' (by
      rw [← image_inter hjN.isOpenEmbedding.injective]
      exact hP.finite_inter.image _)
  have hL := one_smul ℂ f ▸ h.notMem_zeros_of_mem_union hn hY hZ hf hU one_ne_zero
    (L := L₀ ×ˢ antidiagonal N) (V := V)
  subst hα hβ
  have : Finite ↥(restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)) ∩
      movingSet (fun _ => id) (Prod.map j id '' V)) := inter_comm _ _ ▸ T.finite_inter
  refine (hA.ae_hasRegularDots (I := {τ | |τ| ≤ 1 / 8}) (g := G) (deg := D) hpf hUO hL ?_ hp hp'
    T.isClosed_one T.isClosed_zero hT hAt hF ?_ ?_
    (fun {x y w} k hw ⟨θ, hθ⟩ => hGr k x y w hw hθ.exists_notMem_restRegion) ?_
    (fun {x y w} hw ⟨θ, hθ⟩ => hHr x y w hw hθ.exists_notMem_restRegion) ?_).mono fun c hc hcI =>
      (hc hcI).mono fun δ hδ s₀ s₁ hB => hδ s₀ s₁ fun {x y w} => hB x y w
  · subst hH
    exact fun q hq w => (exists_form_totalDot_eq hv hj hS hconj hq w).elim fun v hv => ⟨_, hv⟩
  · exact fun q hq hq' => hH ▸ mem_fibre_totalDot_of_mem_closure hv hj hS (hH ▸ hq)
      (not_not.1 (mt (hpole q.1).2 hq'))
  · exact fun τ hτ q hq hqU hqf => hG q hq ((hpole q.1).1 ⟨hqU, hqf⟩) (1 / 2, τ)
      ⟨by norm_num, mem_univ _⟩ hτ
  · rintro x y w b r hw ⟨θ, hθ⟩ hr
    subst hU
    exact h.exists_isRegularOfIndex_totalSpace hn hκ hY hZ hf hι hμ hs hP.isStraightPair
      hP.isExactSubset_snd hν hd hD rfl rfl hAt (h.isLocalDiffeomorph.isOpen_range.sdiff hK)
      sdiff_subset (h.compl_range_subset K) hp hp' hw (hreg x y w hw hθ.exists_notMem_restRegion) hr
  · subst hH hD
    exact fun {x y v} hv' hvH => hAC.isRegularAt_corner hjN hP.isStraightPair hAt hX hp hp' (O := U)
      (f := f) (fun x hx => (hpole x).2 fun ⟨m, hm⟩ => hx ⟨(m, x.2), Prod.ext hm rfl⟩) hz
        (fun b => eventually_totalDot_iff hv hj z (true, b)) hv' hvH

end SymplecticKhovanov.IsPoleTarget
