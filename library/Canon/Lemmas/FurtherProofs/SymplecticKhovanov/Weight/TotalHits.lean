/-
The discs over the bigon with one pole of small residue are counted by common zeros.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.FiniteHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.NearCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlainChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalTurns

/-!
# Counting the discs with a small residue

In the total space the discs over the bigon with one pole, at a given height and with a given small
residue, are near discs without pole along which the polynomials of the first row have a common zero
at this height.  There is one such disc near each common zero, so their signed numbers agree.

## Main results

* `SeidelSmith.HasRegularTurns.finite_hits`: there are finitely many zeros.
* `SymplecticKhovanov.IsPoleTarget.eventually_cutCount_eq_hitCount`: **the signed numbers**.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer Metric Set
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff ENNReal Manifold Topology unitInterval

noncomputable section

namespace SeidelSmith

/-- The number that counts a zero with a sign is this sign. -/
theorem hasHitSign_hitSign {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {E : X → ℂ} {a : ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
    {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} (h : ∃ ε ≠ 0, HasHitSign o J φ G E a u ε) :
    hitSign o J φ G E a u ≠ 0 ∧ HasHitSign o J φ G E a u (hitSign o J φ G E a u) := by
  unfold hitSign
  split_ifs with h1 h2
  · exact ⟨one_ne_zero, h1⟩
  · exact ⟨by decide, h2⟩
  obtain ⟨ε, hε, h3⟩ := h
  obtain rfl | rfl | rfl := h3.choose_spec.2.eq_one_or
  exacts [absurd h3 h1, absurd h3 h2, absurd rfl hε]

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace HasRegularTurns

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {O : Set X}
  {f : X → ℂ} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {L₀ L₁ : Set X} {F : ℝ → X → X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
  (h : HasRegularTurns p o A deg O f E s₀ s₁ τ b b') (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
include h hp hp' hT hJ

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A disc over the bigon without pole that meets the zeros of the function lowers the degree by at
least two. -/
theorem add_two_le {x y : X × PlanePair} {w : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hw : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w) (hwP : w ∈ plainSections O f)
    {a : ℂ} (ha : a ∈ Icc s₀ s₁ ×ℂ {τ})
    (h0 : SymplecticKhovanov.planeForm E (stripForm w) a = 0) : deg y + 2 ≤ deg x := by
  obtain ⟨n, hn, hr⟩ := h.exists_index hw hwP
  obtain ⟨g, hg, -, hg'⟩ := hwP.1.exists_isRegularAt hp hp' hT hJ hw hr
  have h1 := hg'.le_index hp hp' hT hJ hw hg hr
  have h2 := mt (h.ne_zero hw hwP) fun h2 => h2 a ha h0
  omega

/-- **Finitely many zeros.**  Between two points whose degrees differ by two the discs over the
bigon without pole meet the zeros of the function on the segment finitely often. -/
theorem finite_hits {O' : Set (X × PlanePair)} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))
    (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} (hF : Φ.ExtendsLocally)
    {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
    (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (hs : s₀ < s₁)
    (h1 : s₁ < 1)
    (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
      HasChains (restingSet L₀) (movingSet F L₁) A e x z
        (plainSections O f ∩ {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))
    {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (hxz : deg x - deg z = 2) :
    {b : C(closedBall (0 : ℂ) 1, X × PlanePair) × I | b.1 ∈ plainSections O f ∧
      (b.2 : ℝ) ∈ Icc s₀ s₁ ∧ IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z b.1 ∧
        E (stripForm b.1 (b.2, τ)) = 0}.Finite := by
  have hM := fun {u} {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  refine (h.hasLimits hA hf hO hL hp hp' hT hJ he hc).finite_hits (o := o) (b := b) (b' := b') he hp
    hp' hα hβ hT hJ hF h𝒥 (hA.isCutOut_plainSections hf hO hL) (fun χ w hw => ?_) hE h0 hs h1
    (fun y y' v hv hvS ⟨a, ha, h2⟩ => h.add_two_le hp hp' hT hJ hv hvS ha h2) hxz fun χ w hw => ?_
  · obtain ⟨n, hn, hr⟩ := h.exists_index (hM.1 hw.2).1 hw.1
    obtain rfl : n = 1 + 1 := by omega
    obtain ⟨g, hg, hgv, hg'⟩ := hw.1.1.exists_isRegularAt hp hp' hT hJ (hM.1 hw.2).1 hr
    exact ⟨hr, g, ⟨hg, .of_forall fun v => (hgv v).symm⟩, hg'⟩
  · have h2 := h.re_pos (hM.1 hw.2).1 hw.1 hxz.le
    exact ⟨h2.1, h2.2, h.exists_hasHitSign hxz w hw⟩

end HasRegularTurns

end SeidelSmith

namespace SymplecticKhovanov.IsPoleTarget

open SeidelSmith FurtherProofs.SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i)
  (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
  [T2Space X] {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
  (hμ : Injective μ) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
  [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X]
  (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc 4 A Tα Tβ x y u)
include hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD hα hβ hA hreg

/-- **The discs over the bigon with one pole of small residue** are counted by the common zeros of
the first row along the discs without pole, if near the segment the structure is multiplication by
`i`. -/
theorem eventually_cutCount_eq_hitCount [SecondCountableTopology X]
    (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A)) (hKc : IsCompact K) {ρ : ℝ}
    (hρ : ∀ x y u, IsDiscBetween Tα Tβ A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ)
    (hAi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, (s, p.2) ∈ middleRegion →
      A s p = complexStructurePath (d := 2 * n + N + (1 + 1)) _ s p)
    {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r)
    {E : (X × (Fin N → ℂ)) × PlanePair → ℂ} (hE : E = fun q => coeffResultant (r q.1.1))
    {c : ℂ} (hc : c ≠ 0) {g : X × (Fin N → ℂ) → ℂ} (hg : g = c • f)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair))}
    (h𝒥 : ∀ B, IsTamedPath Tα Tβ B → B ∈ 𝒥) {o : CoherentOrientation 𝒥 Tα Tβ} {s₀ s₁ τ : ℝ}
    (h0 : 0 < s₀) (h01 : s₀ < s₁) (h1 : s₁ < 1) (hτ0 : τ ≠ 0)
    (hτ : ∀ s ∈ Icc s₀ s₁, s + τ * Complex.I ∈ middleStrip) {b b' : ℂ}
    (ht : HasRegularTurns 4 o A D U g E s₀ s₁ τ b b') :
    ∀ᶠ δ in 𝓝[>] 0, cutCount o A (fun u => Fin.append (sectionConditions U g τ u) fun _ : Fin 1 =>
        sectionResidue U g u) (bigonSections U g τ (Ioo s₀ s₁ ×ˢ {δ})) =
      hitCount o A (fun u => ![bigonTime u]) (plainSections U g) E (Icc s₀ s₁ ×ℂ {τ}) := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image h.isChartExtension
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
  have hplain := fun {u} => h.mem_plainSections_iff hn hY hZ hf hU hc (u := u)
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ (hjN.isStraightPair_image hP.isStraightPair)
    hcl hcl' (by
      rw [← image_inter hjN.isOpenEmbedding.injective]
      exact hP.finite_inter.image _)
  have he := T.isClosedEmbedding.isEmbedding
  subst hg
  -- the index of the discs with one pole
  have hindex : ∀ {x y u P}, IsDiscBetween Tα Tβ A x y u → u ∈ bigonSections U (c • f) τ P →
      ∃ m : ℕ, (m : ℤ) = D x - D y + 2 ∧ IsRegularOfIndex 4 Tα Tβ A x y u m := by
    rintro x y u P hu ⟨⟨⟨a, s', r', -, hres, -⟩, -⟩, hθ⟩
    subst hf hU
    exact h.exists_isRegularOfIndex_totalSpace hn hκ hY hZ rfl hι hμ hs hP.isStraightPair
      hP.isExactSubset_snd hν hd hD hα hβ (hα ▸ hβ ▸ hAt)
      (h.isLocalDiffeomorph.isOpen_range.sdiff hK) sdiff_subset (h.compl_range_subset K) hp hp' hu
      (hreg _ _ u hu hθ.exists_notMem_restRegion) (hres.of_const_smul hc)
  subst hα hβ
  have : Finite ↥(restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)) ∩
      movingSet (fun _ => id) (Prod.map j id '' V)) := inter_comm _ _ ▸ T.finite_inter
  refine (eventually_all.2 fun x => eventually_all.2 fun y => ?_).mono fun δ h => funext₂ h
  have hM := fun {u} {φ : WhitneyClass (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (movingSet (fun _ => id) (Prod.map j id '' V)) (x : (X × (Fin N → ℂ)) × PlanePair) y} =>
      mem_moduliSpace_iff (u := u) hAt.1 x.2 y.2 (φ := φ)
  by_cases hxy : D x - D y = 2
  swap
  · refine .of_forall fun δ => (finsum_eq_zero_of_forall_eq_zero fun φ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu => by_contra fun h2 => ?_).trans
        (ht.hitCount_eq_zero hp hp' hT hAt _ hxy).symm
    obtain ⟨m, hm, hr⟩ := hindex (hM.1 hu.2).1 hu.1
    have h3 := hr.eq_of_cutSign_ne_zero hp hp' hT hAt hu.2 h2
    omega
  by_cases hc' : x.1.2 = corners (true, false) ∧ y.1.2 = corners (true, true)
  swap
  · exact .of_forall fun δ => Eq.trans (b := 0) (finsum_eq_zero_of_forall_eq_zero fun φ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu =>
        absurd (hu.1.2.eq_corners_of_isWhitneyDisk hu.2.2.1) hc')
      (finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero fun u hu =>
        absurd (hu.1.1.eq_corners_of_isWhitneyDisk hu.2.2.1) hc').symm
  obtain ⟨hx, hy⟩ := hc'
  refine SeidelSmith.eventually_cutCount_eq_hitCount hAt.1 h0.le h1.le (ht.finite_hits hp hp' hT hAt
    hA (fun r => (hpf r).const_smul hc) hUO (h.notMem_zeros_of_mem_union hn hY hZ hf hU hc)
    T.isClosed_one T.isClosed_zero hF he h𝒥
    (hE ▸ (hr.contMDiff_coeffResultant hn).mdifferentiable (by simp)) h0 h01 h1 (fun x _ z _ u hu =>
      hAC.hasChains hjN he.continuous x z u fun k => ⟨(hu k).2, fun ζ => ?_⟩) hxy) ?_ ?_
  · obtain ⟨q, hq⟩ := (hplain.1 (hu k).1).2 ζ
    exact ⟨(q, (u k ζ).1.2), Prod.ext hq rfl⟩
  · intro v hvS t hts hv h2
    have hvm := hM.2 ⟨hv, rfl⟩
    have hpos := ht.re_pos hv hvS hxy.le
    have hne : ∀ {s : ℝ} {a : ℂ}, 0 < (planeForm E (stripForm v) ⟨s, τ⟩ / a).re → (t : ℝ) ≠ s := by
      rintro _ a h3 rfl
      rw [show planeForm E (stripForm v) ⟨t, τ⟩ = 0 from h2] at h3
      simp at h3
    obtain ⟨hε, hsg⟩ := hasHitSign_hitSign
      (ht.exists_hasHitSign hxy v ⟨hvS, hvm⟩ ⟨t, τ⟩ ⟨hts, rfl⟩ h2)
    obtain ⟨e', he', hes, hed, hev⟩ := exists_value_eq_bigonTime (d := 2 * n + N)
      (hvS.1.bigonPlace_eq PointCondition.centre_mem_strip).1
    have hτc : ((t : ℝ), τ) ≠ PointCondition.centre := fun h3 => hτ0 (congrArg Prod.snd h3)
    obtain ⟨h3, D', hD', hDt, hDu⟩ := h.exists_discs_near_hit hn hY hZ hf hU hκ hK hCK hJ hO hP hμ
      hD rfl rfl hA hreg isOpen_middleRegion hAi hr hE hc rfl h𝒥 hx hy hvm (hplain.1 hvS).2
      ⟨h0.trans_le hts.1, hts.2.trans_lt h1⟩ (τ₀ := τ) (by rw [hvS.1.bigonTime_eq, add_zero])
      (planeBigon_mem_middleRegion ⟨t.2, mem_univ _⟩ (hτ t hts)) hτc h2
      (hsg.deriv_ne_zero hp hp' T.isClosed_one T.isClosed_zero hT hAt hF hvm hε) (k := 1)
      (by rw [hxy]; norm_num) he' hed (fun h3 => hτc (hes h3)) (fun u _ => (hev u).symm) hε
      hsg.hasMovingHitSign
      (Ioo_mem_nhds (hts.1.lt_of_ne (hne hpos.1).symm) (hts.2.lt_of_ne (hne hpos.2)))
    refine ⟨h3.mono fun u hu δ h4 => hu _ h4.1.1, D', fun φ hφ => ?_, hDt, fun δ u hδ hu hoff =>
      hDu δ u hδ (fun k => ⟨(hu k).2, by rw [(hu k).1.2.bigonTime_eq, hvS.1.bigonTime_eq],
        (bigonSections_mono (prod_mono_left (subset_univ _)) (hu k).1).1.1⟩) hoff⟩
    obtain ⟨-, rfl⟩ := hM.1 hφ
    filter_upwards [hD'] with δ ⟨h4, h5, φ', h6, h7, _⟩
    have h8 := (hM.1 h6).1
    have h9 : bigonTime (D' δ) = 0 := (congrFun h4 0).trans hvS.1.bigonTime_eq
    have h10 : D' δ ∈ bigonSections U (c • f) τ (Ioo s₀ s₁ ×ˢ {δ}) :=
      ⟨⟨h5, h9⟩, h9 ▸ hA.isOverBigon h8 hx hy⟩
    obtain ⟨m, hm, hr⟩ := hindex h8 h10
    obtain rfl : m = 2 + 1 + 1 := by omega
    exact ⟨φ', ⟨h10, h6⟩, h7.cutSign_eq hp hp' T.isClosed_one T.isClosed_zero hT hAt hF h6 hr⟩
  · intro δ u hδ hu
    obtain ⟨B, hB, hVB⟩ := hP.exists_isCompact
    have hdeg : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
        (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
          (∃ z z', v z ≠ v z') → D q < D p := fun p q v hv hvj hne => by
      obtain ⟨n, hn, -, hpos⟩ := h.exists_index_of_forall_notMem hn hY hZ hf hU hκ hJ hP hD rfl rfl
        hA hv hc hAC fun z h3 =>
          (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc _).1 h3 (hvj z)
      have h2 := hpos hne
      omega
    subst hf hU hE
    obtain ⟨φ, v, t, hφ, hv, hvj, hv0, hts, hvt, hoff⟩ := h.exists_tendstoOff hr hn hι hκ hY hZ hs
      hKc (fun ζ => ⟨(hJ _).1, (hJ _).2, fun s hs p hp => (hJ _).3 s hs p fun hp' =>
        hp ⟨hCK p hp', mem_univ _⟩⟩) hA (fun p hp => by
          obtain ⟨q, hq, hqp⟩ := hO p hp
          exact ⟨q.1, hCK q hq, congrArg Prod.fst hqp⟩) hP.isStraightPair hP.isExactSubset_fst
      hP.isExactSubset_snd hcl hcl' (hP.isCompact.union hB) (fun p hp => .inl hp.1)
      (fun p hp => .inr (hVB p hp)) hρ T sdiff_subset (h.compl_range_subset K) h0 h1
      (exists_isComplexAt hAi hAt.1.1 isCompact_Icc hτ) hdeg (fun p q v hv hvj hv0 s hs h2 => by
        have h3 := ht.add_two_le hp hp' hT hAt hv (hplain.2 ⟨hv0, hvj⟩) (a := ⟨s, τ⟩) ⟨hs, rfl⟩ h2
        omega) hc (tendsto_nhdsWithin_iff.1 hδ).1 (fun k => (hu k).2)
      fun k => bigonSections_mono (prod_mono_left Ioo_subset_Icc_self) (hu k).1
    exact ⟨φ, hφ, v, hplain.2 ⟨hv0, hvj⟩, t, hts, hv, hvt, hoff⟩

end SymplecticKhovanov.IsPoleTarget
