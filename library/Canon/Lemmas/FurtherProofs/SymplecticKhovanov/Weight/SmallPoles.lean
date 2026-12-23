/-
The discs over the bigon with one pole of small residue in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TargetRow

/-!
# Discs with one pole of small residue in the total space

In the total space, discs over the bigon with one pole on a segment, whose residues tend to zero,
converge off a point of the segment to a disc without poles, and there the polynomials of the first
row have a common zero.  The same holds for discs over translates of the bigon that have a dot at
their centre, if a dot on the segment is a simple common zero.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_tendstoOff`: the limit.
* `SymplecticKhovanov.IsPoleTarget.exists_tendstoOff_of_dots`: the limit of discs with a dot.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer Metric FurtherProofs.SeidelSmith
open SeidelSmith Set
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

namespace SeidelSmith

/-- Convergence off a point carries over to translates by times that converge. -/
theorem TendstoOff.translate {X : Type*} [TopologicalSpace X]
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, X)} {t : ℝ × I} {θ : ℕ → ℝ}
    {θ₀ : ℝ} (h : TendstoOff u v (StripPath.stripPoint t)) (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    TendstoOff (fun n => translate (θ n) (u n)) (translate θ₀ v)
      (StripPath.stripPoint (t.1 - θ₀, t.2)) := by
  intro K hK hb
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K' hK' U hU hv => ?_
  have hK₀ := (hK'.image continuous_subtype_val).image (diskShift θ₀).continuous
  obtain ⟨C, hC, h1, h2⟩ := exists_compact_between hK₀
    ((hU.preimage v.continuous).inter (isOpen_compl_singleton (x := StripPath.stripPoint t))) (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨by simpa [translate_eq_comp_diskShift] using hv hz, fun h0 => hb ?_⟩
      have h1 := congrArg (diskShift (-θ₀)) h0
      rw [← ContinuousMap.comp_apply, ← diskShift_add, neg_add_cancel, diskShift_zero,
        StripPath.diskShift_stripPoint, ← sub_eq_add_neg] at h1
      exact h1 ▸ z.2)
  filter_upwards [h.eventually_mapsTo hC (fun h0 => (h2 h0).2 rfl) hU fun z hz => (h2 hz).1,
    ((continuous_diskShift.tendsto θ₀).comp hθ).eventually (ContinuousMap.eventually_mapsTo
      (hK'.image continuous_subtype_val) isOpen_interior (mapsTo_iff_image_subset.2 h1))]
    with n h3 h4 z hz
  simpa [translate_eq_comp_diskShift] using h3 (interior_subset (h4 (mem_image_of_mem _ hz)))

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] [Nonempty M]
  {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X} {r : X → Fin 2 → Fin n → ℂ}
  (h : IsPoleTarget ι κ j i) (hr : IsFirstRow ι κ j i r)
  (hn : n ≠ 0) (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
  {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {s : ℝ} (hs : 0 < s)
  {C : Set M} (hC : IsCompact C)
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ ζ, IsTamedStructure (planesEmbedding s N ι) (C ×ˢ univ) (J ζ))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSheared (fun ζ => (isChartExtension_prodMap h.isChartExtension).extendPath (J ζ)) O A)
  (hO : ∀ p ∈ O, p.1.1 ∈ j '' C)
  {L V : Set (M × (Fin N → ℂ))} (hT : IsStraightPair (d := 2 * n + N) L V)
  (hL : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) L)
  (hV : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) V)
  (hLc : IsClosed (Prod.map j id '' L)) (hVc : IsClosed (Prod.map j id '' V))
  {K : Set M} (hK : IsCompact K) (hLK : ∀ p ∈ L, p.1 ∈ K) (hVK : ∀ p ∈ V, p.1 ∈ K) {ρ : ℝ}
  (hρ : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' L))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : (X × (Fin N → ℂ)) × PlanePair → W}
  (T : IsStripTarget (E := Fin (2 * n + N + (1 + 1)) → ℂ)
    (movingSet (fun _ => id) (Prod.map j id '' V)) (restingSet (Prod.map j id '' L)) e)
  {O' : Set X} (hOi : O' ⊆ range i) (hOj : (range j)ᶜ ⊆ O') {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
  (hs₁ : s₁ < 1)
  (hhol : ∃ ε > 0, ∀ s ∈ Icc s₀ s₁, ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' L))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → IsOverBigon 0 u →
      ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → dist z (s + τ * Complex.I) < ε →
        IsComplexAt (d := 2 * n + N + (1 + 1)) (stripForm u) (Complex.equivRealProdCLM z))
  {deg : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hdeg : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' L))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
      (∃ z z', v z ≠ v z') → deg q < deg p)
  {x y : (X × (Fin N → ℂ)) × PlanePair}

include h hr hn hι hκ hY hZ hs hC hJ hA hO hT hL hV hLc hVc hK hLK hVK hρ T hOi hOj hs₀ hs₁ hhol
  hdeg

/-- **Discs over the bigon with one pole whose residues tend to zero** have a limit. -/
theorem IsPoleTarget.exists_isPoleLimit {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) {u : ℕ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : ∀ k, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y (u k))
    (hp : ∀ k, u k ∈ bigonSections {p | p.1 ∈ O'}
      (c • fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) τ (Icc s₀ s₁ ×ˢ {δ k}))
    (θ : ℕ → ℝ) :
    ∃ (φ : ℕ → ℕ) (p q : (X × (Fin N → ℂ)) × PlanePair)
      (v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)) (t : I),
      StrictMono φ ∧ (t : ℝ) ∈ Icc s₀ s₁ ∧ IsOverBigon 0 v ∧
      coeffResultant (r (stripForm v (t, τ)).1.1) = 0 ∧
      IsPoleLimit (restingSet (Prod.map j id '' L)) (movingSet (fun _ => id) (Prod.map j id '' V)) A
        {p | p.1.1 ∈ range j} (fun p => r p.1.1) e deg x y (u ∘ φ) (θ ∘ φ) p q v (τ, t) := by
  have hR : Continuous (coeffResultant (n := n)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact contDiff_coeffResultant.continuous
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hji : (range j)ᶜ ⊆ range i := fun x hx =>
    (h.range_union_range.ge (mem_univ x)).resolve_left hx
  have hU := h.setOf_ne_zero hn hY hZ
  have hX := h.hasPoleCoordinates hn hι hκ hY hZ
  have hf := (h.isPoleFunction hn hκ hY hZ h.isLocalDiffeomorph.isOpen_range
    subset_rfl hji fun _ _ _ _ => rfl).1.contMDiffOn.continuousOn
  obtain ⟨ℓ, hΦ⟩ := hX.totalSpace hf N
  obtain ⟨Λ, hΛ⟩ := (hr.isPoleRow h hn hκ.1.isEmbedding.continuous hY hZ).totalSpace
    h.isLocalDiffeomorph.isOpen_range hf N
  obtain ⟨ε, hε, hhol⟩ := hhol
  obtain ⟨R, hdisc⟩ := exists_isPoleDisc h.isChartExtension hA hC hO
    (fun ζ => (hJ ζ).eq_complexStructure) hρ hX hU hK hLK hVK
  have hJt := hA.isTamedPath_extendPath hj' fun ζ => (hJ ζ).isTamedPath hι'
    (hL.inducedForm_eq_zero hι' hT.flattened_fst) (hV.inducedForm_eq_zero hι' hT.flattened_snd)
  have hθ := fun k => (hp k).2
  choose a s' r' hsr hres hg using fun k => (hp k).1.1
  have hj0 : {p : (X × (Fin N → ℂ)) × PlanePair | p ∈ {p | p.1.1 ∈ range i} →
      extend i (fun z => poleFunction n (κ z)) 0 p.1.1 ≠ 0} = {p | p.1.1 ∈ range j} := by
    rw [← hU]
    rfl
  have hdisc' : ∀ k, IsPoleDisc A (Prod.map (Prod.map (extend j ι 0) id)
      (Prod.map planeEmbedding planeEmbedding)) {p | p.1.1 ∈ range i}
        (fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) R ε ⟨s' k, τ⟩ (c * δ k)
        (u k) := by
    intro k
    have h1 : (⟨s' k, τ⟩ : ℂ) = a k := by
      rw [(hθ k).pole_eq (hres k) (hg k), sub_zero]
      exact Complex.ext (by simp) (by simp)
    have h2 : r' k = δ k := (hsr k).2
    rw [h1, ← h2]
    exact hdisc (hu k) (hθ k) (((hres k).of_const_smul hc).congr_set fun p =>
      (h.mem_and_eq_zero_iff hn hY hZ hOi hOj p.1.1).trans (h.mem_and_eq_zero_iff hn hY hZ
        subset_rfl hji p.1.1).symm) fun z hz hza => hhol (s' k) (hsr k).1 x y (u k) (hu k) (hθ k) z
          hz (by rwa [← h1, Complex.mk_eq_add_mul_I] at hza)
  obtain ⟨φ, p, q, v, t, hφ, ht, hv0, hv⟩ := hΦ.exists_isPoleLimit_sections
    (W' := SuspensionSpace (PlaneSpace (Slice n) N) × (ℝ × ℝ) × ℝ × ℝ) hΛ
    (isStraightPair_planes (hj'.isStraightPair_image hT)) T hJt (fun K hK hKU =>
      hA.exists_isExactTaming_image hj' (fun ζ => (hJ ζ).pos) hι' hT hL hV hLc hVc hK
        fun p hp => by
          obtain ⟨m, hm⟩ := hU.subset (hKU hp)
          exact ⟨(m, p.1.2), Prod.ext hm rfl⟩) R hε hs₀ hs₁ (deg := deg)
    (fun p q v hv hv0 => hdeg p q v hv fun z => hj0.subset (hv0 z)) (fun k => (hsr k).1)
    (by simpa using (Complex.continuous_ofReal.tendsto 0).comp hδ |>.const_mul c) hu hθ hdisc' θ
  rw [hj0] at hv
  refine ⟨φ, p, q, v, t, hφ, ht, hv0, ?_, hv⟩
  have h1 := hv.row_mem (Z := {w | coeffResultant w = 0}) (isClosed_eq hR continuous_const)
    fun p hp => hr.coeffResultant_eq_zero h hn hY hZ hp
  have h2 : Complex.equivRealProdCLM (StripPath.stripPair (τ, t)) = ((t : ℝ), τ) :=
    Prod.ext (StripPath.re_stripPair _) (StripPath.im_stripPair _)
  rwa [mem_ofPred_eq, planeForm, Function.comp_apply, Function.comp_apply, h2] at h1

/-- **Discs over the bigon with one pole of small residue** have a limit without poles. -/
theorem IsPoleTarget.exists_tendstoOff
    (hhit : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
        IsOverBigon 0 v → ∀ s ∈ Icc s₀ s₁, coeffResultant (r (stripForm v (s, τ)).1.1) = 0 →
          deg x - deg y ≤ deg p - deg q)
    {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {u : ℕ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : ∀ k, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y (u k))
    (hp : ∀ k, u k ∈ bigonSections {p | p.1 ∈ O'}
      (c • fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) τ (Icc s₀ s₁ ×ˢ {δ k})) :
    ∃ (φ : ℕ → ℕ) (v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)) (t : I),
      StrictMono φ ∧ IsDiscBetween (restingSet (Prod.map j id '' L))
        (movingSet (fun _ => id) (Prod.map j id '' V)) A x y v ∧ (∀ z, (v z).1.1 ∈ range j) ∧
      IsOverBigon 0 v ∧ (t : ℝ) ∈ Icc s₀ s₁ ∧ coeffResultant (r (stripForm v (t, τ)).1.1) = 0 ∧
      TendstoOff (u ∘ φ) v (StripPath.stripPoint (τ, t)) := by
  obtain ⟨φ, p, q, v, t, hφ, ht, hv0, hvt, hv⟩ := h.exists_isPoleLimit hr hn hι hκ hY hZ hs hC hJ hA
    hO hT hL hV hLc hVc hK hLK hVK hρ T hOi hOj hs₀ hs₁ hhol hdeg hc hδ hu hp fun _ => 0
  obtain ⟨rfl, rfl, hoff⟩ := hv.tendstoOff (hhit p q v hv.isDiscBetween hv.mem hv0 t ht hvt)
  exact ⟨φ, v, t, hφ, hv.isDiscBetween, hv.mem, hv0, ht, hvt, hoff⟩

/-- **Discs with a dot and one pole of small residue** have a limit with a dot and without poles.
The dots are the points of `D`, and near the middle of the segment they are those at which the first
row is in `Z`.  A disc with a common zero on the segment and a disc over a corner with a dot lower
the degree by two, a disc with both by three, and the dots of such discs are simple zeros. -/
theorem IsPoleTarget.exists_tendstoOff_of_dots {D : Set ((X × (Fin N → ℂ)) × PlanePair)}
    (hDj : ∀ p ∈ D, p.1.1 ∈ range j) (hD : ∀ p ∈ closure D, p.1.1 ∈ range j → p ∈ D)
    {Z : Set (Fin 2 → Fin n → ℂ)} (hZc : IsClosed Z) (hZ0 : ∀ w ∈ Z, coeffResultant w = 0)
    (hDZ : ∀ᶠ q in 𝓝 ((1 / 2 : ℝ), τ), ∀ m : X × (Fin N → ℂ), m.1 ∈ range j →
      ((m, rightCorner, stripForm planeBigon q) ∈ D ↔ r m.1 ∈ Z)) (hxy : deg x ≤ deg y + 3)
    (hhit : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
        IsOverBigon 0 v → ∀ s ∈ Icc s₀ s₁, coeffResultant (r (stripForm v (s, τ)).1.1) = 0 →
          deg q + 2 ≤ deg p)
    (hdot : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
        (∃ b, ∀ z, (v z).2 = corners (true, b)) → stripForm v PointCondition.centre ∈ D →
          deg q + 2 ≤ deg p)
    (hboth : ∀ p q v θ, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
        IsOverBigon θ v → stripForm v PointCondition.centre ∈ D → ∀ s ∈ Icc s₀ s₁,
          (s, τ - θ) ≠ PointCondition.centre →
            coeffResultant (r (stripForm v (s, τ - θ)).1.1) = 0 → deg q + 3 ≤ deg p)
    (hsimple : ∀ p q v, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A p q v → (∀ z, (v z).1.1 ∈ range j) →
        IsOverBigon τ v → stripForm v PointCondition.centre ∈ D → deg p ≤ deg q + 3 →
          deriv (planeForm (fun p => coeffResultant (r p.1.1)) (stripForm v)) (1 / 2) ≠ 0)
    {c : ℂ} (hc : c ≠ 0) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {u : ℕ → C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
    (hu : ∀ k, IsDiscBetween (restingSet (Prod.map j id '' L))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y (u k)) {θ : ℕ → ℝ}
    (hθ : ∀ k, IsOverBigon (θ k) (u k)) (huD : ∀ k, stripForm (u k) PointCondition.centre ∈ D)
    (hp : ∀ k, u k ∈ poleDiscs (Prod.fst ⁻¹' {p | p.1 ∈ O'})
      ((c • fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) ∘ Prod.fst) bigonPlace τ
        (Icc s₀ s₁ ×ˢ {δ k})) :
    ∃ (φ : ℕ → ℕ) (v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)) (θ₀ : ℝ) (t : I),
      StrictMono φ ∧ IsDiscBetween (restingSet (Prod.map j id '' L))
        (movingSet (fun _ => id) (Prod.map j id '' V)) A x y v ∧ (∀ z, (v z).1.1 ∈ range j) ∧
      IsOverBigon θ₀ v ∧ stripForm v PointCondition.centre ∈ D ∧ (t : ℝ) ∈ Icc s₀ s₁ ∧
      ((t : ℝ), τ - θ₀) ≠ PointCondition.centre ∧
      coeffResultant (r (stripForm v (t, τ - θ₀)).1.1) = 0 ∧
      TendstoOff (u ∘ φ) v (StripPath.stripPoint (τ - θ₀, t)) := by
  have hAc := hA.isAlmostComplexPath
  have hu0 : ∀ k, IsOverBigon 0 (translate (-θ k) (u k)) := fun k => by
    simpa using (hθ k).translate (-θ k)
  obtain ⟨φ, p, q, v, t, hφ, ht, hv0, hvt, hv⟩ := h.exists_isPoleLimit hr hn hι hκ hY hZ hs hC hJ hA
    hO hT hL hV hLc hVc hK hLK hVK hρ T hOi hOj hs₀ hs₁ hhol hdeg hc hδ
    (fun k => (hu k).translate hAc (-θ k))
    (fun k => ⟨⟨translate_mem_poleDiscs (hp k) _, (hu0 k).bigonTime_eq⟩, hu0 k⟩) θ
  have hback : ∀ k, translate (θ k) (translate (-θ k) (u k)) = u k := fun k => by
    simpa using translate_neg_translate (-θ k) (u k)
  have hmid (t : ℝ) : ((1 / 2 : ℝ), t) ∈ HeegaardFloer.strip := ⟨by norm_num, mem_univ _⟩
  have hval : ∀ {v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)},
      (∀ z, (v z).1.1 ∈ range j) → ∀ q ∈ HeegaardFloer.strip, (stripForm v q).1.1 ∈ range j :=
    fun {v} hv q hq => by
      have h1 := StripPath.stripArc_eq_stripForm v q.2 ⟨q.1, hq.1⟩
      exact h1 ▸ hv _
  -- the dot of the translates
  have hdotD : ∀ k, stripForm (translate (-θ k) (u k)) (1 / 2, θ k) ∈ D := fun k => by
    rw [Continuation.stripForm_translate _ _ (hmid _), add_neg_cancel]
    exact huD k
  obtain ⟨s, hs⟩ | ⟨hinf, p', q', v', hv', hv'j, hle, hpart⟩ := hv.exists_translate
  · have hlim : Tendsto (fun n => ((1 / 2 : ℝ), θ (φ n))) atTop (𝓝 (1 / 2, s)) :=
      tendsto_const_nhds.prodMk_nhds hs
    have hw := hv0.translate s
    have hwd := hv.isDiscBetween.translate hAc s
    have hwj : ∀ z, (translate s v z).1.1 ∈ range j := fun z => by
      rw [translate_eq_comp_diskShift]
      exact hv.mem _
    rw [zero_add] at hw
    have hvj := hval hv.mem
    have hwc : stripForm (translate s v) PointCondition.centre = stripForm v (1 / 2, s) := by
      rw [Continuation.stripForm_translate _ _ PointCondition.centre_mem_strip,
        PointCondition.centre, zero_add]
    by_cases hc : ((t : ℝ), τ) = (1 / 2, s)
    · exfalso
      obtain ⟨ht2, rfl⟩ := Prod.ext_iff.1 hc
      have htτ : StripPath.stripPair (τ, t) = ⟨1 / 2, τ⟩ :=
        Complex.ext ((StripPath.re_stripPair _).trans ht2) (StripPath.im_stripPair _)
      have hb : Tendsto (fun n => (⟨1 / 2, θ (φ n)⟩ : ℂ)) atTop (𝓝 (StripPath.stripPair (τ, t))) :=
        htτ ▸ (Complex.equivRealProdCLM.symm.continuous.tendsto (1 / 2, τ)).comp hlim
      have hZn : ∀ᶠ n in atTop, r (stripForm (translate (-θ (φ n)) (u (φ n)))
          (1 / 2, θ (φ n))).1.1 ∈ Z := by
        filter_upwards [hlim.eventually hDZ] with n hn
        refine (hn _ (hDj _ (hdotD (φ n)))).1 ?_
        have h1 := hu0 (φ n) _ (hmid (θ (φ n)))
        rw [add_zero] at h1
        rw [← h1]
        exact hdotD (φ n)
      have hvZ : r (stripForm v (1 / 2, τ)).1.1 ∈ Z := by
        have h1 := hZc.mem_of_tendsto (hv.tendsto_row hb) hZn
        rwa [htτ] at h1
      have hvD : stripForm v (1 / 2, τ) ∈ D := by
        have h1 := (hDZ.self_of_nhds _ (hvj _ (hmid τ))).2 hvZ
        have h2 := hv0 _ (hmid τ)
        rw [add_zero] at h2
        rwa [← h2] at h1
      obtain ⟨a, ha, haj⟩ := hv.exists_pole
      have h1 := hv.deriv_eq_zero (E := coeffResultant) (by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact contDiff_coeffResultant.differentiable (by simp)) ha hb (fun n h0 => haj n (by
          rw [h0]
          exact hDj _ (hdotD (φ n)))) (hZn.mono fun n hn' =>
            (hr.coeffResultant_eq_zero h hn hY hZ (haj n)).trans (hZ0 _ hn').symm)
      refine hsimple p q _ hwd hwj hw (hwc ▸ hvD) (by linarith [hv.degree_le]) ?_
      rw [htτ] at h1
      refine (Filter.EventuallyEq.deriv_eq ?_).trans ((deriv_comp_add_const (planeForm
        (coeffResultant ∘ fun p : (X × (Fin N → ℂ)) × PlanePair => r p.1.1) (stripForm v))
          (τ * Complex.I) (1 / 2)).trans ?_)
      · filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds
          (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re) (by norm_num : (1 / 2 : ℂ).re < 1))] with z hz
        have h2 := Continuation.stripForm_translate τ v (p := (z.re, z.im)) ⟨hz, mem_univ _⟩
        rw [planeForm, planeForm, Function.comp_apply, Function.comp_apply, Function.comp_apply,
          Function.comp_apply, Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_apply, h2]
        simp
      · rwa [show (1 / 2 + τ * Complex.I : ℂ) = ⟨1 / 2, τ⟩ from Complex.ext (by simp) (by simp)]
    · have h1 := (hv.tendsto _ (hmid s) (Ne.symm hc)).comp (tendsto_id.prodMk
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hmid _⟩))
      have hvD := hD _ (mem_closure_of_tendsto h1 (Eventually.of_forall fun n => hdotD _))
        (hvj _ (hmid s))
      have hvs : stripForm (translate s v) (t, τ - s) = stripForm v (t, τ) := by
        rw [Continuation.stripForm_translate _ _ ⟨t.2, mem_univ _⟩, sub_add_cancel]
      have hne : ((t : ℝ), τ - s) ≠ PointCondition.centre := fun h0 =>
        hc (Prod.ext (Prod.ext_iff.1 h0).1 (sub_eq_zero.1 (Prod.ext_iff.1 h0).2))
      have h3 := hboth p q _ s hwd hwj hw (hwc ▸ hvD) t ht hne (hvs ▸ hvt)
      obtain ⟨rfl, rfl, hoff⟩ := hv.tendstoOff (by linarith)
      refine ⟨φ, translate s v, s, t, hφ, hwd, hwj, hw, hwc ▸ hvD, ht, hne, hvs ▸ hvt, ?_⟩
      have h4 := hoff.translate hs
      simp only [Function.comp_apply, hback] at h4
      exact h4
  · exfalso
    simp only [Function.comp_apply, hback] at hpart
    have h1 := IsOverBigon.eq_corners (fun n => hθ (φ n)) hpart T.isClosedEmbedding.isInducing hinf
    have h2 := hdot p' q' v' hv' hv'j h1 (hD _ (mem_closure_of_tendsto
      ((hpart.tendsto T.isClosedEmbedding.isInducing PointCondition.centre_mem_strip).comp
        (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds,
          Eventually.of_forall fun _ => PointCondition.centre_mem_strip⟩)))
      (Eventually.of_forall fun n => huD (φ n))) (hval hv'j _ PointCondition.centre_mem_strip))
    have h3 := hhit p q v hv.isDiscBetween hv.mem hv0 t ht hvt
    linarith

end SymplecticKhovanov
