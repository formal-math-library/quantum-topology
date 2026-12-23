/-
Generic regularity of discs along which functions have zeros at a moving point.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.IndependentDifferentials
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.JetShears

/-!
# Generic regularity of discs with zeros at a moving point

Take a manifold times a pair of planes with two subsets that do not move, and structures that are
sheared over an open set which all discs meet that leave the region of rest.  For a generic one of
them the discs of this kind and the zeros of given functions along them are cut out transversally.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_isRegularAt`: the generic regularity.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- The maps of a compact space that meet a closed set form a closed set. -/
theorem isClosed_setOf_exists_mem {K α β : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace α] [TopologicalSpace β] {g : α → β} (hg : Continuous g) {C : Set β}
    (hC : IsClosed C) : IsClosed {u : C(K, α) | ∃ z, g (u z) ∈ C} := by
  refine isOpen_compl_iff.1 ?_
  convert ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := K))
    (hC.preimage hg).isOpen_compl
  ext u
  simp [MapsTo]

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {κ : Type*}

/-- The part of the region `R` where vectors along the first factor take all values of the
differentials of the functions `f i` of each order `o i`. -/
def jetRegion (R : Set (ℝ × M × PlanePair)) (f : κ → M × PlanePair → ℂ) (o : κ → ℕ) :
    Set (ℝ × M × PlanePair) :=
  {b ∈ R | ∀ (k : ℕ) (c : κ → ℂ), ∃ e ∈ verticalVectors d (1 + 1), ∀ i, o i = k →
    derivAt (E := Fin (d + (1 + 1)) → ℂ) (f i) b.2 e = c i}

/-- This part is open. -/
theorem isOpen_jetRegion [Finite κ] {R : Set (ℝ × M × PlanePair)} (hR : IsOpen R)
    {f : κ → M × PlanePair → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (f i))
    (o : κ → ℕ) : IsOpen (jetRegion (d := d) R f o) := by
  classical
  have := Fintype.ofFinite κ
  have h1 : jetRegion (d := d) R f o = R ∩ ⋂ k ∈ range o, Prod.snd ⁻¹' {x ∈ univ |
      ∀ c : {i // o i = k} → ℂ, ∃ e ∈ verticalVectors d (1 + 1), ∀ i : {i // o i = k},
        derivAt (E := Fin (d + (1 + 1)) → ℂ) (f i) x e = c i} := by
    ext b
    simp only [jetRegion, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq, mem_univ,
      true_and]
    refine and_congr_right fun _ => ⟨fun h k _ c => ?_, fun h k c => ?_⟩
    · obtain ⟨e, he, hc⟩ := h k fun i => if hi : o i = k then c ⟨i, hi⟩ else 0
      exact ⟨e, he, fun i => (hc i i.2).trans (dif_pos i.2)⟩
    · by_cases hk : k ∈ range o
      · obtain ⟨e, he, hc⟩ := h k hk fun i => c i
        exact ⟨e, he, fun i hi => hc ⟨i, hi⟩⟩
      · exact ⟨0, zero_mem _, fun i hi => (hk ⟨i, hi⟩).elim⟩
  rw [h1]
  exact hR.inter ((finite_range o).isOpen_biInter fun k _ => (isOpen_setOf_forall_exists_derivAt
    isOpen_univ (fun i : {i // o i = k} => hf i) fun z x hx v =>
      chartDeriv_mem_verticalVectors_iff hx v).preimage continuous_snd)

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {L V : Set M}
  {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × PlanePair)}
  {A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V))
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
    (complexStructurePath (d := d + (1 + 1)) (M × PlanePair)))
  {N : ℕ} {e : M × PlanePair → EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin (d + (1 + 1)) → ℂ) (movingSet (fun _ => id) V) (restingSet L) e)
  (hU : IsOpen U) (hUO : U ⊆ O)
  (htame : ∀ A ∈ shearedOff J O U A₀, IsTamedPath (restingSet L) (movingSet (fun _ => id) V) A)
  (hmeet : ∀ A ∈ shearedOff J O U A₀, ∀ x y u,
    IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
      (∃ z, (u z).2 ∉ restRegion) → ∃ q ∈ HeegaardFloer.strip, stripForm u q ∈ U)
  {R : Set (ℝ × M × PlanePair)} (hR : ∀ A ∈ shearedOff J O U A₀, IsComplexOn A R) (hRo : IsOpen R)
include hT hI T hU hUO htame hmeet hR hRo

/-- **Generic regularity.** -/
theorem exists_isGδ_dense_isRegularAt [Fintype κ] {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : κ → M × PlanePair → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (f i))
    {o : κ → ℕ} (ho : ∀ i, o i ≤ 1) {q : P → ℂ} (hq : ContDiff ℝ ∞ q) :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y v,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A.1 x y v.2 →
        (∃ z, (v.2 z).2 ∉ restRegion) → IsJetPair (jetRegion (d := d) R f o) f o q v →
          ∃ L₀ : LocalConditions 4 (κ → ℂ) (restingSet L) (movingSet (fun _ => id) V)
            (shearedOff J O U A₀) {v | IsJetPair (jetRegion (d := d) R f o) f o q v} x y,
              L₀.IsRegularAt A.1 v := by
  replace hR : ∀ A ∈ shearedOff J O U A₀, IsComplexOn A (jetRegion (d := d) R f o) := fun A hA =>
    ⟨isOpen_jetRegion hRo hf o, fun s x h => (hR A hA).apply_eq s x h.1⟩
  replace hRo := isOpen_jetRegion hRo hf o
  have hW : ∀ b ∈ jetRegion (d := d) R f o, _ := fun b hb => hb.2
  generalize jetRegion (d := d) R f o = R at *
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space (M × PlanePair) := hemb.t2Space
  have : SecondCountableTopology (M × PlanePair) := hemb.secondCountableTopology
  have : T2Space M := .of_injective_continuous (f := fun m : M => (m, corners (true, true)))
    (fun _ _ h => congrArg Prod.fst h) (by fun_prop)
  have : BaireSpace (shearedOff J O U A₀) := baireSpace_shearedOff
  have : FirstCountableTopology (shearedOff J O U A₀) := firstCountableTopology_shearedOff
  have hfred : ∀ A ∈ shearedOff J O U A₀,
      HasFredholmDiscs 4 (restingSet L) (movingSet (fun _ => id) V) A := fun A hA =>
    hT.hasFredholmDiscs (htame A hA) hp hp' hI fun z hz => hT.exists_isEndBasis (htame A hA) hz
  -- the discs are a countable union of closed classes
  have hrest : IsOpen restRegionᶜ := by
    simpa [shearRegion, compl_def] using
      (isOpen_shearRegion (isOpen_univ (X := Unit))).preimage (Continuous.prodMk_right ())
  obtain ⟨C, hC, hCr, hCu, -⟩ := hrest.exists_iUnion_isClosed
  have hR' : IsOpen (R ∩ Prod.fst ⁻¹' Ioo (0 : ℝ) 1) :=
    hRo.inter (isOpen_Ioo.preimage continuous_fst)
  obtain ⟨R₁, hR₁, hR₁R⟩ := (Topology.IsEmbedding.id.prodMap hemb).isInducing.isOpen_iff.1 hR'
  obtain ⟨D, hD, hDr, hDu, -⟩ := hR₁.exists_iUnion_isClosed
  let 𝒬 (k : ℕ × ℕ) : Set (P × C(closedBall (0 : ℂ) 1, M × PlanePair)) :=
    {v | IsJetPair R f o q v ∧ ((q v.1).re, e (stripForm v.2 (Complex.equivRealProdCLM (q v.1)))) ∈
      D k.1 ∧ ∃ z, (v.2 z).2 ∈ C k.2}
  have h𝒬 (k : ℕ × ℕ) (A : ℕ → shearedOff J O U A₀) (A₁ : shearedOff J O U A₀)
      (v : ℕ → P × C(closedBall (0 : ℂ) 1, M × PlanePair)) (v₁) (_ : Tendsto A atTop (𝓝 A₁))
      (hv : Tendsto v atTop (𝓝 v₁)) (hA : ∀ n, v n ∈ 𝒬 k ∧ ∃ x y, IsDiscBetween (restingSet L)
        (movingSet (fun _ => id) V) (A n).1 x y (v n).2)
      (_ : ∃ x y, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A₁.1 x y v₁.2) :
      v₁ ∈ 𝒬 k := by
    obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := M × PlanePair)
    have hv₂ := (continuous_snd.tendsto v₁).comp hv
    have hqv := (hq.continuous.tendsto v₁.1).comp ((continuous_fst.tendsto v₁).comp hv)
    have hre : Tendsto (fun n => (q (v n).1).re) atTop (𝓝 (q v₁.1).re) :=
      (Complex.continuous_re.tendsto _).comp hqv
    have hre' : (q v₁.1).re ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hre
      (.of_forall fun n => Ioo_subset_Icc_self (hA n).1.1.re_mem)
    have hpt : ((q v₁.1).re, e (stripForm v₁.2 (Complex.equivRealProdCLM (q v₁.1)))) ∈ D k.1 := by
      rw [← hgu _ _ ⟨hre', mem_univ _⟩]
      refine (hD k.1).mem_of_tendsto (hre.prodMk_nhds ((hemb.continuous.comp hg).tendsto _ |>.comp
        (hv₂.prodMk_nhds ((Complex.equivRealProdCLM.continuous.tendsto _).comp hqv))))
          (.of_forall fun n => ?_)
      have h1 := hgu (v n).2 (Complex.equivRealProdCLM (q (v n).1))
        ⟨Ioo_subset_Icc_self (hA n).1.1.re_mem, mem_univ _⟩
      exact (congrArg (fun x => ((q (v n).1).re, e x) ∈ D k.1) h1).mpr (hA n).1.2.1
    have hmem : ((q v₁.1).re, stripForm v₁.2 (Complex.equivRealProdCLM (q v₁.1))) ∈
        R ∩ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 := hR₁R.le (hDr k.1 hpt)
    refine ⟨⟨hmem.2, hmem.1, fun i => ?_⟩, hpt, (isClosed_setOf_exists_mem continuous_snd
      (hC k.2)).mem_of_tendsto hv₂ (.of_forall fun n => (hA n).1.2.2)⟩
    exact IsComplexOn.deriv_eq_zero_of_tendsto (fun _ _ => mem_univ _) (hf i)
      (fun n => ⟨hR _ (A n).2, (htame _ (A n).2).1⟩) (fun n => by
        obtain ⟨x, y, h⟩ := (hA n).2
        exact h.isHolomorphicDisk) hv₂ hqv hmem.2 hmem.1 fun n => (hA n).1.1.jet_eq_zero i
  have key (k : ℕ × ℕ) := (isPathStock_shearedOff hUO htame).exists_isGδ_dense_of_conditions hT
    hfred hp hp' T (F := κ → ℂ) (𝒬 := 𝒬 k) (𝒬' := {v | IsJetPair R f o q v}) (fun v hv => hv.1)
    (h𝒬 k) fun A hA x y v hv𝒬 hu _ => by
      have hne := hv𝒬.2.2.imp fun z hz => hCr _ hz
      obtain ⟨q₀, hq₀, hqU⟩ := hmeet A hA x y v.2 hu hne
      have hxy := snd_ne_of_notMem_restRegion hA.1 hu hne
      have hAf := hfred A hA
      rw [movingSet_id] at hT hu htame hAf ⊢
      have hv := isDiscBetween_basePart hA.1 hu
      obtain ⟨φ, k, hk⟩ := exists_isCutOutWithIndex_planes hv
      exact (hasClock_planes hv hxy).exists_hasDirections hT (fun K hK => ⟨htame K hK, hR K hK⟩) hA
        hA.1 hAf hp hp' hu isAlmostComplexPath_complexStructurePath_planePair hk hU hq₀ hqU
          isOpen_univ (fun _ _ => mem_univ _) hf ho hq hW hv𝒬.1
  choose G hG hGd hreg using key
  refine ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun A hA x y v hv hne hj => ?_⟩
  have hxy := snd_ne_of_notMem_restRegion A.2.1 hv hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.ge hz)
  have h1 : Prod.map id e ((q v.1).re, stripForm v.2 (Complex.equivRealProdCLM (q v.1))) ∈ R₁ :=
    hR₁R.ge ⟨hj.mem_region, hj.re_mem⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hDu.ge h1)
  exact hreg (l, k) A (mem_iInter.1 hA (l, k)) x y v ⟨hj, hl, z, hk⟩ hv
    ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, fun h => hxy <| congrArg Prod.snd <|
      (hv.isWhitneyDisk.1 _ rfl).symm.trans (h.trans (hv.isWhitneyDisk.2.1 _ rfl))⟩

end SymplecticKhovanov
