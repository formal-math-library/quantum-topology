/-
Generic regularity of discs with zeros at a moving point and conditions on the centre.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DottedDirections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.DoubleZeros

/-!
# Generic regularity of discs with zeros and conditions on the centre

Take a manifold times a pair of planes with two subsets that do not move, and structures that are
sheared over an open set which all discs meet that leave the region of rest.  For a generic one of
them the discs of this kind, the zeros of given functions along them and the conditions on their
centres are cut out transversally.  So there are no double zeros along the discs of index at most
three that satisfy a condition at the centre.

## Main definitions

* `SymplecticKhovanov.HasSimpleDottedHits A Tα Tβ R E H`: there are no such double zeros.

## Main results

* `SymplecticKhovanov.exists_isGδ_dense_isRegularAt_dotted`: the generic regularity.
* `SymplecticKhovanov.exists_isGδ_dense_hasSimpleDottedHits`: so there are no double zeros.
-/

open Set Filter Metric HeegaardFloer EmbeddedKahler FloerAnalysis SeidelSmith
open FloerAnalysis.GLUB (flatDeriv)
open FloerAnalysis.Orientation (IsTamedPath chartDeriv)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

open PointCondition

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

section Shears

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O U : Set (M × B)} {L V : Set M} {L' V' : Set B}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {x y : M × B}

/-- **Shears at discs with zeros at a moving point and conditions on the centre.** -/
theorem HasClock.exists_dottedDirections [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [IsManifold 𝓘(ℂ, Fin n → ℂ) ω B] [T2Space M] [T2Space B]
    {v : P × C(closedBall (0 : ℂ) 1, M × B)} (hc : HasClock n (basePart v.2))
    (hT : IsStraightPair (d := d + n) (L ×ˢ L') (V ×ˢ V'))
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B))} {R : Set (ℝ × M × B)}
    (h𝒥 : ∀ K ∈ 𝒥, IsTamedPath (L ×ˢ L') (V ×ˢ V') K ∧ IsComplexOn K R) (hA𝒥 : A ∈ 𝒥)
    (hA : IsSheared J O A) (hfred : HasFredholmDiscs p (L ×ˢ L') (V ×ˢ V') A) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hu : IsDiscBetween (L ×ˢ L') (V ×ˢ V') A x y v.2)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    {φ' : WhitneyClass L' V' x.2 y.2} {k : ℕ}
    (hv : IsCutOutWithIndex (d := n) (complexStructurePath B) φ' (basePart v.2) k) (hU : IsOpen U)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ HeegaardFloer.strip) (hmem : stripForm v.2 q₀ ∈ U)
    {f : κ → M × B → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d + n) (M × B)) univ (f i))
    {o : κ → ℕ} (ho : ∀ i, o i ≤ 1) {q : P → ℂ} (hq : ContDiff ℝ ∞ q)
    (hW : ∀ b ∈ R, ∀ (k : ℕ) (c : κ → ℂ), ∃ e ∈ verticalVectors d n, ∀ i, o i = k →
      derivAt (E := Fin (d + n) → ℂ) (f i) b.2 e = c i) {h : κ' → PointCondition (d + n) (M × B)}
    (hh : ∀ q, (∀ i, q ∈ (h i).fibre 0) → ∀ c : κ' → ℂ,
      ∃ v ∈ verticalVectors d n, ∀ i, (h i).form q v = c i) (hjet : IsDottedPair R f o q h v) :
    ∃ L₀ : LocalConditions p ((κ → ℂ) × (κ' → ℂ)) (L ×ˢ L') (V ×ˢ V') 𝒥
        {v | IsDottedPair R f o q h v} x y,
      L₀.HasDirections (fun Z : {Z // IsShear J U Z} => fun _ => Z.1) A v := by
  obtain ⟨W, hW', hWne, hWs, hWi⟩ := hc.exists_isOpen_injective hu hU hq₀ hmem
  refine hT.exists_dottedDirections h𝒥 hA𝒥 hfred hp hp' isOpen_univ (fun _ _ => mem_univ _) hf ho hq
    hjet hu (W := verticalVectors d n)
    (fun z q hq v h => (chartDeriv_mem_verticalVectors_iff hq v).1 h)
    (hW _ hjet.mem_region) (hh _ hjet.mem_fibre) (fun r hr hm hl => exists_isFibred_of_isCutOut hp'
      hA hI hv hr (fun q hq => by rw [hm q hq, diskExtension_basePart]) hl) hW' hWne hWs
    (fun z hz => ⟨fun h => (hWi z hz).2.1 (congrArg Prod.snd h),
      fun h => (hWi z hz).2.2.1 (congrArg Prod.snd h),
      fun t h => (hWi z hz).2.2.2.1 t (congrArg Prod.snd h)⟩) fun z hz w hw => ?_
  obtain ⟨Z₀, hc, hver, hZ, hcut⟩ := exists_shear_eq hA.isAlmostComplexPath_shearedPath hU
    (hWs hz).1 (hWi z hz).1 (hWi z hz).2.2.2.2 ((joinEquiv d n).symm w).1
  have hw' : w = joinEquiv d n (((joinEquiv d n).symm w).1, 0) :=
    (joinEquiv d n).symm_apply_eq.1 (Prod.ext rfl hw)
  exact ⟨Z₀, hc, hver, hZ.trans hw'.symm, hcut⟩

end Shears

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {P : Type} [NormedAddCommGroup P] {κ κ' : Type*}

/-- The limits of discs with zeros at a moving point and conditions on the centre. -/
theorem isDottedPair_of_tendsto {R : Set (ℝ × X)} {f : κ → X → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) univ (f i)) {o : κ → ℕ}
    {q : P → ℂ} (hq : Continuous q) {h : κ' → PointCondition d X}
    {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : ∀ n, IsComplexOn (J n) R ∧ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J n))
    {v : ℕ → P × C(closedBall (0 : ℂ) 1, X)} {v₁ : P × C(closedBall (0 : ℂ) 1, X)}
    (hv : Tendsto v atTop (𝓝 v₁)) (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J n) (v n).2)
    (hj : ∀ n, IsDottedPair R f o q h (v n)) (hre : (q v₁.1).re ∈ Ioo (0 : ℝ) 1)
    (hR : ((q v₁.1).re, stripForm v₁.2 (Complex.equivRealProdCLM (q v₁.1))) ∈ R)
    (hne : Complex.equivRealProdCLM (q v₁.1) ≠ centre)
    (hs : ∀ i, stripForm v₁.2 centre ∈ (h i).source) : IsDottedPair R f o q h v₁ := by
  have hv₂ := (continuous_snd.tendsto v₁).comp hv
  refine ⟨⟨hre, hR, fun i => IsComplexOn.deriv_eq_zero_of_tendsto (fun _ _ => mem_univ _) (hf i) hJ
    hu hv₂ ((hq.tendsto v₁.1).comp ((continuous_fst.tendsto v₁).comp hv)) hre hR
      fun n => (hj n).jet_eq_zero i⟩, hne, fun i => ⟨hs i, ?_⟩⟩
  obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  have h1 : Tendsto (fun n => stripForm (v n).2 centre) atTop (𝓝 (stripForm v₁.2 centre)) := by
    simp only [← hgu _ _ centre_mem_strip]
    exact (hg.comp (Continuous.prodMk_left centre)).tendsto _ |>.comp hv₂
  refine tendsto_nhds_unique (((h i).contMDiffOn.continuousOn.continuousAt
    ((h i).isOpen_source.mem_nhds (hs i))).tendsto.comp h1) ?_
  exact tendsto_const_nhds.congr fun n => ((hj n).mem_fibre i).2.symm

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The place, the value there and the value at the centre depend continuously on the disc. -/
theorem mem_of_tendsto_places {W : Type*} [TopologicalSpace W] {e : X → W} (he : Continuous e)
    {q : P → ℂ} (hq : Continuous q) {D : Set ((ℝ × W) × W × ℝ × ℝ)} (hD : IsClosed D)
    {v : ℕ → P × C(closedBall (0 : ℂ) 1, X)} {v₁ : P × C(closedBall (0 : ℂ) 1, X)}
    (hv : Tendsto v atTop (𝓝 v₁)) (hre : ∀ n, (q (v n).1).re ∈ Icc (0 : ℝ) 1)
    (h : ∀ n, (((q (v n).1).re, e (stripForm (v n).2 (Complex.equivRealProdCLM (q (v n).1)))),
      e (stripForm (v n).2 centre), Complex.equivRealProdCLM (q (v n).1)) ∈ D) :
    (((q v₁.1).re, e (stripForm v₁.2 (Complex.equivRealProdCLM (q v₁.1)))),
      e (stripForm v₁.2 centre), Complex.equivRealProdCLM (q v₁.1)) ∈ D := by
  obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  have hre' : (q v₁.1).re ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto
    (((Complex.continuous_re.comp (hq.comp continuous_fst)).tendsto v₁).comp hv) (.of_forall hre)
  have h1 : Continuous fun v : P × C(closedBall (0 : ℂ) 1, X) =>
      (((q v.1).re, e (g (v.2, Complex.equivRealProdCLM (q v.1)))),
        e (g (v.2, centre)), Complex.equivRealProdCLM (q v.1)) := by fun_prop
  have h2 := hD.mem_of_tendsto ((h1.tendsto v₁).comp hv) (.of_forall fun n => ?_)
  · rwa [hgu _ _ centre_mem_strip, hgu _ (Complex.equivRealProdCLM _) ⟨hre', mem_univ _⟩] at h2
  · have h3 := h n
    rwa [← hgu _ _ centre_mem_strip,
      ← hgu _ (Complex.equivRealProdCLM _) ⟨hre n, mem_univ _⟩] at h3

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- In the region `R` the zeros of `E` along the discs of index at most three that leave the region
of rest, and whose centres satisfy the condition `H`, are simple. -/
structure HasSimpleDottedHits (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))
    (Tα Tβ : Set (M × PlanePair)) (R : Set (ℝ × M × PlanePair)) (E : M × PlanePair → ℂ)
    (H : PointCondition (d + (1 + 1)) (M × PlanePair)) : Prop where
  deriv_ne_zero : ∀ {x y u}, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
    stripForm u centre ∈ H.fibre 0 → ∀ n ≤ 3, IsRegularOfIndex 4 Tα Tβ A x y u n →
      ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → (z.re, stripForm u (Complex.equivRealProdCLM z)) ∈ R →
        planeForm E (stripForm u) z = 0 → deriv (planeForm E (stripForm u)) z ≠ 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {κ κ' : Type*}
  {L V : Set M}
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
theorem exists_isGδ_dense_isRegularAt_dotted [Fintype κ] [Fintype κ'] {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : κ → M × PlanePair → ℂ}
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (f i))
    {o : κ → ℕ} (ho : ∀ i, o i ≤ 1) {q : P → ℂ} (hq : ContDiff ℝ ∞ q)
    {h : κ' → PointCondition (d + (1 + 1)) (M × PlanePair)}
    (hh : ∀ q, (∀ i, q ∈ (h i).fibre 0) → ∀ c : κ' → ℂ,
      ∃ v ∈ verticalVectors d (1 + 1), ∀ i, (h i).form q v = c i) :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧ ∀ A ∈ G, ∀ x y v,
      IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A.1 x y v.2 →
        (∃ z, (v.2 z).2 ∉ restRegion) → IsDottedPair (jetRegion (d := d) R f o) f o q h v →
          ∃ L₀ : LocalConditions 4 ((κ → ℂ) × (κ' → ℂ)) (restingSet L) (movingSet (fun _ => id) V)
            (shearedOff J O U A₀) {v | IsDottedPair (jetRegion (d := d) R f o) f o q h v} x y,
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
  obtain ⟨S, hS, hSs⟩ := hemb.isInducing.isOpen_iff.1
    (isOpen_iInter_of_finite fun i => (h i).isOpen_source)
  obtain ⟨D, hD, hDr, hDu, -⟩ :=
    (hR₁.prod (hS.prod (isOpen_compl_singleton (x := centre)))).exists_iUnion_isClosed
  let 𝒬 (k : ℕ × ℕ) : Set (P × C(closedBall (0 : ℂ) 1, M × PlanePair)) :=
    {v | IsDottedPair R f o q h v ∧ (((q v.1).re, e (stripForm v.2 (Complex.equivRealProdCLM
      (q v.1)))), e (stripForm v.2 centre), Complex.equivRealProdCLM (q v.1)) ∈ D k.1 ∧
        ∃ z, (v.2 z).2 ∈ C k.2}
  have h𝒬 (k : ℕ × ℕ) (A : ℕ → shearedOff J O U A₀) (A₁ : shearedOff J O U A₀)
      (v : ℕ → P × C(closedBall (0 : ℂ) 1, M × PlanePair)) (v₁) (_ : Tendsto A atTop (𝓝 A₁))
      (hv : Tendsto v atTop (𝓝 v₁)) (hA : ∀ n, v n ∈ 𝒬 k ∧ ∃ x y, IsDiscBetween (restingSet L)
        (movingSet (fun _ => id) V) (A n).1 x y (v n).2)
      (_ : ∃ x y, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A₁.1 x y v₁.2) :
      v₁ ∈ 𝒬 k := by
    have hpt := mem_of_tendsto_places hemb.continuous hq.continuous (hD k.1) hv
      (fun n => Ioo_subset_Icc_self (hA n).1.1.re_mem) fun n => (hA n).1.2.1
    obtain ⟨h1, h2, h3⟩ := hDr k.1 hpt
    have hmem : ((q v₁.1).re, stripForm v₁.2 (Complex.equivRealProdCLM (q v₁.1))) ∈
        R ∩ Prod.fst ⁻¹' Ioo (0 : ℝ) 1 := hR₁R.le h1
    exact ⟨isDottedPair_of_tendsto hf hq.continuous
      (fun n => ⟨hR _ (A n).2, (htame _ (A n).2).1⟩) hv (fun n => by
        obtain ⟨x, y, h⟩ := (hA n).2
        exact h.isHolomorphicDisk) (fun n => (hA n).1.1) hmem.2 hmem.1 h3
          (mem_iInter.1 (hSs.le h2)), hpt,
      (isClosed_setOf_exists_mem continuous_snd (hC k.2)).mem_of_tendsto
        ((continuous_snd.tendsto v₁).comp hv) (.of_forall fun n => (hA n).1.2.2)⟩
  have key (k : ℕ × ℕ) := (isPathStock_shearedOff hUO htame).exists_isGδ_dense_of_conditions hT
    hfred hp hp' T (F := (κ → ℂ) × (κ' → ℂ)) (𝒬 := 𝒬 k) (𝒬' := {v | IsDottedPair R f o q h v})
    (fun v hv => hv.1) (h𝒬 k) fun A hA x y v hv𝒬 hu _ => by
      have hne := hv𝒬.2.2.imp fun z hz => hCr _ hz
      obtain ⟨q₀, hq₀, hqU⟩ := hmeet A hA x y v.2 hu hne
      have hxy := snd_ne_of_notMem_restRegion hA.1 hu hne
      have hAf := hfred A hA
      rw [movingSet_id] at hT hu htame hAf ⊢
      have hv := isDiscBetween_basePart hA.1 hu
      obtain ⟨φ, k, hk⟩ := exists_isCutOutWithIndex_planes hv
      exact (hasClock_planes hv hxy).exists_dottedDirections hT (fun K hK => ⟨htame K hK, hR K hK⟩)
        hA hA.1 hAf hp hp' hu isAlmostComplexPath_complexStructurePath_planePair hk hU hq₀ hqU hf ho
          hq hW hh hv𝒬.1
  choose G hG hGd hreg using key
  refine ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun A hA x y v hv hne hj => ?_⟩
  have hxy := snd_ne_of_notMem_restRegion A.2.1 hv hne
  obtain ⟨z, hz⟩ := hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hCu.ge hz)
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hDu.ge (show (((q v.1).re, e (stripForm v.2
    (Complex.equivRealProdCLM (q v.1)))), e (stripForm v.2 centre), Complex.equivRealProdCLM
      (q v.1)) ∈ _ from ⟨hR₁R.ge ⟨hj.mem_region, hj.re_mem⟩,
        hSs.ge (mem_iInter.2 fun i => (hj.mem_fibre i).1), hj.ne_centre⟩))
  exact hreg (l, k) A (mem_iInter.1 hA (l, k)) x y v ⟨hj, hl, z, hk⟩ hv
    ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, fun h => hxy <| congrArg Prod.snd <|
      (hv.isWhitneyDisk.1 _ rfl).symm.trans (h.trans (hv.isWhitneyDisk.2.1 _ rfl))⟩

/-- **Generic structures have no double zeros** along discs of index at most three whose centres
satisfy a condition. -/
theorem exists_isGδ_dense_hasSimpleDottedHits {ι : Type*} [Countable ι] {E : M × PlanePair → ℂ}
    (hE : IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ E)
    {e : ι → M × PlanePair → ℂ}
    (he : ∀ a, IsHolomorphicFunction (complexStructurePath (d := d + (1 + 1)) _) univ (e a))
    (hs : SplitsDoubleZeros (d := d) R E e) {H : PointCondition (d + (1 + 1)) (M × PlanePair)}
    (hH : ∀ q ∈ H.fibre 0, ∀ c : ℂ, ∃ v ∈ verticalVectors d (1 + 1), H.form q v = c) :
    ∃ G : Set (shearedOff J O U A₀), IsGδ G ∧ Dense G ∧ ∀ A ∈ G,
      HasSimpleDottedHits A.1 (restingSet L) (movingSet (fun _ => id) V) R E H := by
  have := T.isClosedEmbedding.isEmbedding.t2Space
  have := T.isClosedEmbedding.isEmbedding.secondCountableTopology
  have : BaireSpace (shearedOff J O U A₀) := baireSpace_shearedOff
  -- zeros at the centre
  choose G hG hGd hreg using fun k : Option (ι × ι) => exists_isGδ_dense_isRegularAt hT hI T hU hUO
    htame hmeet hR hRo (isHolomorphicFunction_splitFunction hE he k) (splitOrder_le k)
      (contDiff_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 0)) (c := (1 / 2 : ℂ)) (n := ∞))
  -- other zeros
  choose G' hG' hGd' hreg' using fun k : Option (ι × ι) =>
    exists_isGδ_dense_isRegularAt_dotted hT hI T hU hUO htame hmeet hR hRo
      (isHolomorphicFunction_splitFunction hE he k) (splitOrder_le k)
        (contDiff_id (𝕜 := ℝ) (E := ℂ) (n := ∞)) (h := fun _ : Unit => H) fun q hq c => by
          obtain ⟨v, hv, hvc⟩ := hH q (hq ()) (c ())
          exact ⟨v, hv, fun _ => hvc⟩
  refine ⟨(⋂ k, G k) ∩ ⋂ k, G' k, (IsGδ.iInter hG).inter (.iInter hG'),
    (dense_iInter_of_Gδ hG hGd).inter_of_Gδ (.iInter hG) (.iInter hG')
      (dense_iInter_of_Gδ hG' hGd'), fun A hA =>
        ⟨fun {x y u} hu hne huH n hn hn' z hz hzR h0 h1 => ?_⟩⟩
  by_cases hzc : Complex.equivRealProdCLM z = centre
  · obtain rfl : z = 1 / 2 :=
      Complex.equivRealProdCLM.injective (hzc.trans (by ext <;> simp [centre]))
    obtain ⟨k, hk⟩ := hs.exists_isJetPair hE (q := fun _ => 1 / 2)
      (v := ((0 : EuclideanSpace ℝ (Fin 0)), u)) hz hzR h0 h1
    obtain ⟨L₀, hL₀⟩ := hreg k A (mem_iInter.1 hA.1 k) x y (0, u) hu hne hk
    have := hL₀.finrank_le _ hn'
    rw [finrank_two_values, finrank_euclideanSpace_fin] at this
    omega
  · obtain ⟨k, hk⟩ := hs.exists_isJetPair hE (q := id) (v := (z, u)) hz hzR h0 h1
    obtain ⟨L₀, hL₀⟩ := hreg' k A (mem_iInter.1 hA.2 k) x y (z, u) hu hne ⟨hk, hzc, fun _ => huH⟩
    have := hL₀.finrank_le _ hn'
    rw [Module.finrank_prod, finrank_two_values, Module.finrank_pi_fintype,
      Complex.finrank_real_complex] at this
    simp at this
    omega

end SymplecticKhovanov
