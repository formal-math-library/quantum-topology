/-
The weight of a pair from one structure on the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotRow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotSet
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FreeEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDotSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDotTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalWeight

/-!
# The weight of a pair from a regular structure

Take a structure on the total space for which all discs over translates of the bigon are regular,
also those with a dot, and a segment at whose ends they have no pole.  Almost every phase and height
near those of the segment and every small residue off a null set are regular, so they give the pair
a weight.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_isWeight_of_hasFreeEnds`: the weight.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer
open MeasureTheory FurtherProofs.SeidelSmith SeidelSmith Set
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SymplecticKhovanov

variable {m N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin (2 * (m + 1)) → ℂ) ω M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin (2 * (m + 1)) → ℂ) ω X] [T2Space X] [SecondCountableTopology X] [Nonempty M]
  {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)} {j : M → X} {i : P → X}

/-- **The weight of a pair** in the product of a fibre with planes, from a regular structure on the
total space for which the ends of a segment are free. -/
theorem IsPoleTarget.exists_isWeight_of_hasFreeEnds (F : Type*) [Field F] (h : IsPoleTarget ι κ j i)
    {μ : Fin (2 * (m + 1)) → ℂ} (hμ : Injective μ) {hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι}
    (hκ : IsKahlerEmbedding (d := 2 * (m + 1)) κ) (hY : range ι = fibre (m + 1) μ)
    (hZ : range κ = poleSet (m + 1) (fibrePolynomial μ)) {s R ρ : ℝ} {hs : 0 < s} {L₀ : Set M}
    {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume (m + 1)) L₀ V deg)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {B : EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hB : IsTotalStructure h.isChartExtension ι s R ρ J O B) (hρ : 5 ≤ ρ)
    (hBc : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) B))
    (hBr : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) B x y u → (∃ z, (u z).2 ∉ restRegion) →
        IsRegularDisc 4 B (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) x y u)
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ) (M × (Fin N → ℂ))} (hJ0 : J 0 = A)
    (hJ1 : J 1 = A) {r : X → Fin 2 → Fin (m + 1) → ℂ} (hr : IsFirstRow ι κ j i r)
    (hv : ∀ k a b, ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue μ (ι x) k a b) {c : Fin (2 * (m + 1)) → ℂ}
    (hc : ∀ q, (((lineCondition _ (hv q)).overPlanes N).comap (contMDiff_fst.comp
      contMDiff_ofJoined)).IsRegularValue 4 (restingSet (L₀ ×ˢ antidiagonal N))
        (movingSet (fun _ => id) V) (restrictPath (Prod.map (Prod.map j id) id) B) (c q))
    (hreg : ∀ q x y w, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) B x y w → (∃ ζ, (w ζ).2 ∉ restRegion) →
        w ∈ (totalDot (hv q) h.isChartExtension N (c q)).discs 0 →
          (totalDot (hv q) h.isChartExtension N (c q)).IsRegularAt 4
            (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
              (movingSet (fun _ => id) (Prod.map j id '' V)) B x y w)
    {ν : Type*} [Countable ν] {G : Fin (2 * (m + 1)) → ν → Fin 2 →
      PointCondition (2 * (m + 1) + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)}
    (hG : ∀ q, ∀ p ∈ closure ((totalDot (hv q) h.isChartExtension N (c q)).fibre 0),
      p.1.1 ∉ range j → ∀ z ∈ HeegaardFloer.strip, |z.2| ≤ 1 / 8 →
        p.2 = (rightCorner, stripForm planeBigon z) → ∃ k, ∀ b, p ∈ (G q k b).fibre 0)
    (hGr : ∀ q k x y w, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) B x y w → (∃ ζ, (w ζ).2 ∉ restRegion) →
        (∀ b, stripForm w PointCondition.centre ∈ (G q k b).fibre 0) →
          PointCondition.AreRegularAt (G q k) 4
            (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
              (movingSet (fun _ => id) (Prod.map j id '' V)) B x y w)
    (hhit : HasSimpleHits (d := 2 * (m + 1) + N) B
      (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
        (movingSet (fun _ => id) (Prod.map j id '' V)) (hitRegion N j)
          fun p => coeffResultant (r p.1.1))
    (hdot : ∀ q, HasSimpleDottedHits (d := 2 * (m + 1) + N) B
      (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
        (movingSet (fun _ => id) (Prod.map j id '' V)) (hitRegion N j)
          (fun p => coeffResultant (r p.1.1)) (totalDot (hv q) h.isChartExtension N (c q)))
    {l : Bool → ℝ} {φ τ : ℝ} (hl0 : 0 < l false) (hl0' : l false < 1 / 2) (hl1' : 1 / 2 < l true)
    (hl1 : l true < 1) (hτ : 0 < τ)
    (hτl : ∀ x ∈ Icc (l false) (l true), (x + τ * Complex.I : ℂ) ∈ middleStrip)
    {β : Bool → ℂ} {W : Bool → Set (M × (Fin N → ℂ))}
    (hW : ∀ b, ∀ p : (X × (Fin N → ℂ)) × PlanePair, p.1 ∈ Prod.map j id '' W b →
      0 < (coeffResultant (r p.1.1) / β b).re)
    (hfree : ∀ᶠ q in 𝓝 (φ, τ), HasFreeEnds B
      (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V))
      (extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
      {p | ∃ m, (c, m) ∈ dotSet hv N ∧ Prod.map (Prod.map j id) id m = p}
      {p | p.1 ∈ range i \ j '' {x | ‖ι x‖ ≤ R}} ((1 + q.1 * Complex.I : ℂ) •
        fun p => extend i (fun z => poleFunction (m + 1) (κ z)) 0 p.1)
      (fun b => Prod.map j id '' W b) l q.2)
    {I : (Fin N → Bool) → Type*} {e : (Σ s, I s) ≃ ↥((L₀ ×ˢ antidiagonal N) ∩ V)}
    (he : ∀ x, vertexOf (e x).1 = x.1) :
    ∃ (o o' : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * (m + 1) + N) → ℂ)
      (M × (Fin N → ℂ)))) (L₀ ×ˢ antidiagonal N) V) (φ b : _) (w : F), w ≠ 0 ∧
        IsWeight e (fun p => deg p) (signedDifferential F o A) (signedDifferential F o' A)
          (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o A (c q))
          (fun q => ((lineCondition _ (hv q)).overPlanes N).dot F o' A (c q)) φ b w := by
  have hn : m + 1 ≠ 0 := m.succ_ne_zero
  have hj := h.isChartExtension
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have hSv (q x) : rootValue μ (ι x) q ∈ singularMatrices :=
    rootValue_mem hμ (hY ▸ mem_range_self x) q
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : FiniteDimensional ℝ (Slice (m + 1)) := FiniteDimensional.complexToReal _
  have hK : IsCompact {x | ‖ι x‖ ≤ R} := by
    convert hιc.isCompact_preimage (isCompact_closedBall (0 : Slice (m + 1)) R) using 1
    ext x
    simp
  have hKj : IsClosed (j '' {x | ‖ι x‖ ≤ R}) :=
    (hK.image hj.isOpenEmbedding.continuous).isClosed
  -- the functions of the poles and of the turns
  obtain ⟨f, hf⟩ : ∃ f : X × (Fin N → ℂ) → ℂ, f =
    fun p => extend i (fun z => poleFunction (m + 1) (κ z)) 0 p.1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (X × (Fin N → ℂ)), Q = {p | p.1 ∈ range i \ j '' {x | ‖ι x‖ ≤ R}} :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : (X × (Fin N → ℂ)) × PlanePair → ℂ, E = fun p => coeffResultant (r p.1.1) :=
    ⟨_, rfl⟩
  have hBO (p) (hp : p ∈ O) : p.1 ∈ Prod.map j id '' ({x | ‖ι x‖ ≤ R} ×ˢ univ) := by
    obtain ⟨q, hq, hqp⟩ := hB.mem_planeBox p hp
    exact ⟨q, ⟨hq.1, trivial⟩, hqp⟩
  obtain ⟨Φ, hΦ⟩ := hP.exists_framedTori
  have hj'' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hjN
  let i' : C((M × (Fin N → ℂ)) × PlanePair, (X × (Fin N → ℂ)) × PlanePair) :=
    ⟨Prod.map (Prod.map j id) id, hj''.isOpenEmbedding.continuous⟩
  obtain ⟨o, -⟩ := IsChartExtension.exists_isRestriction (j := i') hj'' hΦ image_restingSet
    image_movingSet hj''.intertwinesPaths_restrictPath (hB.isTamedPath hP)
  have hS := h.ae_hasRegularSections hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBc hBr
  have hS' (q) := h.ae_hasRegularDots hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBc hBr (hv q) rfl
      (hc q) (hreg q) (hG q) (hGr q)
  have hT := h.ae_hasRegularTurns hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBc (fun _ h => h)
      (o := o) (hE ▸ hr.contMDiff_coeffResultant hn) (hE ▸ hhit) hl0 hl1 (b := β false)
        (b' := β true)
  let I₀ : Set ℝ := interior
    {t | ∀ x ∈ Icc (l false) (l true), (x + t * Complex.I : ℂ) ∈ middleStrip}
  have hI₀ : τ ∈ I₀ := mem_interior_iff_mem_nhds.2
    (isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => (isOpen_middleStrip.preimage
      (by fun_prop : Continuous fun z : ℝ × ℝ => (z.2 + z.1 * Complex.I : ℂ))).mem_nhds (hτl x hx))
  have hI (t) (ht : t ∈ I₀) : |t| < 1 / 8 := by
    have h1 := (interior_subset ht _ (left_mem_Icc.2 (by linarith))).1
    simpa using h1.trans (by norm_num)
  have hT' (q) := h.ae_hasRegularDotTurns hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBc hr hE
      (fun _ h => h) (o := o) hl0 hl1 isOpen_interior (fun t ht => ⟨(hI t ht).le,
        interior_subset ht⟩) (hv q) rfl (hc q) (hreg q) (hE ▸ hdot q) (b := β false) (b' := β true)
  -- the phase and the height of the poles
  obtain ⟨p, ⟨hp, hp0, hpI⟩, hpS, hpS', hpT, hpT'⟩ := mem_closure_iff_nhds.1 (Measure.dense_of_ae
    (hS.and ((ae_all_iff.2 hS').and ((Measure.quasiMeasurePreserving_eval
      (fun _ : Fin 2 => (volume : Measure ℝ)) 1).ae (hT.and (ae_all_iff.2 hT'))))) ![φ, τ]) _
        (((by fun_prop : Continuous fun p : Fin 2 → ℝ => (p 0, p 1)).tendsto ![φ, τ]).eventually
          (hfree.and ((continuous_snd.tendsto (φ, τ)).eventually
            ((lt_mem_nhds hτ).and (isOpen_interior.mem_nhds hI₀)))))
  have hc1 := one_add_mul_I_ne_zero (p 0)
  obtain ⟨g, hg⟩ : ∃ g : X × (Fin N → ℂ) → ℂ, g = (1 + p 0 * Complex.I : ℂ) • f := ⟨_, rfl⟩
  replace hp : HasFreeEnds B _ _ _ _ Q g _ l (p 1) := hQ ▸ hg ▸ hf ▸ hp
  have hBa := (hB.isTamedPath hP).1
  have hsub (q) : (totalDot (hv q) hj N (c q)).fibre 0 ⊆
      {p | ∃ m, (c, m) ∈ dotSet hv N ∧ Prod.map (Prod.map j id) id m = p} := fun p hp =>
    (mem_fibre_totalDot_iff_dotSet hv hj).1 ⟨q, hp⟩
  have hl : ∀ b, l b ∈ Icc (0 : ℝ) 1 :=
    Bool.forall_bool.2 ⟨⟨hl0.le, by linarith⟩, by linarith, hl1.le⟩
  replace hW (b) (p : (X × (Fin N → ℂ)) × PlanePair) (hp : p.1 ∈ Prod.map j id '' W b) :
      0 < (E p / β b).re := by
    rw [hE]
    exact hW b p hp
  have hT₁ := hpT (interior_subset hpI) _ hc1 fun x y w hw hwP hxy => by
    have h1 := hp.re_pos hw hW (.inl hxy) (hg ▸ hwP)
    exact ⟨h1 false, h1 true⟩
  have hT₂ (q) := hpT' q hpI _ hc1 fun x y w hw hwP hxy => by
    have h1 := hp.re_pos_moved hw hBa (hsub q) hxy hwP.1 hl hW (hg ▸ hwP.2)
    exact ⟨h1 false, h1 true⟩
  -- the residue
  have hρu : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) B x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ :=
    fun x y u hu z k => hB.norm_plane_le hP hρ hu z k
  have hN := h.eventually_cutCount_eq_hitCount hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBr hBc hK hρu
      hB.eq_complexStructurePath hr hE hc1 rfl (fun _ h => h) hl0 (hl0'.trans hl1') hl1 hp0.ne'
        (interior_subset hpI) hT₁
  have hN' (q) := h.eventually_cutCount_eq_movingHitCount hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hBr hBc hK hρu
      hB.eq_complexStructurePath hr hE hc1 rfl (fun _ h => h) hl0 hl0' hl1' hl1
        (interior_subset hpI) hT₁ (hT₂ q) (fun p hp => by
          obtain ⟨m, -, rfl⟩ := hsub q hp
          exact mem_range_self _) (isClosed_setOf_eval_rowPolynomial (centred μ q))
            (fun w hw => coeffResultant_eq_zero_of_eval hw) (by
              have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (1 / 2, p 1), z.1 ∈ Ioo (0 : ℝ) 1 ∧ |z.2| < 1 / 8 :=
                ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt (continuous_abs.comp
                  continuous_snd) continuous_const)).mem_nhds ⟨by norm_num, hI _ hpI⟩
              exact h1.mono fun z hz m hm => hr.mem_fibre_totalDot_iff (hv q) hj (hSv q)
                ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩ hz.2.le hm)
  obtain ⟨ε, hε, hδN⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hN.and (eventually_all.2 hN'))
  obtain ⟨δ, hδ, hδS, hδS'⟩ := (Measure.dense_of_ae (hpS.and (ae_all_iff.2 fun q =>
    hpS' q (hI _ hpI).le))).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 hε)
  obtain ⟨hδN, hδN'⟩ := hδN hδ
  have hS₁ := hδS (l false) (l true) fun x y w hw hxy hwP => by
    rw [← hg] at hwP ⊢
    exact hp.mem_bigonSections hw hδ.1 (.inl hxy) hwP
  have hS₂ (q) := hδS' q (l false) (l true) fun x y w hw hxy hwP => by
    rw [← hg] at hwP ⊢
    exact hp.mem_movedSections hw hBa (hsub q) hxy hwP.1 hδ.1 hwP.2
  obtain ⟨k, e', he', hch⟩ := h.exists_hasChains hn hY hZ hf hQ hκ (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO hP rfl rfl hB.isSuspension hBc hK hρu
      (by simpa using Complex.re_le_norm (1 + p 0 * Complex.I)) hg (τ := p 1) hδ.1 (s₀ := l false)
        (s₁ := l true) (exists_isComplexAt hB.eq_complexStructurePath hBa.1 isCompact_Icc
          (interior_subset hpI))
  -- the formula
  have := hP.finite_inter.to_subtype
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
    hB.isTamedFamily.isTamedStructure hBO
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image hj.isOpenEmbedding
  refine hBc.exists_isWeight F hjN
    (fun x ζ => hj''.isOpenEmbedding.injective.extend_apply _ _ (x, ζ))
    (fun x y u hxy _ => h.mem_range_of_rigid hn hY hZ hf hQ hκ hKj (fun p hp => hp.1)
      hB.isTamedFamily.isTamedStructure hBO hP hμ rfl rfl rfl hB.isSuspension hxy) hJ0 hJ1 hΦ
    (o := o) (st := vertexOf) (fun x y u hu => hB.vertexOf_le hP hu) he hB.isSuspension
    (fun r => (hpf r).const_smul hc1) hUO (fun x => ?_) (p := 4) (by norm_num) (by norm_num)
    (isClosed_restingSet hcl)
    (movingSet_id ▸ hcl'.prod (isClosed_unitCircle.prod isClosed_unitCircle))
    (isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)) (hB.isTamedPath hP) hS₁ hT₁
    hS₂ hT₂ (H₀ := fun q => (lineCondition _ (hv q)).overPlanes N) (c₀ := c)
    (fun q => (isClosed_fibre_lineCondition (hv q) (hSv q) (c q)).preimage continuous_fst) hc
    (fun q b m => mem_source_totalDot_iff (hv q) hj m (true, b))
    (fun q b m hm => (sub_zero _).trans (toFun_totalDot (hv q) hj m (true, b) hm)) he'
    ((hE ▸ hr.contMDiff_coeffResultant hn : ContMDiff _ _ ∞ E).mdifferentiable (by simp)) hl0 hl0'
    hl1' hl1 (fun x _ z _ => hg ▸ hch x z) (fun x z _ _ => congrFun₂ hδN x z)
    fun q x z _ _ => congrFun₂ (hδN' q) x z
  rw [h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hQ hc1]
  simp [range_prodMap]

end SymplecticKhovanov
