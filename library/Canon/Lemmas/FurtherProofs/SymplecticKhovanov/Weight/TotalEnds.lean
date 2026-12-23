/-
Free ends of a segment near the middle line of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EdgeFlows
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FreeEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OneNeck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PhasedBlowDown
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalFormula

/-!
# No pole near the edges

A structure on the total space is given long necks at the two points of the edges of the bigon.  For
a generic phase and two generic angles no disc over the bigon along which the degree falls by little
has its pole, with a positive residue, in the middle of a neck at this angle.  So a segment between
two such points, near the middle line, has free ends, and this stays so for all structures, phases
and heights nearby.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_hasFreeEnds`: free ends of a segment.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer
open MeasureTheory Metric FurtherProofs.SeidelSmith SeidelSmith Set
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- A phase and two angles, one a little larger and one a little smaller than `1 / 2`. -/
theorem exists_phase {P : Bool → ℝ × ℝ → Prop} (h : ∀ b, ∀ᵐ c : ℝ × ℝ, P b c) :
    ∃ (φ : ℝ) (q : Bool → ℝ), q false ∈ Ioo (1 / 2 : ℝ) (14 / 25) ∧
      q true ∈ Ioo (11 / 25 : ℝ) (1 / 2) ∧ ∀ b, P b (φ, q b) := by
  obtain ⟨φ, hφ⟩ := (Measure.ae_ae_of_ae_prod (ae_all_iff.2 h)).exists
  have h1 := Measure.dense_of_ae hφ
  obtain ⟨x, hx, hx'⟩ := h1.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (by norm_num : (1 / 2 : ℝ) < 14 / 25))
  obtain ⟨y, hy, hy'⟩ := h1.exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (by norm_num : (11 / 25 : ℝ) < 1 / 2))
  exact ⟨φ, fun b => if b then y else x, hx', hy', fun b => by cases b; exacts [hx _, hy _]⟩

/-- Near a point far inside a neck the points of a line parallel to the edges are so, too. -/
theorem eventually_exists_neckPoint_eq {b : Bool} {ρ r a T φ τ x q : ℝ} (hρ : 0 < ρ)
    (hx : 0 < (edgeCoordinate b x).re) (hq : q ∈ Ioo (2 / 5 : ℝ) (3 / 5))
    (h : (neckCoordinates b ρ (x + τ * Complex.I)).1 = q ∧
      ρ * Real.exp (-(Real.pi * ((neckCoordinates b ρ (x + τ * Complex.I)).2 - T))) < r ∧
      a < ρ * Real.exp (-(Real.pi * ((neckCoordinates b ρ (x + τ * Complex.I)).2 + T))))
    {P : ℝ × ℝ → Prop} (hP : ∀ᶠ c in 𝓝 (φ, q), P c) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (φ, τ), ∃ z : ℝ × ℝ, neckPoint b ρ z = (x, p.2) ∧
      z.1 ∈ Icc (2 / 5 : ℝ) (3 / 5) ∧ P (p.1, z.1) ∧
      ∀ T' ≤ T, ρ * Real.exp (-(Real.pi * (z.2 - T'))) ≤ r ∧
        a ≤ ρ * Real.exp (-(Real.pi * (z.2 + T'))) := by
  have h0 (τ' : ℝ) : 0 < (edgeCoordinate b (x + τ' * Complex.I)).re := by
    cases b <;> simpa [edgeCoordinate] using hx
  let z (p : ℝ × ℝ) : ℝ × ℝ := neckCoordinates b ρ (x + p.2 * Complex.I)
  have hz : ContinuousAt z (φ, τ) :=
    ContinuousAt.comp (x := (φ, τ)) (f := fun p : ℝ × ℝ => (x + p.2 * Complex.I : ℂ))
      (continuousAt_neckCoordinates hρ (h0 τ)) (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
  have h1 : (z (φ, τ)).1 = q := h.1
  filter_upwards [hz.fst.eventually_mem (Icc_mem_nhds (h1 ▸ hq.1) (h1 ▸ hq.2)),
    (continuousAt_fst.prodMk hz.fst).eventually (h1.symm ▸ hP),
    (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => ρ * Real.exp (-(Real.pi * ((z p).2 - T))))
      (φ, τ)).eventually_lt_const h.2.1,
    (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => ρ * Real.exp (-(Real.pi * ((z p).2 + T))))
      (φ, τ)).eventually_const_lt h.2.2] with p h2 h3 h4 h5
  refine ⟨z p, (neckPoint_neckCoordinates hρ fun h => (h0 p.2).ne' (by simp [h])).trans (by simp),
    h2, h3, fun T' hT' => ?_⟩
  have h6 := mul_le_mul_of_nonneg_left hT' Real.pi_pos.le
  refine ⟨le_trans ?_ h4.le, h5.le.trans ?_⟩ <;>
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hρ.le <;> linarith

/-- Compact sets lie in boxes. -/
theorem exists_forall_subset_planeBox {N : ℕ} {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] {ι : M → E} (hι : Continuous ι) {B : Bool → Set (M × (Fin N → ℂ))}
    (hB : ∀ b, IsCompact (B b)) (R ρ : ℝ) (r : Bool → ℝ) :
    ∃ R' ρ' : ℝ, R ≤ R' ∧ ρ ≤ ρ' ∧ ∀ b, r b ≤ ρ' ∧ B b ⊆ planeBox N ι R' ρ' := by
  obtain ⟨c, hc⟩ := (((hB false).union (hB true)).image
    (hι.prodMap (continuous_id (X := Fin N → ℂ)))).isBounded.exists_norm_le
  have h1 (b : Bool) {p : M × (Fin N → ℂ)} (hp : p ∈ B b) : ‖ι p.1‖ ≤ c ∧ ‖p.2‖ ≤ c :=
    norm_prod_le_iff.1 (hc _ (mem_image_of_mem _ (by cases b; exacts [.inl hp, .inr hp])))
  refine ⟨max R c, max (max ρ c) (max (r false) (r true)), by simp, by simp, fun b =>
    ⟨by cases b <;> simp, fun p hp => ⟨(h1 b hp).1.trans (by simp), fun k =>
      ((norm_le_pi_norm _ k).trans (h1 b hp).2).trans (by simp)⟩⟩⟩

variable {n N : ℕ} {M Z X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X} {s R ρ : ℝ}

/-- **No pole near the edges.**  A structure on the total space is given necks at the two points of
the edges, so that for all structures near it the ends of a segment are free. -/
theorem IsPoleTarget.exists_hasFreeEnds [T2Space X] [SecondCountableTopology X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    {hι : IsKahlerEmbedding (d := 2 * n) ι} (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) {hs : 0 < s}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure h.isChartExtension ι s R ρ J O A) (hρ : 5 ≤ ρ)
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4))
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := 2 * n + N) _)
    {L₀ : Set M} {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg) {r₁ : ℝ}
    (hV : IsEvenLagrangian (range ι) (fibreVolume n) (planesEmbedding s N ι '' V) 1 r₁)
    (hL : IsEvenLagrangian (range ι) (fibreVolume n)
      (planesEmbedding s N ι '' (L₀ ×ˢ antidiagonal N)) Complex.I r₁)
    (hC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A))
    {T : Type} [TopologicalSpace T] [FirstCountableTopology T] {t₀ : T}
    {Δ : Set (T × ((M × (Fin N → ℂ)) × PlanePair))} (hΔ : IsClosed Δ) {ν : Type} [Finite ν]
    {H : ν → PointCondition (2 * n + N + (1 + 1)) ((M × (Fin N → ℂ)) × PlanePair)} {c : ν → ℂ}
    (hH : ∀ p, (t₀, p) ∈ Δ ↔ ∃ k, p ∈ (H k).fibre (c k)) (hcl : ∀ k, IsClosed ((H k).fibre (c k)))
    (hc : ∀ k, (H k).IsRegularValue 4 (restingSet (L₀ ×ˢ antidiagonal N))
      (movingSet (fun _ => id) V) (restrictPath (Prod.map (Prod.map j id) id) A) (c k)) :
    ∃ q₀ : Bool → M × (Fin N → ℂ), (∀ b k, rootValue μ (ι (q₀ b).1) k 0 ≠ 0) ∧
      ∀ W : Bool → Set (M × (Fin N → ℂ)), (∀ b, W b ∈ 𝓝 (q₀ b)) →
      ∃ (R' ρ' a r φ τ : ℝ) (e : Bool → ℝ) (D : Bool → NeckData (2 * n + N) (M × (Fin N → ℂ)))
        (O' : Set ((X × (Fin N → ℂ)) × PlanePair)), R ≤ R' ∧ ρ ≤ ρ' ∧ 0 < e false ∧
        e false < 1 / 2 ∧ 1 / 2 < e true ∧ e true < 1 ∧ 0 < τ ∧
        (∀ x ∈ Icc (e false) (e true), (x + τ * Complex.I : ℂ) ∈ middleStrip) ∧
        (∀ t ∉ Icc (1 / 4 : ℝ) (3 / 4), neckedFamily J D a r t = J t) ∧
        IsTotalStructure h.isChartExtension ι s R' ρ' (neckedFamily J D a r) O'
          (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A) ∧
        ∀ (K : Set M) (U : Set ((X × (Fin N → ℂ)) × PlanePair)),
          ∀ᶠ q in 𝓝[shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
              h.isChartExtension).extendPath (neckedFamily J D a r (bend ζ))) U
                (startRegion N ι j R (ρ' + 1) (1 / 4) (1 / 8) (1 / 4))
                (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A)]
                (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A) ×ˢ
              (𝓝 (φ, τ) ×ˢ 𝓝 t₀),
            HasFreeEnds q.1 (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
              (movingSet (fun _ => id) (Prod.map j id '' V))
              (extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
              {p | ∃ m, (q.2.2, m) ∈ Δ ∧ Prod.map (Prod.map j id) id m = p}
              {p | p.1 ∈ range i \ j '' K} ((1 + q.2.1.1 * Complex.I : ℂ) •
                fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1)
              (fun b => Prod.map j id '' W b) e q.2.1.2 := by
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have hX := h.isAlmostComplexPath_complexStructurePath hι hκ
  have hfib : {p | (t₀, p) ∈ Δ} = ⋃ k, (H k).fibre (c k) := by
    ext p
    simp [hH p]
  obtain ⟨h1, hflow⟩ := hP.exists_isNeckFlow hn hμ hY hV hL hC hcl hc
  rw [← hfib] at hflow
  choose hG H' P k C Rf F Y q₀ m δ hRf hF using hflow
  -- the bounds in the manifold
  obtain ⟨C₁, hC₁, hVC₁⟩ := hP.exists_isCompact
  obtain ⟨R₁, hR₁⟩ := (((hP.isCompact.union hC₁).union ((hF false).isCompact.union
    (hF true).isCompact)).image hιc.continuous).isBounded.exists_norm_le
  have hR₁' {x : M} (hx : x ∈ L₀ ∪ C₁ ∪ (C false ∪ C true)) : ‖ι x‖ ≤ R₁ :=
    hR₁ _ (mem_image_of_mem _ hx)
  obtain ⟨R₂, hR₂, hR₁₂⟩ : ∃ R₂, R ≤ R₂ ∧ R₁ < R₂ :=
    ⟨max R (R₁ + 1), le_max_left _ _, (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hLR (b : Bool) {p : M × (Fin N → ℂ)} (hp : p ∈ if b then L₀ ×ˢ antidiagonal N else V) :
      ‖ι p.1‖ < R₂ := by
    refine (hR₁' (.inl ?_)).trans_lt hR₁₂
    cases b
    exacts [.inr (hVC₁ p hp), .inl hp.1]
  obtain ⟨R₃, hdisc⟩ := h.exists_forall_isNeckPart hn hκ hY hZ hA hO hJi hP hC hΔ
    (fun x y u s hu hs => let ⟨k, hk⟩ := (hH _).1 hs; h1 x y u k s hu hk) hR₂
    (fun m hm => ((hR₁' (.inl (.inl hm))).trans_lt hR₁₂).le) fun p hp => (hLR false hp).le
  have hcrit (b : Bool) (p : M × (Fin N → ℂ)) (hp : planesEmbedding s N ι p ∈ P b) :
      p.1 ∈ interior {x | ‖ι x‖ ≤ R₂} := by
    obtain ⟨p', hp', hpp⟩ := (hF b).isMorseOn.subset hp
    obtain rfl := hι'.1.isEmbedding.injective hpp
    exact interior_maximal (fun x (hx : ‖ι x‖ < R₂) => hx.le)
      (isOpen_lt hιc.continuous.norm continuous_const) (hLR b hp')
  -- the necks
  have hneck (b : Bool) := h.exists_neck hn hμ hι hκ hY hZ hs (r₁ := r₁)
    (V := fun b => if b then L₀ ×ˢ antidiagonal N else V) (e := fun b => if b then Complex.I else 1)
    (by rintro (_ | _) <;> simp) (by rintro (_ | _); exacts [hV, hL])
    (by rintro (_ | _); exacts [hP.isExactSubset_snd, hP.isExactSubset_fst])
    (by rintro (_ | _); exacts [hP.isStraightPair.flattened_snd, hP.isStraightPair.flattened_fst])
    (b := b) (hG b) isOpen_ball (hF b) (hRf b) (fun p hp k hk => by
      have h2 := mem_closedBall.1 (closure_ball_subset_closedBall hk)
      refine (quarter_lt_dist ?_).not_ge (h2.trans (by norm_num))
      cases b
      exacts [.inl (hP.mem_cross p hp k), .inr (hp.2 k)]) (C' := {x | ‖ι x‖ ≤ R₂})
    (fun x hx => ((hR₁' (.inr (by cases b; exacts [.inl hx, .inr hx]))).trans_lt hR₁₂).le)
    (hcrit b) R₃
  choose ε hε B Rn hB hneck using hneck
  refine ⟨q₀, fun b => (hF b).rootValue_ne_zero, fun W hW => ?_⟩
  obtain ⟨R', ρ', hR', hρ', hBb⟩ := exists_forall_subset_planeBox hιc.continuous hB R₂ ρ Rn
  obtain ⟨ε', hε0, hε'⟩ : ∃ ε' > 0, ∀ b, ε' ≤ ε b :=
    ⟨min (ε false) (ε true), lt_min (hε false) (hε true), by rintro (_ | _) <;> simp⟩
  obtain ⟨ρ₁, r, hr, hrρ, hρ₁, hpart⟩ := hdisc hR' (hρ.trans hρ') hε0
  choose D hD hDi hDp hDv hDae hDq using fun b => hneck b hr hrρ hρ₁
  obtain ⟨φ, q, hq0, hq1, hphase⟩ := exists_phase hDae
  have hq (b : Bool) : q b ∈ Ioo (2 / 5 : ℝ) (3 / 5) := by
    cases b
    exacts [⟨by linarith [hq0.1], by linarith [hq0.2]⟩, ⟨by linarith [hq1.1], by linarith [hq1.2]⟩]
  choose T₀ hT₀ hphase using fun b => hphase b (hq b)
  choose δ' hδ' hWδ using fun b => ((hι'.1.isEmbedding.isInducing.nhds_eq_comap (q₀ b) ▸
    nhds_basis_ball.comap (planesEmbedding s N ι)).mem_iff).1 (hW b)
  choose T₁ hT₁ hend using fun b => hDq b (δ' b) (hδ' b)
  obtain ⟨T₂, hT₂, hT₂'⟩ : ∃ T₂ : ℝ, 1 ≤ T₂ ∧ ∀ b, T₀ b ≤ T₂ ∧ T₁ b ≤ T₂ :=
    ⟨max 1 (max (max (T₀ false) (T₁ false)) (max (T₀ true) (T₁ true))), by simp, by
      rintro (_ | _) <;> simp⟩
  obtain ⟨a, τ, e, ha, hτ, he0, he1, he1', he2, hmid, hends⟩ := exists_neckEnds (T₀ := T₂)
    (hr.trans_le hrρ) hr hq0 hq1
  have hr' : r ≤ 1 / 16 := hrρ.trans hρ₁.le
  have hρ₁0 : 0 < ρ₁ := hr.trans_le hrρ
  have hD' (b : Bool) : (D b).IsTamed (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R'} ×ˢ univ) :=
    (hD b).mono fun p hp => ⟨((hBb b).2 hp).1, mem_univ _⟩
  have hS (b : Bool) : stillPlane ρ' ⊆ ball (-((1 / 4 : ℝ) * (1 + Complex.I))) (1 / 8) ∪
      {ζ | Rn b < ‖ζ‖} := union_subset_union_right _ fun ζ hζ => (hBb b).1.trans_lt hζ
  have hA' := hA.neckedStructure hs hι hX hO hJi (hR₂.trans hR') hρ' subset_rfl
    (fun b => (hD b).mono (hBb b).2) hDi (fun b t t' ht' p k hp => (hDp b a r b t).1 t' ht' p k
      (hS b hp)) (fun b p k hp => (hDv b p).2 k (hS b hp)) ha hr hr'
  refine ⟨R', ρ', a, r, φ, τ, e, D, _, hR₂.trans hR', hρ', he0, he1, he1', he2, hτ, hmid,
    fun t ht => funext₂ fun s x => neckedFamily_of_notMem hD' hr hr' ht x, hA', fun K U => ?_⟩
  have h2 := hpart ha hD' (fun b p hp => ⟨(hDv b p).1 hp.not_ge, fun t x hx v =>
    (hDp b a r b t).2 x hx p hp.not_ge v⟩) hA' U
  have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (φ, τ), ∀ b, ∃ z : ℝ × ℝ, _ := eventually_all.2 fun b =>
    eventually_exists_neckPoint_eq hρ₁0 (x := e b) (by cases b <;> simpa [edgeCoordinate])
      (hq b) (hends b) (hphase b)
  filter_upwards [(tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)).eventually h2,
    (h3.prod_inl (𝓝 t₀)).prod_inr _]
  rintro ⟨A', ⟨φ', τ'⟩, t⟩ h2 h3
  choose z hz hz' hzφ hexp using h3
  have hφ' : (1 + φ' * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hpole (p : X × (Fin N → ℂ)) :=
    h.mem_and_const_smul_eq_zero_iff hn hY hZ rfl (K := K) rfl hφ' p
  constructor
  · intro x y u α r' hu hu0 hdeg hr'0 hres b hα
    have hres' := (hres.congr_set fun x =>
      (h.mem_and_eq_zero_iff_totalSpace hn hY hZ rfl hφ' x).symm).of_const_smul (f := (fun p :
        X × (Fin N → ℂ) => extend i (fun z => poleFunction n (κ z)) 0 p.1) ∘ Prod.fst) hφ'
    have hα' : Complex.equivRealProdCLM α = neckPoint b ρ₁ (z b) := by
      rw [hz, hα]
      simp
    have hexp' : 2 * (ρ₁ * Real.exp (-(Real.pi * (z b).2))) ≤ r := by
      refine le_trans ?_ (hexp b 1 hT₂).1
      have h5 : (2 : ℝ) ≤ Real.exp Real.pi :=
        (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ Real.pi + 1).trans (Real.add_one_le_exp _)
      rw [show -(Real.pi * ((z b).2 - 1)) = Real.pi + -(Real.pi * (z b).2) by ring, Real.exp_add,
        mul_left_comm]
      gcongr
    refine hzφ b ha (hexp b _ (hT₂' b).1).1 (hexp b _ (hT₂' b).1).2
      ((h2 hu hu0 hdeg (b := b) (.inr ⟨hz' b, hexp', α, _, hres', hα'⟩)).mono (hε' b))
        ((hpole _).1 ?_) hα' hres'.hasDerivAt hr'0 (mul_comm _ _)
    exact hα' ▸ (hres.eq_zero_iff α (Ioo_subset_Icc_self hres.re_mem)).2 rfl
  · intro x y u hu huP hdeg b
    have h5 (w) : (u w).1.1 ∈ range j := not_not.1 fun hw => huP.2 w ((hpole _).2 hw)
    have he : e b ∈ Icc (0 : ℝ) 1 := by
      cases b
      exacts [⟨he0.le, by linarith⟩, ⟨by linarith, he2.le⟩]
    obtain ⟨m, hm⟩ : (stripForm u (e b, τ')).1.1 ∈ range j :=
      StripPath.stripArc_eq_stripForm u τ' ⟨e b, he⟩ ▸ h5 _
    have h6 : Prod.map j id (m, (stripForm u (e b, τ')).1.2) = (stripForm u (e b, τ')).1 :=
      Prod.ext hm rfl
    exact ⟨_, hWδ b (hend b ha ((h2 hu huP.1 hdeg (b := b) (.inl ⟨h5, rfl⟩)).mono (hε' b)) (z b)
      ⟨Icc_subset_Icc (by norm_num) (by norm_num) (hz' b), mem_univ _⟩ (hexp b _ (hT₂' b).2).1
        (hexp b _ (hT₂' b).2).2 _ (hz b ▸ h6)), h6⟩

end SymplecticKhovanov
