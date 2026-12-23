/-
Lemmas only: small switches leave no scaled discs of index at most zero.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandPairRealisation
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.BlockParts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.MixedSwitch

/-!
# Small switches

Let the free non-constant discs of a path of one diagram have positive index, and let holomorphic
discs of another, an admissible one, stay in a closed set in which a closed set without generators
has only tuples with a repeated or marked point.  Then that set has a neighbourhood such that
discs scaled by a cut-off, one outside it, of the holomorphic ones are constant unless their index
is positive: else such discs for shrinking neighbourhoods would contradict the convergence of
switched discs.  A band pair is admissible, so it can be the second diagram.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isOpen_forall_eq_of_switched`: the neighbourhood.
* `FloerTheory.BorderedUniqueness.isAdmissible_of_isBandPair`: band pairs are admissible.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Metric Filter HeegaardFloer FloerAnalysis FarFloer.Based
open Manifold3 (circleSet)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **A band pair is admissible**: a periodic domain has opposite values on the two lenses of a
band. -/
theorem isAdmissible_of_isBandPair {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : FarFloer.Based.Isotopy.IsBandPair D G) :
    D.IsAdmissible := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨R, -⟩ := h.exists_pairRealisation
  rintro φ ⟨hconst, hw, halt⟩ hpos
  have hoff : (univ : Set D.Surface) \ (circleSet D.lower ∪ circleSet D.upper) =
      offCurves (range ∘ D.lower) (range ∘ D.upper) := (compl_eq_univ_sdiff _).symm
  rw [hoff] at hconst hpos ⊢
  have heq := R.table.eqOn_spread (fun z hz => hconst z hz) hw
  set v := fun n => regionValue φ (R.table.region n)
  have hv : ∀ n, 0 ≤ v n := fun n => by
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp
    exact (heq hpo).trans (R.table.spread_apply v hp) ▸ hpos p hpo
  have hsum : ∀ i, FloerAnalysis.Isotopy.pairValue v i = 0 := fun i => by
    have hc := R.table.isCrossingChart (i, true)
    have h := halt _ (R.table.crossing (i, true)).2 _ hc
      (fun j => quadrantPoint (CornerChart.onUniv (R.table.chart (i, true))) j)
      fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have hval : ∀ j, φ (quadrantPoint (CornerChart.onUniv (R.table.chart (i, true))) j) =
        R.table.quarterValue v (i, true) j := fun j => by
      rw [← R.table.spread_quadrantPoint]
      exact heq (hc.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
    simp only [hval] at h
    have hs := (R.quarterValue_sums v (i, true)).1
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl] at h
    simp only [if_true, one_mul] at hs
    linarith
  have hv0 : ∀ n, v n = 0 := fun ⟨i, s⟩ => by
    have := hsum i
    simp only [FloerAnalysis.Isotopy.pairValue] at this
    cases s <;> linarith [hv (i, true), hv (i, false)]
  intro y hy
  rw [heq hy, RegionTable.spread]
  split_ifs
  exacts [hv0 _, rfl]

variable {B D : BasedDiagram}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A sequence of open sets shrinking to a closed set, with the points of a finite set away from
all of them. -/
private theorem exists_seq_nhds {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] {e : X → Y} (he : Topology.IsClosedEmbedding e) {Q G : Set X}
    (hQ : IsClosed Q) (hG : G.Finite) (hQG : Disjoint Q G) :
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, Q ⊆ U n) ∧
      (∀ V : Set X, IsOpen V → Q ⊆ V → ∀ᶠ n in atTop, U n ⊆ V) ∧
      ∀ g ∈ G, ∀ n, ∀ᶠ q in 𝓝 g, q ∉ U n := by
  have hKc : IsCompact (e '' Q) := hQ.isCompact.image he.continuous
  obtain ⟨r, hr, hrd⟩ := ((disjoint_image_iff he.injective).2 hQG).exists_cthickenings hKc
    (hG.image e).isClosed
  refine ⟨fun n => e ⁻¹' thickening (r / (n + 1)) (e '' Q),
    fun n => isOpen_thickening.preimage he.continuous,
    fun n q hq => self_subset_thickening (by positivity) _ (mem_image_of_mem e hq),
    fun V hV hQV => ?_, fun g hg n => ?_⟩
  · obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open
      (he.isClosedMap _ hV.isClosed_compl).isOpen_compl
      (by rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩; exact hp (he.injective hpq ▸ hQV hq))
    have ht : Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    filter_upwards [ht.eventually (ge_mem_nhds hδ)] with n hn q hq
    by_contra hqV
    exact hsub (thickening_mono hn _ hq) ⟨q, hqV, rfl⟩
  · filter_upwards [(isClosed_cthickening.preimage he.continuous).isOpen_compl.mem_nhds
      (show g ∈ (e ⁻¹' cthickening r (e '' Q))ᶜ from fun hm => disjoint_left.1 hrd hm
        (self_subset_cthickening _ ⟨g, hg, rfl⟩))] with q hq hqU
    exact hq (thickening_subset_cthickening _ _
      (thickening_mono (div_le_self hr.le (by simp)) _ hqU))

/-- **Small switches leave no discs of index at most zero.**  Let the free non-constant discs of
the path `J` of `B` have positive index.  A small neighbourhood of a closed set `Q` without
generators of `D`, which in `C₀` holds only tuples with a repeated or marked point, leaves no
non-constant disc of index at most zero scaled by a cut-off, one outside it, of a holomorphic disc
of `D` in `C₀`. -/
theorem exists_isOpen_forall_eq_of_switched (AD : AnalyticData D) (hD : D.IsAdmissible)
    {C₀ Q : Set (SymmetricProductSpace D.Surface D.d)} (hC₀ : IsClosed C₀) (hQ : IsClosed Q)
    (hQT : ∀ g : D.Generator, g.1 ∉ Q) {P : Set D.Surface} (hP : P.Finite)
    (hPoff : P ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hQC₀ : ∀ q ∈ C₀ ∩ Q, ¬ (points q).Nodup ∨ ∃ p ∈ P, p ∈ points q) (AB : AnalyticData B)
    (hB : B.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : AB.IsPath J)
    (hpos : ∀ (x y : B.Generator)
      (ψ : WhitneyClass (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1),
      IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin B.d → ℂ) J (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          ∃ μ, 1 ≤ μ ∧ IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper) ψ μ) :
    ∃ U, IsOpen U ∧ Q ⊆ U ∧
    ∀ χ : SymmetricProductSpace D.Surface D.d → ℝ,
      ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ q, χ q ∈ Icc (0 : ℝ) 1) →
      (∀ q ∉ U, χ q = 1) →
    ∀ (a b : D.Generator) (θ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w θ →
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (SymmetricProductSpace D.Surface D.d))
        (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 θ → (∀ z, v z ∈ C₀) →
    ∀ (x y : B.Generator) (φ : WhitneyClass (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)),
      (∃ hu : IsWhitneyDisk (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1 u,
        Quot.mk _ ⟨u, hu⟩ = φ) →
      IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w φ →
      IsScaledDisc J (fun z => χ (diskExtension v z)) u →
      (∀ μ, IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper) φ μ → μ ≤ 0) →
      ∀ z, u z = x.1 := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hJD := AD.toNearlySymmetricData.isPath_complexStructurePath
  obtain ⟨N, e, T⟩ := AD.exists_isStripTarget
  have := D.finite_generator
  have := B.finite_generator
  obtain ⟨U, hUo, hQU, hU, hclear⟩ := exists_seq_nhds T.isClosedEmbedding hQ
    (finite_range fun g : D.Generator => g.1)
    (disjoint_right.2 (by rintro _ ⟨g, rfl⟩; exact hQT g))
  by_contra hbad
  push Not at hbad
  choose χ hχ hχI hχ1 a b θ v hθ hv hvC x y φ u hcls hfree hu hμ hne using
    fun n => hbad (U n) (hUo n) (hQU n)
  obtain ⟨⟨a₀, b₀, x₀, y₀⟩, hinf⟩ := Finite.exists_infinite_fiber fun n => (a n, b n, x n, y n)
  obtain ⟨σ, hσ, hsame⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (infinite_coe_iff.1 hinf))
  -- along a subsequence the ends are fixed
  have hdata : ∀ k, ∃ (θ' : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a₀.1 b₀.1)
      (φ' : WhitneyClass (TR.lowerTorus B) (TR.upperTorus B) x₀.1 y₀.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w θ' ∧
      v (σ k) ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (SymmetricProductSpace D.Surface D.d))
        (TR.lowerTorus D) (TR.upperTorus D) a₀.1 b₀.1 θ' ∧
      (∃ h : IsWhitneyDisk (TR.lowerTorus B) (TR.upperTorus B) x₀.1 y₀.1 (u (σ k)),
        Quot.mk _ ⟨u (σ k), h⟩ = φ') ∧
      IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w φ' ∧
      (∀ μ, IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper) φ' μ → μ ≤ 0) ∧
      ∃ z, u (σ k) z ≠ x₀.1 := fun k => by
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a (σ k) = a₀ ∧ b (σ k) = b₀ ∧ x (σ k) = x₀ ∧ y (σ k) = y₀ := by
      simpa using hsame k
    exact ⟨θ (σ k), φ (σ k), hθ _, hv _, hcls _, hfree _, hμ _, hne _⟩
  choose θ' φ' hθ' hv' hcls' hfree' hμ' hne' using hdata
  -- the regularity of the scaled discs
  have hreg : ∀ k, IsSmoothUpToBoundary 𝓘(ℝ, Fin B.d → ℂ) (u (σ k)) ∧
      HasExponentialEnds 𝓘(ℝ, Fin B.d → ℂ) (u (σ k)) x₀.1 y₀.1 := fun k => by
    obtain ⟨hW', -⟩ := hcls' k
    obtain ⟨R₁, hR₁⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hv' k).2.1
      (hclear a₀.1 (mem_range_self a₀) (σ k))
    obtain ⟨R₂, hR₂⟩ := StripDisc.exists_mapsTo_halfStrip_top (hv' k).2.1
      (hclear b₀.1 (mem_range_self b₀) (σ k))
    refine (hu (σ k)).isSmoothUpToBoundary_and_hasExponentialEnds AB hJ hW'
      (ρ := fun p => χ (σ k) (stripForm (v (σ k)) p)) (T := max R₁ R₂)
      (contDiffOn_comp_stripForm (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath AD hJD
        (hv' k).2.1 (hv' k).2.2.2).1 (hχ _))
      (fun s _ t => hχI _ _) (fun s hs t ht => hχ1 _ _ ?_) fun z hz => ?_
    · rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht
        exact hR₂ (x := (s, t)) ⟨hs, le_trans (le_max_right _ _) ht⟩
      · rw [abs_of_nonpos h0] at ht
        simpa using hR₁ (x := (s, -t)) ⟨hs, le_trans (le_max_left _ _) ht⟩
    · have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have hre : (stripInv z).re ∈ Ioo (0 : ℝ) 1 := ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩
      rw [← HeegaardFloer.stripMap_stripInv hn, StripDisc.stripCoordinate_stripMap hre,
        Continuation.stripTime_stripMap hre, StripDisc.stripForm_eq,
        Complex.equivRealProdCLM_symm_apply, Complex.re_add_im]
  have hlim := eventually_forall_eq_of_switched AD hD hJD (fun _ _ _ _ => rfl) hθ' hv' hC₀
    (fun k => hvC (σ k)) hQ hQT hP hPoff hQC₀ (U := fun k => U (σ k))
    (fun V hV hQV => hσ.tendsto_atTop.eventually (hU V hV hQV)) AB (p := 4) (by norm_num)
    (by norm_num) hB hJ (fun x y ψ μ hle hf hind w hw hnc => ?_) hfree' hμ' hcls'
    (fun k => (hreg k).1) (fun G k => EN.energy_ball_ne_top (hreg k).1 (hreg k).2)
    (fun k => hu (σ k)) fun k z _ hz => hχ1 (σ k) _ hz
  · obtain ⟨k, hk⟩ := hlim.exists
    obtain ⟨z, hz⟩ := hne' k
    exact hz (hk z)
  · obtain ⟨ν, hν, hνind⟩ := hpos x y ψ hf w hw hnc
    have := (TR.existsUnique_isMaslovIndex ψ).unique hind hνind
    omega

end FloerTheory.BorderedUniqueness

end
