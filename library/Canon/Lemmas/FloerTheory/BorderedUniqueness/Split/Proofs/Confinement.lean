/-
The values of the discs near a path are near those of the path itself.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Stability

/-!
# The values of the discs of a path

In an admissible based diagram let `J₀` be a path of some data.  The generators and the values of
the discs of `J₀` in classes avoiding the basepoints form a set such that near `J₀` the discs of the
paths of the data in such classes stay in any open set around it: by compactness they converge to
chains of discs of `J₀`, whose classes avoid the basepoints by positivity.

## Main results

* `FloerTheory.BorderedUniqueness.mem_of_isChainLimit`: limits of values lie on the chain.
* `FloerTheory.BorderedUniqueness.exists_subseq_tendsto_value`: values converge to values at `J₀`.
* `FloerTheory.BorderedUniqueness.eventually_forall_value_mem`: near `J₀` they are near those of
  `J₀`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Along a chain limit every limit of values is a value of the chain. -/
theorem mem_of_isChainLimit {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ}
    {p : Fin (m + 1) → W} {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit f m p v c)
    (hv : ∀ i, ContinuousOn (v i) (Icc (0 : ℝ) 1 ×ˢ univ)) {z : ℕ → ℝ × ℝ}
    (hz : ∀ n, z n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {a : W}
    (ha : Tendsto (fun n => f n (z n)) atTop (𝓝 a)) :
    a ∈ range p ∪ ⋃ i, v i '' (Icc (0 : ℝ) 1 ×ˢ univ) := by
  by_contra hmem
  simp only [mem_union, mem_range, mem_iUnion, not_or, not_exists] at hmem
  obtain ⟨hp, hvi⟩ := hmem
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ j, ε ≤ dist a (p j) := by
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => dist a (p j)
    exact ⟨dist a (p j₀), dist_pos.2 (Ne.symm (hp j₀)), hj₀⟩
  obtain ⟨R, hR⟩ := h.neck (ε / 2) (half_pos hε)
  -- eventually the time is near a centre
  have hnear : ∀ᶠ n in atTop, ∃ i, |(z n).2 - c n i| ≤ R := by
    filter_upwards [hR, Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε),
      eventually_all.2 fun i => eventually_all.2 fun k =>
        eventually_imp_distrib_left.2 fun hik : i < k =>
          (h.gap i k hik).eventually_gt_atTop 0] with n hn hna hord
    by_contra hne
    simp only [not_exists, not_le, lt_abs] at hne
    -- the gap holding the time: as many centres as lie before it
    have hmono : StrictMono (c n) := fun i k hik => sub_pos.1 (hord i k hik)
    set s : Finset (Fin m) := Finset.univ.filter fun i => c n i < (z n).2
    have hlt : ∀ i : Fin m, c n i < (z n).2 ↔ (i : ℕ) < s.card := by
      intro i
      constructor
      · intro hi
        have hsub : Finset.Iic i ⊆ s := fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (hmono.monotone (Finset.mem_Iic.1 hk)).trans_lt hi⟩
        simpa [Fin.card_Iic] using Nat.lt_of_succ_le (by simpa using Finset.card_le_card hsub)
      · intro hi
        by_contra hge
        have hsub : s ⊆ Finset.Iio i := fun k hk => Finset.mem_Iio.2 (hmono.lt_iff_lt.1
          ((Finset.mem_filter.1 hk).2.trans_le (not_lt.1 hge)))
        have := Finset.card_le_card hsub
        rw [Fin.card_Iio] at this
        omega
    have hcard : s.card < m + 1 := Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin m))
    have hfar' := hn ⟨s.card, hcard⟩ (z n) (hz n) (fun i hi => ?_) fun i hi => ?_
    · linarith [hfar ⟨s.card, hcard⟩, dist_triangle_left a (p ⟨s.card, hcard⟩) (f n (z n))]
    · have hi' := (hlt i).2 (by simpa [Fin.lt_def] using hi)
      rcases hne i with h' | h' <;> linarith
    · have hi' : ¬ c n i < (z n).2 := fun h' => by
        have := (hlt i).1 h'
        simp [Fin.le_def] at hi
        omega
      rcases hne i with h' | h' <;> linarith
  obtain ⟨i, hi⟩ : ∃ i, ∃ᶠ n in atTop, |(z n).2 - c n i| ≤ R := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨n, hn, i, hi⟩ := ((eventually_all.2 hno).and hnear).exists
    exact hn i hi
  obtain ⟨θ, hθ, hθi⟩ := extraction_of_frequently_atTop hi
  obtain ⟨q, hq, κ, hκ, hlim⟩ := (isCompact_Icc.prod
    (isCompact_Icc (a := -R) (b := R))).tendsto_subseq
    (x := fun n => ((z (θ n)).1, (z (θ n)).2 - c (θ n) i))
    fun n => ⟨(hz (θ n)).1, abs_le.1 (hθi n)⟩
  refine hvi i ⟨q, ⟨hq.1, mem_univ _⟩, tendsto_nhds_unique ?_ (ha.comp (hθ.comp hκ).tendsto_atTop)⟩
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hcont := ((hv i) q ⟨hq.1, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hlim, Eventually.of_forall fun n => ⟨(hz _).1, mem_univ _⟩⟩)
  filter_upwards [(hθ.comp hκ).tendsto_atTop.eventually (h.tendsto i R (η / 2) (half_pos hη)),
    Metric.tendsto_nhds.1 hcont (η / 2) (half_pos hη)] with n hn hn'
  have h1 := hn ((z (θ (κ n))).1, (z (θ (κ n))).2 - c (θ (κ n)) i)
    ⟨(hz _).1, abs_le.1 (hθi (κ n))⟩
  simp only [Function.comp_apply, sub_add_cancel, Prod.mk.eta] at h1 hn' ⊢
  linarith [dist_triangle (f (θ (κ n)) (z (θ (κ n))))
    (v i ((z (θ (κ n))).1, (z (θ (κ n))).2 - c (θ (κ n)) i)) (v i q)]

variable {D : BasedDiagram} (A : AnalyticData D)

/-- The generators and the values of the discs of `J` in classes avoiding the basepoints. -/
def discValues (D : BasedDiagram)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    Set (SymmetricProductSpace D.Surface D.d) :=
  range (Subtype.val : D.Generator → _) ∪
    {a | ∃ (x y : D.Generator) (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        ∃ z, u z = a}

variable {A} {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The links of a chain of discs of classes avoiding the basepoints avoid them. -/
theorem isWFree_of_chain (A : AnalyticData D) (hJ₀ : A.IsPath J₀) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : ℕ → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x y}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {m : ℕ}
    {p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d}
    (hp : ∀ j, p j ∈ TR.lowerTorus D ∩ TR.upperTorus D) (hp0 : p 0 = x)
    (hpl : p (Fin.last m) = y)
    (hu : ∀ n, ∃ h : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x y (u n),
      Quot.mk _ ⟨u n, h⟩ = φ n ∧ IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {v : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : ∀ i : Fin m,
      WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) (p i.castSucc) (p i.succ)}
    (hψ : ∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (TR.lowerTorus D) (TR.upperTorus D)
      (p i.castSucc) (p i.succ) (ψ i))
    {c : ℕ → Fin m → ℝ}
    (hlim : IsChainLimit (fun n z => e (stripForm (u n) z)) m (e ∘ p)
      (fun i z => e (stripForm (v i) z)) c) (i : Fin m) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (ψ i) := by
  obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hnn : ∀ i l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) (ψ i) n →
      0 ≤ n := fun i l n hn => hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ₀.2.1 (hψ i)
    (by rw [iUnion_union_distrib]; exact D.w_notMem l) hn
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (TR.lowerTorus D) (TR.upperTorus D)) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  choose hW hcls hfree using hu
  choose hWv hclass _ using fun i => (hψ i).2
  match m with
  | 0 => exact i.elim0
  | m + 1 =>
    subst hp0 hpl
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P T.isClosedEmbedding.continuous
      T.isClosedEmbedding.injective hp (fun n => ⟨_, hW n⟩) fun i => ⟨v i, hWv i⟩).exists
    have hle := hfree n
    rw [(hcls n).symm.trans (hn.trans (congrArg (GLUA.juxtaposeChain p) (funext hclass)))] at hle
    exact GLUA.isWFree_of_le_zero D.w_notMem
      (GLUA.multiplicity_le_of_juxtaposeChain D.w_notMem hp
        (fun l k hk => ((hle l k).1 hk).le) hnn i) (hnn i)

/-- Values of discs of paths tending to `J₀` have a subsequence tending to a value at `J₀`. -/
theorem exists_subseq_tendsto_value (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀)
    {q : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hq : Tendsto q atTop (𝓝[{K | A.IsPath K}] J₀))
    {a : ℕ → SymmetricProductSpace D.Surface D.d} (ha : ∀ n, a n ∈ discValues D (q n)) :
    ∃ (σ : ℕ → ℕ) (b : SymmetricProductSpace D.Surface D.d), StrictMono σ ∧
      b ∈ discValues D J₀ ∧ Tendsto (a ∘ σ) atTop (𝓝 b) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Finite D.Generator := D.finite_generator
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have he := T.isClosedEmbedding.isEmbedding
  have : FirstCountableTopology (SymmetricProductSpace D.Surface D.d) :=
    he.isInducing.firstCountableTopology
  by_cases hgen : ∃ x : D.Generator, ∃ᶠ n in atTop, a n = x.1
  · obtain ⟨x, hx⟩ := hgen
    obtain ⟨σ, hσ, hσx⟩ := extraction_of_frequently_atTop hx
    exact ⟨σ, x.1, hσ, Or.inl ⟨x, rfl⟩, tendsto_const_nhds.congr fun n => (hσx n).symm⟩
  simp only [not_exists, not_frequently] at hgen
  -- fixed ends along a subsequence
  have hdisc : ∀ᶠ n in atTop, ∃ p : D.Generator × D.Generator, A.IsPath (q n) ∧
      ∃ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) p.1.1 p.2.1,
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (q n) (TR.lowerTorus D) (TR.upperTorus D) p.1.1 p.2.1 φ,
          ∃ z, u z = a n ∧ z ≠ StripPath.bottomPoint ∧ z ≠ StripPath.topPoint := by
    filter_upwards [eventually_all.2 hgen, hq eventually_mem_nhdsWithin] with n hn hn'
    rcases ha n with ⟨x, hx⟩ | ⟨x, y, φ, hφ, u, hu, z, hz⟩
    · exact absurd hx.symm (hn x)
    refine ⟨(x, y), hn', φ, hφ, u, hu, z, hz, fun h => hn x ?_, fun h => hn y ?_⟩
    · rw [← hz, h, hu.2.choose.1 _ rfl]
    · rw [← hz, h, hu.2.choose.2.1 _ rfl]
  obtain ⟨⟨x, y⟩, hxy⟩ : ∃ p : D.Generator × D.Generator, ∃ᶠ n in atTop, A.IsPath (q n) ∧
      ∃ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) p.1.1 p.2.1,
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (q n) (TR.lowerTorus D) (TR.upperTorus D) p.1.1 p.2.1 φ,
          ∃ z, u z = a n ∧ z ≠ StripPath.bottomPoint ∧ z ≠ StripPath.topPoint := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨n, hn, p, hp⟩ := ((eventually_all.2 hno).and hdisc).exists
    exact hn p hp
  obtain ⟨θ, hθ, hθxy⟩ := extraction_of_frequently_atTop hxy
  choose hpath φ hφ u hu z hz hzb hzt using hθxy
  choose hacs hW hcls hhol using hu
  have hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n) := fun n =>
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hpath n) (hW n) (hhol n)).1
  -- bounded energy
  obtain ⟨M, hM⟩ := exists_forall_multiplicity_le A hD x y
  obtain ⟨⟨B, hB⟩, hsmall⟩ := exists_eventually_dirichlet_le_and_small A hJ₀ T x y M
  have hqθ := hq.comp hθ.tendsto_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hqθ.eventually hB)
  set ν : ℕ → ℕ := fun n => n + L
  have hν : StrictMono ν := strictMono_id.add_const L
  have hmoduli : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (q (θ n)) (TR.lowerTorus D)
      (TR.upperTorus D) x.1 y.1 (φ n) := fun n => ⟨hacs n, hW n, hcls n, hhol n⟩
  have hchain := Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀ (fun n => hacs (ν n))
    ((hqθ.mono_right nhdsWithin_le_nhds).comp hν.tendsto_atTop) T (fun n => hW (ν n))
    (fun n => hhol (ν n)) (fun n => hsm (ν n))
    (fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, ((hqθ.comp hν.tendsto_atTop).eventually
      hr.2).mono fun n hn => hn _ (hφ _) _ (hmoduli _)⟩)
    (B := B) fun n => hL _ le_add_self _ (hM _ (hpath _) _ (hφ _) _ (hmoduli _)) _ (hmoduli _)
  obtain ⟨σ, hσ, m, p, v, c, hp, hp0, hpl, hv, hlim⟩ :=
    hchain.exists_discs he hJ₀.1 fun n => hW (ν n)
  choose ψ hψ using fun i => (hv i).1
  -- the links avoid the basepoints
  have hfree : ∀ i, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (ψ i) :=
    isWFree_of_chain A hJ₀ T hp hp0 hpl (fun n => ⟨hW (ν (σ n)), hcls (ν (σ n)), hφ _⟩) hψ hlim
  -- a limit of the values
  obtain ⟨b, -, κ, hκ, hb⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => a (θ (ν (σ n)))) fun n => mem_univ _
  have hstrip : ∀ n, ∃ t : ℝ × unitInterval, StripPath.stripPoint t = z n := fun n => by
    rcases StripPath.eq_or_mem_range (z n) with h | h | h
    exacts [absurd h (hzb n), absurd h (hzt n), h]
  choose t ht using hstrip
  have hcont : ∀ i, ContinuousOn (fun z => e (stripForm (v i) z)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    fun i => (he.continuous.comp ((v i).continuous.comp (StripPath.stripPoint.continuous.comp
      (continuous_snd.prodMk ((continuous_projIcc (h := zero_le_one)).comp
        continuous_fst))))).continuousOn.congr fun s hs => by
      simp only [Function.comp_apply]
      rw [projIcc_of_mem _ hs.1, ← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm]
  have hlimκ : IsChainLimit (fun n z => e (stripForm (u (ν (σ (κ n)))) z)) m (e ∘ p)
      (fun i z => e (stripForm (v i) z)) fun n => c (κ n) :=
    ⟨fun i j hij => (hlim.gap i j hij).comp hκ.tendsto_atTop,
      fun i R ε hε => hκ.tendsto_atTop.eventually (hlim.tendsto i R ε hε), hlim.end_bot,
      hlim.end_top, fun ε hε => (hlim.neck ε hε).imp fun R hR => hκ.tendsto_atTop.eventually hR⟩
  have hmem := mem_of_isChainLimit hlimκ hcont
    (z := fun n => (((t (ν (σ (κ n)))).2 : ℝ), (t (ν (σ (κ n)))).1))
    (fun n => ⟨(t _).2.2, mem_univ _⟩) (a := e b)
    (((he.continuous.tendsto b).comp hb).congr fun n => by
      simp only [Function.comp_apply]
      rw [← StripPath.stripArc_eq_stripForm, StripPath.stripArc_apply, Prod.mk.eta, ht, hz])
  refine ⟨θ ∘ ν ∘ σ ∘ κ, b, hθ.comp (hν.comp (hσ.comp hκ)), ?_, hb⟩
  rcases hmem with ⟨j, hj⟩ | hmem
  · exact Or.inl ⟨⟨p j, hp j⟩, he.injective hj⟩
  · obtain ⟨i, s, hs, hsb⟩ := mem_iUnion.1 hmem
    refine Or.inr ⟨⟨_, hp i.castSucc⟩, ⟨_, hp i.succ⟩, ψ i, hfree i, v i, hψ i,
      StripPath.stripPoint (s.2, ⟨s.1, hs.1⟩), he.injective ?_⟩
    rw [← hsb, ← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm]

/-- **Near a path the discs are near its discs.** -/
theorem eventually_forall_value_mem (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O) (hsub : discValues D J₀ ⊆ O) :
    ∀ᶠ K in 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      A.IsPath K}] J₀, discValues D K ⊆ O := by
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  by_contra h
  obtain ⟨q, hq, hqO⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  choose a ha haO using fun n => not_subset.1 (hqO n)
  obtain ⟨σ, b, -, hb, hlim⟩ := exists_subseq_tendsto_value hD hJ₀ hq ha
  obtain ⟨n, hn⟩ := (hlim.eventually (hO.mem_nhds (hsub hb))).exists
  exact haO _ hn

end FloerTheory.BorderedUniqueness

end
