/-
A regular orbit that is alone in its domain persists for all nearby paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.LowPersistence
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.AvoidedRegions

/-!
# Persistence of a lonely regular orbit

Let the classes with a domain `f` have together one orbit of discs of a path `J₀`, which is regular
of index one.  If the non-constant discs of `J₀` with domains below `f` have index at least one,
discs with domain `f` of nearby paths converge to this orbit up to translation.  So every nearby
path has one orbit in these classes.  The domain may be positive at basepoints.

## Main results

* `FurtherProofs.TautFoliation.eventually_ncard_eq_one`.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Filter Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open scoped Manifold ContDiff ENNReal NNReal Topology

variable {D : PointedDiagram} (A : AnalyticData D)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) {x y : D.Generator} {f : D.Surface → ℤ}

include hJ₀ in
/-- The discs in the classes with domain `f` of the paths near `J₀` have bounded Dirichlet
integrals. -/
private theorem exists_dirichlet_le {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) :
    ∃ B : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 ψ, dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  obtain ⟨F, ⟨hfin, hoff, hV, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := A.isTrivialisedFamily_refl.exists_eventually_energy_le_mul (G := G)
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
    (isChartNull_iUnion fun k =>
      (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    A.meetsEveryRegion ⟨hV, hdiag, hBV, hT, hg⟩ (empty_subset _) hJ₀
    (l := 𝓝[𝒥] J₀) (τ := fun _ => 0) tendsto_const_nhds (K := fun K => K)
    nhdsWithin_le_nhds (hmem.mono fun _ hK => hK.1) (hmem.mono fun K hK s hs x hx => by
      rw [pullbackPath_refl]
      exact ContinuousLinearMap.ext fun v => hK.2.1 s hs x hx v)
  obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G he
    (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z ∈ A.marked, f z ≤ M := by
    obtain ⟨M, hM⟩ := (hfin.image fun z => (f z).toNat).bddAbove
    exact ⟨M, fun z hz => (Int.self_le_toNat _).trans
      (Int.ofNat_le.2 (hM (mem_image_of_mem (fun z => (f z).toNat) hz)))⟩
  refine ⟨(C' * C : ℝ≥0) * M, ?_⟩
  filter_upwards [hC, hmem] with K hCK hK x y ψ hψ u hu
  obtain ⟨hsm, hexp⟩ :=
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2
  refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hu.2.2.2.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, mul_assoc,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  gcongr
  exact hCK x.1 y.1 ψ u hu (EN.energy_ball_ne_top hsm hexp) M fun z hz n hn =>
    ((hψ z (hmarked z hz) n).1 hn).le.trans (hM z hz)

variable
  (hlower : ∀ p ∉ ⋃ k, range (D.lower k), ∃ q ∈ connectedComponentIn (⋃ k, range (D.lower k))ᶜ p,
    q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f q = 0)
  (hupper : ∀ p ∉ ⋃ k, range (D.upper k), ∃ q ∈ connectedComponentIn (⋃ k, range (D.upper k))ᶜ p,
    q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧ f q = 0)
  (hlow : ∀ (p q : SymmetricProductSpace D.Surface D.d)
    (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
    (∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n →
      n ≤ f z) →
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      p q χ, (∃ z z', v z ≠ v z') →
      ∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ ν → 1 ≤ ν)

include hJ₀ hlower hupper hlow

/-- Discs in the classes with domain `f` of paths tending to `J₀` have, up to translation, a
subsequence that tends to a disc of such a class of `J₀`. -/
private theorem exists_tendsto_of_domain
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (ht : Tendsto K atTop (𝓝[{K | A.IsPath K}] J₀))
    {ψ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hψ : ∀ n, IsDomain (range ∘ D.lower) (range ∘ D.upper) (ψ n) f)
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (ψ n) 1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (ψ n)) :
    ∃ (σ : ℕ → ℕ) (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ₀ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ₀ f ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ₀ ∧
      (∀ n, IsTranslate (u (σ n)) (w n)) ∧ Tendsto w atTop (𝓝 v) := by
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := exists_dirichlet_le A hJ₀ (f := f) T.contMDiff
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ht.eventually (hB.and hmem))
  have htL : Tendsto (fun n => K (n + L)) atTop (𝓝[𝒥] J₀) := ht.comp (tendsto_add_atTop_nat L)
  have hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u (n + L)) := fun n =>
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hL _ le_add_self).2
      (hu (n + L)).2.1 (hu (n + L)).2.2.2).1
  have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (u (n + L))) univ ≤ ENNReal.ofReal B :=
    fun n => (hL _ le_add_self).1 x y _ (hψ _) _ (hu _)
  have hsmall' : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u (n + L))) w‖ ^ 2) ≤ ENNReal.ofReal η :=
    fun η hη => by
      obtain ⟨r, hr, hev⟩ :=
        exists_eventually_small_energy A (hψ 0) hlower hupper hJ₀ T.contMDiff hη
      exact ⟨r, hr, (htL.eventually hev).mono fun n hn => hn x y _ (hψ _) _ (hu _) (hsm n)⟩
  obtain ⟨σ, hσ, ψ₀, hev⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => K (n + L)) (htL.mono_right nhdsWithin_le_nhds) (fun n => hu (n + L)) hsm hB'
    hsmall'
  obtain ⟨L', hL'⟩ := eventually_atTop.1 hev
  set ρ : ℕ → ℕ := fun n => σ (n + L') + L
  have hρ : StrictMono ρ := (hσ.comp fun _ _ h => Nat.add_lt_add_right h L').add_const L
  have hcls : ∀ n, ψ (ρ n) = ψ₀ := fun n => hL' _ le_add_self
  have hψ₀ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ₀ f := hcls 0 ▸ hψ _
  obtain ⟨F, ⟨hfin, hoff, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨k, pt, -, hpt⟩ := hfin.fin_param
  have hptm : ∀ i, pt i ∈ A.marked := fun i => hpt.subset (mem_range_self i)
  have hptoff : ∀ i, pt i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun i h => disjoint_left.1 hoff (hptm i) (by rwa [iUnion_union_distrib])
  choose hJ hW hclass hhol using fun n => hu (ρ n)
  have hsub : Tendsto (fun n => σ (n + L')) atTop atTop :=
    hσ.tendsto_atTop.comp (tendsto_add_atTop_nat L')
  obtain ⟨τ, w, v, hτ, hv, hw, hlim⟩ :=
    (Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀ hJ
      ((ht.mono_right nhdsWithin_le_nhds).comp hρ.tendsto_atTop) T hW hhol
      (fun n => hsm (σ (n + L')))
      (fun η hη => (hsmall' η hη).imp fun r hr => ⟨hr.1, hsub.eventually hr.2⟩)
      (fun n => hB' (σ (n + L')))).exists_tendsto_translate_class
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hptoff (φ := ψ₀) (n₀ := f ∘ pt)
      (fun l n hn => ((hψ₀ _ (hptoff l) n).1 hn).le) (hcls 0 ▸ hμ _)
      (fun p q χ v hv l n hn => hasClassMultiplicity_nonneg
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
        A.meetsEveryRegion hV hBV hJ₀.2.1 hv (disjoint_left.1 hoff (hptm l)) hn)
      (fun p _ q _ χ hχ v hv hne ν hν => hlow p q χ
        (fun z hz n hn => by obtain ⟨l, rfl⟩ := hpt.superset hz; exact hχ l n hn) v hv hne ν hν)
      T.isClosedEmbedding.isEmbedding hJ₀.1 hW fun n => (hclass n).trans (hcls n)
  exact ⟨ρ ∘ τ, w, ψ₀, v, hρ.comp hτ, hψ₀, hv, hw, hlim⟩

/-- **A lonely regular orbit persists.**  Let the domain `f` vanish somewhere in each component of
the surface without either family of circles, let the non-constant discs of `J₀` with domains below
`f` have index at least one, and let the classes from `x` to `y` with domain `f` have index one and
together one orbit of discs of `J₀`, which is regular.  Then for every path near `J₀` they have one
orbit. -/
theorem eventually_ncard_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1)
    (hone : (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1)
    (hreg : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 ψ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 u) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀,
      (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 := by
  classical
  have hdisc : TR.HasDiscIndex A p := A.hasDiscIndex hp hp'
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨φ₀, hφ₀, u₀, hu₀, rfl⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  have hne : ∃ z z', u₀ z ≠ u₀ z' := CPT.not_forall_eq_of_isMaslovIndex_one
    (fun ν hν => (TR.existsUnique_isMaslovIndex φ₀).unique hν (hindex φ₀ hφ₀))
    hu₀.2.choose hu₀.2.choose_spec.1
  have hsm₀ : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)), TR.IsDisc A ⟨J₀, hJ₀⟩ a b u →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u a.1 b.1 :=
    fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, hdim, -⟩ :=
    Persistence.exists_regular_chart A (J₀ := ⟨J₀, hJ₀⟩) hp hp' hdisc hsm₀ hu₀ hne
      (hreg φ₀ hφ₀ u₀ hu₀) (hindex φ₀ hφ₀)
  let J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun K => if A.IsPath K then K else J₀
  have hJ' : ∀ K, A.IsPath (J' K) := fun K => by
    simp only [J']
    split_ifs with hK
    exacts [hK, hJ₀]
  have heq : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, J' K = K := hmem.mono fun K hK => if_pos hK
  have ht' : Tendsto J' (𝓝[𝒥] J₀) (𝓝 J₀) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun K hK => hK.symm)
  have hexists := Persistence.eventually_nonempty_inter A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h
    (fun K => (hJ' K).1) ht' hu₀ hξ hsurj (univ_mem : univ ∈ 𝓝 u₀)
  obtain ⟨U, hU, huniq⟩ := Persistence.exists_nhds_isTranslate A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h
    (fun K => (hJ' K).1) ht'
    (fun u hu => hsm₀ x y u (TR.mem_moduliSpace_iff_isDisc.1 hu).1)
    (Eventually.of_forall fun K u hu =>
      isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hJ' K) hu.2.1 hu.2.2.2)
    hu₀ hne hξ hsurj (by exact_mod_cast hdim)
  have hclass₀ := TR.eventually_class_eq hu₀.2.choose
  set M := fun K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
    {v | ∃ ψ, IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 ψ}
  -- a sequence of discs of nearby paths tends, up to translation, to the one at `J₀`
  have hcompact : ∀ (K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Tendsto K atTop (𝓝[𝒥] J₀) → (∀ n, v n ∈ M (K n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ n in atTop, ∃ w, IsTranslate (v (σ n)) w ∧ w ∈ U ∧
        w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K (σ n)) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ₀ := by
    intro K v hK hv
    choose ψ hψ hv using hv
    obtain ⟨σ, w, ψ₀, v₀, hσ, hψ₀, hv₀, hw, hlim⟩ :=
      exists_tendsto_of_domain A hJ₀ hlower hupper hlow hK hψ (fun n => hindex _ (hψ n)) hv
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (show IsTranslate v₀ u₀ from by
      have h0 : {z | IsTranslate v₀ z} ∈ ({{z | IsTranslate u₀ z}} : Set _) :=
        hO.le (mem_iUnion₂.2 ⟨ψ₀, hψ₀, v₀, hv₀, rfl⟩)
      exact (Set.ext_iff.1 (mem_singleton_iff.1 h0) u₀).2 (IsTranslate.refl u₀))
    have hlim' : Tendsto (fun n => translate τ (w n)) atTop (𝓝 u₀) :=
      hτ ▸ Persistence.tendsto_translate hlim tendsto_const_nhds
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [hlim'.eventually hU, hlim'.eventually hclass₀] with n hnU hn
    obtain ⟨τ', hτ'⟩ := GLUB.exists_translate_eq (hw n)
    have htr : IsTranslate (v (σ n)) (translate τ (w n)) :=
      (Set.ext_iff.1 (hw n).setOf_eq _).1 (GLUB.isTranslate_translate τ (w n))
    obtain ⟨hJK, hW, hcls, hhol⟩ :=
      translate_mem_moduliSpace (hτ' ▸ translate_mem_moduliSpace (hv (σ n)) τ') τ
    exact ⟨_, htr, hnU, hJK, hW, (hn hW).trans hu₀.2.choose_spec.1, hhol⟩
  have hone' : ∀ᶠ K in 𝓝[𝒥] J₀, ∀ v ∈ M K, ∀ v' ∈ M K, IsTranslate v v' := by
    by_contra hcon
    obtain ⟨K, hK, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    push Not at hbad
    choose v hv v' hv' hvv using hbad
    obtain ⟨σ, hσ, h1⟩ := hcompact K v hK hv
    obtain ⟨σ', hσ', h2⟩ :=
      hcompact (K ∘ σ) (v' ∘ σ) (hK.comp hσ.tendsto_atTop) fun n => hv' (σ n)
    have hKσ : Tendsto (fun n => K (σ (σ' n))) atTop (𝓝[𝒥] J₀) :=
      hK.comp (hσ.comp hσ').tendsto_atTop
    obtain ⟨n, ⟨⟨a, ha, haU, ham⟩, b, hb, hbU, hbm⟩, hun, hKn⟩ :=
      (((hσ'.tendsto_atTop.eventually h1).and h2).and
        ((hKσ.eventually huniq).and (hKσ.eventually heq))).exists
    have hab := hun a ⟨hKn.symm ▸ ham, haU⟩ b ⟨hKn.symm ▸ hbm, hbU⟩
    refine hvv (σ (σ' n)) ?_
    exact (Set.ext_iff.1 ((ha.setOf_eq.symm.trans hab.setOf_eq.symm).trans hb.setOf_eq)
      (v' (σ (σ' n)))).2 (IsTranslate.refl _)
  filter_upwards [hexists, heq, hone'] with K ⟨v, hv, _⟩ hK h1
  rw [hK] at hv
  refine Set.ncard_eq_one.2 ⟨{z | IsTranslate v z}, eq_singleton_iff_unique_mem.2
    ⟨mem_iUnion₂.2 ⟨φ₀, hφ₀, v, hv, rfl⟩, fun Q hQ => ?_⟩⟩
  obtain ⟨ψ, hψ, w, hw, rfl⟩ := mem_iUnion₂.1 hQ
  exact (h1 v ⟨φ₀, hφ₀, hv⟩ w ⟨ψ, hψ, hw⟩).setOf_eq

end FurtherProofs.TautFoliation
