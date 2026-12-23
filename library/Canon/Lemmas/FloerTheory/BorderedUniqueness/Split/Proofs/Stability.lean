/-
Counts of the discs of classes avoiding given points are stable at a path regular for them.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence

/-!
# Stability of the counts of classes that avoid given points

Let `w` be points off the circles of an admissible based diagram, the basepoints among them, and
`J₀` a path of the data at which the non-constant discs of classes of index at most one that avoid
`w` are regular.  Nothing is asked of the other classes, so `J₀` may be a split path.  Then for all
paths of the data near `J₀`, every class of index one avoiding `w` has finitely many discs up to
translation, as many as at `J₀`.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_forall_finite_and_ncard_eq`: the stability.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {D : BasedDiagram} (A : AnalyticData D)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- In an admissible diagram the discs of paths of the data between two generators, in classes
avoiding the basepoints, have bounded multiplicities at the marked points. -/
theorem exists_forall_multiplicity_le (hD : D.IsAdmissible) (x y : D.Generator) :
    ∃ M : ℕ, ∀ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      A.IsPath K → ∀ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ) := by
  obtain ⟨F, ⟨hfin, hoff, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  let R : Set (A.marked → ℤ) :=
    {v | ∃ (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (f : D.Surface → ℤ),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) ∧ v = fun z => f z.1}
  choose φ f hφ hf hpos hv using fun v : R => v.2
  have : Finite R := by
    refine finite_of_nonneg_domain hfin ?_ A.meetsEveryRegion hD f (fun c c' => ?_)
      (fun c z hz => hpos c z (hmarked z hz)) fun c => ?_
    · rw [Manifold3.circleSet, Manifold3.circleSet, ← iUnion_union_distrib]
      exact hoff
    · refine IsDomain.isPeriodicDomain_sub (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) (hf c) (hf c') ?_
      rintro _ ⟨m, rfl⟩
      have h0 : ∀ c : R, f c (D.w m) = 0 := fun c =>
        (hφ c m _).1 ((hf c _ (D.w_notMem m) _).2 rfl)
      simp [h0]
    · refine (finite_singleton c).subset fun c' hc' => Subtype.ext ?_
      rw [hv c', hv c]
      exact funext fun z => hc' z.2
  have : Finite A.marked := hfin.to_subtype
  obtain ⟨M, hM⟩ := (finite_range fun c : R × A.marked => (c.1.1 c.2).toNat).bddAbove
  refine ⟨M, fun K hK ψ hψ u hu z hz n hn => ?_⟩
  obtain ⟨g, hg, hg0⟩ := exists_nonneg_isDomain (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion hV hBV hK.2.1 hu
  rw [(hg z (hmarked z hz) n).1 hn]
  exact (Int.self_le_toNat _).trans (Int.ofNat_le.2
    (hM ⟨(⟨fun z => g z.1, ψ, g, hψ, hg, hg0, rfl⟩, ⟨z, hz⟩), rfl⟩))

/-- Near a path of the data the discs of classes avoiding the basepoints, with bounded
multiplicities at the marked points, have bounded Dirichlet integrals and small energy on small
squares. -/
theorem exists_eventually_dirichlet_le_and_small (hJ₀ : A.IsPath J₀) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (TR.upperTorus D) (TR.lowerTorus D) e)
    (x y : D.Generator) (M : ℕ) :
    (∃ B : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀,
      ∀ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B) ∧
    ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀,
      ∀ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm u) q‖ ^ 2) ≤ ENNReal.ofReal η := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K := eventually_mem_nhdsWithin
  have hnd : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ A.nearDiagonal, K s q =
      pullbackPath (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞)
        (complexStructurePath (SymmetricProductSpace D.Surface D.d)) s q :=
    hmem.mono fun K hK s hs q hq => by
      rw [pullbackPath_refl]
      exact ContinuousLinearMap.ext fun v => hK.2.1 s hs q hq v
  refine ⟨?_, fun η hη => ?_⟩
  · obtain ⟨F, ⟨-, -, hV, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
    obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
      (M := SymmetricProductSpace D.Surface D.d)
    obtain ⟨C, hC⟩ := A.isTrivialisedFamily_refl.exists_eventually_energy_le_mul (G := G)
      (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
      (isChartNull_iUnion fun k =>
        (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
          (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
      A.meetsEveryRegion ⟨hV, hdiag, hBV, hT, hg⟩ (empty_subset _) hJ₀
      (l := 𝓝[{K | A.IsPath K}] J₀) (τ := fun _ => 0) tendsto_const_nhds (K := fun K => K)
      nhdsWithin_le_nhds (hmem.mono fun _ hK => hK.1) hnd
    obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G T.contMDiff
      (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
    refine ⟨(C' * C : ℝ≥0) * M, ?_⟩
    filter_upwards [hC, hmem] with K hCK hK φ hM u hu
    obtain ⟨hsm, hexp⟩ :=
      isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2
    refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
      fun z hz => ((hu.2.2.2.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt).trans ?_
    rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, mul_assoc,
      ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    gcongr
    exact hCK x.1 y.1 φ u hu (EN.energy_ball_ne_top hsm hexp) M hM
  · obtain ⟨r, hr, hev⟩ := A.exists_eventually_small_energy_stripForm
      A.isTrivialisedFamily_refl (empty_subset _) hJ₀ (l := 𝓝[{K | A.IsPath K}] J₀)
      (τ := fun _ => 0) tendsto_const_nhds (K := fun K => K) nhdsWithin_le_nhds
      (hmem.mono fun _ hK => hK.1) hnd T.contMDiff hη
    refine ⟨r, hr, ?_⟩
    filter_upwards [hev, hmem] with K h hK φ hφ u hu
    exact h x.1 y.1 φ hφ u hu
      (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2).1

/-- **Stability.**  If the non-constant discs at `J₀` of classes of index at most one avoiding `w`
are regular, then the paths of the data near `J₀` have, in all classes of index one avoiding `w`,
finitely many discs up to translation, as many as `J₀`. -/
theorem eventually_forall_finite_and_ncard_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hD : D.IsAdmissible) (hJ₀ : A.IsPath J₀) {j : ℕ} {w : Fin j → D.Surface}
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hbase : range D.w ⊆ range w)
    (hreg : ∀ (x y : D.Generator)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ), μ ≤ 1 →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) w ψ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          TR.IsRegularDisc p J₀ (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 φ).ncard := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := secondCountableTopology_diskMaps D
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  have : Finite D.Generator := D.finite_generator
  refine eventually_all.2 fun x => eventually_all.2 fun y => ?_
  set l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}] J₀
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      in l, A.IsPath K := eventually_mem_nhdsWithin
  let Ω := {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
    IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u}
  have : FirstCountableTopology Ω := IsInducing.subtypeVal.firstCountableTopology
  let cls : Ω → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 := fun u => Quot.mk _ u
  let M : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Set Ω :=
    fun K => {u | IsWFree (range ∘ D.lower) (range ∘ D.upper) w (cls u) ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (cls u) 1 ∧
      u.1 ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 (cls u)}
  let π : Ω → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun u => {v | IsTranslate u.1 v}
  have hπ : ∀ {u u' : Ω}, π u = π u' → IsTranslate u.1 u'.1 := fun {u u'} h =>
    (h.symm ▸ IsTranslate.refl u'.1 : u'.1 ∈ π u)
  have himage : ∀ K φ, IsWFree (range ∘ D.lower) (range ∘ D.upper) w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ =
        π '' (M K ∩ cls ⁻¹' {φ}) := fun K φ hw1 hμ1 => by
    ext O
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hc : cls ⟨v, hv.2.choose⟩ = φ := hv.2.choose_spec.1
      exact ⟨⟨v, hv.2.choose⟩, ⟨⟨hc.symm ▸ hw1, hc.symm ▸ hμ1, hc.symm ▸ hv⟩, hc⟩, rfl⟩
    · rintro ⟨v, ⟨⟨-, -, hv⟩, hc⟩, rfl⟩
      exact ⟨v.1, (mem_singleton_iff.1 hc) ▸ hv, rfl⟩
  -- translates of the members are members of the same class
  have hstep : ∀ K, ∀ u ∈ M K, ∀ τ : ℝ,
      ∃ u' ∈ M K, u'.1 = translate τ u.1 ∧ cls u' = cls u := fun K u hu τ => by
    have h := translate_mem_moduliSpace hu.2.2 τ
    have hc : cls ⟨translate τ u.1, h.2.choose⟩ = cls u := h.2.choose_spec.1
    exact ⟨_, ⟨hc.symm ▸ hu.1, hc.symm ▸ hu.2.1, hc.symm ▸ h⟩, rfl, hc⟩
  have hlabπ : ∀ K, ∀ u ∈ M K, ∀ u' ∈ M K, π u = π u' → cls u = cls u' := by
    intro K u hu u' _ h
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (hπ h)
    obtain ⟨u'', -, hval, hc⟩ := hstep K u hu τ
    rw [← hc, Subtype.ext (hval.trans hτ)]
  have hnn : ∀ (a b : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a b),
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (TR.lowerTorus D) (TR.upperTorus D) a b ψ,
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ n → 0 ≤ n := by
    obtain ⟨F, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
    exact fun a b ψ v hv i n hn => hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ₀.2.1 hv
      (by rw [iUnion_union_distrib]; exact fun h => hw i h) hn
  have hfreeD : ∀ φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) w φ →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ := fun φ h m n => by
    obtain ⟨i, hi⟩ := hbase (mem_range_self m)
    exact hi ▸ h i n
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hsm₀ : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace D.Surface D.d)), TR.IsDisc A ⟨J₀, hJ₀⟩ a b u →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u a.1 b.1 :=
    fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2
  have hne : ∀ K, ∀ u ∈ M K, ∃ z z', u.1 z ≠ u.1 z' := fun K u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex (cls u)).unique hν hu.2.1) u.2 rfl
  have hlab : ∀ u : Ω, ∀ᶠ v in 𝓝 u, cls v = cls u := fun u =>
    ((continuous_subtype_val.tendsto u).eventually (TR.eventually_class_eq u.2)).mono
      fun v hv => hv v.2
  let J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) →
      EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun K => if A.IsPath K then K else J₀
  have hJ' : ∀ K, A.IsPath (J' K) := fun K => by
    simp only [J']
    split_ifs with hK
    exacts [hK, hJ₀]
  have heq : ∀ᶠ K in l, J' K = K := hmem.mono fun K hK => if_pos hK
  have ht' : Tendsto J' l (𝓝 J₀) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun K hK => hK.symm)
  -- each disc at the limit persists, and uniquely up to translation
  have hchart := fun u (hu : u ∈ M J₀) => Persistence.exists_regular_chart A (J₀ := ⟨J₀, hJ₀⟩)
    hp hp' hindex hsm₀ hu.2.2 (hne J₀ u hu)
    (hreg x y (cls u) 1 le_rfl hu.1 hu.2.1 u.1 hu.2.2 (hne J₀ u hu)) hu.2.1
  have hexists : ∀ u ∈ M J₀, ∀ U ∈ 𝓝 u, ∀ᶠ K in l, (M K ∩ U).Nonempty := by
    intro u hu U hU
    obtain ⟨U', hU', hsub⟩ := mem_nhds_subtype _ u U |>.1 hU
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, -, -⟩ := hchart u hu
    filter_upwards [Persistence.eventually_nonempty_inter A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h
      (fun K => (hJ' K).1) ht' hu.2.2 hξ hsurj hU', heq] with K ⟨v, hv, hvU⟩ hK
    rw [hK] at hv
    have hc : cls ⟨v, hv.2.choose⟩ = cls u := hv.2.choose_spec.1
    exact ⟨⟨v, hv.2.choose⟩, ⟨hc.symm ▸ hu.1, hc.symm ▸ hu.2.1, hc.symm ▸ hv⟩, hsub hvU⟩
  have hunique : ∀ u ∈ M J₀, ∃ U ∈ 𝓝 u, ∀ᶠ K in l, ∀ v ∈ M K ∩ U, ∀ v' ∈ M K ∩ U,
      π v = π v' := by
    intro u hu
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hfin, hdim, -⟩ := hchart u hu
    obtain ⟨U, hU, hev⟩ := Persistence.exists_nhds_isTranslate A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h
      (fun K => (hJ' K).1) ht'
      (fun v hv => hsm₀ x y v (TR.mem_moduliSpace_iff_isDisc.1 hv).1)
      (Eventually.of_forall fun K v hv =>
        isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hJ' K) hv.2.1 hv.2.2.2)
      hu.2.2 (hne J₀ u hu) hξ hsurj (by exact_mod_cast hdim)
    refine ⟨Subtype.val ⁻¹' U ∩ {v | cls v = cls u}, inter_mem
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) (hlab u), ?_⟩
    filter_upwards [hev, heq] with K hK hKJ v ⟨hv, hvU, hvc⟩ v' ⟨hv', hvU', hvc'⟩
    rw [hKJ] at hK
    exact (hK v.1 ⟨(show cls v = cls u from hvc) ▸ hv.2.2, hvU⟩ v'.1
      ⟨(show cls v' = cls u from hvc') ▸ hv'.2.2, hvU'⟩).setOf_eq.symm
  -- compactness up to translation, in all the classes at once
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨bd, hbd⟩ := exists_forall_multiplicity_le A hD x y
  obtain ⟨⟨B, hB⟩, hsmall⟩ := exists_eventually_dirichlet_le_and_small A hJ₀ T x y bd
  have hcompact : ∀ (q : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) (v : ℕ → Ω), Tendsto q atTop l →
      (∀ n, v n ∈ M (q n)) → ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u ∈ M J₀, ∃ z : ℕ → Ω,
        (∀ n, z n ∈ M (q (σ n)) ∧ π (z n) = π (v (σ n))) ∧ Tendsto z atTop (𝓝 u) := by
    intro q v hq hv
    obtain ⟨L, hL⟩ := eventually_atTop.1 (hq.eventually (hB.and hmem))
    have hqL : Tendsto (fun n => q (n + L)) atTop l := hq.comp (tendsto_add_atTop_nat L)
    have hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (v (n + L)).1 := fun n =>
      (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hL _ le_add_self).2
        (hv _).2.2.2.1 (hv _).2.2.2.2.2).1
    have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (v (n + L)).1) univ ≤ ENNReal.ofReal B :=
      fun n => (hL _ le_add_self).1 _ (hbd _ (hL _ le_add_self).2 _ (hfreeD _ (hv _).1) _
        (hv _).2.2) _ (hv _).2.2
    have hsmall' : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ n in atTop,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
          ∫⁻ a in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (v (n + L)).1) a‖ ^ 2) ≤ ENNReal.ofReal η :=
      fun η hη => by
        obtain ⟨r, hr, hev⟩ := hsmall η hη
        exact ⟨r, hr, (hqL.eventually hev).mono fun n hn =>
          hn _ (hfreeD _ (hv _).1) _ (hv _).2.2⟩
    obtain ⟨σ, hσ, φ, hev⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
      (J := fun n => q (n + L)) (hqL.mono_right nhdsWithin_le_nhds)
      (fun n => (hv (n + L)).2.2) hsm hB' hsmall'
    obtain ⟨L', hL'⟩ := eventually_atTop.1 hev
    set ρ : ℕ → ℕ := fun n => σ (n + L') + L
    have hρ : StrictMono ρ := (hσ.comp fun _ _ h => Nat.add_lt_add_right h L').add_const L
    have hcls : ∀ n, cls (v (ρ n)) = φ := fun n => hL' _ le_add_self
    have hφfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) w φ := hcls 0 ▸ (hv _).1
    have hφμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := hcls 0 ▸ (hv _).2.1
    choose hJ hW hclass hhol using fun n => (hv (ρ n)).2.2
    have hsub : Tendsto (fun n => σ (n + L')) atTop atTop :=
      hσ.tendsto_atTop.comp (tendsto_add_atTop_nat L')
    obtain ⟨τ, z, v₀, hτ, hv₀, hz, hlim⟩ :=
      (Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀ hJ
        ((hq.mono_right nhdsWithin_le_nhds).comp hρ.tendsto_atTop) T hW hhol
        (fun n => hsm (σ (n + L')))
        (fun η hη => (hsmall' η hη).imp fun r hr => ⟨hr.1, hsub.eventually hr.2⟩)
        (fun n => hB' (σ (n + L')))).exists_tendsto_translate_class
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hw (φ := φ) (n₀ := fun _ => 0)
        (fun i n hn => ((hφfree i n).1 hn).le) hφμ hnn
        (fun a ha b hb ψ hψ u hu hune ν hν => by
          by_contra hlt
          obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h1⟩ := Persistence.exists_regular_chart A
            (J₀ := ⟨J₀, hJ₀⟩) (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) hp hp' hindex hsm₀ hu hune
            (hreg ⟨a, ha⟩ ⟨b, hb⟩ ψ ν (by omega)
              (GLUA.isWFree_of_le_zero hw hψ (hnn a b ψ u hu)) hν u hu hune) hν
          exact hlt h1)
        T.isClosedEmbedding.isEmbedding hJ₀.1 hW fun n => (hclass n).trans (hcls n)
    have hc₀ : cls ⟨v₀, hv₀.2.choose⟩ = φ := hv₀.2.choose_spec.1
    choose t ht using fun n => GLUB.exists_translate_eq (hz n)
    choose z' hz' hzval hzc using fun n => hstep _ _ (hv (ρ (τ n))) (t n)
    refine ⟨ρ ∘ τ, hρ.comp hτ, ⟨v₀, hv₀.2.choose⟩,
      ⟨hc₀.symm ▸ hφfree, hc₀.symm ▸ hφμ, hc₀.symm ▸ hv₀⟩, z', fun n => ⟨hz' n, ?_⟩, ?_⟩
    · change {a | IsTranslate (z' n).1 a} = _
      rw [hzval n]
      exact (GLUB.isTranslate_translate (t n) _).setOf_eq
    · exact tendsto_subtype_rng.2 (hlim.congr fun n => (ht n).symm.trans (hzval n).symm)
  have hfin : (π '' M J₀).Finite := FloerAnalysis.Persistence.finite_image_of_seq_compact
    (fun u hu => by
      obtain ⟨U, hU, hev⟩ := hunique u hu
      exact ⟨U, hU, fun v hv =>
        (hev.self_of_nhdsWithin hJ₀) v hv u ⟨hu, mem_of_mem_nhds hU⟩⟩)
    fun v hv => hcompact (fun _ => J₀) v
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hJ₀⟩) hv
  have hmove : ∀ u ∈ M J₀, ∀ u' ∈ M J₀, π u = π u' → ∀ (q : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) (z : ℕ → Ω), Tendsto q atTop l →
      (∀ n, z n ∈ M (q n)) → Tendsto z atTop (𝓝 u) →
        ∃ z' : ℕ → Ω, (∀ n, z' n ∈ M (q n) ∧ π (z' n) = π (z n)) ∧ Tendsto z' atTop (𝓝 u') := by
    intro u _ u' _ huu q z _ hz hlim
    obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq (hπ huu)
    choose z' hz' hzval _ using fun n => hstep _ _ (hz n) τ
    refine ⟨z', fun n => ⟨hz' n, ?_⟩, tendsto_subtype_rng.2 ?_⟩
    · change {a | IsTranslate (z' n).1 a} = _
      rw [hzval n]
      exact (GLUB.isTranslate_translate τ _).setOf_eq
    · rw [← hτ]
      exact (Persistence.tendsto_translate ((continuous_subtype_val.tendsto u).comp hlim)
        tendsto_const_nhds).congr fun n => (hzval n).symm
  have hlim : ∀ (q : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (z z' : ℕ → Ω), Tendsto q atTop l →
      (∀ n, z n ∈ M (q n) ∧ z' n ∈ M (q n) ∧ π (z n) = π (z' n)) → ∀ u ∈ M J₀, ∀ u' ∈ M J₀,
        Tendsto z atTop (𝓝 u) → Tendsto z' atTop (𝓝 u') → π u = π u' :=
    fun q z z' _ hz u _ u' hu' hl hl' => Persistence.setOf_isTranslate_eq_of_tendsto
      (hne J₀ u' hu') (fun n => (hz n).2.2) ((continuous_subtype_val.tendsto u).comp hl)
      ((continuous_subtype_val.tendsto u').comp hl')
  filter_upwards [OrbitPersistence.eventually_bijOn hfin hexists hunique hcompact hmove hlim
      (fun u _ => hlab u),
    OrbitPersistence.eventually_ncard_eq hfin hexists hunique hcompact hmove hlim
      (fun u _ => hlab u) hlabπ (hlabπ J₀)] with K ⟨f, hf, _⟩ hcard φ hφ hμ
  rw [himage K φ hφ hμ, himage J₀ φ hφ hμ]
  exact ⟨(hf.image_eq ▸ hfin.image f).subset (image_mono inter_subset_left), hcard φ⟩

end FloerTheory.BorderedUniqueness

end
