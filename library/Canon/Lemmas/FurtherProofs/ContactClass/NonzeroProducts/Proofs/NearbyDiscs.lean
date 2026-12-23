/-
The hat differentials of paths on nearby surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.PulledCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyDiscs

/-!
# Discs that avoid the basepoint on nearby marked surfaces

Let a path on an admissible diagram be regular for the hat complex.  Then all paths near it on
nearby marked surfaces have as many discs that avoid the basepoint.

## Main results

* `FurtherProofs.ContactClass.eventually_hatDifferential_eq_of_isNearbyPaths`: the differentials
  agree.
* `FurtherProofs.ContactClass.exists_nhds_hatDiscs`: nearby marked surfaces.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)

noncomputable section

namespace FurtherProofs.ContactClass

section Pointed

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hp : 2 < p) (hp' : p ≠ ⊤) (hreg : D.IsHatRegular p J₀)

include H hF hWV hJ₀ hp hp' hreg

/-- Eventually a class of index one that avoids the basepoints has as many discs for the nearby
paths as for a path that is regular for the hat complex. -/
theorem eventually_ncard_eq_of_isWFree (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    ∀ᶠ i in l, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨_, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
  have key := Persistence.eventually_card_unparametrizedModuli_eq A
    (J₀ := ⟨J₀, hJ₀⟩) (φ := φ) hp hp' (A.hasDiscIndex hp hp') (mem_range_self (f := D.w))
    (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
    (fun a b ψ μ _ hψ _ u hu hne => Persistence.isRegularDisc_of_isHatRegular A hreg hψ hu hne)
    T H.tendsto_path H.isAlmostComplexPath hfree hμ (H.isSmooth.mono fun i hi u hu => hi x y φ u hu)
    ⟨C * M, hC.mono fun i hi u hu => hi x y φ u hu M hM⟩
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A hF hWV hJ₀
        H.tendsto_param H.tendsto_path H.isAlmostComplexPath H.eq_pullback T.contMDiff hη
      refine ⟨r, hr, ?_⟩
      filter_upwards [hev, H.isSmooth] with i hi hsm
      exact fun u hu => hi x.1 y.1 φ hfree u hu (hsm x y φ u hu).1
  filter_upwards [key] with i hi
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hi

/-- **The differentials agree eventually** on an admissible diagram. -/
theorem eventually_hatDifferential_eq_of_isNearbyPaths (hD : D.IsAdmissible) :
    ∀ᶠ i in l, D.hatDifferential (J i) = D.hatDifferential J₀ := by
  refine D.eventually_hatDifferential_eq hD A
    (eventually_ncard_eq_of_isWFree H hF hWV hJ₀ hp hp' hreg)
    ((H.eventually_nonneg_domain hF hWV).mono fun i hi x y φ hne => ?_)
    (fun x y => A.finite_classes_of_isPath hJ₀ hD x y 1) fun x y i M hi φ hφ => ?_
  · obtain ⟨_, u, hu, _⟩ := hne
    exact hi x y φ u hu
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and H.isSmooth))
  choose hfree _ hne hM using hφ
  choose _ u hu _ using hne
  have hiK : Tendsto (fun n => i (n + K)) atTop l := hi.comp (tendsto_add_atTop_nat K)
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => J (i (n + K))) (H.tendsto_path.comp hiK)
    (φ := fun n => φ (n + K)) (u := fun n => u (n + K)) (fun n => hu _)
    (fun n => ((hK (n + K) le_add_self).2 x y _ _ (hu _)).1)
    (fun n => (hK (n + K) le_add_self).1 x y _ _ (hu _) M (hM _))
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A hF hWV hJ₀
        H.tendsto_param H.tendsto_path H.isAlmostComplexPath H.eq_pullback T.contMDiff hη
      exact ⟨r, hr, (hiK.eventually hev).mono fun n hn =>
        hn x.1 y.1 _ (hfree _) _ (hu _) ((hK (n + K) le_add_self).2 x y _ _ (hu _)).1⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  exact ⟨fun n => σ (n + L) + K, (hσ.comp fun _ _ h => Nat.add_lt_add_right h L).add_const K, ψ,
    fun n => hL (n + L) le_add_self⟩

end Pointed

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface}

/-- **Discs that avoid the basepoint persist** for all paths near one that is regular for the hat
complex. -/
theorem exists_nhds_hatDiscs (T : NearbyMulti Δ c) (hij : i ≠ j) (hk : M.k = 1)
    (hM : ((markedMulti M (c 0)).pair i j hij).IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀)
    (hreg : ((markedMulti M (c 0)).pair i j hij).IsHatRegular p P₀) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (T.time a)) Δ).nearDiagonal
        (markedMultiData (c (T.time a)) Δ).metric P → pullbackPath (T.map a) P ∈ O →
      ∀ (x y : M.Generator i j) (m : Fin M.k),
        discs (D := markedMulti M (c (T.time a))) m P (markedPoint M _ i j x)
            (markedPoint M _ i j y) 0 =
          discs (D := markedMulti M (c 0)) m P₀ (markedPoint M _ i j x) (markedPoint M _ i j y)
            0 := by
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
  have : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let A₀ := (markedMultiData (c 0) Δ).pairData i j hij
  let ι := {q : Σ a, MarkedPath (c (T.time a)) // IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (markedMultiData (c (T.time q.1)) Δ).nearDiagonal
    (markedMultiData (c (T.time q.1)) Δ).metric q.2}
  have hF : IsTrivialisedFamily (T := fun a => (c (T.time a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (T.time a)).map) T.map A₀.metric
      (fun a => (markedMultiData (c (T.time a)) Δ).metric) univ 0 T.support := T.isTrivialisedFamily
  have hWV : T.support ⊆ A₀.nearDiagonal := T.support_subset
  have hcount := isCountablyGenerated_nhdsWithin hP₀.1
  set l : Filter ι := comap (fun q : ι => (q.1.1, pullbackPath (T.map q.1.1) q.1.2))
    (𝓝 0 ×ˢ 𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ) K}] P₀) with hl
  have hτ : Tendsto (fun q : ι => q.1.1) l (𝓝 0) := tendsto_fst.comp tendsto_comap
  have hB : Tendsto (fun q : ι => pullbackPath (T.map q.1.1) q.1.2) l (𝓝 P₀) :=
    (tendsto_snd.comp tendsto_comap).mono_right nhdsWithin_le_nhds
  have hac : ∀ q : ι, IsAlmostComplexPath 𝓘(ℝ, Fin M.d → ℂ)
      (pullbackPath (T.map q.1.1) q.1.2) := fun q =>
    (isAlmostComplexPath_iff (intertwines_pullbackPath (T.map q.1.1) _)).1 q.2.1
  have H : IsNearbyPaths A₀ T.map (fun q : ι => q.1.1)
      (fun q : ι => pullbackPath (T.map q.1.1) q.1.2) 0 P₀ l :=
    .of_eq_pullback hF hWV hP₀ hτ hB (Eventually.of_forall hac)
      (Eventually.of_forall fun q r hr x hx => T.pullbackPath_of_mem q.2 hr hx)
  obtain ⟨u, hu, hsub⟩ := mem_comap.1
    (eventually_hatDifferential_eq_of_isNearbyPaths H hF hWV hP₀ hp hp' hreg hM)
  obtain ⟨U, hU, Q, hQ, hUQ⟩ := mem_prod_iff.1 hu
  obtain ⟨O, hO, hOQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hQ
  refine ⟨O, hO, ?_⟩
  filter_upwards [hU] with a ha P hP hPO x y m
  have hd := @hsub ⟨⟨a, P⟩, hP⟩ (hUQ ⟨ha, hOQ ⟨hPO, hac ⟨⟨a, P⟩, hP⟩⟩⟩)
  have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (T.time a)).map) univ :=
    hF.isOrientationPreservingOn (mem_univ a) (markedMultiData (c 0) Δ).data_conditions.2.2.2
  have hball : a ∈ ball (0 : ℝ) (|a| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  have := ((markedMulti M (c 0)).pair i j hij).finite_generator
  have h3 := levelCount_eq_of_classCount (f := (c (T.time a)).map) (f' := (c 0).map)
    (fun V => (classCount_pushforward_markedDiagram (D := M.pair i j hij) (c 0) (c (T.time a)) hh P
      x y V).symm.trans (classCount_of_isTrivialisedFamily (a := a) (c 0).map V hF hWV
        (subset_univ _) hball hh P (markedGenerator (M.pair i j hij) (c 0) x)
        (markedGenerator (M.pair i j hij) (c 0) y))) (M.w m) 0
  have h4 := DFunLike.congr_fun (LinearMap.congr_fun hd
    (Finsupp.single (markedPoint M (c 0) i j x) 1)) (markedPoint M (c 0) i j y)
  exact h3.trans ((MinusTriangle.levelCount_zero (markedMulti M (c 0)).w m _ _ _).symm.trans
    (h4.trans (MinusTriangle.levelCount_zero (markedMulti M (c 0)).w m _ _ _)))

end FurtherProofs.ContactClass

end
