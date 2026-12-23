/-
Numbers of discs and regular paths along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.NearbyGeneric
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.Transition
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.LowPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles

/-!
# Discs on nearby marked surfaces

Let a path at the time zero of a smooth curve of marked surfaces be regular in low index.  Then so
are all paths near it at nearby times, and they have as many discs of each multiplicity.  Near every
path of the data there are regular paths at all nearby times.

## Main results

* `FurtherProofs.FloerNaturality.NearbyMulti.exists_nhds_discs`: the numbers of discs.
* `FurtherProofs.FloerNaturality.NearbyMulti.eventually_exists_isRegularPath`: regular paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)

noncomputable section

namespace FurtherProofs.FloerNaturality.NearbyMulti

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} {Δ : MultiAnalyticData M}
  {c : ℝ → MarkedSurface M.Surface} (T : NearbyMulti Δ c)

/-- Near the diagonal a path of the data at a nearby time is read as the complex structure. -/
theorem pullbackPath_of_mem {a : ℝ} {P : MarkedPath (c (T.time a))}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (markedMultiData (c (T.time a)) Δ).nearDiagonal (markedMultiData (c (T.time a)) Δ).metric P)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace (c 0).Carrier M.d}
    (hx : x ∈ (markedMultiData (c 0) Δ).nearDiagonal) :
    pullbackPath (T.map a) P r x = pullbackPath (T.map a)
      (complexStructurePath (SymmetricProductSpace (c (T.time a)).Carrier M.d)) r x :=
  ContinuousLinearMap.ext fun v => mfderiv_injective (T.map a) x <|
    (intertwines_pullbackPath (T.map a) P r x v).trans
      ((hP.2.1 r hr _ (T.image_nearDiagonal a ▸ mem_image_of_mem _ hx) _).trans
        (intertwines_pullbackPath (T.map a) (complexStructurePath _) r x v).symm)

/-- **Discs persist** for all paths near one that is regular in low index. -/
theorem exists_nhds_discs (hij : i ≠ j) (hk : M.k = 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {G : Set (M.Generator i j)} {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀)
    (hG : ∀ x ∈ G, ∀ y : M.Generator i j, Nonempty (M.DiscClass x y) → y ∈ G)
    (hord : HasDomainOrder (M.pair i j hij) G)
    (hlow : IsLowRegular (D := (markedMulti M (c 0)).pair i j hij) p (markedPoint M (c 0) i j '' G)
      P₀) :
    ∃ O ∈ 𝓝 P₀, ∀ᶠ a in 𝓝 0, ∀ P : MarkedPath (c (T.time a)),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk
        (markedMultiData (c (T.time a)) Δ).nearDiagonal
        (markedMultiData (c (T.time a)) Δ).metric P → pullbackPath (T.map a) P ∈ O →
      IsLowRegular (D := (markedMulti M (c (T.time a))).pair i j hij) p
        (markedPoint M (c (T.time a)) i j '' G) P ∧
      ∀ x ∈ G, ∀ y ∈ G, ∀ (m : Fin M.k) n,
        discs (D := markedMulti M (c (T.time a))) m P (markedPoint M _ i j x)
            (markedPoint M _ i j y) n =
          discs (D := markedMulti M (c 0)) m P₀ (markedPoint M _ i j x) (markedPoint M _ i j y)
            n := by
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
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
  have hS₀ := isClassClosed_marked (D := M.pair i j hij) (c 0) hG
  have hord₀ := hasDomainOrder_marked (D := M.pair i j hij) (c 0) hord
  have h1 := H.eventually_ncard_eq hF hWV hP₀ hk hp hp' hS₀ hlow hord₀
  have h2 := H.eventually_isLowRegular hF hWV hP₀ hk hp hp' hS₀ hlow hord₀
  obtain ⟨u, hu, hsub⟩ := mem_comap.1 (h1.and h2)
  obtain ⟨U, hU, Q, hQ, hUQ⟩ := mem_prod_iff.1 hu
  obtain ⟨O, hO, hOQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hQ
  refine ⟨O, hO, ?_⟩
  filter_upwards [hU] with a ha P hP hPO
  obtain ⟨k1, k2⟩ := @hsub ⟨⟨a, P⟩, hP⟩ (hUQ ⟨ha, hOQ ⟨hPO, hac ⟨⟨a, P⟩, hP⟩⟩⟩)
  have hh : IsOrientationPreservingOn ((c 0).map.symm.trans (c (T.time a)).map) univ :=
    hF.isOrientationPreservingOn (mem_univ a) (markedMultiData (c 0) Δ).data_conditions.2.2.2
  have hball : a ∈ ball (0 : ℝ) (|a| + 1) := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact lt_add_one _
  refine ⟨?_, fun x hx y hy m n => ?_⟩
  · have h3 := k2.carried (a := a) hF hWV (subset_univ _) hball hh
    rw [show pullbackPath (T.map a).symm (pullbackPath (T.map a) P) = P from
      transport_pullbackPath P] at h3
    exact (isLowRegular_pushforward_iff (D := M.pair i j hij) (c 0) (c (T.time a)) hh).1 h3
  · refine levelCount_eq_of_classCount (f := (c (T.time a)).map) (f' := (c 0).map) (fun Q => ?_)
      (M.w m) n
    have h3 := classCount_of_isTrivialisedFamily (a := a) (c 0).map Q hF hWV (subset_univ _) hball
      hh P (markedGenerator (M.pair i j hij) (c 0) x) (markedGenerator (M.pair i j hij) (c 0) y)
    refine Eq.trans ?_ (h3.trans (classCount_congr _ Q fun φ hφ => k1 _ (mem_image_of_mem _ hx) _
      (mem_image_of_mem _ hy) φ hφ))
    exact (classCount_pushforward_markedDiagram (D := M.pair i j hij) (c 0) (c (T.time a)) hh P x y
      Q).symm

/-- **Regular paths over nearby surfaces** exist near every path of the data. -/
theorem eventually_exists_isRegularPath (hc : IsSurfaceFamily univ fun t => (c t).map) (hij : i ≠ j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {P₀ : MarkedPath (c 0)}
    (hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric P₀) {O : Set (MarkedPath (c 0))} (hO : O ∈ 𝓝 P₀) :
    ∀ᶠ a in 𝓝 0, ∃ P : MarkedPath (c (T.time a)),
      (markedMultiData (c (T.time a)) Δ).IsRegularPath p i j hij P ∧
        pullbackPath (T.map a) P ∈ O := by
  have : CompactSpace M.Surface := M.isOfType.compactSpace
  obtain ⟨O', hO'O, hO', hmem⟩ := mem_nhds_iff.1 hO
  obtain ⟨J, hJ0, hev⟩ := exists_continuedPath hc (g := fun t => (markedMultiData (c t) Δ).metric)
    (fun t => isInvariantI_markedMetric (c t) Δ)
    (area := fun x v w => Δ.metric.inner x (Complex.I * v) w)
    (fun t => metric_markedMultiData (c t) Δ) Δ.data_conditions.1 Δ.data_conditions.2.1 (b₀ := 0)
    (J₀ := P₀) hP₀
  have hlim : Tendsto (fun a => pullbackPath (T.map a) (J (T.time a))) (𝓝 0) (𝓝 (J 0)) :=
    hev.self_of_nhds.2 id contDiff_id rfl T.time T.support T.map _ _ T.time_zero T.support_subset
      T.isTrivialisedFamily
  rw [nhds_eq_of_eqOn_Icc hJ0] at hlim
  have htime : Tendsto T.time (𝓝 0) (𝓝 0) :=
    T.contDiff_time.continuous.tendsto' 0 0 T.time_zero
  filter_upwards [hlim (hO'.mem_nhds hmem), htime.eventually hev] with a ha hJa
  have hpre := (tendsto_pullbackPath (T.map a) hJa.1.1) (hO'.mem_nhds ha)
  obtain ⟨O₁, hO₁, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  obtain ⟨K, hKO, hK, hKT⟩ := exists_mem_of_holdsForGenericPath
    ((markedMultiData (c (T.time a)) Δ).pairData i j hij).toNearlySymmetricData
    ((markedMultiData (c (T.time a)) Δ).holdsForGenericPath_isRegularPath hp hp' hij) hJa.1 hO₁
  exact ⟨K, hKT, hO'O (hsub ⟨hKO, hK.1⟩)⟩

end FurtherProofs.FloerNaturality.NearbyMulti
