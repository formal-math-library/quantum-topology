/-
Lemmas only: properties that hold along sequences of paths of given data hold near their limits.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.UpperPaths

/-!
# Paths near those of a triangle

The paths of two given data near two paths that the metric of smaller data tames are tamed by it
too.  So a property of such paths that holds along every pair of sequences tending to the two,
given a third sequence in a class that accumulates at a third path, holds on neighbourhoods.

## Main results

* `FloerTheory.BorderedUniqueness.exists_open_forall_of_seq`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **From sequences to neighbourhoods.**  A property of regular paths of two data that holds
somewhere along all sequences of tamed paths tending to two given ones, with an auxiliary sequence
in a class `R` accumulating at a third, holds for all regular paths of the data near the two. -/
theorem exists_open_forall_of_seq {N : FarFloer.Based.MultiDiagram 3} (Δ : MultiAnalyticData N)
    {a b c d : Fin 3} {hab : a ≠ b} {hcd : c ≠ d} (E : AnalyticData (N.pair a b hab))
    (E' : AnalyticData (N.pair c d hcd)) (hE : Δ.nearDiagonal ⊆ E.nearDiagonal)
    (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal)
    {Q Q' Q'' : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hQ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q')
    (hQ'' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q'')
    (hQE : E.IsPath Q) (hQE' : E'.IsPath Q')
    {R R₁ R₂ : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop}
    (hR : ∀ O ∈ 𝓝 Q'', ∃ K ∈ O,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K ∧ R K)
    {G : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) →
      EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d) → Prop}
    (hG : ∀ s s' K : ℕ → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
        (SymmetricProductSpace N.Surface N.d),
      (∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (s n)) →
      (∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (s' n)) →
      (∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (K n)) →
      Tendsto s atTop (𝓝 Q) → Tendsto s' atTop (𝓝 Q') → Tendsto K atTop (𝓝 Q'') →
      (∀ n, R₁ (s n)) → (∀ n, R₂ (s' n)) → (∀ n, R (K n)) → ∃ n, G (s n) (s' n)) :
    ∃ O, IsOpen O ∧ Q ∈ O ∧ ∃ O', IsOpen O' ∧ Q' ∈ O' ∧
      ∀ J ∈ O, ∀ J' ∈ O', E.IsPath J → E'.IsPath J' → R₁ J → R₂ J' → G J J' := by
  classical
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  set S : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) :=
    {K | E.IsPath K}
  set S' : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) :=
    {K | E'.IsPath K}
  set S'' : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)) :=
    {K | IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K}
  have hg : (𝓝[S] Q).IsCountablyGenerated := E.isCountablyGenerated_nhdsWithin_isPath hQE
  have hg' : (𝓝[S'] Q').IsCountablyGenerated := E'.isCountablyGenerated_nhdsWithin_isPath hQE'
  have hg'' : (𝓝[S''] Q'').IsCountablyGenerated :=
    (Δ.pairData a b hab).isCountablyGenerated_nhdsWithin_isPath hQ''
  suffices h : ∀ᶠ p in (𝓝[S] Q) ×ˢ (𝓝[S'] Q'), R₁ p.1 → R₂ p.2 → G p.1 p.2 by
    obtain ⟨pa, ha, pb, hb, hpab⟩ := eventually_prod_iff.1 h
    obtain ⟨O, hOs, hO, hQO⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 ha)
    obtain ⟨O', hOs', hO', hQO'⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hb)
    exact ⟨O, hO, hQO, O', hO', hQO', fun J h J' h' p p' r r' =>
      hpab (hOs h p) (hOs' h' p') r r'⟩
  by_contra hcon
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨hp, hp'⟩ := tendsto_prod_iff'.1 hp
  obtain ⟨hp, hpE⟩ := tendsto_nhdsWithin_iff.1 hp
  obtain ⟨hp', hpE'⟩ := tendsto_nhdsWithin_iff.1 hp'
  -- auxiliary paths tending to the third one
  obtain ⟨B, hB⟩ := (𝓝[S''] Q'').exists_antitone_basis
  have hK : ∀ n, ∃ K ∈ B n,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K ∧ R K :=
    fun n => by
      obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hB.mem n)
      obtain ⟨K, hKO, hKp, hKR⟩ := hR O hO
      exact ⟨K, hsub ⟨hKO, hKp⟩, hKp, hKR⟩
  choose K hKB hKp hKR using hK
  have hKlim : Tendsto K atTop (𝓝 Q'') := tendsto_nhds_of_tendsto_nhdsWithin (hB.tendsto hKB)
  -- the paths of the two data are tamed by the metric of the smaller ones
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, hVo, hVd, -⟩ := (hJ₀ a b).1
  have htame : ∀ {A : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
      (SymmetricProductSpace N.Surface N.d))} {P : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
      (SymmetricProductSpace N.Surface N.d)}
      {s : ℕ → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)},
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P →
      Tendsto s atTop (𝓝 P) → (∀ᶠ n in atTop, s n ∈ A) →
      (∀ J ∈ A, IsAlmostComplexPath 𝓘(ℝ, Fin N.d → ℂ) J ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ x ∈ Δ.nearDiagonal, ∀ v : Fin N.d → ℂ, J t x v = Complex.I • v) →
      ∀ᶠ n in atTop,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (s n) :=
    fun hP hs hA hAJ => ((hs.eventually (eventually_isNearlySymmetricPathFor_of_isPath hVo hVd
      hP)).and hA).mono fun n hn => hn.1 (hAJ _ hn.2).1 (hAJ _ hn.2).2
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((htame hQ hp hpE fun J hJ => ⟨hJ.1, fun t ht x hx => hJ.2.1 t ht x (hE hx)⟩).and
      (htame hQ' hp' hpE' fun J hJ => ⟨hJ.1, fun t ht x hx => hJ.2.1 t ht x (hE' hx)⟩))
  have hsh := tendsto_add_atTop_nat n₀
  simp only [not_forall, exists_prop] at hbad
  obtain ⟨n, hn⟩ := hG (fun n => (p (n + n₀)).1) (fun n => (p (n + n₀)).2) K
    (fun n => (hn₀ _ (n₀.le_add_left n)).1) (fun n => (hn₀ _ (n₀.le_add_left n)).2) hKp
    (hp.comp hsh) (hp'.comp hsh) hKlim (fun n => (hbad _).1) (fun n => (hbad _).2.1) hKR
  exact (hbad (n + n₀)).2.2 hn

end FloerTheory.BorderedUniqueness

end
