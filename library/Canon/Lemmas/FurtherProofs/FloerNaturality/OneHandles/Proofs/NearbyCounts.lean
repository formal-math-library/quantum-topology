/-
The counts of index one persist near a path whose counted discs are regular.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.PositiveLimits

/-!
# The counts near a path whose discs have positive index

On a diagram with one basepoint let non-constant discs of a path of the data have index at least
one, between generators in a set that is closed under classes of discs.  Where its discs of index
one between two of these generators are regular, nearby paths have as many of them in each class;
nothing is asked of the discs between other generators.

## Main results

* `FurtherProofs.FloerNaturality.IsPositivePath.eventually_ncard_eq_of_class`: one class.
* `FurtherProofs.FloerNaturality.IsPositivePath.eventually_ncard_eq`: all classes.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality.IsPositivePath

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ι : Type*}
  {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  [l.IsCountablyGenerated] (h : IsPositivePath S J₀) (hJ₀ : A.IsPath J₀)
  (hF : Tendsto F l (𝓝 J₀)) (hpath : ∀ᶠ i in l, A.IsPath (F i)) (hk : D.k = 1) {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator} (hx : x ∈ S) {b : ℕ}
  (hb : HasLowDiscBound A x y b)

include h hJ₀ hF hpath hk hp hp' hx hb

/-- **The count of one class persists** if its discs for the limit path are regular. -/
theorem eventually_ncard_eq_of_class {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 u) :
    ∀ᶠ i in l, (Orbits D.lower D.upper J₀ φ).Finite ∧
      (Orbits D.lower D.upper (F i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  classical
  rcases l.eq_or_neBot with hl | hl
  · simp [hl]
  have H := isNearbyPaths_of_isPath hJ₀ hF hpath
  let Ω := C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  have := secondCountableTopology_diskMaps D
  let J' := fun i => if IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (F i) then F i else J₀
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J' i) := fun i => by
    simp only [J']
    split_ifs with hi
    exacts [hi, hJ₀.1]
  have hJ' : ∀ᶠ i in l, J' i = F i := H.isAlmostComplexPath.mono fun i hi => if_pos hi
  have ht' : Tendsto J' l (𝓝 J₀) := H.tendsto_path.congr' (hJ'.mono fun i hi => hi.symm)
  let M : ι → Set Ω := fun i => moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J' i) (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ
  let M₀ : Set Ω := moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ
  let π : Ω → Set Ω := fun v => {w | IsTranslate v w}
  have hπ : ∀ {v w : Ω}, IsTranslate v w → π v = π w := fun h => h.setOf_eq.symm
  have hπ' : ∀ {v w : Ω}, π v = π w → IsTranslate v w := fun {v w} h =>
    (h.symm ▸ IsTranslate.refl w : w ∈ π v)
  have hsm' : ∀ᶠ i in l, ∀ u ∈ M i, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
    filter_upwards [H.isSmooth, hJ'] with i hi he u hu
    exact hi x y φ u (by simpa only [M, he] using hu)
  have hsm₀ : ∀ (a b : D.Generator) (u : Ω), TR.IsDisc A ⟨J₀, hJ₀⟩ a b u →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u a.1 b.1 :=
    fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2
  have hsm₀' : ∀ u ∈ M₀, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 :=
    fun u hu => hsm₀ x y u ⟨hu.2.choose, hu.2.choose_spec.2⟩
  have hnc : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  have hchart := fun u (hu : u ∈ M₀) => Persistence.exists_regular_chart A (J₀ := ⟨J₀, hJ₀⟩) hp hp'
    (A.hasDiscIndex hp hp') hsm₀ hu (hnc u hu) (hreg u hu) hμ
  have hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ i in l, (M i ∩ U).Nonempty := fun u hu U hU => by
    obtain ⟨_, _, _, _, _, _, h, ξ, hξ, hsurj, hfin, -, -⟩ := hchart u hu
    exact Persistence.eventually_nonempty_inter A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h hac ht' hu hξ hsurj hU
  have hlocal : ∀ {K : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)},
      (∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K i)) → Tendsto K l (𝓝 J₀) →
      (∀ᶠ i in l, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) →
      ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ i in l, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i)
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ ∩ U,
        ∀ v' ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ ∩ U, IsTranslate v v' := by
    intro K hK hKt hKsm u hu
    obtain ⟨_, _, _, _, _, _, h, ξ, hξ, hsurj, hfin, hdim, -⟩ := hchart u hu
    exact Persistence.exists_nhds_isTranslate A (J₀ := ⟨J₀, hJ₀⟩) hp hp' h hK hKt hsm₀' hKsm hu
      (hnc u hu) hξ hsurj (by exact_mod_cast hdim)
  have hcompact : ∀ (q : ℕ → ι) (v : ℕ → Ω), Tendsto q atTop l → (∀ n, v n ∈ M (q n)) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u ∈ M₀, ∃ w : ℕ → Ω,
        (∀ n, w n ∈ M (q (σ n)) ∧ π (w n) = π (v (σ n))) ∧ Tendsto w atTop (𝓝 u) := by
    intro q v hq hv
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hq.eventually hJ')
    obtain ⟨σ, ψ, w, v₀, hσ, hψ, hv₀, -, hw, hlim⟩ := h.exists_tendsto_translate hJ₀ hF hpath hk
      hx hb (hq.comp (tendsto_add_atTop_nat K)) (φ := fun _ => φ) (μ := fun _ => 1)
      (fun _ => hμ) (fun _ => le_rfl) (u := fun n => v (n + K))
      (fun n => by
        have h := hv (n + K)
        simp only [M, hK _ le_add_self] at h
        exact h) fun n => hnc _ (hv (n + K))
    obtain rfl := hψ 0
    refine ⟨fun n => σ n + K, hσ.add_const K, v₀, hv₀, w, fun n => ⟨?_, (hπ (hw n)).symm⟩, hlim⟩
    obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hw n)
    exact ht ▸ translate_mem_moduliSpace (hv _) t
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have hfin : (π '' M₀).Finite := by
    refine (Persistence.finite_orbits_of_persistence T.isClosedEmbedding.isEmbedding (M₀ := M₀)
      (fun u hu t => translate_mem_moduliSpace hu t) (fun u hu => ?_) hexists
      fun q v hq hv => ?_).subset fun O ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩
    · obtain ⟨U, hU, hev⟩ := hlocal (K := fun _ => J₀) (fun _ => hJ₀.1)
        tendsto_const_nhds (Eventually.of_forall fun _ => hsm₀') u hu
      exact ⟨U, hU, fun v hv => hev.exists.choose_spec v hv u ⟨hu, mem_of_mem_nhds hU⟩⟩
    · obtain ⟨σ, hσ, u, hu, w, hw, hlim⟩ := hcompact q v hq hv
      exact ⟨σ, hσ, u, hu, w, fun n => hπ' (hw n).2.symm, hlim⟩
  have key := OrbitPersistence.eventually_ncard_eq (lab := fun _ : Ω => ()) (π := π) (M := M)
    (M₀ := M₀) hfin hexists
    (fun u hu => (hlocal hac ht' hsm' u hu).imp fun U hU =>
      ⟨hU.1, hU.2.mono fun i hi v hv v' hv' => hπ (hi v hv v' hv')⟩)
    hcompact
    (fun u _ u' _ huu' q w _ hw hwlim => by
      obtain ⟨t, rfl⟩ := GLUB.exists_translate_eq (hπ' huu')
      exact ⟨fun n => translate t (w n), fun n => ⟨translate_mem_moduliSpace (hw n) t,
        (hπ (GLUB.isTranslate_translate t (w n))).symm⟩,
        Persistence.tendsto_translate hwlim tendsto_const_nhds⟩)
    (fun q w w' _ hw u _ u' hu' hwlim hwlim' => Persistence.setOf_isTranslate_eq_of_tendsto
      (hnc u' hu') (fun n => (hw n).2.2) hwlim hwlim')
    (fun _ _ => Eventually.of_forall fun _ => rfl) (fun _ _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  have himage : ∀ K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      Orbits D.lower D.upper K φ = π '' moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ :=
    fun K => Set.ext fun O => ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩
  filter_upwards [key, hJ'] with i hi he
  refine ⟨(himage J₀).symm ▸ hfin, ?_⟩
  rw [himage, himage]
  simpa [M, M₀, he] using hi ()

/-- **The counts persist in all classes** between two generators whose discs of index one for the
limit path are regular. -/
theorem eventually_ncard_eq
    (hreg : ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 u) :
    ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (F i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  have hone := fun {ψ : Cls D.lower D.upper x y}
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) =>
    h.eventually_ncard_eq_of_class hJ₀ hF hpath hk hp hp' hx hb hψ (hreg ψ hψ)
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hne using hbad
  have hl : l.NeBot := hi.neBot
  -- every one of these classes has a disc for some nearby path
  obtain ⟨B, hB⟩ := l.exists_antitone_basis
  have hnon : ∀ n, ∃ j, (j ∈ B n ∨ j = i n) ∧ (Orbits D.lower D.upper (F j) (φ n)).Nonempty := by
    intro n
    by_cases hn : (Orbits D.lower D.upper (F (i n)) (φ n)).Nonempty
    · exact ⟨i n, Or.inr rfl, hn⟩
    have h₀ : (Orbits D.lower D.upper J₀ (φ n)).Nonempty := by
      by_contra h₀
      exact hne n (by rw [not_nonempty_iff_eq_empty.1 hn, not_nonempty_iff_eq_empty.1 h₀])
    obtain ⟨j, ⟨hfin, hj⟩, hjb⟩ := ((hone (hμ n)).and (hB.mem n)).exists
    exact ⟨j, Or.inl hjb, nonempty_of_ncard_ne_zero (hj ▸ (ncard_pos hfin).2 h₀ |>.ne')⟩
  choose j hj hjne using hnon
  have hjl : Tendsto j atTop l := hB.toHasBasis.tendsto_right_iff.2 fun m _ => by
    filter_upwards [hi.eventually (hB.mem m), eventually_ge_atTop m] with n hn hmn
    rcases hj n with h | h
    exacts [hB.antitone hmn h, h ▸ hn]
  choose O u hu _ using hjne
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := h.exists_tendsto_translate hJ₀ hF hpath hk hx hb
    hjl hμ (fun _ => le_rfl) hu fun n => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex (φ n)).unique hν (hμ n)) (hu n).2.choose
      (hu n).2.choose_spec.1
  obtain ⟨n, -, hn⟩ := ((hi.comp hσ.tendsto_atTop).eventually (hone (hψ 0 ▸ hμ (σ 0)))).exists
  exact hne (σ n) (hψ n ▸ hn)

end FurtherProofs.FloerNaturality.IsPositivePath

end
