/-
The count of one class of discs of index one persists at nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Setting
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence

/-!
# The count of one class is locally constant

Let paths of almost complex structures on a diagram with analytic data tend to a path of the data,
and let the discs of that path in a class of index one be regular.  If discs of nearby paths in this
class have translates that converge to discs of that path, then eventually nearby paths have
finitely many unparametrised discs in it, as many as the limit.

## Main result

* `FurtherTheory.FloerNaturality.IsNearbyPaths.eventually_ncard_eq_of_compact`: the count.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsNearbyPaths

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] {R : E → Type*} [∀ a, TopologicalSpace (R a)]
  [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **The count of one class persists**, when the discs of the limit path in it are regular and
discs of nearby paths have translates that converge to them. -/
theorem eventually_ncard_eq_of_compact (H : IsNearbyPaths A Φ τ J a₀ J₀ l) (hJ₀ : A.IsPath J₀)
    (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hcomp : ∀ i : ℕ → ι, Tendsto i atTop l →
      ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) →
      ∃ (σ : ℕ → ℕ) (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
        v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ ∧ (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀)) :
    ∀ᶠ i in l, (Orbits D.lower D.upper J₀ φ).Finite ∧ (Orbits D.lower D.upper (J i) φ).Finite ∧
      (Orbits D.lower D.upper (J i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  classical
  rcases l.eq_or_neBot with hl | hl
  · simp [hl]
  let Ω := C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  have := secondCountableTopology_diskMaps D
  let J' := fun i => if IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i) then J i else J₀
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J' i) := fun i => by
    simp only [J']
    split_ifs with hi
    exacts [hi, hJ₀.1]
  have hJ' : ∀ᶠ i in l, J' i = J i := H.isAlmostComplexPath.mono fun i hi => if_pos hi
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
    obtain ⟨σ, w, v₀, hσ, hv₀, hw, hlim⟩ := hcomp _ (hq.comp (tendsto_add_atTop_nat K))
      (fun n => v (n + K)) fun n => by
        have h := hv (n + K)
        simp only [M, hK _ le_add_self] at h
        exact h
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
  have key := OrbitPersistence.eventually_bijOn (lab := fun _ : Ω => ()) (π := π) (M := M)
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
    fun _ _ => Eventually.of_forall fun _ => rfl
  have himage : ∀ K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      Orbits D.lower D.upper K φ = π '' moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ :=
    fun K => Set.ext fun O => ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, h.symm⟩⟩
  filter_upwards [key, hJ'] with i ⟨e, he, _⟩ hi
  have h : Orbits D.lower D.upper (J i) φ = e '' Orbits D.lower D.upper J₀ φ := by
    rw [himage, himage, ← hi]
    exact he.image_eq.symm
  rw [h, himage J₀]
  exact ⟨hfin, hfin.image e, he.injOn.ncard_image⟩

end FurtherTheory.FloerNaturality.IsNearbyPaths
