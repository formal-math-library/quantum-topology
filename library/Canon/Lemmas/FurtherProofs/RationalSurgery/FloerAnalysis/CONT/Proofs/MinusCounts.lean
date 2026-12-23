/-
The minus differential of a diagram with any number of basepoints persists at nearby parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.NearbyPullbacks
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.AdmissibleBound
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackBubbles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# The minus differential near a parameter

Let `J₀` be a path of an admissible diagram with a grading `μ - 2 ∑ n_w` all whose non-constant
discs are regular.  The discs of index one of the paths pulled back from nearby parameters have
non-negative multiplicities at the basepoints of a fixed sum, so by admissibility bounded ones at
all marked points and bounded Dirichlet integrals.  Their gradients are bounded too: otherwise a
chain of discs of `J₀` of smaller multiplicities would join their ends, whose indices would add up
to a negative number.  So by compactness every class of index one has eventually as many discs
for them as for `J₀`, and finitely many classes matter: the differentials agree (Ozsváth and
Szabó, Holomorphic disks, p.50; Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Beltrami.Deformation.exists_eventually_gradient_bound`: the gradient bound.
* `FloerAnalysis.Beltrami.Deformation.eventually_forall_ncard_nearbyPullbacks_of_index_one`: the
  counts persist for all classes at once.
* `FloerAnalysis.Beltrami.Deformation.eventually_minusDifferential_eq_nearbyPullbacks`: the
  differentials agree.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- Maps with one bound on the gradient have little energy on small squares. -/
theorem Persistence.exists_radius_small_energy_of_gradient_bound {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (G : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ f : ℝ × ℝ → W,
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G) →
      ∀ z : ℝ × ℝ, ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) ≤ ENNReal.ofReal η := by
  set r := min 1 (η / (4 * (G ^ 2 + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  have hbd : G ^ 2 * (2 * r * (2 * r)) ≤ η := by
    have h1 : r * r ≤ r := mul_le_of_le_one_right hr.le (min_le_left _ _)
    have h2 : r * (4 * (G ^ 2 + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [sq_nonneg G, mul_le_mul_of_nonneg_left h1 (sq_nonneg G)]
  refine ⟨r, hr, fun f hf z s hs => ?_⟩
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s) :=
    ((isOpen_Ioo.prod isOpen_univ).measurableSet).inter measurableSet_closedBall
  calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (G ^ 2) := by
        refine setLIntegral_mono' hS fun w hw => ENNReal.ofReal_le_ofReal ?_
        have hw' : w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
          ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩
        have h := hf w hw'
        rw [fderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.1)
          (prod_mono Ioo_subset_Icc_self subset_rfl))] at h
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ ENNReal.ofReal (G ^ 2) * volume (closedBall z r) := by
        rw [setLIntegral_const]
        gcongr
        exact inter_subset_right.trans (closedBall_subset_closedBall hs)
    _ ≤ ENNReal.ofReal η := by
        rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (sq_nonneg G)]
        exact ENNReal.ofReal_le_ofReal hbd

namespace Beltrami.Deformation

open _root_.FloerAnalysis.Beltrami

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d ≃ₘ^∞⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯
    SymmetricProductSpace (F.At (τ a)) D₀.d}
  {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
  (hWV : W ⊆ (F.dataAt A₀ t₀).nearDiagonal)
  (hid : ∀ a, ∀ p : Fin D₀.d → F.At t₀, SymmetricProductSpace.mk p ∉ W →
    Φ a (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => F.identify t₀ (τ a) (p k))
  (hF : IsTrivialisedFamily (T := fun a => F.At (τ a)) (fun a => F.identify t₀ (τ a)) Φ
    (F.dataAt A₀ t₀).metric (fun a => (F.dataAt A₀ (τ a)).metric) univ t₀ W)
  (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hadm : (F.diagramAt t₀).IsAdmissible)
  {M : (F.diagramAt t₀).Generator → ℤ}
  (hM : ∀ (x y : (F.diagramAt t₀).Generator)
    (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
      (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin (F.diagramAt t₀).k → ℤ),
    IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) ((F.diagramAt t₀).w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
  {N : ℕ} {e : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d →
    EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin D₀.d → ℂ) (torus (range ∘ (F.diagramAt t₀).upper))
    (torus (range ∘ (F.diagramAt t₀).lower)) e)

include hWV hid hF hJ₀ hadm hM T

/-- The discs of index one of the pullbacks have eventually one bound on the Dirichlet
integrals. -/
theorem exists_eventually_dirichlet_of_index_one :
    ∃ B : ℝ, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ,
        dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  let D := F.diagramAt t₀
  let A := F.dataAt A₀ t₀
  have : Finite D.Generator := D.finite_generator
  obtain ⟨J, ⟨-, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  choose L hL using fun (q : D.Generator × D.Generator) (n : Fin D.k → ℤ) =>
    A.exists_domain_bound hadm q.1 q.2 n
  obtain ⟨L', hL'⟩ := Finite.exists_le fun q : D.Generator × D.Generator =>
    (Fintype.piFinset fun _ : Fin D.k => Finset.Icc 0 (1 - (M q.1 - M q.2))).sup (L q)
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  refine ⟨C * L', ?_⟩
  filter_upwards [hC, F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF] with q hq hqd
  intro x y φ hμ u hu
  obtain ⟨f, hf, hpos⟩ := hqd x y φ ⟨_, u, hu, rfl⟩
  have hn := hM x y φ 1 (fun i => f (D.w i)) hμ fun i => (hf _ (D.w_notMem i) _).2 rfl
  simp only [maslovDifference] at hn
  have hmem : (fun i => f (D.w i)) ∈
      Fintype.piFinset fun _ : Fin D.k => Finset.Icc 0 (1 - (M x - M y)) := by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨hpos _ (D.w_notMem i), ?_⟩
    have h := Finset.single_le_sum (fun j _ => hpos _ (D.w_notMem j)) (Finset.mem_univ i)
    linarith [hpos _ (D.w_notMem i)]
  refine hq x y φ u hu L' fun z hz a ha => ?_
  rw [(hf z (hmarked z hz) a).1 ha]
  refine (hL (x, y) _ φ f hf (fun z hz => hpos z (hmarked z hz)) (fun _ => rfl) z hz).trans ?_
  exact_mod_cast (Finset.le_sup (f := L (x, y)) hmem).trans (hL' (x, y))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : (F.diagramAt t₀).IsMinusRegular p J₀)

include hp hp' hreg

/-- **The gradient bound.**  The discs of index one of the pullbacks have eventually one bound on
the gradient: a bubbled chain of discs of `J₀` would have negative index. -/
theorem exists_eventually_gradient_bound :
    ∃ G : ℝ, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  let D := F.diagramAt t₀
  let A := F.dataAt A₀ t₀
  have : Finite D.Generator := D.finite_generator
  have hTR := AnalyticData.moduli_of_isMinusRegular hp hp' (A.hasDiscIndex hp hp') hJ₀ hreg
  obtain ⟨B, hB⟩ := F.exists_eventually_dirichlet_of_index_one A₀ hWV hid hF hJ₀ hadm hM T
  suffices hxy : ∀ q : D.Generator × D.Generator, ∃ G : ℝ, ∀ᶠ a in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q.1.1 q.2.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) a.2 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) q.1.1 q.2.1 φ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G by
    choose G hG using hxy
    obtain ⟨G', hG'⟩ := Finite.exists_le G
    refine ⟨G', ?_⟩
    filter_upwards [eventually_all.2 hG] with a ha x y φ hμ u hu z hz
    exact (ha (x, y) φ hμ u hu z hz).trans (hG' (x, y))
  rintro ⟨x, y⟩
  dsimp only
  by_contra hcon
  push Not at hcon
  -- a sequence of discs with unbounded gradient
  obtain ⟨b, hb⟩ := (F.nearbyPullbacks A₀ Φ J₀).exists_antitone_basis
  choose i hibad hi using fun n : ℕ => (((hcon n).and_eventually ((hB.and
    (F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid)).and
    ((F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF).and
    (F.eventually_eq_pullback_complexStructure A₀ hWV hid)))).and_eventually
      (hb.mem n)).exists
  have hlim : Tendsto i atTop (F.nearbyPullbacks A₀ Φ J₀) := hb.tendsto hi
  choose φ hμ u hu P hP hbig using fun n => (hibad n).1
  -- a subsequence has the same multiplicities throughout
  choose f hf hnn using fun n => (hibad n).2.2.1 x y (φ n) ⟨_, u n, hu n, rfl⟩
  set a : ℕ → Fin D.k → ℤ := fun n j => f n (D.w j)
  have hmult : ∀ n j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w j) (φ n)
      (a n j) := fun n j => (hf n _ (D.w_notMem j) _).2 rfl
  have htot : ∀ n, 2 * ∑ j, a n j = 1 - (M x - M y) := fun n => by
    have := hM x y _ 1 (a n) (hμ n) (hmult n)
    simp only [maslovDifference] at this
    linarith
  have hfin : (range a).Finite := by
    refine (Set.Finite.pi fun _ : Fin D.k => Set.finite_Icc (0 : ℤ) (1 - (M x - M y))).subset ?_
    rintro _ ⟨n, rfl⟩ j -
    refine ⟨hnn n _ (D.w_notMem j), ?_⟩
    have h := Finset.single_le_sum (fun l _ => hnn n _ (D.w_notMem l)) (Finset.mem_univ j)
    linarith [htot n, hnn n _ (D.w_notMem j)]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ n in atTop, a n = m := by
    by_contra! hno
    obtain ⟨n, hn⟩ := ((hfin.eventually_all (l := atTop)).2 fun m _ => hno m).exists
    exact hn (a n) (mem_range_self n) rfl
  obtain ⟨σ, hσ, hσm⟩ := extraction_of_frequently_atTop hm
  obtain ⟨l, q, v, ψ, r, hq0, hq1, hv, -, hsum⟩ := A.exists_bubbled_chain_of_pullbacks hF hWV hJ₀ T
    ((F.tendsto_fst_nearbyPullbacks A₀).comp (hlim.comp hσ.tendsto_atTop))
    ((F.tendsto_snd_nearbyPullbacks A₀).comp (hlim.comp hσ.tendsto_atTop))
    (fun n => (hibad (σ n)).2.2.2) (fun n => hu (σ n))
    (fun n => ((hibad (σ n)).2.1.2 x y _ _ (hu (σ n))).1)
    (m := m) (fun n j => ⟨_, le_rfl, hσm n ▸ hmult (σ n) j⟩)
    (fun n => (hibad (σ n)).2.1.1 x y _ (hμ (σ n)) _ (hu (σ n))) (fun n => hP (σ n))
    ((tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop)
  choose ν hν _ using fun j => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ j)
  have hpos : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ => by
    linarith [GLUA.one_le_index_of_transversality hTR (q j.castSucc).2 (q j.succ).2
      (hv j).1 (hv j).2.1 (hν j)]
  have htel : ∑ j : Fin l, (M (q j.castSucc) - M (q j.succ)) = M x - M y := by
    have h := (Fin.sum_univ_castSucc fun j => M (q j)).symm.trans
      (Fin.sum_univ_succ fun j => M (q j))
    rw [Finset.sum_sub_distrib, ← hq0, ← hq1]
    linarith
  have hdeg : ∑ j, ν j - 2 * ∑ i₀, ∑ j, r i₀ j = M x - M y := by
    rw [← htel, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hM _ _ _ _ (fun i₀ => r i₀ j) (hν j) fun i₀ => ((hv j).2.2 i₀).2).symm
  have hφ := htot (σ 0)
  rw [hσm 0] at hφ
  have hsum' : ∑ i₀ : Fin D.k, ∑ j, r i₀ j + 1 ≤ ∑ i₀ : Fin D.k, m i₀ := hsum
  linarith

/-- **The counts persist for all classes at once.**  Eventually every class of index one has as
many discs for the pullbacks as for `J₀`. -/
theorem eventually_forall_ncard_nearbyPullbacks_of_index_one :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : WhitneyClass (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ).ncard := by
  classical
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  let D := F.diagramAt t₀
  let A := F.dataAt A₀ t₀
  have : Finite D.Generator := D.finite_generator
  have hindex := A.hasDiscIndex hp hp'
  have hTR := AnalyticData.moduli_of_isMinusRegular hp hp' hindex hJ₀ hreg
  obtain ⟨B, hB⟩ := F.exists_eventually_dirichlet_of_index_one A₀ hWV hid hF hJ₀ hadm hM T
  obtain ⟨G, hG⟩ := F.exists_eventually_gradient_bound A₀ hWV hid hF hJ₀ hadm hM T hp hp' hreg
  have hsm := F.eventually_isSmooth_nearbyPullbacks A₀ (J₀ := J₀) hWV hid
  -- the count of one class
  have hclass : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
        (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
    intro x y φ hμ
    have key := Persistence.eventually_card_unparametrizedModuli_eq A (J₀ := ⟨J₀, hJ₀⟩) (φ := φ)
      hp hp' hindex (j := 0) (w := fun i => i.elim0) (fun i => i.elim0)
      (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
      (fun a b ψ μ _ _ _ u hu hne => A.isRegularDisc_of_isMinusRegular hJ₀ hreg
        (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩).1 hu).1 hne)
      T (F.tendsto_snd_nearbyPullbacks A₀) (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
      (fun i => i.elim0) hμ (hsm.mono fun q hq u hu => hq x y φ u hu)
      ⟨B, hB.mono fun q hq u hu => hq x y φ hμ u hu⟩
      fun η hη => by
        obtain ⟨r, hr, hsmall⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
          (W := EuclideanSpace ℝ (Fin N)) G hη
        exact ⟨r, hr, hG.mono fun q hq u hu z _ => hsmall _ (hq x y φ hμ u hu) z⟩
    filter_upwards [key] with q hq
    rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hq
  suffices h : ∀ x y : D.Generator, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard from
    eventually_all.2 fun x => eventually_all.2 (h x)
  intro x y
  -- finitely many classes have discs of `J₀`
  set S : Set (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :=
    {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}
  have hS : S.Finite := Set.Finite.subset
    ((A.finite_classes_of_sum hJ₀ hTR hM hadm x).preimage
      (f := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
        (⟨y, φ⟩ : Σ a : D.Generator, WhitneyClass _ _ x.1 a.1))
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    fun φ h => h
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hne using hbad
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (((hB.and hG).and hsm).and
    (hS.eventually_all.2 fun ψ hψ => hclass x y ψ hψ.1)))
  have hnon : ∀ n, (unparametrizedModuli 𝓘(ℝ, Fin D₀.d → ℂ) (i (n + K)).2
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ (n + K))).Nonempty :=
    fun n => by
      by_contra h0
      refine hne (n + K) ?_
      by_cases h₀ : φ (n + K) ∈ S
      · exact (hK (n + K) le_add_self).2 _ h₀
      · rw [not_nonempty_iff_eq_empty.1 h0,
          not_nonempty_iff_eq_empty.1 fun h => h₀ ⟨hμ _, h⟩]
  choose _ u hu _ using hnon
  have hiK : Tendsto (fun n => i (n + K)) atTop (F.nearbyPullbacks A₀ Φ J₀) :=
    hi.comp (tendsto_add_atTop_nat K)
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => (i (n + K)).2) ((F.tendsto_snd_nearbyPullbacks A₀).comp hiK)
    (φ := fun n => φ (n + K)) (u := fun n => u n) (fun n => hu n)
    (fun n => ((hK (n + K) le_add_self).1.2 x y _ _ (hu n)).1)
    (B := B) (fun n => (hK (n + K) le_add_self).1.1.1 x y _ (hμ _) _ (hu n))
    fun η hη => by
      obtain ⟨r, hr, hsmall⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
        (W := EuclideanSpace ℝ (Fin N)) G hη
      exact ⟨r, hr, Eventually.of_forall fun n z _ => hsmall _
        ((hK (n + K) le_add_self).1.1.2 x y _ (hμ _) _ (hu n)) z⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  obtain ⟨n, hn, hnL⟩ := (((hiK.comp hσ.tendsto_atTop).eventually
    (hclass x y ψ (hL L le_rfl ▸ hμ _))).and (eventually_ge_atTop L)).exists
  exact hne _ (hL n hnL ▸ hn)

omit T in
/-- **The differentials agree.**  Eventually the pullbacks have the minus differential of `J₀`,
for any numbered points of the surface. -/
theorem eventually_minusDifferential_eq_nearbyPullbacks {l : ℕ}
    (w : Fin l → (F.diagramAt t₀).Surface) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      minusDifferential (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) w q.2 =
        minusDifferential (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) w
          J₀ := by
  obtain ⟨N, e, T⟩ := (F.dataAt A₀ t₀).exists_isStripTarget
  filter_upwards [F.eventually_forall_ncard_nearbyPullbacks_of_index_one A₀ hWV hid hF hJ₀ hadm hM
    T hp hp' hreg] with q hq
  refine congrArg (Finsupp.linearCombination _) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (finsum_congr fun n => congrArg (MvPolynomial.monomial n)
      (finsum_congr fun φ => ?_)))
  split_ifs with hφ
  · exact congrArg Nat.cast (hq x y φ hφ.1)
  · rfl

end Beltrami.Deformation

end FurtherProofs.RationalSurgery.FloerAnalysis

end
