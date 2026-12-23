/-
The counts up to each multiplicity persist at nearby parameters of a deformation.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CONT.Proofs.MinusCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusDeformation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.PullbackDomain

/-!
# Persistence of the counts of every multiplicity

Near a regular path of a diagram with one basepoint, discs of index one of pulled back paths
have bounded gradient when their domain is fixed: a bubble would leave a chain of discs of the
regular path whose index is at most minus one, and these have index at least one.  So each class
of index one keeps its number of discs.  Between generators with a domain antichain, as for a
`Spin^c` structure for which the diagram is admissible, the classes with bounded multiplicity at
the basepoint that carry discs have finitely many domains, and discs of one domain have a
subsequence in one class, so the counts up to each multiplicity agree eventually
(Ozsváth and Szabó, Holomorphic disks, Lemma 4.13 and p.50).

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_gradient_le_of_exponent`: the gradient bound.
* `FloerAnalysis.Beltrami.Deformation.eventually_ncard_nearbyPullbacks_of_index_one`: one class.
* `FloerAnalysis.Beltrami.Deformation.eventually_ncard_nearbyPullbacks_of_exponent`: one domain.
* `FloerAnalysis.FlavourLevels.hasPlusPersistence`: the counts persist.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- In an antichain the classes of one index and one multiplicity at the basepoint that are not
negative at the marked points have finitely many exponents. -/
theorem AnalyticData.finite_exponent_of_antichain {D : PointedDiagram} (A : AnalyticData D)
    (hk : D.k = 1) (m : Fin D.k) {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)
    {S : Set D.Generator} (hS : FlavourLevels.HasDomainAntichain D S) {x y : D.Generator}
    (hx : x ∈ S) (hy : y ∈ S) {μ : ℤ} (n : ℤ) :
    {k | ∃ φ : Degeneration.Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n ∧
      (∀ i a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ a → 0 ≤ a) ∧
      Degeneration.exponent D.lower D.upper w φ = k}.Finite := by
  refine Set.Finite.of_finite_image (f := fun k : Fin l →₀ ℕ => ⇑k) ?_ DFunLike.coe_injective.injOn
  refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
  rintro _ ⟨_, ⟨φ, hμ, hn, hpos, rfl⟩, rfl⟩ _ ⟨_, ⟨φ', hμ', hn', hpos', rfl⟩, rfl⟩ hne hle
  exact hne (congrArg (fun k : Fin l →₀ ℕ => ⇑k)
    (A.exponent_eq_of_le hk m hw hS hx hy hμ hμ' hpos hpos' hn hn' hle) :)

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
  (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hk : D₀.k = 1)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hreg : (F.diagramAt t₀).IsMinusRegular p J₀)
  {l : ℕ} {w : Fin l → (F.diagramAt t₀).Surface} (hw : range w = (F.dataAt A₀ t₀).marked)

include hWV hid hF hw in
/-- Eventually the classes of discs are non-negative at the marked points. -/
theorem eventually_nonneg_exponent_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y),
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) (w i) φ n → 0 ≤ n := by
  filter_upwards [F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF] with q hq
  intro x y φ hne i n hn
  obtain ⟨f, hf, hf0⟩ := hq x y φ hne
  have hoff := (F.dataAt A₀ t₀).mem_offCurves_of_range_eq hw i
  exact (hf _ hoff n).1 hn ▸ hf0 _ hoff

include hWV hid hF hJ₀ hk hp hp' hreg hw

/-- **The gradient is bounded.**  The discs of index one of nearby pullbacks with one exponent at
the marked points have one bound on their gradient. -/
theorem eventually_gradient_le_of_exponent {N : ℕ}
    {e : SymmetricProductSpace (F.diagramAt t₀).Surface (F.diagramAt t₀).d →
      EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D₀.d → ℂ) (torus (range ∘ (F.diagramAt t₀).upper))
      (torus (range ∘ (F.diagramAt t₀).lower)) e)
    (x y : (F.diagramAt t₀).Generator) (k : Fin l →₀ ℕ) :
    ∃ G : ℝ, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y,
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D₀.d → ℂ) q.2 (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) x.1 y.1 φ,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  have : Subsingleton (Fin (F.diagramAt t₀).k) := by
    show Subsingleton (Fin D₀.k)
    rw [hk]
    infer_instance
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨b, hb⟩ := (F.nearbyPullbacks A₀ Φ J₀).exists_antitone_basis
  by_contra! h
  have h' := fun n : ℕ => ((h n).and_eventually ((eventually_of_mem (hb.mem n) fun _ hq => hq).and
    (hC.and ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).and
      ((F.eventually_nonneg_exponent_nearbyPullbacks A₀ hWV hid hF hw).and
        (F.eventually_eq_pullback_complexStructure A₀ hWV hid)))))).exists
  choose q hq hqb hqC hqs hqn hqV using h'
  choose φ hμ hexp u hu P hP hbig using hq
  have hqt : Tendsto q atTop (F.nearbyPullbacks A₀ Φ J₀) := hb.tendsto hqb
  have hoff := A.mem_offCurves_of_range_eq hw
  have hdom : ∀ n, ∀ q' ∈ offCurves (range ∘ (F.diagramAt t₀).lower)
      (range ∘ (F.diagramAt t₀).upper), ∀ a,
      IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) q'
          (φ n) a ↔
        IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) q'
          (φ 0) a := fun n =>
    A.multiplicity_congr_of_exponent hw (hqn n x y (φ n) ⟨_, u n, hu n, rfl⟩)
      (hqn 0 x y (φ 0) ⟨_, u 0, hu 0, rfl⟩) ((hexp n).trans (hexp 0).symm)
  obtain ⟨U, V, hU, hV⟩ := (F.diagramAt t₀).exists_dual_circleMaps ⟨0, by show 0 < D₀.k; omega⟩
  obtain ⟨m, v, χ, ψ, c, hp0, hp1, hv, hc, hsum⟩ := A.exists_bubbled_chain_domain_of_pullbacks hF
    hWV hJ₀ T ⟨0, by show 0 < D₀.k; omega⟩ hU hV
    ((F.tendsto_fst_nearbyPullbacks A₀).comp hqt) ((F.tendsto_snd_nearbyPullbacks A₀).comp hqt)
    hqV hu (fun n => (hqs n x y _ _ (hu n)).1) hdom (B := C * ((∑ i, k i : ℕ) : ℝ≥0))
    (fun n => by
      refine (hqC n x y (φ n) (u n) (hu n) (∑ i, k i) fun z hz a ha => ?_).trans_eq (by simp)
      obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := Degeneration.exponent_apply hoff (φ := φ n) ha
      rw [hexp n] at h1
      have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
      have h3 := hqn n x y (φ n) ⟨_, u n, hu n, rfl⟩ i a ha
      omega)
    hP (tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop)
  choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    (F.diagramAt t₀).isCurveFamily_lower (F.diagramAt t₀).isCurveFamily_upper
    (F.diagramAt t₀).crosses (ψ i)
  have hnn : 0 ≤ ∑ i, ν i := Finset.sum_nonneg fun i _ => zero_le_one.trans
    (A.one_le_index_of_isMinusRegular hp hp' hJ₀ hreg _ _ _ (χ i) (hv i).1 (hv i).2 _ (hν i))
  have he := (F.diagramAt t₀).index_eq_sum_add_of_chain (hμ 0) hp0 hp1 hν hsum
  rw [show (F.diagramAt t₀).k = 1 from hk, Nat.cast_one, mul_one] at he
  omega

/-- **The count of one class persists**, whatever its multiplicities. -/
theorem eventually_ncard_nearbyPullbacks_of_index_one {x y : (F.diagramAt t₀).Generator}
    {φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y}
    (hμ : IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard := by
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G, hG⟩ := F.eventually_gradient_le_of_exponent A₀ hWV hid hF hJ₀ hk hp hp' hreg hw T x y
    (Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w φ)
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨J, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
  have key := Persistence.eventually_card_unparametrizedModuli_eq A
    (J₀ := ⟨J₀, hJ₀⟩) (φ := φ) hp hp' (A.hasDiscIndex hp hp')
    (w := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
    (fun a b ψ μ _ _ _ u hu hne => hreg a b ψ u hu (by
      by_contra! hconst
      obtain ⟨c, c', h⟩ := hne
      exact h ((hconst c).trans (hconst c').symm)))
    T (F.tendsto_snd_nearbyPullbacks A₀) (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
    (fun i => i.elim0) hμ
    ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).mono fun q hq u hu => hq x y φ u hu)
    ⟨C * M, hC.mono fun q hq u hu => hq x y φ u hu M hM⟩
    fun η hη => by
      obtain ⟨r, hr, hsmall⟩ :=
        Persistence.exists_radius_small_energy_of_gradient_bound (W := EuclideanSpace ℝ (Fin N))
          G hη
      exact ⟨r, hr, hG.mono fun q hq u hu z _ => hsmall _ (hq φ hμ rfl u hu) z⟩
  filter_upwards [key] with q hq
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hq

/-- **The counts persist for one exponent**, uniformly in the class. -/
theorem eventually_ncard_nearbyPullbacks_of_exponent (x y : (F.diagramAt t₀).Generator)
    (k : Fin l →₀ ℕ) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y,
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w φ = k →
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard := by
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  have hone := fun {ψ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y}
      (h : IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) ψ 1) =>
    F.eventually_ncard_nearbyPullbacks_of_index_one A₀ hWV hid hF hJ₀ hk hp hp' hreg hw h
  have hfin : {φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y |
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 ∧
      Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w φ = k ∧
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀
        φ).Nonempty}.Finite := by
    have := (A.squareInputs hp hp' hJ₀ hreg hk hw).finite x y k
    refine (Set.finite_range fun t : {t : Degeneration.Disc (F.diagramAt t₀).lower
        (F.diagramAt t₀).upper J₀ x y //
      Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w t.1.1 = k} =>
        t.1.1.1).subset ?_
    rintro φ ⟨hμ, he, O, hO⟩
    exact ⟨⟨⟨⟨φ, hμ⟩, O, hO⟩, he⟩, rfl⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hexp hne using hbad
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨G, hG⟩ := F.eventually_gradient_le_of_exponent A₀ hWV hid hF hJ₀ hk hp hp' hreg hw T x y k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and (hG.and
    ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).and
      ((F.eventually_nonneg_exponent_nearbyPullbacks A₀ hWV hid hF hw).and
        (hfin.eventually_all.2 fun ψ hψ => hone hψ.1))))))
  have hnon : ∀ n, (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper
      (i (n + K)).2 (φ (n + K))).Nonempty :=
    fun n => by
      by_contra h0
      refine hne (n + K) ?_
      by_cases h₀ : (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀
          (φ (n + K))).Nonempty
      · exact (hK (n + K) le_add_self).2.2.2.2 _ ⟨hμ _, hexp _, h₀⟩
      · rw [not_nonempty_iff_eq_empty.1 h0, not_nonempty_iff_eq_empty.1 h₀]
  have hnn := fun n => (hK (n + K) le_add_self).2.2.2.1 x y _ (hnon n)
  choose _ u hu _ using hnon
  have hiK : Tendsto (fun n => i (n + K)) atTop (F.nearbyPullbacks A₀ Φ J₀) :=
    hi.comp (tendsto_add_atTop_nat K)
  have hoff := A.mem_offCurves_of_range_eq hw
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => (i (n + K)).2) ((F.tendsto_snd_nearbyPullbacks A₀).comp hiK)
    (φ := fun n => φ (n + K)) (u := fun n => u n) (fun n => hu n)
    (fun n => ((hK (n + K) le_add_self).2.2.1 x y _ _ (hu n)).1)
    (B := C * ((∑ i, k i : ℕ) : ℝ≥0)) (fun n => by
      refine ((hK (n + K) le_add_self).1 x y _ _ (hu n) (∑ i, k i) fun z hz a ha => ?_).trans_eq
        (by simp)
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := Degeneration.exponent_apply hoff (φ := φ (n + K)) ha
      rw [hexp] at h1
      have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have h3 := hnn n j a ha
      omega)
    fun η hη => by
      obtain ⟨r, hr, hsmall⟩ :=
        Persistence.exists_radius_small_energy_of_gradient_bound (W := EuclideanSpace ℝ (Fin N))
          G hη
      exact ⟨r, hr, Eventually.of_forall fun n z _ =>
        hsmall _ ((hK (n + K) le_add_self).2.1 _ (hμ _) (hexp _) _ (hu n)) z⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  obtain ⟨n, hn, hn'⟩ := (((hiK.comp hσ.tendsto_atTop).eventually
    (hone (hL L le_rfl ▸ hμ (σ L + K)))).and (eventually_ge_atTop L)).exists
  exact hne _ (hL n hn' ▸ hn)

omit hw in
/-- **The counts up to a multiplicity persist.**  Between generators with a domain antichain,
eventually every class of index one with multiplicity at most `N` at the basepoint has as many
discs as at `J₀`: by Dickson's lemma these classes have finitely many exponents. -/
theorem eventually_ncard_nearbyPullbacks_of_multiplicity_le
    {S : Set (F.diagramAt t₀).Generator}
    (hS : FlavourLevels.HasDomainAntichain (F.diagramAt t₀) S) (N : ℕ) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ x ∈ S, ∀ y ∈ S,
      ∀ φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y,
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      ∀ m n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
        ((F.diagramAt t₀).w m) φ n → n ≤ (N : ℤ) →
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard := by
  classical
  set A := F.dataAt A₀ t₀
  have := (F.diagramAt t₀).finite_generator
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hoff := A.mem_offCurves_of_range_eq hw
  have : Subsingleton (Fin (F.diagramAt t₀).k) := by
    show Subsingleton (Fin D₀.k)
    rw [hk]
    infer_instance
  filter_upwards [eventually_all.2 fun x : ↥S => eventually_all.2 fun y : ↥S =>
      eventually_all.2 fun r : Fin (N + 1) => eventually_all.2 fun m : Fin (F.diagramAt t₀).k =>
        (A.finite_exponent_of_antichain hk m hw hS (x := x.1) (y := y.1) x.2 y.2
          (μ := 1) (r : ℤ)).eventually_all.2 fun k _ =>
          F.eventually_ncard_nearbyPullbacks_of_exponent A₀ hWV hid hF hJ₀ hk hp hp' hreg hw
            x.1 y.1 k,
    F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF] with q hq hqd
  intro x hx y hy φ hμ m n hn hnN
  by_cases hne : (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2
        φ).Nonempty ∨
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).Nonempty
  · obtain ⟨f, hf, hf0⟩ : ∃ f, FloerAnalysis.IsDomain (range ∘ (F.diagramAt t₀).lower)
          (range ∘ (F.diagramAt t₀).upper) φ f ∧
        ∀ z ∈ offCurves (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper),
          0 ≤ f z := by
      rcases hne with h | ⟨-, u, hu, -⟩
      · exact hqd x y φ h
      · obtain ⟨f, hf⟩ := exists_isDomain φ
        exact ⟨f, hf, fun z hz => GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ₀ hu hz
          ((hf z hz _).2 rfl)⟩
    have hn0 : 0 ≤ n := ((hf _ ((F.diagramAt t₀).w_notMem m) n).1 hn).symm ▸
      hf0 _ ((F.diagramAt t₀).w_notMem m)
    exact hq ⟨x, hx⟩ ⟨y, hy⟩ ⟨n.toNat, by omega⟩ m _
      ⟨φ, hμ, by rwa [Int.toNat_of_nonneg hn0],
        fun i a ha => ((hf _ (hoff i) a).1 ha).symm ▸ hf0 _ (hoff i), rfl⟩ φ hμ rfl
  · push Not at hne
    rw [hne.1, hne.2]

end Beltrami.Deformation

namespace FlavourLevels

/-- **The counts up to each multiplicity persist.** -/
theorem hasPlusPersistence : HasPlusPersistence := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro D₀ hk S' _ _ _ F A₀ t₀ J₀ hJ₀ τ Φ W hWV hid hF S hS N
  filter_upwards [F.eventually_ncard_nearbyPullbacks_of_multiplicity_le A₀ hWV hid hF hJ₀.1 hk
    (p := 3) (by norm_num) (by norm_num) hJ₀.2 hS N] with q hq
  intro m x y hx hy n hn hnN
  classical
  unfold plusCount DiscLevels.count levelCount diskCount
  rw [if_neg hn.not_gt, if_neg hn.not_gt]
  refine finsum_congr fun φ => ?_
  split_ifs with h
  · exact congrArg Nat.cast (hq x.1 hx y.1 hy φ h.1 m n ((h.2.2 n).2 rfl) hnN)
  · rfl

end FlavourLevels

end FurtherProofs.RationalSurgery.FloerAnalysis

end
