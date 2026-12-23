/-
The numbers of discs that the degeneration parity sees persist at nearby parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.NearbyPullbacks
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Matching
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps

/-!
# Persistence of the pairs that cover the surface once

The two classes of a pair that covers the surface once have multiplicities zero and one at the
marked points, and neither class vanishes everywhere, as a disc without domain is constant.  So
each vanishes at some marked point, and with the basepoint moved there it avoids the basepoint:
its count persists, and uniformly, since classes with bounded multiplicities have subsequences
in one class.

## Main definitions

* `FloerAnalysis.PointedDiagram.atPoint`: a diagram with its one basepoint moved.
* `FloerAnalysis.AnalyticData.atPoint`: its data.

## Main results

* `FloerAnalysis.Beltrami.Deformation.eventually_ncard_mul_nearbyPullbacks`: the products persist.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace PointedDiagram

open _root_.FloerAnalysis.PointedDiagram

/-- A diagram with one basepoint, with the basepoint moved to a point off the circles. -/
@[reducible] def atPoint (D : PointedDiagram) (hk : D.k = 1) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : PointedDiagram :=
  { D with
    w := fun _ => q
    w_injective := fun i j _ => Fin.ext (by omega)
    w_notMem := fun _ => hq
    lower_component := fun p hp => by
      have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
      exact ⟨⟨0, by omega⟩, (MinusParity.isConnected_compl_of_component (w := D.w)
        (U := (⋃ i, range (D.lower i))ᶜ) ⟨0, by omega⟩ (fun h => D.w_notMem _ (Or.inl h))
        D.lower_component).isPreconnected.subset_connectedComponentIn hp subset_rfl
          (fun h => hq (Or.inl h)), fun _ _ => Subsingleton.elim _ _⟩
    upper_component := fun p hp => by
      have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
      exact ⟨⟨0, by omega⟩, (MinusParity.isConnected_compl_of_component (w := D.w)
        (U := (⋃ i, range (D.upper i))ᶜ) ⟨0, by omega⟩ (fun h => D.w_notMem _ (Or.inr h))
        D.upper_component).isPreconnected.subset_connectedComponentIn hp subset_rfl
          (fun h => hq (Or.inr h)), fun _ _ => Subsingleton.elim _ _⟩ }

/-- A disc without Dirichlet integral is constant. -/
theorem eq_const_of_dirichletIntegral_eq_zero (D : PointedDiagram) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x y φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (h : dirichletIntegral (e ∘ stripForm u) univ = 0) (z : closedBall (0 : ℂ) 1) :
    u z = stripForm u (0, 0) := by
  obtain ⟨hJ, hW, -, hhol⟩ := hu
  have hsol := isStripSolution_stripForm (T₀ := torus (range ∘ D.upper))
    (T₁ := torus (range ∘ D.lower)) hJ.1 hW hhol hsm
  have hc : ContDiffOn ℝ 1 (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((T.contMDiff.comp_contMDiffOn hsol.contMDiffOn).mono (by simp)).contDiffOn.of_le (by simp)
  exact TR.eq_const_of_eqOn_openStrip (fun p hp => T.isClosedEmbedding.injective
    (eqOn_const_of_dirichletIntegral_eq_zero hc h p ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩ (0, 0)
      ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩)) z

end PointedDiagram

namespace AnalyticData

open _root_.FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)

/-- The marked points lie off the circles. -/
theorem mem_offCurves_of_mem_marked {q : D.Surface} (hq : q ∈ A.marked) :
    q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  obtain ⟨J, ⟨-, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  intro h
  exact Set.disjoint_left.1 hoff hq (by rwa [iUnion_union_distrib])

/-- The same data, for the basepoint moved to a marked point. -/
@[reducible] def atPoint (hk : D.k = 1) {q : D.Surface} (hq : q ∈ A.marked) :
    AnalyticData (D.atPoint hk (A.mem_offCurves_of_mem_marked hq)) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.isData
  meetsEveryRegion := A.meetsEveryRegion
  disjoint_closure := A.disjoint_closure
  w_mem _ := hq

end AnalyticData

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

include hWV hid hF hJ₀ hk hp hp' hreg

/-- The count of a class of index one that vanishes at a marked point persists. -/
theorem eventually_ncard_nearbyPullbacks_of_marked {z : (F.diagramAt t₀).Surface}
    (hz : z ∈ (F.dataAt A₀ t₀).marked) {x y : (F.diagramAt t₀).Generator}
    {φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y}
    (hμ : IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1)
    (hφ : IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
      z φ 0) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard := by
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  set A' := A.atPoint hk hz
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨J, ⟨hBfin, hBoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
  have hfree : IsWFree (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
      (fun _ : Fin D₀.k => z) φ := fun _ n =>
    ⟨fun hn => (Degeneration.existsUnique_mult φ (A.mem_offCurves_of_mem_marked hz)).unique hn hφ,
      fun hn => hn ▸ hφ⟩
  have key := Persistence.eventually_card_unparametrizedModuli_eq A'
    (J₀ := ⟨J₀, hJ₀⟩) (φ := φ) hp hp' (A'.hasDiscIndex hp hp')
    mem_range_self
    (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A' hJ₀ hu.1 hu.2)
    (fun a b ψ μ _ _ _ u hu hne => hreg a b ψ u hu (by
      by_contra! hconst
      obtain ⟨c, c', h⟩ := hne
      exact h ((hconst c).trans (hconst c').symm)))
    T (F.tendsto_snd_nearbyPullbacks A₀) (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
    hfree hμ
    ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).mono fun q hq u hu => hq x y φ u hu)
    ⟨C * M, hC.mono fun q hq u hu => hq x y φ u hu M hM⟩
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A' hF hWV hJ₀
        (F.tendsto_fst_nearbyPullbacks A₀) (F.tendsto_snd_nearbyPullbacks A₀)
        (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
        (F.eventually_eq_pullback_complexStructure A₀ hWV hid) T.contMDiff hη
      refine ⟨r, hr, ?_⟩
      filter_upwards [hev, F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid] with q hq hsm
      exact fun u hu => hq x.1 y.1 φ hfree u hu (hsm x y φ u hu).1
  filter_upwards [key] with q hq
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hq

/-- The counts persist for all classes of index one with multiplicities zero and one at the
marked points that vanish at one of them. -/
theorem eventually_forall_ncard_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      (∀ z ∈ (F.dataAt A₀ t₀).marked, ∀ n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) z φ n → 0 ≤ n ∧ n ≤ 1) →
      (∃ z ∈ (F.dataAt A₀ t₀).marked, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) z φ 0) →
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard := by
  classical
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set D := F.diagramAt t₀
  set A := F.dataAt A₀ t₀
  have := D.finite_generator
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hSq := A.squareInputs hp hp' hJ₀ hreg hk hw
  suffices h : ∀ x y : D.Generator, ∀ z ∈ A.marked, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ : Degeneration.Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n →
        0 ≤ n ∧ n ≤ 1) →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ 0 →
      (Degeneration.Orbits D.lower D.upper q.2 φ).ncard =
        (Degeneration.Orbits D.lower D.upper J₀ φ).ncard by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y =>
      hmfin.eventually_all.2 (h x y)] with q hq x y φ hμ h01 ⟨z, hz, hz0⟩
    exact hq x y z hz φ hμ h01 hz0
  intro x y z hz
  set G : Set (Degeneration.Cls D.lower D.upper x y) := {φ |
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
    (∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n →
      0 ≤ n ∧ n ≤ 1) ∧
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ 0} with hG
  have hG₀ : {φ | φ ∈ G ∧ (Degeneration.Orbits D.lower D.upper J₀ φ).Nonempty}.Finite := by
    have hfin := fun f : Fin l → Fin 2 => hSq.finite x y
      (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))
    refine (Set.finite_iUnion fun f : Fin l → Fin 2 => Set.finite_range
      fun t : {t : Degeneration.Disc D.lower D.upper J₀ x y //
        Degeneration.exponent D.lower D.upper w t.1.1 =
          Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)} => t.1.1.1).subset ?_
    rintro φ ⟨⟨hμ, h01, -⟩, O, hO⟩
    have h2 : ∀ i, Degeneration.exponent D.lower D.upper w φ i < 2 := fun i => by
      obtain ⟨n, hn, -⟩ := Degeneration.existsUnique_mult φ (hSq.off i)
      have := h01 _ (hw ▸ mem_range_self i) n hn
      rw [Degeneration.exponent_apply hSq.off hn]
      omega
    exact mem_iUnion.2 ⟨fun i => ⟨_, h2 i⟩, ⟨⟨⟨φ, hμ⟩, O, hO⟩, Finsupp.ext fun i => rfl⟩, rfl⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ h01 hz0 hne using hbad
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually ((hC.and
    (F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid)).and (hG₀.eventually_all.2 fun ψ hψ =>
      F.eventually_ncard_nearbyPullbacks_of_marked A₀ hWV hid hF hJ₀ hk hp hp' hreg hz hψ.1.1
        hψ.1.2.2)))
  have hnon : ∀ n, (Degeneration.Orbits D.lower D.upper (i (n + K)).2 (φ (n + K))).Nonempty :=
    fun n => by
      by_contra h0
      refine hne (n + K) ?_
      by_cases h₀ : (Degeneration.Orbits D.lower D.upper J₀ (φ (n + K))).Nonempty
      · exact (hK (n + K) le_add_self).2 _ ⟨⟨hμ _, h01 _, hz0 _⟩, h₀⟩
      · rw [not_nonempty_iff_eq_empty.1 h0, not_nonempty_iff_eq_empty.1 h₀]
  choose _ u hu _ using hnon
  have hiK : Tendsto (fun n => i (n + K)) atTop (F.nearbyPullbacks A₀ Φ J₀) :=
    hi.comp (tendsto_add_atTop_nat K)
  have hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin D₀.k => z) (φ n) :=
    fun n _ r => ⟨fun hr =>
      (Degeneration.existsUnique_mult (φ n) (A.mem_offCurves_of_mem_marked hz)).unique hr (hz0 n),
      fun hr => hr ▸ hz0 n⟩
  set A' := A.atPoint hk hz
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A' (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => (i (n + K)).2) ((F.tendsto_snd_nearbyPullbacks A₀).comp hiK)
    (φ := fun n => φ (n + K)) (u := fun n => u n) (fun n => hu n)
    (fun n => ((hK (n + K) le_add_self).1.2 x y _ _ (hu n)).1)
    (B := C * 1) (fun n => by
      simpa using (hK (n + K) le_add_self).1.1 x y _ _ (hu n) 1 fun z hz r hr =>
        by simpa using (h01 _ z hz r hr).2)
    fun η hη => by
      obtain ⟨r, hr, hev⟩ := AnalyticData.exists_eventually_small_energy_stripForm A' hF hWV hJ₀
        (F.tendsto_fst_nearbyPullbacks A₀) (F.tendsto_snd_nearbyPullbacks A₀)
        (F.eventually_isAlmostComplexPath_nearbyPullbacks A₀)
        (F.eventually_eq_pullback_complexStructure A₀ hWV hid) T.contMDiff hη
      exact ⟨r, hr, (hiK.eventually hev).mono fun n hn =>
        hn x.1 y.1 _ (hfree _) _ (hu _) ((hK (n + K) le_add_self).1.2 x y _ _ (hu n)).1⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  have hψμ := hL L le_rfl ▸ hμ (σ L + K)
  have hψz := hL L le_rfl ▸ hz0 (σ L + K)
  obtain ⟨n, hn, hn'⟩ := ((((hiK.comp hσ.tendsto_atTop).eventually
    (F.eventually_ncard_nearbyPullbacks_of_marked A₀ hWV hid hF hJ₀ hk hp hp' hreg hz hψμ
      hψz)).and (eventually_ge_atTop L))).exists
  exact hne _ (hL n hn' ▸ hn)

/-- **The products persist.**  At nearby parameters the pairs of classes of index one that cover
the surface once have as many pairs of orbits as at `J₀`. -/
theorem eventually_ncard_mul_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀, ∀ (x y : (F.diagramAt t₀).Generator)
      (φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y)
      (ψ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper y x),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) ψ 1 →
      Degeneration.IsFull (F.diagramAt t₀).lower (F.diagramAt t₀).upper (juxtapose φ ψ) →
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).ncard *
          (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 ψ).ncard =
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).ncard *
          (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ ψ).ncard := by
  classical
  set D := F.diagramAt t₀
  set A := F.dataAt A₀ t₀
  have hmne : A.marked.Nonempty := ⟨_, A.w_mem ⟨0, by show 0 < D₀.k; omega⟩⟩
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  filter_upwards [F.eventually_forall_ncard_nearbyPullbacks A₀ hWV hid hF hJ₀ hk hp hp' hreg, hC,
    F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid,
    F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF] with q hq hqC hqs hqd
  intro x y φ ψ hφ hψ hfull
  have hzero : ∀ (a b : D.Generator) (χ : Degeneration.Cls D.lower D.upper a b),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 →
      (∀ z ∈ A.marked, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ 0) →
      (Degeneration.Orbits D.lower D.upper q.2 χ).ncard = 0 ∧
        (Degeneration.Orbits D.lower D.upper J₀ χ).ncard = 0 := by
    intro a b χ hχ h0
    have hle : ∀ z ∈ A.marked, ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n → n = 0 := fun z hz n hn =>
      (Degeneration.existsUnique_mult χ (A.mem_offCurves_of_mem_marked hz)).unique hn (h0 z hz)
    have hempty : Degeneration.Orbits D.lower D.upper q.2 χ = ∅ := by
      rw [← not_nonempty_iff_eq_empty]
      rintro ⟨-, u, hu, -⟩
      have hb := hqC a b χ u hu 0 fun z hz n hn => (hle z hz n hn).le
      rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb
      have hconst := D.eq_const_of_dirichletIntegral_eq_zero T hu (hqs a b χ u hu).1 hb
      obtain ⟨c, c', hcc⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses a.2 hχ one_ne_zero hu.2.choose hu.2.choose_spec.1
      exact hcc ((hconst c).trans (hconst c').symm)
    have := hq a b χ hχ (fun z hz n hn => by simp [hle z hz n hn])
      (hmne.imp fun z hz => ⟨hz, h0 z hz⟩)
    rw [hempty, ncard_empty] at this ⊢
    exact ⟨rfl, this.symm⟩
  have hcompl := (Degeneration.isFull_juxtapose_iff φ ψ).1 hfull
  -- where both classes have discs they have multiplicities zero and one and vanish somewhere
  have hgood : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ (a b : D.Generator) (χ : Degeneration.Cls D.lower D.upper a b),
        (Degeneration.Orbits D.lower D.upper K χ).Nonempty → ∀ z ∈ A.marked, ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n → 0 ≤ n) →
      (∀ (a b : D.Generator) (χ : Degeneration.Cls D.lower D.upper a b),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 →
        (∀ z ∈ A.marked, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ 0) →
        (Degeneration.Orbits D.lower D.upper K χ).ncard = 0) →
      (Degeneration.Orbits D.lower D.upper K φ).ncard *
        (Degeneration.Orbits D.lower D.upper K ψ).ncard ≠ 0 →
      (Degeneration.Orbits D.lower D.upper q.2 φ).ncard =
          (Degeneration.Orbits D.lower D.upper J₀ φ).ncard ∧
        (Degeneration.Orbits D.lower D.upper q.2 ψ).ncard =
          (Degeneration.Orbits D.lower D.upper J₀ ψ).ncard := by
    intro K hnn h0 hne
    obtain ⟨hnφ, hnψ⟩ := mul_ne_zero_iff.1 hne
    choose n hn using fun z (hz : z ∈ A.marked) =>
      (Degeneration.existsUnique_mult φ (A.mem_offCurves_of_mem_marked hz)).exists
    choose m hm using fun z (hz : z ∈ A.marked) =>
      (Degeneration.existsUnique_mult ψ (A.mem_offCurves_of_mem_marked hz)).exists
    have h01 : ∀ z hz, 0 ≤ n z hz ∧ 0 ≤ m z hz ∧ n z hz + m z hz = 1 := fun z hz =>
      ⟨hnn x y φ (nonempty_of_ncard_ne_zero hnφ) z hz _ (hn z hz),
        hnn y x ψ (nonempty_of_ncard_ne_zero hnψ) z hz _ (hm z hz),
        hcompl z (A.mem_offCurves_of_mem_marked hz) _ _ (hn z hz) (hm z hz)⟩
    have hex : ∀ {a b : D.Generator} {χ : Degeneration.Cls D.lower D.upper a b}
        {k k' : ∀ z ∈ A.marked, ℤ},
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 →
        (Degeneration.Orbits D.lower D.upper K χ).ncard ≠ 0 →
        (∀ z hz, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ (k z hz)) →
        (∀ z hz, 0 ≤ k z hz ∧ 0 ≤ k' z hz ∧ k z hz + k' z hz = 1) →
        ∃ z, ∃ hz : z ∈ A.marked, k' z hz = 0 := by
      intro a b χ k k' hχ hne' hk' h
      by_contra! hno
      refine hne' (h0 a b χ hχ fun z hz => ?_)
      have := h z hz
      have := hno z hz
      convert hk' z hz
      omega
    obtain ⟨z₂, hz₂, h2⟩ := hex hφ hnφ hn h01
    obtain ⟨z₁, hz₁, h1⟩ := hex hψ hnψ hm (k' := n) fun z hz => by
      have := h01 z hz
      omega
    refine ⟨hq x y φ hφ (fun z hz k hk' => ?_) ⟨z₁, hz₁, h1 ▸ hn z₁ hz₁⟩,
      hq y x ψ hψ (fun z hz k hk' => ?_) ⟨z₂, hz₂, h2 ▸ hm z₂ hz₂⟩⟩
    · obtain rfl := (Degeneration.existsUnique_mult φ (A.mem_offCurves_of_mem_marked hz)).unique
        hk' (hn z hz)
      have := h01 z hz
      omega
    · obtain rfl := (Degeneration.existsUnique_mult ψ (A.mem_offCurves_of_mem_marked hz)).unique
        hk' (hm z hz)
      have := h01 z hz
      omega
  by_cases h₁ : (Degeneration.Orbits D.lower D.upper q.2 φ).ncard *
      (Degeneration.Orbits D.lower D.upper q.2 ψ).ncard = 0
  · by_cases h₂ : (Degeneration.Orbits D.lower D.upper J₀ φ).ncard *
        (Degeneration.Orbits D.lower D.upper J₀ ψ).ncard = 0
    · rw [h₁, h₂]
    · obtain ⟨e₁, e₂⟩ := hgood (fun a b χ ⟨_, u, hu, _⟩ z hz k hk' =>
        GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ₀ hu
          (A.mem_offCurves_of_mem_marked hz) hk') (fun a b χ h h' => (hzero a b χ h h').2) h₂
      rw [e₁, e₂]
  · obtain ⟨e₁, e₂⟩ := hgood (fun a b χ hne z hz k hk' => by
        obtain ⟨f, hf, hf0⟩ := hqd a b χ hne
        exact (hf z (A.mem_offCurves_of_mem_marked hz) k).1 hk' ▸
          hf0 z (A.mem_offCurves_of_mem_marked hz))
      (fun a b χ h h' => (hzero a b χ h h').1) h₁
    rw [e₁, e₂]

end Beltrami.Deformation

end FurtherProofs.RationalSurgery.FloerAnalysis

end
