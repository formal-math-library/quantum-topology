import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.RegularExponent
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Transport.Proofs.LocalSigns

/-!
# Persistence of the signed pairs that cover the surface once

Near a regular path the pullbacks of the paths at nearby parameters have, in every class of index
one with multiplicities zero and one at the marked points that vanishes at one of them, as many
orbits as that path, and each keeps its sign.  The two classes of a pair that covers the surface
once are of this kind where both have orbits, so for every system of orientations the products of
their signed counts persist.

## Main results

*
  `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.eventually_forall_finsum_diskSign_nearbyPullbacks`:
  one class.
*
  `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.eventually_forall_finsum_mul_nearbyPullbacks`:
  the products. -/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily

open FloerAnalysis.Orientation (IsTamedPath)

open FloerAnalysis.Degeneration (Cls Orbits IsFull)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs

variable {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S') (A₀ : AnalyticData D₀) {t₀ : ℝ}
  {τ : ℝ → ℝ} {W : Set (SymmetricProductSpace (F.At t₀) D₀.d)}
  {Φ : ∀ a, SymmetricProductSpace (F.At t₀) D₀.d
    ≃ₘ⟮𝓘(ℝ, Fin D₀.d → ℂ), 𝓘(ℝ, Fin D₀.d → ℂ)⟯ SymmetricProductSpace (F.At (τ a)) D₀.d}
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
  (htame : ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
    IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper))
      q.2)

include hWV hid hF hJ₀ hk hp hp' hreg htame

/-- **The signed counts persist** for all classes of index one with multiplicities zero and one at
the marked points that vanish at one of them, for every system of orientations. -/
theorem eventually_forall_finsum_diskSign_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ (o : CoherentOrientation
          {K | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
            (torus (range ∘ (F.diagramAt t₀).upper)) K}
          (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper)))
        (x y : (F.diagramAt t₀).Generator)
        (φ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      (∀ z ∈ (F.dataAt A₀ t₀).marked, ∀ n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) z φ n → 0 ≤ n ∧ n ≤ 1) →
      (∃ z ∈ (F.dataAt A₀ t₀).marked, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) z φ 0) →
      (Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).Finite →
        ∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ,
            o.diskSign (x := x) (y := y) q.2 φ O =
          ∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ,
            o.diskSign (x := x) (y := y) J₀ φ O := by
  classical
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set D := F.diagramAt t₀
  set A := F.dataAt A₀ t₀
  have := D.finite_generator
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hSq := A.squareInputs hp hp' hJ₀ hreg hk hw
  have hcount := F.eventually_forall_ncard_nearbyPullbacks A₀ hWV hid hF hJ₀ hk hp hp' hreg
  have key : ∀ x y : D.Generator, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ ∈ {φ : Cls D.lower D.upper x y | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (∀ z ∈ A.marked, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n →
            0 ≤ n ∧ n ≤ 1) ∧
          (∃ z ∈ A.marked, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ 0) ∧
          (Orbits D.lower D.upper J₀ φ).Nonempty},
        (Orbits D.lower D.upper q.2 φ).Finite →
        ∀ o : CoherentOrientation
            {K | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K}
            (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
          ∑ᶠ O ∈ Orbits D.lower D.upper q.2 φ, o.diskSign (x := x) (y := y) q.2 φ O =
            ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := x) (y := y) J₀ φ O := by
    intro x y
    refine (Finite.eventually_all ?_).2 fun φ ⟨hμ, h01, hz, _⟩ => ?_
    · have hfin := fun f : Fin l → Fin 2 => hSq.finite x y
        (Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ))
      refine (Set.finite_iUnion fun f : Fin l → Fin 2 => Set.finite_range
        fun t : {t : FloerAnalysis.Degeneration.Disc D.lower D.upper J₀ x y //
          FloerAnalysis.Degeneration.exponent D.lower D.upper w t.1.1 =
            Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)} => t.1.1.1).subset ?_
      rintro φ ⟨hμ, h01, -, O, hO⟩
      have h2 : ∀ i, FloerAnalysis.Degeneration.exponent D.lower D.upper w φ i < 2 := fun i => by
        obtain ⟨n, hn, -⟩ := FloerAnalysis.Degeneration.existsUnique_mult φ (hSq.off i)
        have := h01 _ (hw ▸ mem_range_self i) n hn
        rw [FloerAnalysis.Degeneration.exponent_apply hSq.off hn]
        omega
      exact mem_iUnion.2
        ⟨fun i => ⟨_, h2 i⟩, ⟨⟨⟨φ, hμ⟩, O, hO⟩, Finsupp.ext fun i => rfl⟩, rfl⟩
    exact eventually_forall_finsum_diskSign_eq_of_straight D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses
      (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (isStraightJoining_const A.toNearlySymmetricData hJ₀ 0)
      (fun u hu => (TR.eventually_class_eq hu).mono fun v hv hv' _ => hv hv')
      htame (F.tendsto_snd_nearbyPullbacks A₀)
      (fun u hu => TR.hasSmoothDiscs A x y ⟨J₀, hJ₀⟩ u
        (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩).1 hu).1)
      ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).mono fun q hq u hu => hq x y φ u hu)
      (fun u hu => by
        have hne := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses x.2 hμ one_ne_zero hu.2.choose hu.2.choose_spec.1
        refine ⟨hne, exists_smallChart_four hJ₀ hμ hu hp hp' (hreg x y φ u hu ?_)⟩
        by_contra! hconst
        obtain ⟨c, c', h⟩ := hne
        exact h ((hconst c).trans (hconst c').symm))
      (hSq.finite_orbits hμ) (hcount.mono fun q hq => hq x y φ hμ h01 hz)
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x), hcount]
    with q hq hc o x y φ hμ h01 hz hfin
  by_cases hne : (Orbits D.lower D.upper J₀ φ).Nonempty
  · exact hq x y φ ⟨hμ, h01, hz, hne⟩ hfin o
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 := (ncard_eq_zero hfin).1 ((hc x y φ hμ h01 hz).trans (by rw [hne, ncard_empty]))
    rw [h0, hne]
    simp

/-- **The signed products persist.**  At nearby parameters every pair of classes of index one
whose juxtaposition covers the surface once has, where finite, the product of signed counts of
`J₀`, for every system of orientations. -/
theorem eventually_forall_finsum_mul_nearbyPullbacks :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ (o : CoherentOrientation
          {K | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
            (torus (range ∘ (F.diagramAt t₀).upper)) K}
          (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper)))
        (x y : (F.diagramAt t₀).Generator)
        (φ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y)
        (ψ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper y x),
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) ψ 1 →
      IsFull (F.diagramAt t₀).lower (F.diagramAt t₀).upper (juxtapose φ ψ) →
      (Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).Finite →
      (Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 ψ).Finite →
        (∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ,
            o.diskSign (x := x) (y := y) q.2 φ O) *
          (∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 ψ,
            o.diskSign (x := y) (y := x) q.2 ψ O) =
        (∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ,
            o.diskSign (x := x) (y := y) J₀ φ O) *
          (∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ ψ,
            o.diskSign (x := y) (y := x) J₀ ψ O) := by
  classical
  set D := F.diagramAt t₀
  set A := F.dataAt A₀ t₀
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hSq := A.squareInputs hp hp' hJ₀ hreg hk hw
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := F.exists_eventually_dirichlet_nearbyPullbacks A₀ hWV hid hF hJ₀ T.contMDiff
  filter_upwards [F.eventually_ncard_mul_nearbyPullbacks A₀ hWV hid hF hJ₀ hk hp hp' hreg,
    eventually_forall_finsum_diskSign_nearbyPullbacks F A₀ hWV hid hF hJ₀ hk hp hp' hreg htame,
    hC, F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid,
    F.eventually_nonneg_domain_nearbyPullbacks A₀ hWV hid hF] with q hmul hsum hqC hqs hqd
  intro o x y φ ψ hφ hψ hfull hfφ hfψ
  by_cases h0 : (Orbits D.lower D.upper q.2 φ).ncard * (Orbits D.lower D.upper q.2 ψ).ncard = 0
  · have h0' := (hmul x y φ ψ hφ hψ hfull).symm.trans h0
    have hz : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
        (Orbits D.lower D.upper K φ).Finite → (Orbits D.lower D.upper K ψ).Finite →
        (Orbits D.lower D.upper K φ).ncard * (Orbits D.lower D.upper K ψ).ncard = 0 →
        (∑ᶠ O ∈ Orbits D.lower D.upper K φ, o.diskSign (x := x) (y := y) K φ O) *
          (∑ᶠ O ∈ Orbits D.lower D.upper K ψ, o.diskSign (x := y) (y := x) K ψ O) = 0 := by
      intro K h₁ h₂ h
      rcases mul_eq_zero.1 h with h | h
      · rw [(ncard_eq_zero h₁).1 h]; simp
      · rw [(ncard_eq_zero h₂).1 h]; simp
    rw [hz hfφ hfψ h0, hz (hSq.finite_orbits hφ) (hSq.finite_orbits hψ) h0']
  obtain ⟨hnφ, hnψ⟩ := mul_ne_zero_iff.1 h0
  have hmult := fun {a b : D.Generator} (χ : Cls D.lower D.upper a b) {z} (hz : z ∈ A.marked) =>
    FloerAnalysis.Degeneration.existsUnique_mult χ (A.mem_offCurves_of_mem_marked hz)
  have hnn : ∀ {a b : D.Generator} {χ : Cls D.lower D.upper a b},
      (Orbits D.lower D.upper q.2 χ).ncard ≠ 0 → ∀ z ∈ A.marked, ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ n → 0 ≤ n := by
    intro a b χ hne z hz n hn
    obtain ⟨f, hf, hf0⟩ := hqd a b χ (nonempty_of_ncard_ne_zero hne)
    exact (hf z (A.mem_offCurves_of_mem_marked hz) n).1 hn ▸
      hf0 z (A.mem_offCurves_of_mem_marked hz)
  -- a class of index one with a disc does not vanish at all marked points
  have hex : ∀ {a b : D.Generator} {χ : Cls D.lower D.upper a b},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1 →
      (Orbits D.lower D.upper q.2 χ).ncard ≠ 0 →
      ∃ z ∈ A.marked, ¬ IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z χ 0 := by
    intro a b χ hχ hne
    by_contra! h
    obtain ⟨-, u, hu, -⟩ := nonempty_of_ncard_ne_zero hne
    have hb := hqC a b χ u hu 0 fun z hz n hn => by
      rw [(hmult χ hz).unique hn (h z hz)]
      exact le_rfl
    rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hb
    have hconst := D.eq_const_of_dirichletIntegral_eq_zero T hu (hqs a b χ u hu).1 hb
    obtain ⟨c, c', hcc⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses a.2 hχ one_ne_zero hu.2.choose hu.2.choose_spec.1
    exact hcc ((hconst c).trans (hconst c').symm)
  have hadd := (FloerAnalysis.Degeneration.isFull_juxtapose_iff φ ψ).1 hfull
  have hsummand : ∀ z ∈ A.marked, ∃ n m,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z φ n ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z ψ m ∧
          0 ≤ n ∧ 0 ≤ m ∧ n + m = 1 := fun z hz => by
    obtain ⟨n, hn, -⟩ := hmult φ hz
    obtain ⟨m, hm, -⟩ := hmult ψ hz
    exact ⟨n, m, hn, hm, hnn hnφ z hz n hn, hnn hnψ z hz m hm,
      hadd z (A.mem_offCurves_of_mem_marked hz) n m hn hm⟩
  obtain ⟨z₁, hz₁, h₁⟩ := hex hψ hnψ
  obtain ⟨z₂, hz₂, h₂⟩ := hex hφ hnφ
  refine congrArg₂ (· * ·) (hsum o x y φ hφ (fun z hz k hk' => ?_) ⟨z₁, hz₁, ?_⟩ hfφ)
    (hsum o y x ψ hψ (fun z hz k hk' => ?_) ⟨z₂, hz₂, ?_⟩ hfψ)
  · obtain ⟨n, m, hn, -, hn0, hm0, hnm⟩ := hsummand z hz
    obtain rfl := (hmult φ hz).unique hk' hn
    omega
  · obtain ⟨n, m, hn, hm, hn0, hm0, hnm⟩ := hsummand z₁ hz₁
    have hm1 : m ≠ 0 := fun h => h₁ (h ▸ hm)
    rwa [show n = 0 by omega] at hn
  · obtain ⟨n, m, -, hm, hn0, hm0, hnm⟩ := hsummand z hz
    obtain rfl := (hmult ψ hz).unique hk' hm
    omega
  · obtain ⟨n, m, hn, hm, hn0, hm0, hnm⟩ := hsummand z₂ hz₂
    have hn1 : n ≠ 0 := fun h => h₂ (h ▸ hn)
    rwa [show m = 0 by omega] at hm

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
