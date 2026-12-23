import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.RegularExponent
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusPersistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Transport.Proofs.LocalSigns

/-!
# Persistence of the signed counts of every multiplicity

Near a regular path of a diagram with one basepoint the pullbacks of the paths at nearby parameters
have, in every class of index one between generators with a domain antichain, with bounded
multiplicity at the basepoint, as many discs as that path.  Each of the finitely many of these
classes that carry discs keeps its signed count, for every system of orientations on all tamed
paths, and the others carry none (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, Lemma 4.13 and Theorem 6.1).

## Main results

* `Beltrami.Deformation.eventually_finsum_diskSign_nearbyPullbacks_of_multiplicity_le`:
  the signed counts of all these classes persist, for all systems at once.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Beltrami.Deformation

open _root_.FloerAnalysis _root_.FloerAnalysis.Beltrami

open FurtherProofs.DInvariant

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

omit hWV hid hF in
/-- Between two generators with a domain antichain the classes of index one with multiplicity at
most `N` at the basepoint that have discs of a regular path are finitely many. -/
theorem finite_classes_of_multiplicity_le {S : Set (F.diagramAt t₀).Generator}
    (hS : FlavourLevels.HasDomainAntichain (F.diagramAt t₀) S) (N : ℕ)
    {x y : (F.diagramAt t₀).Generator} (hx : x ∈ S) (hy : y ∈ S) :
    {φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y |
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 ∧
      (∃ m n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
        (range ∘ (F.diagramAt t₀).upper) ((F.diagramAt t₀).w m) φ n ∧ n ≤ (N : ℤ)) ∧
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀
        φ).Nonempty}.Finite := by
  set A := F.dataAt A₀ t₀
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hoff := A.mem_offCurves_of_range_eq hw
  have hSq := A.squareInputs hp hp' hJ₀ hreg hk hw
  have : Subsingleton (Fin (F.diagramAt t₀).k) := by
    show Subsingleton (Fin D₀.k)
    rw [hk]
    infer_instance
  refine (Set.finite_iUnion fun r : Fin (F.diagramAt t₀).k × Fin (N + 1) =>
    (A.finite_exponent_of_antichain hk r.1 hw hS hx hy (μ := 1) (r.2 : ℤ)).biUnion fun k _ => by
      have := hSq.finite x y k
      exact Set.finite_range fun t : {t : Degeneration.Disc (F.diagramAt t₀).lower
          (F.diagramAt t₀).upper J₀ x y //
        Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w t.1.1 = k} =>
          t.1.1.1).subset ?_
  rintro φ ⟨hμ, ⟨m, n, hn, hnN⟩, O, hO⟩
  obtain ⟨u, hu, -⟩ := id hO
  have hnn : ∀ z ∈ offCurves (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper),
      ∀ a, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
        z φ a → 0 ≤ a := fun z hz a ha =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ₀ hu hz ha
  have hn0 : 0 ≤ n := hnn _ ((F.diagramAt t₀).w_notMem m) n hn
  exact mem_iUnion.2 ⟨(m, ⟨n.toNat, by omega⟩), mem_iUnion₂.2
    ⟨Degeneration.exponent (F.diagramAt t₀).lower (F.diagramAt t₀).upper w φ,
      ⟨φ, hμ, by simpa [Int.toNat_of_nonneg hn0] using hn, fun i a => hnn _ (hoff i) a, rfl⟩,
      ⟨⟨⟨φ, hμ⟩, O, hO⟩, rfl⟩, rfl⟩⟩

/-- **The signed counts up to a multiplicity persist.**  Between generators with a domain antichain,
eventually every class of index one with multiplicity at most `N` at the basepoint has, where its
discs are finitely many, the signed count of `J₀`, for every system of orientations on all tamed
paths. -/
theorem eventually_finsum_diskSign_nearbyPullbacks_of_multiplicity_le
    (htame : ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) q.2)
    {S : Set (F.diagramAt t₀).Generator}
    (hS : FlavourLevels.HasDomainAntichain (F.diagramAt t₀) S) (N : ℕ) :
    ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ (o : CoherentOrientation
          {K | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
            (torus (range ∘ (F.diagramAt t₀).upper)) K}
          (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper))),
      ∀ x ∈ S, ∀ y ∈ S,
      ∀ φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y,
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      ∀ m n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
        ((F.diagramAt t₀).w m) φ n → n ≤ (N : ℤ) →
      (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).Finite →
        ∑ᶠ O ∈ Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ,
            o.diskSign (x := x) (y := y) q.2 φ O =
          ∑ᶠ O ∈ Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ,
            o.diskSign (x := x) (y := y) J₀ φ O := by
  classical
  have := F.isCountablyGenerated_nearbyPullbacks A₀ (Φ := Φ) hJ₀.1
  set A := F.dataAt A₀ t₀
  have := (F.diagramAt t₀).finite_generator
  obtain ⟨J, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hSq := A.squareInputs hp hp' hJ₀ hreg hk hw
  have hcount := F.eventually_ncard_nearbyPullbacks_of_multiplicity_le A₀ hWV hid hF hJ₀ hk hp hp'
    hreg hS N
  have key : ∀ x y : ↥S, ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      ∀ φ ∈ {φ : Degeneration.Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x.1 y.1 |
          IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 ∧
          (∃ m n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower)
            (range ∘ (F.diagramAt t₀).upper) ((F.diagramAt t₀).w m) φ n ∧
            n ≤ (N : ℤ)) ∧
          (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).Nonempty},
        (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ).Finite →
        ∀ o : CoherentOrientation
            {K | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
              (torus (range ∘ (F.diagramAt t₀).upper)) K}
            (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper)),
          ∑ᶠ O ∈ Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q.2 φ,
              o.diskSign (x := x.1) (y := y.1) q.2 φ O =
            ∑ᶠ O ∈ Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ,
              o.diskSign (x := x.1) (y := y.1) J₀ φ O := by
    intro x y
    refine (F.finite_classes_of_multiplicity_le A₀ hJ₀ hk hp hp' hreg hS N x.2
      y.2).eventually_all.2 fun φ ⟨hμ, _, _⟩ => ?_
    exact FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_straight
      (F.diagramAt t₀).isCurveFamily_lower
      (F.diagramAt t₀).isCurveFamily_upper (F.diagramAt t₀).crosses
      (fun k => ((F.diagramAt t₀).lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (fun k => ((F.diagramAt t₀).upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (FarFloer.Signs.isStraightJoining_const A.toNearlySymmetricData hJ₀ 0)
      (fun u hu => (TR.eventually_class_eq hu).mono fun v hv hv' _ => hv hv')
      htame (F.tendsto_snd_nearbyPullbacks A₀)
      (fun u hu => TR.hasSmoothDiscs A x.1 y.1 ⟨J₀, hJ₀⟩ u
        (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J₀, hJ₀⟩).1 hu).1)
      ((F.eventually_isSmooth_nearbyPullbacks A₀ hWV hid).mono fun q hq u hu =>
        hq x.1 y.1 φ u hu)
      (fun u hu => by
        have hne := GLUA.exists_ne_of_isMaslovIndex (F.diagramAt t₀).isCurveFamily_lower
          (F.diagramAt t₀).isCurveFamily_upper
          (F.diagramAt t₀).crosses x.1.2 hμ one_ne_zero hu.2.choose hu.2.choose_spec.1
        refine ⟨hne, FarFloer.Signs.exists_smallChart_four hJ₀ hμ hu hp hp'
          (hreg x.1 y.1 φ u hu ?_)⟩
        by_contra! hconst
        obtain ⟨c, c', h⟩ := hne
        exact h ((hconst c).trans (hconst c').symm))
      (hSq.finite_orbits hμ)
      ((F.eventually_ncard_nearbyPullbacks_of_index_one A₀ hWV hid hF hJ₀ hk hp hp' hreg hw hμ))
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (key x), hcount]
    with q hq hc o x hx y hy φ hμ m n hn hnN hfin
  by_cases hne : (Degeneration.Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ).Nonempty
  · exact hq ⟨x, hx⟩ ⟨y, hy⟩ φ ⟨hμ, ⟨m, n, hn, hnN⟩, hne⟩ hfin o
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 := (ncard_eq_zero hfin).1
      ((hc x hx y hy φ hμ m n hn hnN).trans (by rw [hne, ncard_empty]))
    rw [h0, hne]
    simp

end FurtherProofs.DInvariant.FloerAnalysis.Beltrami.Deformation

end
