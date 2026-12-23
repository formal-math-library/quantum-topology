import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.SignedStages
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.PushedTamed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.RatioTwist
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.SignedPersistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedContinuation

/-!
# Matched systems near a parameter of a deformation

The diagrams along a deformation of the complex structure of a pointed diagram are placed in a
space through their maps to the first surface.  Near each parameter the systems for tamed paths
correspond in both directions, with the same ratios over corresponding classes and the same signed
counts up to any given multiplicity at some regular paths.  So the diagram at the parameter and
those near it are matched, with a strong antichain in every flavour and with an antichain for hat
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 6.1, p.50).

## Main definitions

* `HeegaardFloer.deformedPlaced F lb ub ι V t`: the diagram at a parameter, placed.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.eventually_exists_tamedCount_eq`: the systems and counts
  near a parameter.
* `FurtherProofs.DInvariant.HeegaardFloer.eventually_signedMatched_deformedPlaced`: both
  matchings. -/

open scoped Manifold ContDiff Topology ENNReal Polynomial

open Set Function Filter FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

open HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

open FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

/-- Systems whose ratio over every class is one have the same signed counts. -/
theorem tamedCount_eq_of_hasSignRatio_one {D : PointedDiagram} {o o' : TamedOrientations D}
    (h : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      HasSignRatio (x := x) (y := y) o o' φ 1) (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) : tamedCount o' m J S = tamedCount o m J S := by
  funext a b
  unfold tamedCount
  congr 1
  funext x y t
  simp [FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (h x y t.1.1) J t.2.1]

/-- Coefficients that agree at the differences of the levels give isomorphic homology. -/
theorem nonempty_levelHomology_equiv_of_eq_on {R G G' : Type*} [CommRing R] {L : Set ℤ}
    {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} (e : G ≃ G')
    (h : ∀ x y, ∀ i ∈ L, ∀ k ∈ L, c' (e x) (e y) (i - k) = c x y (i - k)) :
    Nonempty (levelHomology c L ≃ₗ[R[X]] levelHomology c' L) := by
  have hc : levelDifferential (fun a b n => c (e.symm a) (e.symm b) n) L =
      levelDifferential c' L := by
    unfold levelDifferential
    congr 1
    funext p
    refine finsum_congr fun q => ?_
    simp only [← h _ _ _ p.2.2 _ q.2.2, e.apply_symm_apply]
  have h' := nonempty_linearEquiv_of_units (L := L) (c := c)
    (c' := fun a b n => c (e.symm a) (e.symm b) n) e (fun _ => 1) fun x y n => by simp
  unfold levelHomology at h' ⊢
  rwa [← hc]

section Pushed

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}

/-- The regions of a diagram and of its image correspond. -/
theorem isRegionMap_pushforward : SignedStages.IsRegionMap (D' := D.pushforward h hh) h
    (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  refine ⟨fun p hp => ⟨hp, mem_offCurves_pushforward h hh hp⟩,
    fun q hq => ⟨q, hq, mem_connectedComponentIn hq⟩, fun q hq => ?_⟩
  obtain ⟨p, rfl⟩ := h.surjective q
  refine ⟨p, fun hp => hq ?_, mem_connectedComponentIn hq⟩
  rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
  exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]

/-- A correspondence that keeps the ratios over corresponding classes has a right inverse up to
ratio one, which keeps them too. -/
theorem exists_backward_of_hasSignRatio {μ : TamedOrientations D →
      TamedOrientations (D.pushforward h hh)}
    (hμ : ∀ õ õ₂ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε, HasSignRatio õ õ₂ φ ε →
      HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (μ õ) (μ õ₂)
        (D.pushClass h hh x.1 y.1 φ) ε) :
    ∃ ν : TamedOrientations (D.pushforward h hh) → TamedOrientations D,
      (∀ o o₂ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε,
        HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) o o₂
          (D.pushClass h hh x.1 y.1 φ) ε → HasSignRatio (ν o) (ν o₂) φ ε) ∧
      ∀ o (x y : (D.pushforward h hh).Generator)
        (ψ : Cls (D.pushforward h hh).lower (D.pushforward h hh).upper x y),
        HasSignRatio (x := x) (y := y) (μ (ν o)) o ψ 1 := by
  obtain ⟨F₀, hF₀⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨õ₁⟩ := nonempty_coherentOrientation hF₀
    (P := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) fun _ hJ => hJ
  have hdom : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ (D.pushforward h hh).lower)
        (range ∘ (D.pushforward h hh).upper) (D.pushClass h hh x.1 y.1 φ) (f ∘ h.symm) :=
    fun x y φ f hf q hq n => by
    obtain ⟨p, rfl⟩ : ∃ p, h p = q := h.surjective q
    have hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hp => hq (by
      rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
      exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)])
    rw [comp_apply, h.symm_apply_apply]
    exact (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).trans (hf p hp n)
  obtain ⟨ν, hν⟩ := SignedStages.exists_twist_backward (D' := D.pushforward h hh)
    isRegionMap_pushforward (D.pushGenerator h hh)
    (fun x y φ f hf => ⟨_, _, 0, hdom x y φ f hf, fun p _ => by
      rw [comp_apply, h.symm_apply_apply, add_zero]⟩) õ₁ (μ õ₁)
  have key : ∀ o (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε,
      HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (μ õ₁) o
        (D.pushClass h hh x.1 y.1 φ) ε → HasSignRatio õ₁ (ν o) φ ε := fun o x y φ ε hε => by
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact hν o x y φ _ f _ 0 ε hf (hdom x y φ f hf)
      (fun p _ => by rw [comp_apply, h.symm_apply_apply, add_zero]) hε
  refine ⟨ν, fun o o₂ x y φ ε hε => ?_, fun o x' y' ψ => ?_⟩
  · obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed (μ õ₁) o
      (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ)
    obtain ⟨b, hb⟩ := exists_hasSignRatio_tamed (μ õ₁) o₂
      (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ)
    rw [SignedStages.hasSignRatio_tamed_unique hε (SignedStages.hasSignRatio_mul ha hb)]
    exact SignedStages.hasSignRatio_mul (key o x y φ a ha) (key o₂ x y φ b hb)
  · obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
    obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective ψ
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed (μ õ₁) o
      (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ)
    have h2 := SignedStages.hasSignRatio_mul (hμ _ _ x y φ a (key o x y φ a ha)) ha
    rwa [Int.units_mul_self] at h2

end Pushed

variable {D₀ : PointedDiagram} {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')

/-- **Systems and counts near a parameter.**  Near a parameter with a regular path some regular
path has the signed counts of the first up to `N` on a set with an antichain, for correspondences
of the systems in both directions that keep the ratios over corresponding classes. -/
theorem eventually_exists_tamedCount_eq (A₀ : AnalyticData D₀) (hk : D₀.k = 1) {t₀ : ℝ}
    {J₀ : PlusPath (F.diagramAt t₀)} (hJ₀ : IsPlusRegular (F.dataAt A₀ t₀) J₀)
    {V : Set D₀.Generator} (hV : HasDomainAntichain D₀ V) (N : ℕ) :
    ∀ᶠ t in 𝓝 t₀, ∃ K, IsPlusRegular (F.dataAt A₀ t) K ∧
      ∃ (μ : TamedOrientations (F.diagramAt t₀) → TamedOrientations (F.diagramAt t))
        (ν : TamedOrientations (F.diagramAt t) → TamedOrientations (F.diagramAt t₀)),
        (∀ õ õ₂ (x y : (F.diagramAt t₀).Generator)
          (φ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y) ε,
          HasSignRatio õ õ₂ φ ε →
            HasSignRatio
              (x := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) x)
              (y := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) y) (μ õ) (μ õ₂)
              ((F.diagramAt t₀).pushClass (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) x.1 y.1 φ) ε) ∧
        (∀ o o₂ (x y : (F.diagramAt t₀).Generator)
          (φ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y) ε,
          HasSignRatio
              (x := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) x)
              (y := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) y) o o₂
              ((F.diagramAt t₀).pushClass (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t) x.1 y.1 φ) ε →
            HasSignRatio (ν o) (ν o₂) φ ε) ∧
        (∀ (o : TamedOrientations (F.diagramAt t)) (m : Fin D₀.k) J S,
          tamedCount o m J S = tamedCount (μ (ν o)) m J S) ∧
        ∀ (õ : TamedOrientations (F.diagramAt t₀)) (m : Fin D₀.k) (x y : deformedSet F V t₀)
          (n : ℤ), n ≤ N →
          tamedCount (μ õ) m K (deformedSet F V t)
              (((F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t)).subtypeEquiv
                  (mem_deformedSet_iff F V t₀ t) x)
              (((F.diagramAt t₀).pushGenerator (F.identify t₀ t)
                (F.isOrientationPreservingOn_identify t₀ t)).subtypeEquiv
                  (mem_deformedSet_iff F V t₀ t) y) n =
            tamedCount õ m J₀ (deformedSet F V t₀) x y n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsm
  obtain ⟨J', ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (F.dataAt A₀ t₀).exists_isNearlySymmetric
  have himage : ∀ a, Φ a '' (F.dataAt A₀ t₀).nearDiagonal =
      (F.dataAt A₀ (τ a)).nearDiagonal := fun a => by
    rw [F.nearDiagonal_dataAt_eq A₀ t₀ (τ a)]
    exact image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV
      (F.eqOn_compl_support hid a)
  have htamed' : ∀ᶠ a in 𝓝 t₀, ∀ K, (F.dataAt A₀ (τ a)).IsPath K →
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) (pullbackPath (Φ a) K) :=
    (FarFloer.Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀.1
      (F.diagramAt t₀).isCurveFamily_lower (F.diagramAt t₀).isCurveFamily_upper
      (F.diagramAt t₀).contMDiff_lower (F.diagramAt t₀).contMDiff_upper hVT).mono
      fun a ha K hK => ha K (by rw [himage a]; exact hK)
  have htame : ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) q.2 :=
    ((F.tendsto_fst_nearbyPullbacks A₀).eventually htamed').and
      (F.eventually_exists_isPath_nearbyPullbacks A₀) |>.mono
        fun q ⟨hq, K, hK, hKq⟩ => hKq ▸ hq K hK
  have hS := hasDomainAntichain_deformedSet F hV t₀
  have hcount := F.eventually_finsum_diskSign_nearbyPullbacks_of_multiplicity_le A₀ hWV hid hF
    hJ₀.1 hk hp hp' hJ₀.2 htame hS N
  have h := F.eventually_exists_generic_pullback A₀ (τ := τ) (Φ := Φ) hW hWV hτ₀ hid hcont hbase
    h₀ hsm hJ₀.1 (fun t => IsPlusRegular (D := F.diagramAt t) (F.dataAt A₀ t))
    (fun t => holdsForGenericPath_isPlusRegular _)
    (Q := fun q => ∀ (o : TamedOrientations (F.diagramAt t₀)),
      ∀ x ∈ deformedSet F V t₀, ∀ y ∈ deformedSet F V t₀,
      ∀ φ : Cls (F.diagramAt t₀).lower (F.diagramAt t₀).upper x y,
      IsMaslovIndex (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper) φ 1 →
      ∀ m n, IsClassMultiplicity (range ∘ (F.diagramAt t₀).lower) (range ∘ (F.diagramAt t₀).upper)
        ((F.diagramAt t₀).w m) φ n → n ≤ (N : ℤ) →
      (Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q φ).Finite →
        ∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper q φ,
            o.diskSign (x := x) (y := y) q φ O =
          ∑ᶠ O ∈ Orbits (F.diagramAt t₀).lower (F.diagramAt t₀).upper J₀ φ,
            o.diskSign (x := x) (y := y) J₀ φ O)
    ((Filter.eventually_inf_principal.1 hcount).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [h, htamed', Metric.ball_mem_nhds t₀ hε]
    with a ⟨K, _, hK, hQ, htori, hhom⟩ hta hab
  rw [← hτ a hab]
  set D := F.diagramAt t₀ with hD
  set hm := F.identify t₀ (τ a)
  set hh := F.isOrientationPreservingOn_identify t₀ (τ a)
  obtain ⟨μ, hμr, hμc⟩ := exists_pushedTamed (D := D) (h := hm) (hh := hh)
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (F.dataAt A₀ (τ a)) hta
  obtain ⟨ν, hνr, hμν⟩ := exists_backward_of_hasSignRatio hμr
  refine ⟨K, hK, μ, ν, hμr, hνr,
    fun o m J S => tamedCount_eq_of_hasSignRatio_one (hμν o) m J S, fun õ m x y n hn => ?_⟩
  obtain ⟨l, w, hw⟩ := (F.dataAt A₀ t₀).exists_range_eq_marked
  obtain ⟨l', w', hw'⟩ := (F.dataAt A₀ (τ a)).exists_range_eq_marked
  have hfin' : ∀ x' ∈ deformedSet F V (τ a), ∀ y' ∈ deformedSet F V (τ a),
      Finite (DiscLevels.LevelDisc (F.diagramAt (τ a)).lower (F.diagramAt (τ a)).upper
        ((F.diagramAt (τ a)).w m) K x' y' n) := fun x' hx' y' hy' =>
    (F.dataAt A₀ (τ a)).finite_levelDisc hp hp' hK.1 hK.2 hk m hw'
      (hasDomainAntichain_deformedSet F hV (τ a)) hx' hy' n
  have hfx := hfin' _ ((mem_deformedSet_iff F V t₀ (τ a) x.1).1 x.2) _
    ((mem_deformedSet_iff F V t₀ (τ a) y.1).1 y.2)
  refine (tamedCount_eq_signedCount (D := F.diagramAt (τ a)) (μ õ) m _ _ n hfx).trans ?_
  rw [tamedCount_eq_signedCount õ m x y n ((F.dataAt A₀ t₀).finite_levelDisc hp hp' hJ₀.1 hJ₀.2
    hk m hw hS x.2 y.2 n)]
  unfold CoherentOrientation.signedCount
  refine (finsum_comp_equiv (D.pushClass hm hh x.1.1 y.1.1)).symm.trans (finsum_congr fun φ => ?_)
  have hiff := and_congr (D.isMaslovIndex_pushClass_iff hm hh x.1 y.1 φ 1)
    (D.isClassMultiplicity_pushClass_iff hm hh x.1.1 y.1.1 φ (D.w m) n)
  beta_reduce
  by_cases hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n
  swap
  · exact (if_neg fun h => hφ (hiff.1 h)).trans (if_neg hφ).symm
  refine (if_pos (hiff.2 hφ)).trans (Eq.trans ?_ (if_pos hφ).symm)
  have hfK : (Orbits (D.pushforward hm hh).lower (D.pushforward hm hh).upper
      (x := D.pushGenerator hm hh x.1) (y := D.pushGenerator hm hh y.1) K
      (D.pushClass hm hh x.1.1 y.1.1 φ)).Finite :=
    Set.finite_coe_iff.1 (@Finite.of_injective _ _ hfx
      (fun O => ⟨⟨⟨_, (D.isMaslovIndex_pushClass_iff hm hh x.1 y.1 φ 1).2 hφ.1⟩, O⟩,
        (D.isClassMultiplicity_pushClass_iff hm hh x.1.1 y.1.1 φ (D.w m) n).2 hφ.2⟩)
      fun O O' hOO => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val hOO)).2)
  obtain ⟨hf, heq⟩ := hμc K hK.1 õ x.1 y.1 φ
  exact heq.trans (hQ õ x.1 x.2 y.1 y.2 φ hφ.1 m n hφ.2 hn (hf hfK))

variable {Y : Type}

/-- The diagram at a parameter with the deformed set, placed through the map to the first
surface. -/
@[reducible]
def deformedPlaced (lb ub : Set Y) (ι : D₀.Surface → Y) (V : Set D₀.Generator) (t : ℝ) :
    PlacedSet Y where
  diagram := F.diagramAt t
  lowerBody := lb
  upperBody := ub
  map := ι ∘ F.toBase t
  gens := deformedSet F V t

/-- The sets along a deformation admit the flavours that the first one asks for. -/
theorem admitsFlavour_deformedSet {f : Flavour} {V : Set D₀.Generator}
    (hf : HasStrongDomainAntichain D₀ V ∨ HasDomainAntichain D₀ V ∧ f.levels = {0}) (t : ℝ) :
    AdmitsFlavour (F.diagramAt t) (deformedSet F V t) f :=
  match hf with
  | Or.inl h => Or.inl (h.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F V t))
  | Or.inr h => Or.inr ⟨hasDomainAntichain_deformedSet F h.1 t, h.2 ▸ bddBelow_singleton⟩

variable [TopologicalSpace Y]

/-- Corresponding systems have the same differences on a placed set and on its image under a
diffeomorphism over the space. -/
theorem hasTamedDifference_pushforward_iff {D : PointedDiagram} {T : Type} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    {hh : IsOrientationPreservingOn h univ} {lb ub : Set Y} {g : D.Surface → Y} {g' : T → Y}
    (hg : ∀ p, g' (h p) = g p) {G : Set D.Generator} {G' : Set (D.pushforward h hh).Generator}
    (hG : ∀ x, x ∈ G ↔ D.pushGenerator h hh x ∈ G') {õ õ' : TamedOrientations D}
    {o o' : TamedOrientations (D.pushforward h hh)} {δ : C(Y, Circle) →* ℤˣ}
    (hr : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε, HasSignRatio õ õ' φ ε ↔
      HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) o o'
        (D.pushClass h hh x.1 y.1 φ) ε) :
    HasTamedDifference ⟨D, lb, ub, g, G⟩ õ õ' δ ↔
      HasTamedDifference ⟨D.pushforward h hh, lb, ub, g', G'⟩ o o' δ := by
  have hl : (fun i => g' ∘ (D.pushforward h hh).lower i) = fun i => g ∘ D.lower i :=
    funext fun i => funext fun u => hg (D.lower i u)
  have hu : (fun i => g' ∘ (D.pushforward h hh).upper i) = fun i => g ∘ D.upper i :=
    funext fun i => funext fun u => hg (D.upper i u)
  refine ⟨fun H x' hx' φ' T' θ h1 hT hdual => ?_, fun H x hx φ T' θ h1 hT hdual => ?_⟩
  · obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 x.1).surjective φ'
    refine (hr x x φ _).1 (H x ((hG x).2 hx') φ T' θ
      (h1.imp_left fun h1 m => (D.isClassMultiplicity_pushClass_iff h hh x.1 x.1 φ (D.w m) 0).1
        (h1 m)) (fun p hp => ?_) (hl ▸ hu ▸ hdual))
    show IsClassMultiplicity _ _ p φ (T' (g p))
    rw [← hg p]
    exact (D.isClassMultiplicity_pushClass_iff h hh x.1 x.1 φ p _).1
      (hT (h p) (mem_offCurves_pushforward h hh hp))
  · refine (hr x x φ _).2 (H _ ((hG x).1 hx) _ T' θ
      (h1.imp_left fun h1 m => (D.isClassMultiplicity_pushClass_iff h hh x.1 x.1 φ (D.w m) 0).2
        (h1 m)) (fun q hq => ?_) ?_)
    · obtain ⟨p, rfl⟩ : ∃ p, h p = q := h.surjective q
      refine (D.isClassMultiplicity_pushClass_iff h hh x.1 x.1 φ p _).2 ?_
      show IsClassMultiplicity _ _ p φ (T' (g' (h p)))
      rw [hg p]
      refine hT p fun hp => hq ?_
      rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
      exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]
    · show HasChernPairing.IsDual lb ub (fun i => g' ∘ (D.pushforward h hh).lower i)
        (fun i => g' ∘ (D.pushforward h hh).upper i) T' _
      rw [hl, hu]
      exact hdual

/-- **Both matchings near a parameter**, with a strong antichain in every flavour and with an
antichain for hat. -/
theorem eventually_signedMatched_deformedPlaced {f : Flavour} (hk : D₀.k = 1)
    (lb ub : Set Y) (ι : D₀.Surface → Y) {V : Set D₀.Generator} (hV : IsClassClosed D₀ V)
    (hf : HasStrongDomainAntichain D₀ V ∨ HasDomainAntichain D₀ V ∧ f.levels = {0}) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      SignedMatched f (deformedPlaced F lb ub ι V t₀) (deformedPlaced F lb ub ι V t) ∧
        SignedMatched f (deformedPlaced F lb ub ι V t) (deformedPlaced F lb ub ι V t₀) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hanti : HasDomainAntichain D₀ V := hf.elim (fun h => h.hasDomainAntichain) fun h => h.1
  have hadm := admitsFlavour_deformedSet F hf
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular (F.dataAt A₀ t₀)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, HasMultiplicityBound N D₀ V ∨ f.levels = {0} :=
    hf.elim (fun h => h.exists_hasMultiplicityBound.imp fun _ => Or.inl)
      fun h => ⟨0, Or.inr h.2⟩
  filter_upwards [eventually_exists_tamedCount_eq F A₀ hk hJ₀ hanti N] with t ht
  obtain ⟨K, hK, μ, ν, hμ, hν, hμν, hcount⟩ := ht
  have : Subsingleton (Fin D₀.k) := by rw [hk]; infer_instance
  set e : deformedSet F V t₀ ≃ deformedSet F V t :=
    ((F.diagramAt t₀).pushGenerator (F.identify t₀ t)
      (F.isOrientationPreservingOn_identify t₀ t)).subtypeEquiv (mem_deformedSet_iff F V t₀ t)
  have hmid : ∀ (õ : TamedOrientations (F.diagramAt t₀)) (m m' : Fin D₀.k),
      Nonempty (levelHomology (tamedCount õ m J₀ (deformedSet F V t₀)) f.levels ≃ₗ[ℤ[X]]
        levelHomology (tamedCount (μ õ) m' K (deformedSet F V t)) f.levels) := by
    intro õ m m'
    rw [Subsingleton.elim m' m]
    rcases hN with hN | h0
    · exact SignedStages.nonempty_levelHomology_equiv_of_tamedCount_eq hJ₀ hK
        (hN.pushforward _ (F.isOrientationPreservingOn_fromBase t₀)
          (mem_iff_pushGenerator_mem_deformedSet F V t₀))
        (hN.pushforward _ (F.isOrientationPreservingOn_fromBase t)
          (mem_iff_pushGenerator_mem_deformedSet F V t))
        õ (μ õ) m m e (fun x y n _ hn => hcount õ m x y n hn) f.levels
    · refine nonempty_levelHomology_equiv_of_eq_on e fun x y i hi k hk' => ?_
      rw [h0, mem_singleton_iff] at hi hk'
      exact hcount õ m x y _ (by omega)
  have hiso : ∀ (A : AnalyticData (F.diagramAt t₀)) (A' : AnalyticData (F.diagramAt t)) J J',
      IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m m' : Fin D₀.k)
        (õ : TamedOrientations (F.diagramAt t₀)),
        Nonempty (levelHomology (tamedCount õ m J (deformedSet F V t₀)) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount (μ õ) m' J' (deformedSet F V t)) f.levels) :=
    fun A A' J J' hJ hJ' m m' õ =>
      ⟨(nonempty_tamedHomology_equiv A hp hp' hk m hJ.1 hJ.2 hJ₀.2 (F.dataAt A₀ t₀) hJ₀.1 õ
          (isClassClosed_deformedSet F hV t₀) (hadm t₀)).some.trans
        ((hmid õ m m').some.trans
          (nonempty_tamedHomology_equiv (F.dataAt A₀ t) hp hp' hk m' hK.1 hK.2 hJ'.2 A' hJ'.1
            (μ õ) (isClassClosed_deformedSet F hV t) (hadm t)).some)⟩
  have hg : ∀ p, (ι ∘ F.toBase t) (F.identify t₀ t p) = (ι ∘ F.toBase t₀) p := fun p =>
    congrArg ι ((F.toBase t).apply_symm_apply (F.toBase t₀ p))
  have hdiff := fun (õ õ' : TamedOrientations (F.diagramAt t₀))
      (o o' : TamedOrientations (F.diagramAt t)) (δ : C(Y, Circle) →* ℤˣ) =>
    hasTamedDifference_pushforward_iff (D := F.diagramAt t₀) (T := F.At t)
      (h := F.identify t₀ t) (hh := F.isOrientationPreservingOn_identify t₀ t) (lb := lb) (ub := ub)
      (g := ι ∘ F.toBase t₀) (g' := ι ∘ F.toBase t) hg (G := deformedSet F V t₀)
      (G' := deformedSet F V t) (mem_deformedSet_iff F V t₀ t) (õ := õ) (õ' := õ') (o := o)
      (o' := o') (δ := δ)
  refine ⟨⟨μ, fun _ _ õ õ' δ hd => (hdiff õ õ' (μ õ) (μ õ') δ ?_).1 hd,
      fun A A' => ⟨IsPlusRegular A, IsPlusRegular A', holdsForGenericPath_isPlusRegular A,
        holdsForGenericPath_isPlusRegular A', fun J J' hJ hJ' m m' õ =>
          hiso A A' J J' hJ hJ' m m' õ⟩⟩,
    ⟨ν, fun _ _ o o' δ hd => (hdiff (ν o) (ν o') o o' δ ?_).2 hd,
      fun A' A => ⟨IsPlusRegular A', IsPlusRegular A, holdsForGenericPath_isPlusRegular A',
        holdsForGenericPath_isPlusRegular A, fun J' J hJ' hJ m' m o => ?_⟩⟩⟩
  · intro x y φ ε
    refine ⟨hμ õ õ' x y φ ε, fun h => ?_⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed õ õ' (x := x) (y := y) φ
    rwa [SignedStages.hasSignRatio_tamed_unique h (hμ õ õ' x y φ a ha)]
  · intro x y φ ε
    refine ⟨fun h => ?_, hν o o' x y φ ε⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed o o'
      (x := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) x)
      (y := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) y)
      ((F.diagramAt t₀).pushClass (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) x.1 y.1 φ)
    rwa [SignedStages.hasSignRatio_tamed_unique h (hν o o' x y φ a ha)]
  · have h := (hiso A A' J J' hJ hJ' m m' (ν o)).some.symm
    rw [← hμν o m' J' (deformedSet F V t)] at h
    exact ⟨h⟩

end FurtherProofs.DInvariant.HeegaardFloer

end
