/-
Lemmas only: one line along a deformation of the complex structure.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.LocalStep
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.PlusTransfer
import Canon.Lemmas.FloerApplications.Signs.CoordinateTriples
import Canon.Lemmas.FloerApplications.Signs.CoordinateUnique
import Canon.Lemmas.FloerApplications.Signs.Proofs.CoordinateNear
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.LinesOnSets

/-!
# One line along a deformation

Near a parameter of a deformation of the complex structure of a diagram some regular path has, class
by class, the signed counts of a regular path there, for systems of orientations that correspond in
both directions (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 6.1).  So every system of orientations at one parameter has a partner at
any other with which the homology with twisted coefficients is `ℤ` for the same characters.  The
partner of a coordinate system is a coordinate system.

## Main definitions

* `FloerTheory.TwistedInfinity.ClassCorrespondence.ofPushforward`: a diagram and its image.

## Main results

* `FloerTheory.TwistedInfinity.eventually_exists_hasSameCounts`: the counts persist.
* `FloerTheory.TwistedInfinity.exists_hasLineOn_deformedSet`: any two parameters.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
open FloerAnalysis.Orientation
open FarFloer.Signs (IsCoordinateSystem)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.TwistedInfinity

section Coordinate

variable {D : PointedDiagram}

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
  {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} {hh : IsOrientationPreservingOn h univ}

/-- A correspondence that keeps the ratios and carries coordinate systems to coordinate systems
carries no others to them. -/
theorem isCoordinateSystem_of_map {μ : TamedSystem D → TamedSystem (D.pushforward h hh)}
    (hμ : ∀ o o₂ (x y : D.Generator) (φ : Cls D.lower D.upper x y) ε, HasSignRatio o o₂ φ ε →
      HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (μ o) (μ o₂)
        (D.pushClass h hh x.1 y.1 φ) ε)
    (hc : ∀ o, IsCoordinateSystem o → IsCoordinateSystem (μ o)) {o : TamedSystem D}
    (ho : IsCoordinateSystem (μ o)) : IsCoordinateSystem o := by
  obtain ⟨o₀, ho₀⟩ := FarFloer.Signs.exists_isCoordinateSystem D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper
  obtain ⟨ε, hε⟩ := (hc o₀ ho₀).exists_hasSignRatio ho
  refine ho₀.of_hasSignRatio (fun x => ε (D.pushGenerator h hh x)) fun x y φ => ?_
  obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed o₀ o φ
  rwa [← SignedStages.hasSignRatio_tamed_unique (hμ _ _ x y φ a ha) (hε _ _ _)]

end Coordinate

/-- A diagram corresponds to its image under a diffeomorphism. -/
def ClassCorrespondence.ofPushforward (D : PointedDiagram) {T : Type} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hh : IsOrientationPreservingOn h univ) : ClassCorrespondence D (D.pushforward h hh) h where
  gen := D.pushGenerator h hh
  cls x y := D.pushClass h hh x.1 y.1
  isMaslovIndex_iff φ μ := D.isMaslovIndex_pushClass_iff h hh _ _ φ μ
  isClassMultiplicity_iff φ p n := D.isClassMultiplicity_pushClass_iff h hh _ _ φ p n
  surjective := h.surjective
  mem_offCurves_iff p := by
    refine ⟨fun hp hp' => hp ?_, mem_offCurves_pushforward h hh⟩
    rcases hp' with hp' | hp' <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp'
    exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]

variable {R : Type*} [CommRing R] {l : ℕ} {D₀ : PointedDiagram} {S' : Type} [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')

/-- The diagrams along a deformation correspond to each other. -/
def deformedCorrespondence (t t' : ℝ) :
    ClassCorrespondence (F.diagramAt t) (F.diagramAt t') (F.identify t t') :=
  .ofPushforward (F.diagramAt t) (F.identify t t') (F.isOrientationPreservingOn_identify t t')

/-- **The signed counts of the classes persist**: near a parameter with a regular path some regular
path has the same ones on a set with a strong antichain, where the systems correspond. -/
theorem eventually_exists_hasSameCounts (A₀ : AnalyticData D₀) (hk : D₀.k = 1) {t₀ : ℝ}
    {J₀ : PlusPath (F.diagramAt t₀)} (hJ₀ : IsPlusRegular (F.dataAt A₀ t₀) J₀)
    {V : Set D₀.Generator} (hs : HasStrongDomainAntichain D₀ V) :
    ∀ᶠ t in 𝓝 t₀, ∃ K, IsPlusRegular (F.dataAt A₀ t) K ∧
      (∀ os, ∃ os', (IsCoordinateSystem os → IsCoordinateSystem os') ∧
        (deformedCorrespondence F t₀ t).HasSameCounts (deformedSet F V t₀) J₀ K os os') ∧
      ∀ os', ∃ os, (IsCoordinateSystem os' → IsCoordinateSystem os) ∧
        (deformedCorrespondence F t₀ t).HasSameCounts (deformedSet F V t₀) J₀ K os os' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨N, hN⟩ := hs.exists_hasMultiplicityBound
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
  have hS := hasDomainAntichain_deformedSet F hs.hasDomainAntichain t₀
  have hcount := F.eventually_finsum_diskSign_nearbyPullbacks_of_multiplicity_le A₀ hWV hid hF
    hJ₀.1 hk hp hp' hJ₀.2 htame hS N
  have h := F.eventually_exists_generic_pullback A₀ (τ := τ) (Φ := Φ) hW hWV hτ₀ hid hcont hbase
    h₀ hsm hJ₀.1 (fun t => IsPlusRegular (D := F.diagramAt t) (F.dataAt A₀ t))
    (fun t => holdsForGenericPath_isPlusRegular _)
    (Q := fun q => ∀ (o : TamedSystem (F.diagramAt t₀)),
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
  have hcoord := FarFloer.Signs.eventually_isCoordinateSystem (D := F.diagramAt t₀)
    (h := fun a => F.identify t₀ (τ a))
    (hh := fun a => F.isOrientationPreservingOn_identify t₀ (τ a)) (Φ := Φ)
    (fun a s hs => F.eqOn_compl_support hid a fun hsW => disjoint_left.1 hVT (hWV hsW) hs) h₀ hsm
    (htamed'.mono fun a ha => ha _
      (F.dataAt A₀ (τ a)).toNearlySymmetricData.isPath_complexStructurePath)
  filter_upwards [h, htamed', hcoord, Metric.ball_mem_nhds t₀ hε]
    with a ⟨K, _, hK, hQ, htori, hhom⟩ hta hco hab
  rw [← hτ a hab]
  let D := F.diagramAt t₀
  let hm := F.identify t₀ (τ a)
  have hh := F.isOrientationPreservingOn_identify t₀ (τ a)
  obtain ⟨μ, hμr, hμΦ, hμc⟩ := exists_pushedTamed (D := D) (h := hm) (hh := hh)
    (fun s hs => htori s (Or.inl hs)) (fun s hs => htori s (Or.inr hs)) hhom
    (F.dataAt A₀ (τ a)) hta
  obtain ⟨ν, -, hμν⟩ := exists_backward_of_hasSignRatio hμr
  have hst (t : ℝ) : HasStrongDomainAntichain (F.diagramAt t) (deformedSet F V t) :=
    hs.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F V t)
  have hNt (t : ℝ) : HasMultiplicityBound N (F.diagramAt t) (deformedSet F V t) :=
    hN.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F V t)
  let m : Fin D₀.k := ⟨0, hk ▸ one_pos⟩
  have hempty {t : ℝ} {L : PlusPath (F.diagramAt t)} (hL : (F.dataAt A₀ t).IsPath L)
      {x y : (F.diagramAt t).Generator} (hx : x ∈ deformedSet F V t) (hy : y ∈ deformedSet F V t)
      {φ : Cls (F.diagramAt t).lower (F.diagramAt t).upper x y}
      (hφ : IsMaslovIndex (range ∘ (F.diagramAt t).lower) (range ∘ (F.diagramAt t).upper) φ 1)
      {n : ℤ} (hn : IsClassMultiplicity (range ∘ (F.diagramAt t).lower)
        (range ∘ (F.diagramAt t).upper) ((F.diagramAt t).w m) φ n) (hnN : (N : ℤ) < n) :
      Orbits (F.diagramAt t).lower (F.diagramAt t).upper L φ = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun O ⟨v, hv, _⟩ => hnN.not_ge ?_
    obtain ⟨f, hf⟩ := exists_isDomain φ
    rw [(hf _ ((F.diagramAt t).w_notMem m) n).1 hn]
    exact hNt t x hx y hy φ f hφ hf (fun p hp =>
      GLUA.isClassMultiplicity_nonneg (F.dataAt A₀ t).toNearlySymmetricData hL hv hp
        ((hf p hp _).2 rfl)) m
  have hgen : ∀ x, x ∈ deformedSet F V t₀ ↔ D.pushGenerator hm hh x ∈ deformedSet F V (τ a) :=
    mem_deformedSet_iff F V t₀ (τ a)
  have hsum (õ : TamedSystem D) : ∀ x ∈ deformedSet F V t₀, ∀ y ∈ deformedSet F V t₀,
      ∀ φ : Cls D.lower D.upper x y, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∑ᶠ O ∈ Orbits (D.pushforward hm hh).lower (D.pushforward hm hh).upper
          (x := D.pushGenerator hm hh x) (y := D.pushGenerator hm hh y) K
          (D.pushClass hm hh x.1 y.1 φ), (μ õ).diskSign (x := D.pushGenerator hm hh x)
            (y := D.pushGenerator hm hh y) K (D.pushClass hm hh x.1 y.1 φ) O =
        ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, õ.diskSign (x := x) (y := y) J₀ φ O := by
    intro x hx y hy φ hφ
    obtain ⟨n, hn, -⟩ := existsUnique_mult φ (D.w_notMem m)
    have hφ' := (D.isMaslovIndex_pushClass_iff hm hh x y φ 1).2 hφ
    rcases le_or_gt n N with hnN | hnN
    · obtain ⟨hf, heq⟩ := hμc K hK.1 õ x y φ
      refine heq.trans (hQ õ x hx y hy φ hφ m n hn hnN (hf ?_))
      have := (F.dataAt A₀ (τ a)).finite_disc_of_strong hp hp' hk (hst (τ a)) hK.1 hK.2
        ((hgen x).1 hx) ((hgen y).1 hy)
      exact Set.finite_coe_iff.1 (@Finite.of_injective _ _ this
        (fun O => ⟨⟨D.pushClass hm hh x.1 y.1 φ, hφ'⟩, O⟩)
          fun O O' hOO => eq_of_heq (Sigma.mk.inj_iff.1 hOO).2)
    · exact ((finsum_mem_congr (hempty (t := τ a) hK.1 ((hgen x).1 hx) ((hgen y).1 hy) hφ'
        ((D.isClassMultiplicity_pushClass_iff hm hh x.1 y.1 φ (D.w m) n).2 hn) hnN)
          fun _ _ => rfl).trans finsum_mem_empty).trans
            ((finsum_mem_congr (hempty hJ₀.1 hx hy hφ hn hnN) fun _ _ => rfl).trans
              finsum_mem_empty).symm
  have hc := hco hhom μ hμr hμΦ
  refine ⟨K, hK, fun õ => ⟨μ õ, hc õ, hsum õ⟩, fun o => ⟨ν o, fun ho =>
    isCoordinateSystem_of_map hμr hc (ho.of_hasSignRatio 1 fun x y ψ =>
      hasSignRatio_tamed_symm (hμν o x y ψ)), fun x hx y hy φ hφ =>
    (finsum_mem_congr rfl fun O _ => ?_).trans (hsum (ν o) x hx y hy φ hφ)⟩⟩
  exact (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio (hμν o _ _ _) K O).trans (one_mul _)

/-- **One line along a deformation**: every system at one parameter has a partner at any other, with
the same lines.  The partner of a coordinate system is one. -/
theorem exists_hasLineOn_deformedSet (hk : D₀.k = 1) {V : Set D₀.Generator}
    (hV : IsClassClosed D₀ V) (hs : HasStrongDomainAntichain D₀ V) {q : Fin l → D₀.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ D₀.lower) (range ∘ D₀.upper)) (u : Fin l → R) (t t' : ℝ)
    (os' : TamedSystem (F.diagramAt t')) : ∃ os : TamedSystem (F.diagramAt t),
      (IsCoordinateSystem os' → IsCoordinateSystem os) ∧ ∀ χ : R →+* ℤ,
        HasLineOn os χ (deformedSet F V t) ((F.toBase t).symm ∘ q) u →
          HasLineOn os' χ (deformedSet F V t') ((F.toBase t').symm ∘ q) u := by
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  have hst (t : ℝ) : HasStrongDomainAntichain (F.diagramAt t) (deformedSet F V t) :=
    hs.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F V t)
  have hqt (t : ℝ) (i : Fin l) : (F.toBase t).symm (q i) ∈
      offCurves (range ∘ (F.diagramAt t).lower) (range ∘ (F.diagramAt t).upper) :=
    mem_offCurves_pushforward _ (F.isOrientationPreservingOn_fromBase t) (hq i)
  have hcl := isClassClosed_deformedSet F hV
  refine PreconnectedSpace.induction₂' (fun t t' => ∀ os' : TamedSystem (F.diagramAt t'),
    ∃ os : TamedSystem (F.diagramAt t), (IsCoordinateSystem os' → IsCoordinateSystem os) ∧
      ∀ χ : R →+* ℤ, HasLineOn os χ (deformedSet F V t) ((F.toBase t).symm ∘ q) u →
        HasLineOn os' χ (deformedSet F V t') ((F.toBase t').symm ∘ q) u) (fun t₀ => ?_)
      ⟨fun _ _ _ h h' os₂ => ?_⟩ t t' os'
  · obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular (F.dataAt A₀ t₀)
    filter_upwards [eventually_exists_hasSameCounts F A₀ hk hJ₀ hs] with t ⟨K, hK, h, h'⟩
    have key {os : TamedSystem (F.diagramAt t₀)} {os' : TamedSystem (F.diagramAt t)}
        (h : (deformedCorrespondence F t₀ t).HasSameCounts (deformedSet F V t₀) J₀ K os os')
        (χ : R →+* ℤ) : HasLineOn os' χ (deformedSet F V t) ((F.toBase t).symm ∘ q) u ↔
          HasLineOn os χ (deformedSet F V t₀) ((F.toBase t₀).symm ∘ q) u :=
      (deformedCorrespondence F t₀ t).hasLineOn_iff (D := F.diagramAt t₀) hk (hcl t₀) (hst t₀)
        (hqt t₀) (D' := F.diagramAt t) hk (mem_deformedSet_iff F V t₀ t) hJ₀ hK h
    exact ⟨fun os' => (h' os').imp fun os h => ⟨h.1, fun χ => (key h.2 χ).2⟩,
      fun os => (h os).imp fun os' h => ⟨h.1, fun χ => (key h.2 χ).1⟩⟩
  · obtain ⟨os₁, h1, h2⟩ := h' os₂
    obtain ⟨os, h3, h4⟩ := h os₁
    exact ⟨os, h3 ∘ h1, fun χ => h2 χ ∘ h4 χ⟩

end FloerTheory.TwistedInfinity

end
