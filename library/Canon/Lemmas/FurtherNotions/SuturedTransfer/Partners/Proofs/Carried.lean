/-
Systems of orientations of based diagrams carried along maps of the surfaces.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist

/-!
# Carried systems

The systems of one based diagram are carried to another along a map of the surfaces when ratios over
corresponding loops and groups on corresponding sets are kept.  This composes, and it carries the
groups of twisted systems.  A diffeomorphism of the symmetric products that carries the tori to the
tori, and the paths of some data to tamed paths, gives such a map of systems.

## Main definitions

* `FurtherNotions.SuturedTransfer.CarriesSystems`: carried systems.

## Main results

* `FurtherNotions.SuturedTransfer.HasTwistedGroups.of_carriesSystems`: twisted groups are carried.
* `FurtherNotions.SuturedTransfer.exists_pulledSystems`: systems along a diffeomorphism.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.WhitneyPath HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.SymFamily FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {P Q T : BasedDiagram} {Λ : Type*}

/-- The systems of the first diagram are *carried* to the second along a map of the surfaces: over
each loop at a generator of the second set the ratios are those over a loop at one of the first set
whose domain corresponds, and the groups on the two sets are the same. -/
def CarriesSystems (e : P.Surface → Q.Surface) (S : Set P.Generator) (S' : Set Q.Generator) :
    Prop :=
  ∃ μ : TamedSystems P → TamedSystems Q,
    (∀ y ∈ S', ∀ (ψ : DiskClass Q y y) (F : Q.Surface → ℤ), HasDomain Q ψ F →
      ∃ x ∈ S, ∃ φ : DiskClass P x x, HasDomain P φ (F ∘ e) ∧ ∀ p p₁ ε,
        HasSignRatio (x := x) (y := x) p p₁ φ ε →
          HasSignRatio (x := y) (y := y) (μ p) (μ p₁) ψ ε) ∧
    ∀ p, KeepsGroup p S (μ p) S'

/-- Systems are carried along the identity. -/
theorem carriesSystems_refl (S : Set P.Generator) : CarriesSystems id S S :=
  ⟨id, fun y hy ψ _ hF => ⟨y, hy, ψ, hF, fun _ _ _ h => h⟩, fun _ _ _ h => h⟩

/-- Carried systems are carried further. -/
theorem CarriesSystems.trans {e : P.Surface → Q.Surface} {e' : Q.Surface → T.Surface}
    {S : Set P.Generator} {S' : Set Q.Generator} {S'' : Set T.Generator}
    (h : CarriesSystems e S S') (h' : CarriesSystems e' S' S'') :
    CarriesSystems (e' ∘ e) S S'' := by
  obtain ⟨μ, hμ, hk⟩ := h
  obtain ⟨μ', hμ', hk'⟩ := h'
  refine ⟨μ' ∘ μ, fun z hz χ F hF => ?_, fun p G _ hG => hk' _ G (hk p G hG)⟩
  obtain ⟨y, hy, ψ, hψ, hr'⟩ := hμ' z hz χ F hF
  obtain ⟨x, hx, φ, hφ, hr⟩ := hμ y hy ψ _ hψ
  exact ⟨x, hx, φ, hφ, fun p p₁ ε h => hr' _ _ ε (hr _ _ ε h)⟩

/-- **Twisted groups are carried** with the systems, for rules that correspond. -/
theorem HasTwistedGroups.of_carriesSystems {e : P.Surface → Q.Surface}
    (hw : ∀ i, e (P.w i) ∈ range Q.w) {S : Set P.Generator} {S' : Set Q.Generator}
    (hc : CarriesSystems e S S') {R : Λ → SignRule P} {R' : Λ → SignRule Q}
    (hR : ∀ l F ε, R' l F ε → R l (F ∘ e) ε) (htot : ∀ l, IsTotalOn (R' l) S')
    (htw : ∀ l p, ∃ p₁, IsTwist (R l) S p p₁) {G : Λ → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroups R S G) : HasTwistedGroups R' S' G := by
  obtain ⟨μ, hμ, hk⟩ := hc
  refine hG.of_pairs htot fun p => ⟨μ p, fun l => ?_⟩
  obtain ⟨p₁, hp₁⟩ := htw l p
  refine ⟨p₁, μ p₁, hp₁, fun y hy ψ F ε hF h0 hε => ?_, hk p₁⟩
  obtain ⟨x, hx, φ, hφ, hr⟩ := hμ y hy ψ F hF
  refine hr p p₁ ε (hp₁ x hx φ _ ε hφ (fun i => ?_) (hR l F ε hε))
  obtain ⟨j, hj⟩ := hw i
  exact (congrArg F hj.symm).trans (h0 j)

variable {D : BasedDiagram}

/-- A system for the paths of data is, with its signs, the restriction of one for tamed paths. -/
theorem exists_tamedSystem {A : AnalyticData D} (o : Systems A) :
    ∃ o' : TamedSystems D, ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d),
      A.IsPath J → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections D.d) (stripTargets D.d) (stripForms D.d) →
        o'.sign (x := x) (y := y) φ J r b = o.sign (x := x) (y := y) φ J r b := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  have hJi := A.toNearlySymmetricData.isPath_complexStructurePath
  exact FarFloer.Signs.exists_extension
    (hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu) hF
    (paths_subset_tamed A) (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁) hJi
    (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε => FarFloer.Signs.hasSignRatio_one_of_boundary_const F hJi
      (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε) o

/-- **A ratio at the complex structure is the ratio** at all tamed paths. -/
theorem hasSignRatio_of_complexStructurePath {o o' : TamedSystems D} {x y : D.Generator}
    {φ : DiskClass D x y} {ε : ℤˣ}
    (h : ∀ (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d),
      r.IsOver φ → b.IsFraming (r.operator (complexStructurePath _)) (stripSections D.d)
        (stripTargets D.d) (stripForms D.d) →
      o'.sign (x := x) (y := y) φ (complexStructurePath _) r b =
        ε * o.sign (x := x) (y := y) φ (complexStructurePath _) r b) :
    HasSignRatio (x := x) (y := y) o o' φ ε := by
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  obtain ⟨χ, hχ, -⟩ := exists_ratioCharacter o o'
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hl hu) hF x.2 y.2 φ 0
  have hJ := isTamedPath_complexStructurePath D
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  have := (isRatioAt_of_framing hJ hr hb (h r b hr hb)).unique (hχ x y φ _ r hJ hr) hJ hr hb
  exact this ▸ hχ x y φ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {Tα Tβ : Set (SymmetricProductSpace X D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X D.d))}
  {Ψ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace X D.d}

/-- **Systems along a diffeomorphism** of the symmetric product that carries the tori to two sets
and the paths of data to paths of a set: the ratios over corresponding classes and the groups at
corresponding paths are kept. -/
theorem exists_pulledSystems (hα : Ψ '' torus (range ∘ D.lower) = Tα)
    (hβ : Ψ '' torus (range ∘ D.upper) = Tβ) (A : AnalyticData D)
    (hP : ∀ K, A.IsPath K → pullbackPath Ψ.symm K ∈ 𝒥)
    {C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ x.1 y.1 → Prop}
    (hC : ∀ (x y : D.Generator) φ, C (intersectionImage hα hβ x) (intersectionImage hα hβ y)
      (classImage hα hβ rfl rfl φ) ↔ IsHatClass D x y φ) :
    ∃ μ : CoherentOrientation 𝒥 Tα Tβ → TamedSystems D,
      (∀ o o₁ (x y : D.Generator) (φ : DiskClass D x y) ε,
        HasSignRatio (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y) o o₁
          (classImage hα hβ rfl rfl φ) ε → HasSignRatio (x := x) (y := y) (μ o) (μ o₁) φ ε) ∧
      ∀ o K, A.IsPath K → ∀ G : Set D.Generator,
        Nonempty ((μ o).signedHomology K (IsHatClass D) G ≃+
          o.signedHomology (pullbackPath Ψ.symm K) C (intersectionImage hα hβ '' G)) := by
  have hPc : ContinuousOn (pullbackPath Ψ.symm) {K | A.IsPath K} := fun K hK =>
    (tendsto_pullbackPath Ψ.symm hK.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ K ∈ {K | A.IsPath K}, Intertwines Ψ K (pullbackPath Ψ.symm K) := fun K _ =>
    (intertwines_pullbackPath Ψ.symm K).symm
  have hP' : MapsTo (pullbackPath Ψ.symm) {K | A.IsPath K} 𝒥 := hP
  let pulled : CoherentOrientation 𝒥 Tα Tβ → Systems A :=
    fun o => pullbackOrientation hα hβ hP' hPc hPi o
  choose μ hμ using fun o => exists_tamedSystem (A := A) (pulled o)
  refine ⟨μ, fun o o₁ x y φ ε hε => hasSignRatio_of_complexStructurePath fun r b hr hb => ?_,
    fun o K hK G => ?_⟩
  · have hJ : A.IsPath (complexStructurePath _) :=
      A.toNearlySymmetricData.isPath_complexStructurePath
    rw [hμ o₁ φ _ r b hJ hr hb, hμ o φ _ r b hJ hr hb]
    exact hε _ _ (hP' hJ) (isOver_pushRep hα hβ rfl rfl hr) b
      ((operator_pushRep (hPi _ hJ) r).symm ▸ hb)
  · obtain ⟨a⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq (pulled o) (μ o) K G fun x y φ O =>
      FarFloer.Signs.diskSign_eq_of_sign_eq (o := pulled o) hK (paths_subset_tamed A hK)
        (fun r b hr hb => hμ o φ K r b hK hr hb) O
    obtain ⟨b⟩ := nonempty_signedHomology_pullback hα hβ hP' hPc hPi o hK hC G
    exact ⟨a.symm.trans b⟩

end FurtherNotions.SuturedTransfer

end
