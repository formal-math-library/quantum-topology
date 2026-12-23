/-
Two systems of orientations of a Floer complex differ by a multiplicative sign of the classes.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.OrientationSigns
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Juxtaposition

/-!
# The difference of two systems of orientations

Over every class of strips one system of orientations is the other up to a sign, and these signs
multiply when classes are juxtaposed.  On a complex manifold this is the statement on straight
pairs; the ratios are carried along a diffeomorphism to the manifold of the Floer data.

## Main results

* `FurtherNotions.KahlerFloer.hasSignRatio_pullback_iff`: a diffeomorphism keeps ratios.
* `FurtherNotions.KahlerFloer.exists_differenceClass`: the sign of the classes.
-/

open Set HeegaardFloer EmbeddedKahler SeidelSmith FarFloer.Sutured
open HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open FloerAnalysis (juxtapose)
open FloerAnalysis.Orientation (HasSignRatio IsTamedPath)
open scoped Manifold ContDiff

namespace FurtherNotions.KahlerFloer

section Diffeomorphism

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
  (hI : Intertwines Φ J J')
  (o o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')) Tα' Tβ')

include hI in
/-- The system pulled back along a diffeomorphism that carries one path to the other. -/
noncomputable def pulledSystem :
    CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ :=
  pullbackOrientation hα hβ (P := fun _ => J') (𝒥' := {J'}) (fun _ _ => rfl) continuousOn_const
    (fun K hK => by rwa [mem_singleton_iff.1 hK]) o

/-- **A diffeomorphism keeps the ratios** of systems of orientations. -/
theorem hasSignRatio_pullback_iff {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) (ε : ℤˣ) :
    HasSignRatio (pulledSystem hα hβ hI o) (pulledSystem hα hβ hI o') φ ε ↔
      HasSignRatio o o' (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ y)
        (classImage hα hβ rfl rfl φ) ε := by
  constructor
  · rintro h K r rfl hr b hb
    have hback : classImage (image_symm_eq hα) (image_symm_eq hβ) (Φ.symm_apply_apply x.1)
        (Φ.symm_apply_apply y.1) (classImage hα hβ rfl rfl φ) = φ := by
      induction φ using Quot.ind with
      | _ w =>
        exact congrArg (Quot.mk _)
          (Subtype.ext (ContinuousMap.ext fun z => Φ.symm_apply_apply (w.1 z)))
    have hover : (pushRep Φ.symm r).IsOver φ :=
      hback ▸ isOver_pushRep (image_symm_eq hα) (image_symm_eq hβ) (Φ.symm_apply_apply x.1)
        (Φ.symm_apply_apply y.1) hr
    have := h J _ rfl hover b ((operator_pushRep hI.symm r).symm ▸ hb)
    change o'.sign _ _ (pushRep Φ (pushRep Φ.symm r)) b =
      ε * o.sign _ _ (pushRep Φ (pushRep Φ.symm r)) b at this
    rwa [pushRep_pushRep_symm] at this
  · rintro h K r rfl hr b hb
    exact h J' _ rfl (isOver_pushRep hα hβ rfl rfl hr) b ((operator_pushRep hI r).symm ▸ hb)

section Straight

variable [T2Space X] (h : IsStraightPair (d := d) Tα Tβ) (hTα : IsClosed Tα) (hTβ : IsClosed Tβ)
  (hC : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hJ : IsTamedPath Tα Tβ J)
include h hTα hTβ hC hJ

/-- Over a class there is one ratio. -/
theorem hasSignRatio_unique {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {q q' : CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) Tα Tβ}
    {ε ε' : ℤˣ} (h₁ : HasSignRatio q q' φ ε) (h₂ : HasSignRatio q q' φ ε') : ε = ε' := by
  obtain ⟨r, R, -, hr, -⟩ := h.exists_isOver_still hTα hTβ hJ x.2 y.2 φ
  obtain ⟨f, hf⟩ := h.exists_framing hC hJ hr
  exact (h₁ J r rfl hr).unique (h₂ J r rfl hr) rfl hr hf

include hα hβ hI

/-- **Two systems on the image of a straight pair** differ by a sign of the classes that multiplies
under juxtaposition. -/
theorem exists_differenceClass_of_straight :
    ∃ δ : ∀ ⦃x y : ↥(Tα' ∩ Tβ')⦄, WhitneyClass Tα' Tβ' (x : X') y → ℤˣ,
      (∀ ⦃x y : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα' Tβ' (x : X') y),
        HasSignRatio o o' φ (δ φ)) ∧
      ∀ ⦃x y z : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα' Tβ' (x : X') y)
        (φ' : WhitneyClass Tα' Tβ' (y : X') z), δ (juxtapose φ φ') = δ φ * δ φ' := by
  have key {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) (ε : ℤˣ) :=
    hasSignRatio_pullback_iff hα hβ hI o o' φ ε
  have hex : ∀ ⦃x y : ↥(Tα' ∩ Tβ')⦄ (φ : WhitneyClass Tα' Tβ' (x : X') y),
      ∃ ε, HasSignRatio o o' φ ε := fun x y φ => by
    obtain ⟨x, rfl⟩ := (intersectionImage hα hβ).surjective x
    obtain ⟨y, rfl⟩ := (intersectionImage hα hβ).surjective y
    obtain ⟨φ, rfl⟩ := (classImage hα hβ rfl rfl).surjective φ
    obtain ⟨ε, hε⟩ := h.exists_sign_ratio hTα hTβ hC hJ (pulledSystem hα hβ hI o)
      (pulledSystem hα hβ hI o') φ
    exact ⟨ε, (key φ ε).1 hε⟩
  choose δ hδ using hex
  refine ⟨δ, hδ, fun x y z φ φ' => ?_⟩
  obtain ⟨x, rfl⟩ := (intersectionImage hα hβ).surjective x
  obtain ⟨y, rfl⟩ := (intersectionImage hα hβ).surjective y
  obtain ⟨z, rfl⟩ := (intersectionImage hα hβ).surjective z
  obtain ⟨φ, rfl⟩ := (classImage hα hβ rfl rfl).surjective φ
  obtain ⟨φ', rfl⟩ := (classImage hα hβ rfl rfl).surjective φ'
  have hj : juxtapose (classImage hα hβ rfl rfl φ) (classImage hα hβ rfl rfl φ') =
      classImage hα hβ rfl rfl (juxtapose φ φ') := by
    induction φ using Quot.ind with
    | mk u =>
      induction φ' using Quot.ind with
      | mk v =>
        exact congrArg (Quot.mk _)
          (Subtype.ext (ContinuousMap.ext fun p => (apply_ite Φ _ _ _).symm))
  exact hasSignRatio_unique h hTα hTβ hC hJ
    ((key _ _).2 (hj ▸ hδ (x := intersectionImage hα hβ x) (y := intersectionImage hα hβ z)
      (juxtapose (classImage hα hβ rfl rfl φ) (classImage hα hβ rfl rfl φ'))))
    (h.hasSignRatio_juxtapose hTα hTβ hC hJ ((key φ _).2 (hδ _)) ((key φ' _).2 (hδ _)))

end Straight

end Diffeomorphism

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} {D : FloerData Y η L₀ θ₀ L₁ θ₁}

/-- **Two systems of orientations differ by a sign of the classes**, which multiplies when classes
are juxtaposed. -/
theorem exists_differenceClass (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    ∃ δ : ∀ ⦃x y : D.Generator⦄, WhitneyClass D.firstSet D.secondSet (x : D.M) y → ℤˣ,
      (∀ ⦃x y : D.Generator⦄ (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y)
        (r : StripRep d D.M) (b : StripBorder d), r.IsOver φ →
        b.IsFraming (r.operator D.J) (stripSections d) (stripTargets d) (stripForms d) →
          o'.sign φ D.J r b = δ φ * o.sign φ D.J r b) ∧
      ∀ ⦃x y z : D.Generator⦄ (φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y)
        (φ' : WhitneyClass D.firstSet D.secondSet (y : D.M) z),
        δ (juxtapose φ φ') = δ φ * δ φ' := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨N, _, _, _, e, J, K, θ, hκ, -, hJ, hJD, hη, h₀, h₁⟩ := exists_complexModel D
  have : T2Space N := hκ.1.isEmbedding.t2Space
  have hI : Intertwines e (transport e.symm D.J) D.J := (intertwines_transport e.symm _).symm
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, transport e.symm D.J s = J s := fun s hs => funext fun z =>
    ContinuousLinearMap.ext fun v => mfderiv_injective e z <|
      (hI s z v).trans (hJD s hs z trivial v)
  have hT : IsTamedPath (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) (transport e.symm D.J) := by
    obtain ⟨h1, h2⟩ := hJ.isTamedPath_preimage hκ h₀ h₁
    refine ⟨isAlmostComplexPath_congr (fun s hs => (hK s hs).symm) h1, fun x => ?_⟩
    obtain ⟨β, hβ, hpos, h3⟩ := h2 x
    refine ⟨β, hβ, fun s hs v hv => ?_, h3⟩
    rw [FloerAnalysis.GLUB.flatPath, hK s hs]
    exact hpos s hs v hv
  obtain ⟨δ, hδ, hm⟩ := exists_differenceClass_of_straight
    (image_preimage_eq _ e.surjective) (image_preimage_eq _ e.surjective) hI o o'
    (isStraightPair_preimage (ι := D.ι ∘ e) hκ h₀.2.1 h₁.2.1 h₀.1 h₁.1 D.isRegularPath.2.1)
    (D.isCompact_fst.isClosed.preimage hκ.1.isEmbedding.continuous)
    ((exists_isGradedLagrangian D).1.isClosed.preimage hκ.1.isEmbedding.continuous)
    (isAlmostComplexPath_complexStructurePath hκ) hT
  exact ⟨δ, fun x y φ r b hr hb => hδ φ D.J r rfl hr b hb, hm⟩

end FurtherNotions.KahlerFloer
