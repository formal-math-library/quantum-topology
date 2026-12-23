/-
Systems of orientations of a based diagram carried to its image under a diffeomorphism.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Carried

/-!
# Systems carried to the image of a diagram

Let a diffeomorphism of the symmetric products be entrywise a diffeomorphism of the surfaces on the
tori and homotopic to it on Whitney discs, and let the pullbacks of the paths of data on the image
diagram be tamed.  Then the systems of the diagram are carried to the image with the ratios over
corresponding classes and the groups at corresponding paths.  A correspondence of systems with these
ratios has an inverse up to ratio one.  So the systems are carried in both directions as soon as the
groups at one pair of regular paths are the same.

## Main results

* `FurtherNotions.SuturedTransfer.exists_pushedSystems`: to the image.
* `FurtherNotions.SuturedTransfer.carriesSystems_of_pushClass`: in both directions.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.WhitneyPath HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.SymFamily FarFloer.Based FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}

/-- A correspondence of systems of a diagram and its image that keeps the ratios over corresponding
classes. -/
def KeepsRatios (μ : TamedSystems D → TamedSystems (D.pushforward h hh)) : Prop :=
  ∀ p p₁ (x y : D.Generator) (φ : DiskClass D x y) ε, HasSignRatio (x := x) (y := y) p p₁ φ ε →
    HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) (μ p) (μ p₁)
      (D.pushClass h hh x.1 y.1 φ) ε

/-- **Systems carried to the image**: the ratios over corresponding classes and the groups at
corresponding paths are kept. -/
theorem exists_pushedSystems
    {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
      SymmetricProductSpace T D.d}
    (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
    (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
    (hΦ : ∀ (x y : D.Generator)
      (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u →
        ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
          ((symmetricMap h).comp u)
          (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
            (torus (range ∘ (D.pushforward h hh).upper))
            (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))
    (A' : AnalyticData (D.pushforward h hh))
    (hP : ∀ K, A'.IsPath K → IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (pullbackPath Φ K)) :
    ∃ μ : TamedSystems D → TamedSystems (D.pushforward h hh), KeepsRatios μ ∧
      ∀ p K, A'.IsPath K → ∀ G : Set (D.pushforward h hh).Generator,
        Nonempty ((μ p).signedHomology K (IsHatClass (D.pushforward h hh)) G ≃+
          p.signedHomology (pullbackPath Φ K) (IsHatClass D) (D.pushGenerator h hh ⁻¹' G)) := by
  have hα := image_symm_eq (D.image_torus_push h hA)
  have hβ := image_symm_eq (D.image_torus_push h hB)
  obtain ⟨μ, hμ, hg⟩ := exists_pulledSystems (D := D.pushforward h hh) (Ψ := Φ.symm)
    (𝒥 := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) hα hβ A' hP
    (C := IsHatClass D) (fun x' y' φ' => by
      obtain ⟨u⟩ := φ'
      refine (D.isHatClass_classImage_iff h hh hA hB hΦ (x' := x') (y' := y')
        (Φ.apply_symm_apply _) (Φ.apply_symm_apply _) _).symm.trans (iff_of_eq (congrArg _ ?_))
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.apply_symm_apply _)))
  refine ⟨μ, fun p p₁ x y φ ε hε => ?_, fun p K hK G => ?_⟩
  · have hx : ∀ x : D.Generator, Φ.symm (D.pushGenerator h hh x).1 = x.1 := fun x =>
      (congrArg Φ.symm (hA _ x.2.1).symm).trans (Φ.symm_apply_apply _)
    have hcls : classImage hα hβ (hx x) (hx y) (D.pushClass h hh x.1 y.1 φ) = φ := by
      rw [← D.classImage_eq_pushClass h hh hA hB hΦ x y φ]
      obtain ⟨u⟩ := φ
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.symm_apply_apply _))
    suffices key : ∀ (x' y' : (D.pushforward h hh).Generator)
        (ψ : DiskClass (D.pushforward h hh) x' y') (x y : D.Generator)
        (hx : Φ.symm x'.1 = x.1) (hy : Φ.symm y'.1 = y.1),
        HasSignRatio (x := x) (y := y) p p₁ (classImage hα hβ hx hy ψ) ε →
          HasSignRatio (x := x') (y := y') (μ p) (μ p₁) ψ ε from
      key _ _ _ x y (hx x) (hx y) (hcls.symm ▸ hε)
    intro x' y' ψ x y hx hy hε
    obtain rfl : x = intersectionImage hα hβ x' := Subtype.ext hx.symm
    obtain rfl : y = intersectionImage hα hβ y' := Subtype.ext hy.symm
    exact hμ p p₁ x' y' ψ ε hε
  · have key := hg p K hK G
    rw [image_intersectionImage_symm D h hh hA hB G] at key
    exact key

/-- The domain of an image class. -/
theorem hasDomain_pushClass {x y : D.Generator} {φ : DiskClass D x y} {F : D.Surface → ℤ}
    (hF : HasDomain D φ F) :
    HasDomain (D.pushforward h hh) (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y)
      (D.pushClass h hh x.1 y.1 φ) (F ∘ h.symm) := fun q hq n => by
  obtain ⟨p, rfl⟩ : ∃ p, h p = q := h.surjective q
  have hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hp => hq (by
    rcases hp with hp | hp <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
    exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)])
  rw [Function.comp_apply, h.symm_apply_apply]
  exact (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).trans (hF p hp n)

/-- The domain of a class from that of its image. -/
theorem hasDomain_of_pushClass {x y : D.Generator} {φ : DiskClass D x y} {F : T → ℤ}
    (hF : HasDomain (D.pushforward h hh) (x := D.pushGenerator h hh x)
      (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ) F) : HasDomain D φ (F ∘ h) :=
  fun p hp n => by
  refine (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ p n).symm.trans (hF (h p) ?_ n)
  have hinj : Function.Injective h := h.injective
  rintro (hq | hq) <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 hq
  exacts [hp (Or.inl (mem_iUnion.2 ⟨i, u, hinj hu⟩)), hp (Or.inr (mem_iUnion.2 ⟨i, u, hinj hu⟩))]

/-- **A correspondence that keeps ratios has an inverse** up to ratio one, which keeps them too. -/
theorem KeepsRatios.exists_inverse {μ : TamedSystems D → TamedSystems (D.pushforward h hh)}
    (hμ : KeepsRatios μ) : ∃ ν : TamedSystems (D.pushforward h hh) → TamedSystems D,
      (∀ q q₁ (x y : D.Generator) (φ : DiskClass D x y) ε,
        HasSignRatio (x := D.pushGenerator h hh x) (y := D.pushGenerator h hh y) q q₁
          (D.pushClass h hh x.1 y.1 φ) ε → HasSignRatio (x := x) (y := y) (ν q) (ν q₁) φ ε) ∧
      ∀ q (x y : (D.pushforward h hh).Generator) (ψ : DiskClass (D.pushforward h hh) x y),
        HasSignRatio (x := x) (y := y) q (μ (ν q)) ψ 1 := by
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F₀, hF₀⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  obtain ⟨p₀⟩ := nonempty_coherentOrientation hF₀
    (P := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) fun _ hJ => hJ
  choose χ hχ hmul hdom using fun q => exists_ratioCharacter (μ p₀) q
  have key : ∀ q, ∃ p : TamedSystems D, ∀ (x y : D.Generator) (φ : DiskClass D x y),
      HasSignRatio (x := x) (y := y) p₀ p φ (χ q (x := D.pushGenerator h hh x)
        (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ)) := fun q =>
    FarFloer.Signs.exists_orientation_of_character D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses p₀ (κ := fun x y φ => χ q (x := D.pushGenerator h hh x)
        (y := D.pushGenerator h hh y) (D.pushClass h hh x.1 y.1 φ))
      (fun x y z φ φ' => by
        obtain ⟨F, hF⟩ := exists_isDomain φ
        obtain ⟨F', hF'⟩ := exists_isDomain φ'
        refine (hdom q _ _ _ _ 0 (isDomain_juxtapose (D.pushGenerator h hh x).2
          (D.pushGenerator h hh y).2 (D.pushGenerator h hh z).2 (hasDomain_pushClass hF)
            (hasDomain_pushClass hF')) (hasDomain_pushClass (isDomain_juxtapose x.2 y.2 z.2 hF hF'))
          fun q _ => (add_zero _).symm).trans (hmul q _ _))
      fun x y φ φ' F F' k hF hF' hk => hdom q _ _ _ _ k (hasDomain_pushClass hF)
        (hasDomain_pushClass hF') fun t ht => by
          obtain ⟨s, rfl⟩ : ∃ s, h s = t := h.surjective t
          simp only [Function.comp_apply, h.symm_apply_apply]
          refine hk s fun hs => ht ?_
          rcases hs with hs | hs <;> obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hs
          exacts [Or.inl (mem_iUnion.2 ⟨i, u, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, u, rfl⟩)]
  choose ν hν using key
  refine ⟨ν, fun q q₁ x y φ ε hε => ?_, fun q x' y' ψ => ?_⟩
  · rw [hasSignRatio_unique hε (hasSignRatio_mul (hχ q _ _ _) (hχ q₁ _ _ _))]
    exact hasSignRatio_mul (hν q x y φ) (hν q₁ x y φ)
  · obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective x'
    obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective y'
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective ψ
    have h2 := hasSignRatio_mul (hχ q _ _ _) (hμ _ _ x y φ _ (hν q x y φ))
    rwa [Int.units_mul_self] at h2

/-- **Systems carried in both directions** between a diagram and its image, by a correspondence that
keeps the ratios and the groups at one pair of regular paths. -/
theorem carriesSystems_of_pushClass {μ : TamedSystems D → TamedSystems (D.pushforward h hh)}
    (hμ : KeepsRatios μ) (hD : D.IsAdmissible) {S : Set D.Generator}
    {S' : Set (D.pushforward h hh).Generator} (hSS' : D.pushGenerator h hh ⁻¹' S' = S)
    (hS : IsClassClosed S) (hS' : IsClassClosed S') (A : AnalyticData D)
    (A' : AnalyticData (D.pushforward h hh))
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hJ : A.IsPath J) (hK : A'.IsPath K) (hr : D.IsHatRegular 4 J)
    (hr' : (D.pushforward h hh).IsHatRegular 4 K)
    (hg : ∀ p, Nonempty ((μ p).signedHomology K (IsHatClass (D.pushforward h hh)) S' ≃+
      p.signedHomology J (IsHatClass D) S)) :
    CarriesSystems (P := D) (Q := D.pushforward h hh) h S S' ∧
      CarriesSystems (P := D.pushforward h hh) (Q := D) h.symm S' S := by
  subst hSS'
  have hD' := D.isAdmissible_pushforward h hh hD
  obtain ⟨ν, hν, hone⟩ := hμ.exists_inverse
  refine ⟨⟨μ, fun y hy ψ F hF => ?_, fun p G _ hG => ?_⟩,
    ⟨ν, fun x hx φ F hF => ⟨D.pushGenerator h hh x, hx, D.pushClass h hh x.1 x.1 φ,
      hasDomain_pushClass hF, fun q q₁ ε hε => hν q q₁ x x φ ε hε⟩, fun q G _ hG => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective y
    obtain ⟨φ, rfl⟩ := (D.pushClass h hh x.1 x.1).surjective ψ
    exact ⟨x, hy, φ, hasDomain_of_pushClass hF, fun p p₁ ε hε => hμ p p₁ x x φ ε hε⟩
  · exact hasGroup_of_regular hD' hS' A' hK hr' ⟨(hg p).some.trans (hG A J hJ hr).some⟩
  · have hG' : HasGroup (μ (ν q)) S' G := hG.of_ratio_one fun x _ φ _ _ _ => hone q x x φ
    exact hasGroup_of_regular hD hS A hJ hr ⟨(hg (ν q)).some.symm.trans (hG' A' K hK hr').some⟩

end FurtherNotions.SuturedTransfer

end
