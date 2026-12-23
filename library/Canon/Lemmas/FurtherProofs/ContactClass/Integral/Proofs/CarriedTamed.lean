/-
Systems of orientations for tamed paths that a diffeomorphism carries to each other.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.LocalStep
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems

/-!
# Carried systems for tamed paths

Let a diffeomorphism of the symmetric products of a pointed diagram and of its image pull the paths
of some data of the image back to tamed paths.  Then every system of orientations for tamed paths on
either side has the signs of one on the other side, at the paths of the data.

## Main result

* `FurtherProofs.ContactClass.exists_agreeAlong`: both directions.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.Orientation FloerAnalysis.SymFamily
open FarFloer.Sutured (pushRep classImage isOver_pushRep operator_pushRep pushRep_pushRep_symm
  image_symm_eq)

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] {h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- **Systems for tamed paths correspond.**  Let `Φ` be `h` on the entries of the points of the tori
and homotopic to it on Whitney discs, and let the paths of the data `A'` pull back to tamed paths.
Then every system on either side has the signs of one on the other side along `A'`. -/
theorem exists_agreeAlong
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
      (carriedPath Φ.symm K)) :
    (∀ o : TamedOrientations D, ∃ o' : TamedOrientations (D.pushforward h hh),
      AgreeAlong Φ {K | A'.IsPath K} o o') ∧
    ∀ o' : TamedOrientations (D.pushforward h hh), ∃ o : TamedOrientations D,
      AgreeAlong Φ {K | A'.IsPath K} o o' := by
  have hα := FarFloer.Signs.image_torus_of_entrywise hA
  have hβ := FarFloer.Signs.image_torus_of_entrywise hB
  have hα' := image_symm_eq hα
  have hβ' := image_symm_eq hβ
  let 𝒥 := {K | A'.IsPath K}
  have hP' : MapsTo (carriedPath Φ.symm) 𝒥
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} := hP
  choose pulled hpulled using fun õ : TamedOrientations D =>
    exists_agreeAlong_of_mapsTo hα hβ (fun K hK => hK.1) hP' õ
  choose μ hμ using fun õ => exists_tamedExtension (A := A') (pulled õ)
  have key : ∀ õ, AgreeAlong Φ 𝒥 õ (μ õ) := fun õ K hK x y x' y' φ φ' r b hr hr' hb =>
    (hμ õ φ' K _ b hK hr' (operator_pushRep (intertwines_carriedPath Φ.symm K).symm r ▸ hb)).trans
      (hpulled õ K hK φ φ' r b hr hr' hb)
  have hx : ∀ x : D.Generator, Φ.symm (D.pushGenerator h hh x).1 = x.1 := fun x =>
    (congrArg Φ.symm (hA _ x.2.1).symm).trans (Φ.symm_apply_apply _)
  have hcls : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      classImage hα' hβ' (hx x) (hx y) (D.pushClass h hh x.1 y.1 φ) = φ := by
    intro x y φ
    induction φ using Quot.ind with
    | mk u =>
      have e : D.pushClass h hh x.1 y.1 (Quot.mk _ u) = classImage hα hβ
          (hA _ x.2.1) (hA _ y.2.1) (Quot.mk _ u) := (Quot.sound (hΦ x y u.1 u.2)).symm
      rw [e]
      exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun w => Φ.symm_apply_apply _))
  have hJ : A'.IsPath (complexPath _ _) := A'.toNearlySymmetricData.isPath_complexStructurePath
  obtain ⟨ν, -, hν⟩ := exists_backward_of_hasSignRatio (μ := μ) fun õ õ₂ x y φ ε hε =>
    hasSignRatio_of_complexPath fun r b hr hb => by
      have e : pushRep Φ (pushRep Φ.symm r) = r := pushRep_pushRep_symm r
      have h1 := hcls x y φ ▸ isOver_pushRep hα' hβ' (hx x) (hx y) hr
      have h2 : b.IsFraming ((pushRep Φ.symm r).operator (carriedPath Φ.symm (complexPath _ _)))
          (stripSections D.d) (stripTargets D.d) (stripForms D.d) :=
        (operator_pushRep (intertwines_carriedPath Φ.symm _) r).symm ▸ hb
      have h3 := fun o => key o _ hJ φ _ _ b h1 (e.symm ▸ hr) h2
      rw [e] at h3
      rw [h3, h3]
      exact hε _ _ (hP' hJ) h1 b h2
  refine ⟨fun õ => ⟨μ õ, key õ⟩, fun o' => ⟨ν o', fun K hK x y x' y' φ φ' r b hr hr' hb => ?_⟩⟩
  have h1 := hν o' x' y' φ' K _ (FarFloer.Signs.isTamedPath_of_isPath hK) hr' b
    ((operator_pushRep (intertwines_carriedPath Φ.symm K).symm r).symm ▸ hb)
  rw [h1, Units.val_one, one_mul, key (ν o') K hK φ φ' r b hr hr' hb]

end FurtherProofs.ContactClass

end
