/-
Regular ways of analytic choices are small changes for the hat complex.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.PerturbedLinks
import Canon.StatementNotions.SignedPerturbation

/-!
# Regular ways are small changes

Where the discs of index at most one in hat pieces are regular, those of index at most zero are
constant.  So a way of analytic choices on which these discs stay regular is a deformation by small
changes for the hat complex.

## Main results

* `FurtherProofs.ContactClass.HasRegularHatSolutions.hasNoLowDiscs`: low discs are constant.
* `FurtherProofs.ContactClass.isSmallDeformation_of_hasRegularHatDiscs`: regular ways.
-/

open scoped Manifold ENNReal
open Set Metric HeegaardFloer FloerAnalysis StatementNotions
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.ContactClass

section Pointed

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {z : D.Surface}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Discs of index at most zero are constant** in hat pieces, if the discs there are regular. -/
theorem HasRegularHatSolutions.hasNoLowDiscs
    (h : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) :
    HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ0 hμ ⟨x', hx', y', hy', ψ, hψ, ⟨i, hi, j, hj, hz⟩, hle⟩
    u hu
  obtain rfl : i = 0 := hi
  obtain rfl : j = 0 := hj
  by_contra! ⟨c, hc⟩
  have h1 := (TR.regular_moduli hp hp' (A.hasDiscIndex hp hp') (TR.hasSmoothDiscs A x y)
    (J := ⟨J, hJ⟩) (fun v hv => h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) φ μ
      (by omega) hμ ⟨x', hx', y', hy', ψ, hψ, hz, hle⟩ v hv.1 hv.2) hμ).1 hμ0
  exact eq_empty_iff_forall_notMem.1 h1 u ⟨hu, c, StripPath.bottomPoint, fun e =>
    hc (e.trans (hu.2.choose.1 _ rfl))⟩

end Pointed

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}
  {J : D.StructurePath}

/-- Where the discs in hat pieces are cut out transversally, those of low index are constant. -/
theorem HasRegularHatDiscs.hasNoLowDiscs
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (h : HasRegularHatDiscs (range ∘ D.lower) (range ∘ D.upper) D.basepoint
      (Subtype.val '' D.spinGenerators s) J) :
    HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) D.basepoint
      (Subtype.val '' D.spinGenerators s) J := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · intro x _ y _ φ μ _ _ _ u _ c
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u c)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x
    rw [← hp, ← hq]
    exact congrArg _ (funext fun k => (hd ▸ k).elim0)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  exact (hasRegularHatSolutions_of_hasRegularHatDiscs (D := pointed D hd) (A := data D hd)
    (S := D.spinGenerators s) (p := 4) (by norm_num) ENNReal.ofNat_ne_top hJ h).hasNoLowDiscs
      (A := data D hd) (by norm_num) ENNReal.ofNat_ne_top hJ

/-- **Regular ways** are deformations by small changes. -/
theorem isSmallDeformation_of_hasRegularHatDiscs {E : ℝ → AnalyticDiagram X.orientation}
    {K : ∀ t, (E t).StructurePath} {h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface}
    {F : ∀ t, (E 0).SymProduct → (E t).SymProduct}
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, AgreeUpToStructure (E 0) (E t) (h t) (F t) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (E t).nearDiagonal (E t).metric (K t) ∧
      HasRegularHatDiscs (range ∘ (E t).lower) (range ∘ (E t).upper) (E t).basepoint
        (Subtype.val '' (E t).spinGenerators s) (K t))
    (hk : DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ)
    (hK : DependsSmoothly (E := Fin ((E 0).genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples (E 0).Surface ((E 0).genus + 1 - 1))ᶜ) :
    IsSmallDeformation .hat s K h := by
  have hV : IsNearlySymmetricData SymmetricProductSpace.mk (E 0).marked
      (torus.model SymmetricProductSpace.mk (range ∘ (E 0).lower) ∪
        torus.model SymmetricProductSpace.mk (range ∘ (E 0).upper)) (E 0).nearDiagonal
      (E 0).metric := (E 0).exists_isNearlySymmetric.choose_spec.1.2.2
  refine ⟨F, (E 0).nearDiagonal, hV.1, hV.2.1, fun t ht => ?_, hk, hK⟩
  obtain ⟨hA, hKt, hreg⟩ := hE t ht
  exact ⟨hA.1, (FurtherNotions.identityDiffeo hA.1).isLocalDiffeomorph, hA.2.1,
    fun x => (FurtherNotions.isLocalDiffeomorphAt_of_agree hA x.2).2, fun x hx => hA.2.2.2.1.ge hx,
    fun r hr => ⟨(E t).exists_isNearlySymmetric.choose_spec.1,
      isNearlySymmetricPathFor_const hKt hr⟩, hreg.hasNoLowDiscs hKt⟩

end FurtherProofs.ContactClass

end
