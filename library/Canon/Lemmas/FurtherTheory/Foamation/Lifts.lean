/-
A foamation lifts quantum skew Howe duality and vanishes at weights that are not bounded.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Decategorification
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Foamation.Decategorification
import Canon.Lemmas.FoamCategories.SkewHowe.Exists

/-!
# Lifts of quantum skew Howe duality

* `FurtherTheory.Foamation.map_glUdotWord`: a skew Howe functor sends a word to the composite of
  its ladders.
* `FurtherTheory.Foamation.exists_liftsSkewHowe`: a foamation lifts every skew Howe functor.
* `FurtherTheory.Foamation.liftsSkewHowe_iff`: a lift in terms of the classes of words.
* `FurtherTheory.Foamation.exists_foamation`: there is a foamation when the foams of the diagrams
  keep the relations.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
open QuantumGroup (glCartan ReductiveDatum)
open CategoryTheory.Limits (IsZero)

noncomputable section

namespace FurtherTheory.Foamation

attribute [local instance] glPresentedGrading shiftAlgebra Shifted.formalSumsHomShift

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- A skew Howe functor sends a word to the composite of its one-rung ladders. -/
theorem map_glUdotWord (S : SkewHoweFunctor n m) (lam : Fin m → ℤ) :
    ∀ (w : List (Letter (Fin (m - 1)))) (mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu),
      S.map lam mu (glUdotWord w lam mu hw) = ladderComposite n w lam mu hw
  | [], mu, hw => by
    obtain rfl : lam = mu := hw
    have h₁ : glUdotWord [] lam lam rfl =
        QuantumGroup.UdotOver.one (glCartan m) (ReductiveDatum.gl m).root
        (ReductiveDatum.gl m).coroot (RatFunc ℚ) QuantumGroup.Udot.indeterminate lam :=
      QuantumGroup.UdotOver.divWord_nil _ _ _ _ _ _ _
    refine (congrArg (S.map lam lam) h₁).trans ?_
    show _ = if IsBounded n lam then 𝟙 (weightObj n lam) else 0
    by_cases hl : IsBounded n lam
    · exact (S.map_one lam hl).trans (if_pos hl).symm
    · exact (LinearMap.congr_fun (S.map_of_not_bounded lam lam fun h => hl h.1) _).trans
        (if_neg hl).symm
  | l :: w, mu, hw => by
    show _ = ladderComposite n w lam _ rfl ≫
      ladderRung n l.1 l.2 (wordAct (act (glRoot m)) w lam) mu hw
    rw [← map_glUdotWord S lam w _ rfl,
      ← S.map_gen l.1 l.2 (wordAct (act (glRoot m)) w lam) mu hw]
    exact (congrArg (S.map lam mu) (glUdotWord_cons l w lam _ mu rfl hw hw).symm).trans
      (S.map_comp _ _ _ _ _)

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- Isomorphic sums of webs have the same class. -/
theorem foamClass_eq_of_iso {a b : NFoam k n} {F G : a ⟶ b} (e : F ≅ G) :
    foamClass F = foamClass G :=
  congrArg (TensorProduct.tmul _ _)
    (KTheory.SplitK0.of_iso ((Idempotents.toKaroubi _).mapIso e))

/-- A graded 2-functor keeps the shifts of identities. -/
theorem IsGradedTwoFunctor.map_id_shift (h : IsGradedTwoFunctor Φ) (a : CategorifiedGl k m)
    (t : ℤ) : Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧) := by
  obtain ⟨c, -⟩ := h.commShift
  exact ⟨((c a a).commShiftIso t).app (𝟙 a) ≪≫ (shiftFunctor _ t).mapIso (Φ.mapId a)⟩

/-- A foamation lifts every skew Howe functor. -/
theorem exists_liftsSkewHowe (hΦ : IsFoamation n Φ) (S : SkewHoweFunctor n m) :
    ∃ γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
        FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)),
      IsDecategorification Φ γ ∧ LiftsSkewHowe Φ γ S := by
  obtain ⟨ψ, hψ⟩ := hΦ.exists_webClass S
  have hG := hΦ.isGradedTwoFunctor
  have hγ : IsDecategorification Φ fun lam mu => (ψ lam mu).comp (S.map lam mu) :=
    isDecategorification_of_word hG.additive hG.map_id_shift hψ
  refine ⟨_, hγ, hG, hΦ.obj_weight, hγ, ψ, fun w lam mu hw => ?_, fun _ _ => rfl⟩
  obtain ⟨ι, -⟩ := hΦ.images
  rw [← map_glUdotWord S lam w mu hw, ← foamClass_eq_of_iso (ι w lam mu hw 0)]
  exact hψ w lam mu hw

/-- **A lift of quantum skew Howe duality without the passage from webs to classes**: a graded
2-functor with the right values on weights lifts the skew Howe functor exactly when the image of
each word in `E_i` and `F_i` has the class of its ladder and the maps on classes vanish wherever
that functor does. -/
theorem liftsSkewHowe_iff {S : SkewHoweFunctor n m}
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} :
    LiftsSkewHowe Φ γ S ↔ (IsGradedTwoFunctor Φ ∧
        (∀ lam, Φ.obj (glWeight k lam) = foamObj k n lam) ∧ IsDecategorification Φ γ) ∧
      (∀ w lam mu hw, foamClass (Φ.map (glWord k w lam mu hw 0)) =
        foamClass (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) 0)) ∧
      ∀ lam mu x, S.map lam mu x = 0 → γ lam mu x = 0 := by
  refine ⟨fun ⟨hG, ho, hd, ψ, hψ, hγ⟩ =>
      ⟨⟨hG, ho, hd⟩, fun w lam mu hw => ?_, fun lam mu x hx => ?_⟩,
    fun ⟨⟨hG, ho, hd⟩, hw, h0⟩ => ⟨hG, ho, hd, ?_⟩⟩
  · rw [← hψ w lam mu hw, ← map_glUdotWord S lam w mu hw]
    exact (hd.map_word w lam mu hw).symm.trans (LinearMap.congr_fun (hγ lam mu) _)
  · rw [hγ, LinearMap.comp_apply, hx, map_zero]
  · have h (lam mu : Fin m → ℤ) : ∃ ψ, γ lam mu = ψ ∘ₗ S.map lam mu := by
      obtain ⟨s, hs⟩ := (S.map lam mu).rangeRestrict.exists_rightInverse_of_surjective
        (S.map lam mu).range_rangeRestrict
      obtain ⟨ψ, hψ⟩ := ((γ lam mu).comp s).exists_extend
      refine ⟨ψ, LinearMap.ext fun x => ?_⟩
      have e := congrArg Subtype.val (LinearMap.congr_fun hs ((S.map lam mu).rangeRestrict x))
      have e' := h0 lam mu (s ((S.map lam mu).rangeRestrict x) - x)
        ((map_sub _ _ _).trans (sub_eq_zero.2 e))
      exact (sub_eq_zero.1 ((map_sub _ _ _).symm.trans e')).symm.trans
        (LinearMap.congr_fun hψ ((S.map lam mu).rangeRestrict x)).symm
    choose ψ hψ using h
    refine ⟨ψ, fun w lam mu h => ?_, hψ⟩
    rw [← hw w lam mu h, ← map_glUdotWord S lam w mu h]
    exact (LinearMap.congr_fun (hψ lam mu) _).symm.trans (hd.map_word w lam mu h)

omit Φ in
/-- A sum without summands is a zero object. -/
theorem isZero_of_isEmpty {a b : NFoam k n} (F : a ⟶ b) [IsEmpty F.ι] : IsZero F :=
  ⟨fun _ => ⟨⟨⟨fun p => isEmptyElim p⟩, fun _ => funext fun p => isEmptyElim p⟩⟩,
    fun _ => ⟨⟨⟨fun _ q => isEmptyElim q⟩, fun _ => funext fun _ => funext fun q => isEmptyElim q⟩⟩⟩

/-- The identity of the image of a weight that is not `n`-bounded is zero. -/
theorem isZero_id_of_not_bounded (hR : RespectsRelations k n m) {lam : Fin m → ℤ}
    (h : ¬ IsBounded n lam) :
    IsZero (𝟙 (hR.toPseudofunctor.obj (glWeight k lam))) := by
  have : IsEmpty (sumFoam n (𝟙 (glWeight k lam))).ι := ⟨fun p => h p.2.source⟩
  exact (isZero_of_isEmpty _).of_iso (sumFoamId (glWeight k lam)).symm

/-- If the foams of the diagrams keep the relations, there is a foamation 2-functor that is zero
at weights that are not `n`-bounded and lifts quantum skew Howe duality. -/
theorem exists_foamation (hR : RespectsRelations k n m) :
    ∃ Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n), IsFoamationTwoFunctor n Φ ∧
      (∀ lam, ¬ IsBounded n lam → IsZero (𝟙 (Φ.obj (glWeight k lam)))) ∧
      ∃ S : SkewHoweFunctor n m,
      ∃ γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
          FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)),
        IsDecategorification Φ γ ∧ LiftsSkewHowe Φ γ S := by
  obtain ⟨S⟩ := nonempty_skewHoweFunctor n m
  exact ⟨_, ⟨isGradedTwoFunctor_toPseudofunctor hR, fun _ => rfl, hR.isFoamation.images⟩,
    fun _ h => isZero_id_of_not_bounded hR h, S, exists_liftsSkewHowe hR.isFoamation S⟩

end FurtherTheory.Foamation
