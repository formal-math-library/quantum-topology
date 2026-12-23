/-
Diffeomorphisms that reverse the orientation commute with surgeries of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.PairMirrors
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LowerSurgeries

/-!
# Mirrors and surgeries of pairs

From the other side of the common boundary a surgery of the second handlebody of a pair is a surgery
of the first one, and conversely.  The isomorphisms of a diffeomorphism to the based surface from
the one with the opposite orientation commute with the morphisms of these surgeries.

## Main results

* `FurtherProofs.FloerNaturality.IsAdmissibleFamily.mirror`: admissible families of circles.
* `FurtherProofs.FloerNaturality.upperSurgeryHom_comp_pairMirror`: surgeries of the second
  handlebody.
* `FurtherProofs.FloerNaturality.lowerSurgeryHom_comp_pairMirror`: surgeries of the first
  handlebody.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {E : PointedDiagram} {m : Fin E.k}

/-- **Admissible families are carried along.** -/
theorem IsAdmissibleFamily.mirror {N : ℕ} {ι : Type*} {β β' : ι → CircleFamily E}
    {c : Fin N → CircleFamily E} {σ : Fin N → ι} (h : IsAdmissibleFamily m β c σ) (hk : E.k = 1)
    (X : SurfaceMirror E)
    (hβ : ∀ i, AreEquivalentFamilies (E.w m) (β' i) (X.family (β i))) :
    IsAdmissibleFamily m β' (fun a => X.family (c a)) σ := by
  obtain ⟨hc, hadm, hj⟩ := h
  have hg := (hc.areGuarded_zero (m := m) (f := .minus) hk hadm univ ∅).mirror X (fun _ => rfl)
    (disjoint_empty _)
  rw [show X.push 0 = 0 from neg_zero] at hg
  exact ⟨X.areFamilies hc, hg.isAdmissible _ (empty_union _), fun a =>
    (hβ _).trans (X.areEquivalentFamilies (hj a))⟩

variable {F : BasedSurface} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {g : Diffeo F.reverse F} {P Q P' Q' : BodyPair F}
  (hP : BodyPair.move g P.turn = P') (hQ : BodyPair.move g Q.turn = Q') {f : Flavour}

/-- **Surgeries of the second handlebody** become surgeries of the first one. -/
theorem upperSurgeryHom_comp_pairMirror (h : P.IsUpperSurgery Q) (h' : P'.IsLowerSurgery Q')
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex d m f P')
    (w' : PairVertex d m f Q') :
    upperSurgeryHom hk hd h v w ≫ (pairMirror hk hd hQ w w').hom =
      (pairMirror hk hd hP v v').hom ≫ lowerSurgeryHom hk hd h' v' w' := by
  have c₁ := carries_mirror hk hd (apply_readMirror hk hd g) hP
  have c₂ := carries_mirror hk hd (apply_readMirror hk hd g) hQ
  have key : ∀ {a₀ b₀} (e : bodyCircles d m Q.lower = a₀) (e' : bodyCircles d m Q'.upper = b₀),
      ∃ hc : (readMirror hk hd g).Carries m (pairTuples d m Q) (IsPairSetting d m Q) a₀
        (bodyCircles d m Q.upper) (pairTuples d m Q') (IsPairSetting d m Q')
        (bodyCircles d m Q'.lower) b₀, ∀ hR hR', mirrorIso hc (isSidedClass_isPairSetting hk hd)
          (isSidedClass_isPairSetting hk hd) hR hR' (w.rename e) (w'.renameUpper e') =
            pairMirror hk hd hQ w w' := by
    rintro _ _ rfl rfl
    exact ⟨c₂, fun _ _ => rfl⟩
  obtain ⟨hc, e⟩ := key (congrArg (bodyCircles d m) h.lower_eq)
    (congrArg (bodyCircles d m) h'.upper_eq)
  rw [← e (isExchangeClass_isSurgeryFamily (f := f) hk hd h).references_snd
    (isLowExchangeClass_isLowSurgeryFamily hk hd h').references_snd]
  refine exchangeHom_comp_mirrorIso (isExchangeClass_isSurgeryFamily hk hd h)
    (isLowExchangeClass_isLowSurgeryFamily hk hd h') c₁ hc (fun {a b c} hg => ?_) v _ v' _
  rw [show ![(readMirror hk hd g).family a, (readMirror hk hd g).family b,
    (readMirror hk hd g).family c] = fun x => (readMirror hk hd g).family (![a, b, c] x)
      from funext fun x => by fin_cases x <;> rfl]
  refine hg.mirror hk (readMirror hk hd g) fun i => ?_
  fin_cases i
  exacts [c₁.lower .refl, c₁.upper .refl, c₂.upper .refl]

/-- **Surgeries of the first handlebody** become surgeries of the second one. -/
theorem lowerSurgeryHom_comp_pairMirror (h : P.IsLowerSurgery Q) (h' : P'.IsUpperSurgery Q')
    (v : PairVertex d m f P) (w : PairVertex d m f Q) (v' : PairVertex d m f P')
    (w' : PairVertex d m f Q') :
    lowerSurgeryHom hk hd h v w ≫ (pairMirror hk hd hQ w w').hom =
      (pairMirror hk hd hP v v').hom ≫ upperSurgeryHom hk hd h' v' w' := by
  have c₁ := carries_mirror hk hd (apply_readMirror hk hd g) hP
  have c₂ := carries_mirror hk hd (apply_readMirror hk hd g) hQ
  have key : ∀ {a₀ b₀} (e : bodyCircles d m Q.upper = b₀) (e' : bodyCircles d m Q'.lower = a₀),
      ∃ hc : (readMirror hk hd g).Carries m (pairTuples d m Q) (IsPairSetting d m Q)
        (bodyCircles d m Q.lower) b₀ (pairTuples d m Q') (IsPairSetting d m Q') a₀
        (bodyCircles d m Q'.upper), ∀ hR hR', mirrorIso hc (isSidedClass_isPairSetting hk hd)
          (isSidedClass_isPairSetting hk hd) hR hR' (w.renameUpper e) (w'.rename e') =
            pairMirror hk hd hQ w w' := by
    rintro _ _ rfl rfl
    exact ⟨c₂, fun _ _ => rfl⟩
  obtain ⟨hc, e⟩ := key (congrArg (bodyCircles d m) h.upper_eq)
    (congrArg (bodyCircles d m) h'.lower_eq)
  rw [← e (isLowExchangeClass_isLowSurgeryFamily hk hd h).references_snd
    (isExchangeClass_isSurgeryFamily (f := f) hk hd h').references_snd]
  refine lowExchangeHom_comp_mirrorIso (isLowExchangeClass_isLowSurgeryFamily hk hd h)
    (isExchangeClass_isSurgeryFamily hk hd h') c₁ hc (fun {a b c} hg => ?_) v _ v' _
  rw [show ![(readMirror hk hd g).family a, (readMirror hk hd g).family b,
    (readMirror hk hd g).family c] = fun x => (readMirror hk hd g).family (![a, b, c] x)
      from funext fun x => by fin_cases x <;> rfl]
  refine hg.mirror hk (readMirror hk hd g) fun i => ?_
  fin_cases i
  exacts [c₁.upper .refl, c₁.lower .refl, c₂.lower .refl]

end FurtherProofs.FloerNaturality
