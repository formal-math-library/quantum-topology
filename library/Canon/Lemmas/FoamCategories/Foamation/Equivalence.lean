/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bicategory.SumCover
import Canon.Lemmas.FoamCategories.Foamation.Uniqueness

/-!
# The foamation 2-functor is unique up to equivalence

A foamation is fixed on weights, on words in the `E_i` and `F_i` and on the generating diagrams,
hence on all diagrams between words, with its comparisons of identities and composites. As every
1-morphism of the categorified quantum group of `gl_m` is a formal sum of shifted words, two
foamations are equivalent.

## Main results

* `FoamCat.IsFoamation.nonempty_equivalence`,
  `FurtherTheory.Foamation.IsFoamationTwoFunctor.nonempty_equivalence`: two foamation 2-functors are
  equivalent.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody CoversBySums
  Supplements.SkewHowe

open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The values of a foamation on words and diagrams, with its comparisons of identities and
composites, read between given objects. -/
theorem IsFoamation.exists_values {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) {o : CategorifiedGl k m → NFoam k n} (h : ∀ a, Φ.obj a = o a) :
    ∃ ι : ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
        (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ),
        (mapTo Φ h (glWeight k lam) (glWeight k mu)).obj (glWord k w lam mu hw t) ≅
          webSum (o (glWeight k lam)) (o (glWeight k mu)) (rungWord n w lam) t,
      (∀ lam, (ι [] lam lam rfl 0).inv ≫
          (mapTo Φ h _ _).map (glMatrix 1 (glWord k [] lam lam rfl 0) (𝟙 (glWeight k lam))) ≫
            (mapIdTo Φ h (glWeight k lam)).hom =
        foamMatrix 1 (webSum _ _ (rungWord n [] lam) 0) (𝟙 (o (glWeight k lam)))) ∧
      (∀ w v lam mu nu (hw : wordAct (act (glRoot m)) w lam = mu)
          (hv : wordAct (act (glRoot m)) v mu = nu) (s t : ℤ),
        (ι (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)).inv ≫
          (mapTo Φ h _ _).map
              (glMatrix 1 (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t))
                (glWord k w lam mu hw s ≫ glWord k v mu nu hv t)) ≫
            (mapCompTo Φ h (glWord k w lam mu hw s) (glWord k v mu nu hv t)).hom ≫
              (ι w lam mu hw s).hom ▷ _ ≫ _ ◁ (ι v mu nu hv t).hom =
          foamMatrix 1 (webSum _ _ (rungWord n (v ++ w) lam) (s + t))
            (webSum _ _ (rungWord n w lam) s ≫ webSum _ _ (rungWord n v mu) t)) ∧
      ∀ lam mu, HasDiagramImages (mapTo Φ h (glWeight k lam) (glWeight k mu))
        fun w hw t => ι w lam mu hw t := by
  obtain rfl : Φ.obj = o := funext h
  obtain ⟨ι, h₁, h₂, h₃⟩ := hΦ.images
  have hι : IsCoherent ι := ⟨hΦ.obj_weight, hΦ.map₂_linear, h₂, fun g mu hd hc s t =>
    (FurtherTheory.Foamation.conj_generator_iff hΦ.map₂_linear g _ _).1 (h₃ g mu hd hc s t)⟩
  exact ⟨ι, h₁, h₂, fun lam mu x y hx hy s t γ hγ hγd => (isImage_diagramFoam hι hx hy hγ hγd).2.2⟩

/-- Every formal sum is a sum of its summands. -/
theorem coversBySums_oneSum {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    (a b : FormalSums (Shifted B)) :
    CoversBySums (Shifted.oneSum : (a.as ⟶ b.as) → (a ⟶ b)) := fun M =>
  ⟨M.ι, inferInstance, M.X, FurtherTheory.SkewHowe.matProj M, FurtherTheory.SkewHowe.matIncl M,
    FurtherTheory.SkewHowe.matProj_total M⟩

/-- The diagram `1` from the empty word to the identity is invertible. -/
theorem isIso_glMatrix_one_id {lam : Fin m → ℤ} (h : wordAct (act (glRoot m)) [] lam = lam) :
    IsIso (glMatrix 1 (glWord k [] lam lam h 0) (𝟙 (glWeight k lam))) := by
  have : IsIso (glMatrix 1 (glWord k [] lam lam h 0) (glWord k [] lam lam h 0)) := by
    rw [glMatrix_one h]
    infer_instance
  exact this

/-- The weight of an object. -/
abbrev objectWeight (a : CategorifiedGl k m) : Fin m → ℤ :=
  (FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) a).as.as

/-- **Two foamations are equivalent 2-functors.** -/
theorem IsFoamation.nonempty_equivalence {Φ Ψ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ) : Nonempty (Φ ≌ Ψ) := by
  let o : CategorifiedGl k m → NFoam k n := fun a => foamObj k n (objectWeight a)
  have hF : ∀ a, Φ.obj a = o a := fun a => hΦ.obj_weight (objectWeight a)
  have hG : ∀ a, Ψ.obj a = o a := fun a => hΨ.obj_weight (objectWeight a)
  obtain ⟨ι, ι₁, ι₂, ι₃⟩ := hΦ.exists_values hF
  obtain ⟨κ, κ₁, κ₂, κ₃⟩ := hΨ.exists_values hG
  have hF' (a b : CategorifiedGl k m) : (mapTo Φ hF a b).Additive := by
    have := hΦ.additive a b
    have := FoamCat.Sl2.homCongr_additive (hF a) (hF b)
    infer_instance
  have hG' (a b : CategorifiedGl k m) : (mapTo Ψ hG a b).Additive := by
    have := hΨ.additive a b
    have := FoamCat.Sl2.homCongr_additive (hG a) (hG b)
    infer_instance
  refine CoversBySums.nonempty_equivalence (hF := hF) (hG := hG) coversBySums_oneSum
    (fun {a b} x => ι x.1.1 (objectWeight a) (objectWeight b) x.1.2 x.2)
    (fun {a b} x => κ x.1.1 (objectWeight a) (objectWeight b) x.1.2 x.2) (fun {a b x y} η => ?_)
    (fun a => ?_) fun {a b c} x y => ?_
  · obtain ⟨γ, hγ, hγd, he⟩ := Hom₂.mem_degree_iff.1 (η PUnit.unit PUnit.unit).2
    obtain rfl : glMatrix γ (glWord k x.1.1 (objectWeight a) (objectWeight b) x.1.2 x.2)
        (glWord k y.1.1 (objectWeight a) (objectWeight b) y.1.2 y.2) = η :=
      Mat_.hom_ext _ _ fun p q => Subtype.ext
        ((glMatrix_glWord_apply x.1.2 y.1.2 hγ hγd p q).trans he)
    exact (ι₃ _ _ _ _ x.1.2 y.1.2 x.2 y.2 γ hγ hγd).trans
      (κ₃ _ _ _ _ x.1.2 y.1.2 x.2 y.2 γ hγ hγd).symm
  · exact ⟨Shifted.Hom.mk (homMk [] rfl) 0, glMatrix 1 _ _, isIso_glMatrix_one_id rfl,
      (ι₁ (objectWeight a)).trans (κ₁ (objectWeight a)).symm⟩
  · exact ⟨Shifted.Hom.mk (homMk (y.1.1 ++ x.1.1) (wordAct_append_of_eq x.1.2 y.1.2)) (x.2 + y.2),
      glMatrix 1 _ _, exists_inv_glMatrix_one x.1.2 y.1.2 x.2 y.2,
      (ι₂ _ _ _ _ _ x.1.2 y.1.2 x.2 y.2).trans (κ₂ _ _ _ _ _ x.1.2 y.1.2 x.2 y.2).symm⟩

/-- **Two foamation 2-functors are equivalent.** -/
theorem _root_.FurtherTheory.Foamation.IsFoamationTwoFunctor.nonempty_equivalence
    {Φ Ψ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : FurtherTheory.Foamation.IsFoamationTwoFunctor n Φ)
    (hΨ : FurtherTheory.Foamation.IsFoamationTwoFunctor n Ψ) : Nonempty (Φ ≌ Ψ) :=
  IsFoamation.nonempty_equivalence ⟨hΦ.1, hΦ.2, hΦ.3⟩ ⟨hΨ.1, hΨ.2, hΨ.3⟩

end FoamCat

end
