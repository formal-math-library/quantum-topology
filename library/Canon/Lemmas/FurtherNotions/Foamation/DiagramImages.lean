/-
The images of all diagrams under a 2-functor with the values of the foamation.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweUniqueness
import Canon.Lemmas.FoamCategories.Sl2.IdempotentComplete
import Canon.Lemmas.FurtherNotions.Foamation.TableTranslation

/-!
# The images of diagrams

A 2-functor with the values of the foamation on words and generating diagrams sends every
combination of diagrams between words to the foam that is drawn for it.

* `FurtherNotions.Foamation.map₂_eq_matrix`: the theorem, for any coherent isomorphisms of the images of
  words with their ladders.
* `FurtherNotions.Foamation.exists_diagramImages`: the same for combinations of diagrams.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2 FurtherTheory

noncomputable section

namespace FurtherNotions.Foamation

variable {m : ℕ} {x y : List (KacMoody.Letter (Fin (m - 1)))} {lam mu : Fin (m - 1) → ℤ}
  {hx : wordAct (KacMoody.act (slRoot m)) x lam = mu}
  {hy : wordAct (KacMoody.act (slRoot m)) y lam = mu} {s t : ℤ} {γ : SlCell m}

/-- The extension of a translation sends every diagram to its translation. -/
theorem liftWordIso_diagram {T : FoamTranslation m} (hT : T.AvoidsZero)
    (S : ∀ {a b : UdotSl ℤ m} (P : a ⟶ b), IdempotentImage T.toPseudofunctor P.p)
    {η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t} (hη : Rep η.f fun _ _ => γ) :
    (liftWordIso S hT x lam mu hx s).inv ≫ (imageLift T.toPseudofunctor S).map₂ η ≫
        (liftWordIso S hT y lam mu hy t).hom =
      Foam.matrix (T.diag lam γ) (endLadder T x lam mu s) (endLadder T y lam mu t) := by
  refine (isoMap_conj (S (UdotSl.word x lam mu hx s)) (S (UdotSl.word y lam mu hy t))
    (PrelaxFunctor.map₂_id _ _) (PrelaxFunctor.map₂_id _ _) (wordLadderIso hT x lam mu hx s)
    (wordLadderIso hT y lam mu hy t) _).trans ?_
  have hr := rep_wordLadderIso_diagram hT hη
  exact rep_const_ext_matrix hr (fun _ _ => by rw [sub_self]; exact zero_mem _) hr.mem_cells

variable {front : Bool} {N : ℕ} {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)}

/-- **A 2-functor with the values of the foamation sends every diagram to its foam.** -/
theorem map₂_eq_matrix (h : HasFoamationValues front N Φ) {ι : WordImages front Φ}
    (hι : ι.IsCoherent N) {η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t}
    (hη : Rep η.f fun _ _ => γ) :
    (ι x lam mu hx s).inv ≫ Φ.map₂ η ≫ (ι y lam mu hy t).hom =
      Foam.matrix (diagramFoam front (ofWeight N (weightFrom front lam)) γ) _ _ := by
  have := fun a b : Foam m => isIdempotentComplete_foam a b
  have hT := translation_avoidsZero (m := m) front N
  let S {a b : UdotSl ℤ m} (P : a ⟶ b) :=
    IdempotentImage.ofKaroubi (translation (m := m) front N).toPseudofunctor P
  exact SkewHowe.eq_matrix_of_images h.map₂_add (hasFoamationValues_imageLift front N rfl S).map₂_add
    h.obj_eq ((areImages_iff h.map₂_add).1 hι)
    (FoamTranslation.areImages S hT (translation_hasGenerators front N))
    (liftWordIso_diagram hT S hη)

/-- **A 2-functor with the values of the foamation sends every combination of diagrams to its
foam.** -/
theorem exists_diagramImages (h : HasFoamationValues front N Φ) :
    ∃ ι : ∀ (w : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
        (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
        Φ.map (UdotSl.word w lam mu hw t) ≅ imageLadder front Φ w lam mu t,
      ∀ (x y : List (KacMoody.Letter (Fin (m - 1)))) (lam mu : Fin (m - 1) → ℤ)
        (hx : wordAct (KacMoody.act (slRoot m)) x lam = mu)
        (hy : wordAct (KacMoody.act (slRoot m)) y lam = mu) (s t : ℤ) (γ : SlCell m),
        γ ∈ cells ℤ (KacMoody.act (slRoot m)) (KacMoody.Gen.reg KacMoody.leftReg)
            (KacMoody.Gen.dom KacMoody.leftDom) (KacMoody.Gen.cod KacMoody.leftCod) lam x y →
          SlDiagrams.diagram (homMk x hx : (SlDiagrams.weightObj m lam).as ⟶
              (SlDiagrams.weightObj m mu).as) (homMk y hy) γ ∈ Grading.deg _ _ (s - t) →
          (ι x lam mu hx s).inv ≫ Φ.map₂ (UdotSl.diagram γ (UdotSl.word x lam mu hx s)
              (UdotSl.word y lam mu hy t)) ≫ (ι y lam mu hy t).hom =
            Foam.matrix (diagramFoam front (ofWeight N (weightFrom front lam)) γ)
              (imageLadder front Φ x lam mu s) (imageLadder front Φ y lam mu t) :=
  h.images.imp fun ι hι x y lam mu hx hy s t γ hγ hd => map₂_eq_matrix h hι <| by
    rw [diagram_f _ rfl rfl]
    exact rep_slMatrix_of_mem fun _ _ => ⟨hγ, hd⟩

end FurtherNotions.Foamation
