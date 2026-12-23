import Canon.Lemmas.FurtherProofs.CatC.Proofs.FibrantCompletion

/-!
# Fully faithful maps extend along equivalences

A map to a complete fibrant functor extends, up to homotopy, along a Dwyer–Kan equivalence: it
extends to a fibrant completion of the target of the equivalence. A map of n-fold Segal spaces is
fully faithful when it is a Dwyer–Kan equivalence on spaces of arrows. This does not change under
homotopy, and it passes to the completion, since equivalent objects of a complete Segal space lie
in one path component. So the extension of a fully faithful map is fully faithful.

## Main results

* `FurtherProofs.CatC.isDwyerKanEquivalence_homSpaceMap_comp_eval_iff`
* `FurtherProofs.CatC.isDwyerKanEquivalence_homSpaceMap_of_comp`
* `FurtherProofs.CatC.exists_fullyFaithful_extension`
-/

universe u

open CategoryTheory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace

namespace FurtherProofs.CatC

variable {n : ℕ}

/-- A map to a space of paths is a Dwyer–Kan equivalence on a space of arrows exactly when its
value at an end is one. -/
theorem isDwyerKanEquivalence_homSpaceMap_comp_eval_iff {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (q : X ⟶ Canon.pathDiagram Y) (e : Fin 2)
    (x x' : X.Obj) :
    IsDwyerKanEquivalence (homSpaceMap (q ≫ Canon.pathDiagram.eval Y e) x x') ↔
      IsDwyerKanEquivalence (homSpaceMap q x x') := by
  have kP : ∀ k, SSet.KanComplex ((Canon.pathDiagram Y).obj k) := fun k =>
    have := hY.kanComplex_level k
    kanComplex_pathSpace _
  have he : ∀ k, IsWeakEquivalence ((Canon.pathDiagram.eval Y e).app k) := fun k =>
    (isWeakEquivalence_iff _).1
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval hY.kanComplex_level e k)
  have hP : IsNFoldSegal (Canon.pathDiagram Y) :=
    (isNFoldSegal_iff_of_levelwise _ kP hY.kanComplex_level he).2 hY
  rw [homSpaceMap_comp]
  exact (isDwyerKanEquivalence_iff_of_levelwise (Category.id_comp _).symm (hX.homSpace _ _)
    (hP.homSpace _ _) (hX.homSpace _ _) (hY.homSpace _ _)
    (fun _ => isWeakEquivalence_of_isIso _)
    (isWeakEquivalence_homSpaceMapOfEq_app _ rfl rfl kP hY.kanComplex_level he)
    (kanComplex_homSpace_obj hX.kanComplex_level _ _) (kanComplex_homSpace_obj kP _ _)
    (kanComplex_homSpace_obj hX.kanComplex_level _ _)
    (kanComplex_homSpace_obj hY.kanComplex_level _ _)).symm

/-- A map of complete Segal spaces is fully faithful when its composite with a Dwyer–Kan
equivalence is. -/
theorem isDwyerKanEquivalence_homSpaceMap_of_comp {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsDwyerKanEquivalence f) (hX : IsNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z)
    (h : ∀ x x', IsDwyerKanEquivalence (homSpaceMap (f ≫ g) x x')) (y y' : Y.Obj) :
    IsDwyerKanEquivalence (homSpaceMap g y y') := by
  obtain ⟨x, hx⟩ := hf.1 y
  obtain ⟨x', hx'⟩ := hf.1 y'
  have e := h x x'
  rw [homSpaceMap_comp] at e
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ isDwyerKanEquivalence_iff_of_levelwise g hY.1
    hZ.1 ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx)
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hY _ _).1 hx')).1
      (IsDwyerKanEquivalence.of_comp_left_of_isCompleteNFoldSegal (hf.2 x x') e (hX.homSpace _ _)
        (isCompleteNFoldSegal_homSpace hY _ _) (isCompleteNFoldSegal_homSpace hZ _ _))

/-- Homotopic natural maps to a fibrant functor are joined by a family of paths. -/
theorem exists_paths_of_π₀_eq {X K : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hK : Canon.IsInjectivelyFibrant (toGammaSpace K)) {f g : X ⟶ K}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (toGammaSpaceMap f)) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (toGammaSpaceMap g))) :
    ∃ q : X.obj (1 : ℕ) ⟶ Canon.pathDiagram (K.obj (1 : ℕ)),
      q ≫ Canon.pathDiagram.eval _ 0 = f.app (1 : ℕ) ∧
        q ≫ Canon.pathDiagram.eval _ 1 = g.app (1 : ℕ) := by
  obtain ⟨q, h₀, h₁⟩ := Canon.pathDiagram.exists_eval_eq_of_π₀_eq hK h
  let r : X.obj (1 : ℕ) ⟶ Canon.pathDiagram (K.obj (1 : ℕ)) :=
    (toGammaSpaceLevel X 1).inv ≫ (Functor.curry.map q).app (Canon.SegalGamma.mk 1) ≫
      Functor.whiskerRight (toGammaSpaceLevel K 1).hom (ihom Δ[1])
  have hr : ∀ (e : Fin 2) (g : X ⟶ K), q ≫ Canon.pathDiagram.eval _ e = toGammaSpaceMap g →
      r ≫ Canon.pathDiagram.eval _ e = g.app (1 : ℕ) := by
    intro e g h
    refine NatTrans.ext (funext fun k => ?_)
    let p := (Canon.SegalGamma.mk 1, k)
    have e₁ : q.app p ≫ (ihom Δ[1]).map (𝟙 ((toGammaSpace K).obj p)) = q.app p :=
      (congrArg (q.app p ≫ ·) ((ihom Δ[1]).map_id _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ _) ((Category.id_comp _).trans e₁)).trans (NatTrans.congr_app h p)
  exact ⟨r, hr 0 f h₀, hr 1 g h₁⟩

/-- A fully faithful map to a complete fibrant functor extends along an equivalence. -/
theorem exists_fullyFaithful_extension {X L K : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hX : ∀ m, IsNFoldSegal (X.obj m)) (hL : ∀ m, IsNFoldSegal (L.obj m)) {w : X ⟶ L}
    (hw : ∀ m, IsDwyerKanEquivalence (w.app m)) (hK : ∀ m, IsCompleteNFoldSegal (K.obj m))
    (hK' : Canon.IsInjectivelyFibrant (Bridge.toGammaSpace K)) {f : X ⟶ K}
    (hf : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (f.app (1 : ℕ)) x y)) :
    ∃ g : L ⟶ K, ∀ x y, IsDwyerKanEquivalence (homSpaceMap (g.app (1 : ℕ)) x y) := by
  obtain ⟨C, c, -, hc⟩ := exists_fibrantCompletion_levels hL fun m => (hL m).kanComplex_level
  have hwc : ∀ m, IsCompletion ((w ≫ c).app m) := fun m =>
    ⟨hX m, (hc m).2.1, (hw m).comp_of_isNFoldSegal (hc m).2.2 (hc m).2.1.1⟩
  obtain ⟨Z, hZ, -, -⟩ := exists_extension_of_isCompletion (𝟙 X) (w ≫ c)
    (fun _ _ => isWeakEquivalence_of_isIso _) hwc
    (fun m => canon_isCompleteNFoldSegalSpace (hK m)) hK' f
  obtain ⟨r, h₀, h₁⟩ := exists_paths_of_π₀_eq hK' hZ
  have h := fun x y => (isDwyerKanEquivalence_homSpaceMap_comp_eval_iff (hX (1 : ℕ))
    (hK (1 : ℕ)).1 r 1 x y).1 (by rw [h₁]; exact hf x y)
  have h' := fun x y => (isDwyerKanEquivalence_homSpaceMap_comp_eval_iff (hX (1 : ℕ))
    (hK (1 : ℕ)).1 r 0 x y).2 (h x y)
  rw [h₀, Category.id_comp] at h'
  refine ⟨c ≫ Z, fun x y => ?_⟩
  have e := isDwyerKanEquivalence_homSpaceMap_of_comp (g := Z.app (1 : ℕ)) (hwc (1 : ℕ)).2.2
    (hX (1 : ℕ)) (hc (1 : ℕ)).2.1 (hK (1 : ℕ)) h'
  rw [NatTrans.comp_app, homSpaceMap_comp]
  exact ((hc (1 : ℕ)).2.2.2 x y).comp_of_isNFoldSegal (e _ _) ((hK (1 : ℕ)).1.homSpace _ _)

end FurtherProofs.CatC
