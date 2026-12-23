/-
Duals with exact faces and official duals of symmetric monoidal (∞, n)-categories agree for n ≥ 1.
-/
import Canon.CobordismGeneral.DualPart.Proofs.Deloop
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.MonoidalDuals
import Canon.Lemmas.Links3.Proofs.HigherCat.AdjointsAgree
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.DualsFromImages
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MonoidDuals

/-!
# Duals in symmetric monoidal (∞, n)-categories

Both notions of duals are read off from a delooping: an object has duals when, as a 1-morphism of
the delooping, it has adjoints.  The delooping of an injectively fibrant space is injectively
fibrant only when the level at `⟨0⟩` is a point.  In general each of its 1-morphisms is one of the
delooping of the fibre over its source, whose level at `⟨0⟩` is a point.

## Main results

* `Published3.Links.StrictAdjoints.hasStrictDualsForObjects_iff`: duals of objects.
* `Published3.Links.StrictAdjoints.hasStrictDuals_iff`: duals, for `n ≥ 1`.
* `Published3.Links.StrictAdjoints.exists_hasStrictDuals_not_hasDuals`: for `n = 0` they differ.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (IsInjectivelyFibrant IsLevelwiseWeakEquivalence)
open Canon.GammaSpace (constAt deloopMap overPoint pointedPart pointedPartι toZeroIndex)
open Canon.MultiSimplicialSpace (Hom IsAdjointPair Object mapHom objectSimplex face)

namespace Published3.Links.StrictAdjoints

variable {n : ℕ}

/-- A 1-morphism of a delooping lies over its source, an object of the level at `⟨0⟩`. -/
theorem mem_overPoint {Z : Canon.GammaSpace.{0} (n + 1)} {x y : Z.deloop.Object}
    (f : (Hom x y).Object) :
    (f.1 : (Z.obj (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero (n + 1)))) _⦋0⦌) ∈
      (overPoint (A := Z) (x : (Z.level 0).Object)
        (Canon.SegalGamma.mk 1, op (Canon.MultiSimplex.zero (n + 1)))).obj (op ⦋0⦌) := by
  change (Z.map (toZeroIndex _)).app _ _ = constAt _ _ _
  have h := Canon.MultiSimplicialSpace.Hom.source_eq f
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun φ => (Z.map φ).app (op ⦋0⦌) f.1) (Prod.ext ?_ ?_)
    · exact Canon.SegalGamma.Hom.ext (funext fun i => Subsingleton.elim (α := Option (Fin 0)) _ _)
    · rfl
  · unfold constAt
    rw [SimplexCategory.const_eq_id, op_id]
    refine Eq.trans ?_ (Functor.map_id_apply (Z.obj _) (op ⦋0⦌) _).symm
    refine congrArg (fun φ => (Z.map φ).app (op ⦋0⦌) x) (Prod.ext ?_ ?_)
    · exact Canon.SegalGamma.Hom.ext (funext fun i => i.elim0)
    · rfl

/-- Every 1-morphism of a delooping is the image of one of the delooping of a pointed part. -/
theorem induction_pointedPart {Z : Canon.GammaSpace.{0} (n + 1)} {x y : Z.deloop.Object}
    (f : (Hom x y).Object) {motive : ∀ x y : Z.deloop.Object, (Hom x y).Object → Prop}
    (h : ∀ (x₀ : (Z.level 0).Object) {a b : (pointedPart x₀).deloop.Object} (f₀ : (Hom a b).Object),
      motive _ _ (Object.map (mapHom (deloopMap (pointedPartι x₀)) a b) f₀)) :
    motive x y f := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (Z.level 0).Object, x₀ = x := ⟨x, rfl⟩
  obtain ⟨a, b, f₀, hf₀⟩ := exists_mkObject (X := (pointedPart x₀).deloop)
    ⟨f.1, hx₀ ▸ mem_overPoint f⟩
  let L := deloopMap (pointedPartι x₀)
  have hLf : Object.map (Canon.MultiSimplicialSpace.sliceMap L _) f₀.1 = f.1 :=
    congrArg (Object.map (Canon.MultiSimplicialSpace.sliceMap L _)) hf₀
  have hend : ∀ (i : Fin 2) (p : (pointedPart x₀).deloop.Object) (z : Z.deloop.Object),
      face i f₀.1 = objectSimplex p _ → face i f.1 = objectSimplex z _ → z = p.map L :=
    fun i p z hp hz ↦ by
      refine Canon.MultiSimplicialSpace.degenerate_injective _ (hz.symm.trans ?_)
      exact (congrArg (face i) hLf.symm).trans ((Canon.MultiSimplicialSpace.face_map L i _).trans
        ((congrArg _ hp).trans (Canon.MultiSimplicialSpace.map_degenerate L p _)))
  obtain rfl := hend 1 _ _ (Hom.source_eq _) (Hom.source_eq f)
  obtain rfl := hend 0 _ _ (Hom.target_eq _) (Hom.target_eq f)
  obtain rfl : f = Object.map (mapHom L _ _) f₀ := Subtype.ext hLf.symm
  exact h _ f₀

/-- **Duals of objects with exact faces are duals of objects up to paths**, for an injectively
fibrant symmetric monoidal complete n-fold Segal space. -/
theorem hasStrictDualsForObjects_iff_cells {Z : Canon.GammaSpace.{0} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) (hs : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    Z.HasStrictDualsForObjects ↔
      Bridge.AdmitsAdjointCells (NUpleSimplicialSpace.cells 1 Z.deloop) := by
  -- for a pointed space the delooping is injectively fibrant
  have key {P : Canon.GammaSpace.{0} (n + 1)} (r : Z ⟶ P) (hr : IsLevelwiseWeakEquivalence r)
      (hP : IsInjectivelyFibrant P)
      (h0 : ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l))) :
      P.HasStrictDualsForObjects ↔
        Bridge.AdmitsAdjointCells (NUpleSimplicialSpace.cells 1 Z.deloop) := by
    have hPs : P.IsSymmetricMonoidalCompleteNFoldSegalSpace :=
      ⟨hs.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hr hP.kanComplex_obj, fun m =>
        (hs.isComplete m).of_levelwise (F := (Functor.curry.map r).app (Canon.SegalGamma.mk m))
          (fun k => hr (Canon.SegalGamma.mk m, k)) fun _ => hP.kanComplex_obj _⟩
    have hR (a) : IsCompleteSegalSpace ((NUpleSimplicialSpace.cells 1 P.deloop).obj a) :=
      .of_iso ((Functor.curry.mapIso (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft
          (cellIndexFunctor 1 (n + 2)).op (Bridge.deloopIso P).symm))).app a)
        (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
          (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
            fun m => ((Bridge.isSymmetricMonoidalComplete_ofGammaSpace hPs).2 m).2.2 0) a)
    exact (hasAdjointsForOneMorphisms_iff_cells
      (Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0)
      (CobordismGeneral.DualPart.isNFoldSegalSpace_deloop hPs) hR).trans
        (Bridge.admitsAdjointCells_cells_iff 1 (deloopMap r) (fun _ => hZ.kanComplex_obj _)
          (fun _ => hP.kanComplex_obj _) fun _ => (Bridge.isWeakEquivalence_iff _).1 (hr _)).symm
  refine ⟨fun h => ?_, fun h x y f => ?_⟩
  · obtain ⟨P, r, hr, hP, -, h0⟩ := hs.exists_pointed_model
    exact (key r hr hP h0).1 (h.of_levelwise (F := deloopMap r) (fun _ => hr _)
      (Canon.GammaSpace.isInjectivelyFibrant_deloop hP h0))
  · refine induction_pointedPart
      (motive := fun _ _ f => (∃ g, IsAdjointPair f g) ∧ ∃ g, IsAdjointPair g f) f
      fun x₀ a b f₀ => ?_
    have hP := Canon.GammaSpace.isInjectivelyFibrant_pointedPart x₀ hZ
    obtain ⟨r, hr, -⟩ := Canon.exists_levelwise_inverse
      (Canon.GammaSpace.isLevelwiseWeakEquivalence_pointedPartι x₀ hZ
        hs.toIsSymmetricMonoidalNFoldSegalSpace.isWeakEquivalence_level_zero) hP
    obtain ⟨⟨g, hg⟩, g', hg'⟩ :=
      (key r hr hP (Canon.GammaSpace.nonempty_unique_pointedPart x₀)).2 h a b f₀
    exact ⟨⟨_, hg.map _⟩, _, hg'.map _⟩

/-- **Duals of objects with exact faces are adjoints for the 1-morphisms of the bar
construction**, for an injectively fibrant symmetric monoidal complete n-fold Segal space. -/
theorem hasStrictDualsForObjects_iff_admitsAdjoints {Z : Canon.GammaSpace.{0} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) (hs : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    Z.HasStrictDualsForObjects ↔ AdmitsAdjoints 1 (deloopingSpace (Bridge.ofGammaSpace Z)) :=
  have hA := Bridge.isSymmetricMonoidalComplete_ofGammaSpace hs
  (hasStrictDualsForObjects_iff_cells hZ hs).trans <|
    (Bridge.admitsAdjointCells_cells_iff 1 (Bridge.deloopIso Z).hom
      (fun _ => hZ.kanComplex_obj _) (fun _ => hZ.kanComplex_obj _)
      fun _ => isWeakEquivalence_of_isIso _).trans <|
    admitsAdjointCells_iff (fun _ => hZ.kanComplex_obj _)
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (by omega)
        (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
          fun m => (hA.2 m).2.2 0) _)

/-- **Duals of objects with exact faces are the official duals of objects** of the monoidal
structure in Segal's form. -/
theorem hasStrictDualsForObjects_iff {Z : Canon.GammaSpace.{0} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) (hs : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    Z.HasStrictDualsForObjects ↔
      HigherCat.HasDualsForObjects (HigherCat.SegalGamma.ofSimplex ⋙ Bridge.ofGammaSpace Z) :=
  hasStrictDualsForObjects_iff_admitsAdjoints hZ hs

/-- **Duals with exact faces are the official duals** of a symmetric monoidal `(∞, n)`-category,
`n ≥ 1`. -/
theorem hasStrictDuals_iff {Z : Canon.GammaSpace.{0} (n + 1)}
    (hZ : IsInjectivelyFibrant Z) (hs : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    Z.HasStrictDuals ↔ HigherCat.HasDuals (Bridge.ofGammaSpace Z) :=
  and_congr (hasStrictDualsForObjects_iff_admitsAdjoints hZ hs)
    (hasAdjoints_iff (hZ.gammaLevel (Canon.SegalGamma.mk 1)) (hs.isComplete 1))

/-- The natural numbers, as a discrete symmetric monoidal space, do not have duals. -/
theorem not_hasDuals_nat :
    ¬ HigherCat.HasDuals (Bridge.ofGammaSpace (Canon.monoidGammaSpace ℕ (Canon.onePoint 0))) := by
  intro h
  obtain ⟨y, p, e, hx, -, hp⟩ := isInvertibleObj_of_hasDuals _ h (fun _ _ => 1)
  have h₁ := congrFun (congrFun (Canon.eq_of_π₀_mk_eq hx) (0 : Fin 1)) PUnit.unit
  have h₂ := congrFun (congrFun (Canon.eq_of_π₀_mk_eq hp) (0 : Fin 1)) PUnit.unit
  let g : Fin 2 → ℕ := fun i => (p : Fin 2 → PUnit → ℕ) i PUnit.unit
  have sum (f : Fin 2 → Option (Fin 1)) :
      (∑ i, if f i = some 0 then g i else 0) =
        (if f 0 = some 0 then g 0 else 0) + if f 1 = some 0 then g 1 else 0 :=
    Fin.sum_univ_two _
  have h₁' : g 0 = 1 :=
    (show g 0 = g 0 + 0 from rfl).trans
      ((sum (Bridge.toCanonGamma.map (SegalGamma.segalMorphism 2 0)).toFun).symm.trans h₁)
  have h₂' : g 0 + g 1 = 0 :=
    (sum (Bridge.toCanonGamma.map TensorCat.foldMorphism).toFun).symm.trans h₂
  omega

/-- **Without directions the two notions differ**: for `n = 0` the condition with exact faces asks
nothing, while officially every object must be invertible, which fails for the natural numbers. -/
theorem exists_hasStrictDuals_not_hasDuals :
    ∃ Z : Canon.GammaSpace.{0} 0, IsInjectivelyFibrant Z ∧
      Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ Z.HasStrictDuals ∧
        ¬ HigherCat.HasDuals (Bridge.ofGammaSpace Z) := by
  have hZ : IsInjectivelyFibrant (Canon.monoidGammaSpace ℕ (Canon.onePoint 0)) :=
    Canon.isInjectivelyFibrant_of_discrete _ fun _ => ⟨_, rfl⟩
  have hN (m : ℕ) : ((Canon.monoidGammaSpace ℕ (Canon.onePoint 0)).level m).IsNFoldSegalSpace :=
    ⟨⟨fun _ => hZ.kanComplex_obj _, fun i => i.elim0⟩, fun i => i.elim0⟩
  exact ⟨_, hZ, ⟨⟨hN, Canon.isWeakEquivalence_monoidGammaSpace ℕ _⟩,
    fun m => ⟨hN m, fun i => i.elim0⟩⟩, trivial, not_hasDuals_nat⟩

end Published3.Links.StrictAdjoints
