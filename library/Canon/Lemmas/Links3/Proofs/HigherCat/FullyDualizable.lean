/-
Fully dualizable objects of symmetric monoidal higher categories: the two versions agree.
-/
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.CobordismLurie.DualizablePart.Proofs.Universal
import Canon.HigherCat.MonoidalDuals
import Canon.Lemmas.Links3.Proofs.HigherCat.DualsAgree
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable

/-!
# Fully dualizable objects of symmetric monoidal higher categories

The proofs describe duals with exact faces in an injectively fibrant model of a symmetric monoidal
complete `n`-fold Segal space, and a fully dualizable object as one in the image of a space with
duals.  For `n ≥ 1` this is what the official notions say of the functor on Segal's category.

## Main statements

* `Published3.Links.FullyDualizable.hasDualsForObjects_iff`: duals of the objects.
* `Published3.Links.FullyDualizable.hasDuals_iff`: duals.
* `Published3.Links.FullyDualizable.isFullyDualizable_iff`: fully dualizable objects.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon.GammaSpace (mapObject)

namespace Published3.Links.FullyDualizable

variable {n : ℕ}

/-- A levelwise weak equivalence to a diagram of Kan complexes carries symmetric monoidal complete
n-fold Segal spaces to such. -/
theorem isComplete_of_levelwise {A B : Canon.GammaSpace.{0} n} {j : A ⟶ B}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hj : Canon.IsLevelwiseWeakEquivalence j)
    (kB : ∀ p, SSet.KanComplex (B.obj p)) : B.IsSymmetricMonoidalCompleteNFoldSegalSpace :=
  ⟨hA.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hj kB, fun m ↦
    (hA.isComplete m).of_levelwise (F := (Functor.curry.map j).app (Canon.SegalGamma.mk m))
      (fun _ ↦ hj _) fun _ ↦ kB _⟩

/-- **Duals.**  A symmetric monoidal complete `n`-fold Segal space, `n ≥ 1`, has duals in the sense
of the proofs exactly when it has them officially. -/
theorem hasDuals_iff {D : Canon.GammaSpace.{0} (n + 1)}
    (hD : D.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    D.HasDuals ↔ HasDuals (ofGammaSpace D) := by
  have kD : ∀ p, SSet.KanComplex (D.obj p) := fun p => (hD.isNFold p.1.card).isKan p.2
  constructor
  · rintro ⟨Z, j, hj, hZ, hd⟩
    have hZ' := isComplete_of_levelwise hD hj hZ.kanComplex_obj
    have h := CobordismLurie.DualizablePart.hasDualCells_of_hasDuals
      (isSymmetricMonoidalComplete_ofGammaSpace hZ')
      ((StrictAdjoints.hasStrictDuals_iff hZ hZ').1 hd)
    exact ((hasDualCells_ofGammaSpace_iff j kD hZ.kanComplex_obj hj).2 h).hasDuals
      fun m k => kD _
  · intro h
    obtain ⟨Z, j, -, hZ, hj⟩ := Canon.InjectiveReplacement.exists_replacement kD
    have hZ' := isComplete_of_levelwise hD hj hZ.kanComplex_obj
    have h := CobordismLurie.DualizablePart.hasDualCells_of_hasDuals
      (isSymmetricMonoidalComplete_ofGammaSpace hD) h
    exact ⟨Z, j, hj, hZ, (StrictAdjoints.hasStrictDuals_iff hZ hZ').2
      (((hasDualCells_ofGammaSpace_iff j kD hZ.kanComplex_obj hj).1 h).hasDuals
        fun m k => hZ.kanComplex_obj _)⟩

/-- The functor of a symmetric monoidal complete diagram has Kan levels. -/
theorem kanComplex_ofGammaSpace {A : Canon.GammaSpace.{0} n} (kA : ∀ p, SSet.KanComplex (A.obj p))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((ofGammaSpace A).obj m).obj K) :=
  kA _

open CobordismLow.DimensionTwo in
/-- A fully dualizable object of the proofs is officially fully dualizable. -/
theorem isFullyDualizable_of_canon {A : Canon.GammaSpace.{0} (n + 1)} {x : A.Object}
    (h : A.IsFullyDualizable x) :
    IsFullyDualizable (ofGammaSpace A) x := by
  obtain ⟨hA, A', j, D, F, y, hj, hA', hD, hd, e⟩ := h
  have kA := kanComplex_ofGammaSpace fun p => (hA.isNFold p.1.card).isKan p.2
  have kD := kanComplex_ofGammaSpace fun p => (hD.isNFold p.1.card).isKan p.2
  have kA' := kanComplex_ofGammaSpace hA'.kanComplex_obj
  let r : ofGammaSpace A ⟶ ofGammaSpace A' :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map j)
  let g : ofGammaSpace D ⟶ ofGammaSpace A' :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map F)
  have hr : ∀ m K, IsWeakEquivalence ((r.app m).app K) :=
    fun m K => (isWeakEquivalence_iff _).1 (hj _)
  have kP : ∀ m K, SSet.KanComplex (((levelwiseHoPullback r g).obj m).obj K) := fun m K =>
    have := kA m K
    have := kD m K
    have := kA' m K
    kanComplex_hoPullback ((r.app m).app K) ((g.app m).app K)
  let snd := levelwiseHoPullback.snd r g
  have hsnd : ∀ m K, IsWeakEquivalence ((snd.app m).app K) := fun m K =>
    have := kA m K
    have := kD m K
    have := kA' m K
    isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hr m K) ((g.app m).app K)
  have hC := isSymmetricMonoidalComplete_ofGammaSpace hA
  have hP : HasDualCells (levelwiseHoPullback r g) :=
    (hasDualCells_iff_of_isWeakEquivalence snd kP kD hsnd).2
      (CobordismLurie.DualizablePart.hasDualCells_of_hasDuals
        (isSymmetricMonoidalComplete_ofGammaSpace hD) ((hasDuals_iff hD).1 hd))
  obtain ⟨c, hc⟩ := (hsnd (1 : ℕ) (op (zeroIndex (n + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk y)
  obtain ⟨v, rfl⟩ := c.mk_surjective
  refine ⟨_, levelwiseHoPullback.fst r g, v,
    (isSymmetricMonoidal_iff_of_levelwise snd kP kD hsnd).2
      (isSymmetricMonoidalComplete_ofGammaSpace hD).1, hP.hasDuals kP,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_⟩
  have := kA' (1 : ℕ) (op (zeroIndex (n + 1)))
  refine (hr (1 : ℕ) (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine (π₀_mk_app_fst_eq _ _ v).trans ?_
  refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ ((g.app _).app _))
    ((SSet.mapπ₀_mk _ v).symm.trans hc)).trans (SSet.mapπ₀_mk _ _))).trans ?_
  exact e

/-- A functor on Segal's category has duals up to paths when the functor of its diagram has. -/
theorem hasDualCells_ofGammaSpace_toGammaSpace {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K)) :
    HasDualCells (ofGammaSpace (toGammaSpace B)) ↔ HasDualCells B := by
  obtain ⟨f, hf⟩ := exists_toGammaSpaceMap_eq (toGammaSpaceOfGammaSpace (toGammaSpace B)).hom
  refine hasDualCells_iff_of_isWeakEquivalence f (fun m K => kB _ _) kB fun m K => ?_
  have e := congrArg (fun t ↦ t.app (toCanonGamma.obj m, K)) hf
  refine Eq.mpr (congrArg IsWeakEquivalence e) ?_
  have := ((toGammaSpaceOfGammaSpace (toGammaSpace B)).app (toCanonGamma.obj m, K)).isIso_hom
  exact @isWeakEquivalence_of_isIso _ _ _ this

/-- **Fully dualizable objects.**  An object of a symmetric monoidal complete `n`-fold Segal space,
`n ≥ 1`, is fully dualizable in the sense of the proofs exactly when it is officially. -/
theorem isFullyDualizable_iff {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) (x : A.Object) :
    A.IsFullyDualizable x ↔ IsFullyDualizable (ofGammaSpace A) x := by
  refine ⟨isFullyDualizable_of_canon, fun h => ?_⟩
  have hC := isSymmetricMonoidalComplete_ofGammaSpace hA
  obtain ⟨B₀, F₀, b₀, hB₀, hd₀, e₀⟩ := h
  obtain ⟨B, F, hB, hBc, hBd, hb⟩ :=
    CobordismGeneral.DualPart.exists_complete_hasDualCells_over hC hB₀ hd₀ F₀
  obtain ⟨b, hb⟩ := hb (1 : ℕ) (op (zeroIndex (n + 1))) b₀
  have e := hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 e₀)
  obtain ⟨Z, j, -, hZ, hj⟩ := Canon.InjectiveReplacement.exists_replacement
    (fun p => (hA.isNFold p.1.card).isKan p.2 : ∀ p, SSet.KanComplex (A.obj p))
  have kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K) := fun m K => (hB.2 m).2.1 K.unop
  refine ⟨hA, Z, j, toGammaSpace B, toGammaSpaceMap F ≫ (toGammaSpaceOfGammaSpace A).hom ≫ j, b,
    hj, hZ, CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace hB,
    (hasDuals_iff
      (CobordismLow.Powers.isSymmetricMonoidalCompleteNFoldSegalSpace_toGammaSpace hB)).2
        (((hasDualCells_ofGammaSpace_toGammaSpace kB).2 hBc).hasDuals fun m k => kB _ _), ?_⟩
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ (j.app _)) e).trans
    (SSet.mapπ₀_mk _ _))

/-- Adjoints for the 1-morphisms of the delooping of a complete symmetric monoidal space are
adjoints up to paths. -/
theorem admitsAdjoints_deloopingSpace_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}
    (hB : IsSymmetricMonoidalComplete B) :
    AdmitsAdjoints 1 (deloopingSpace B) ↔ AdmitsAdjointCells ((deloopingSpace B).cells 1) :=
  ⟨CobordismGeneral.DualPart.admitsAdjointCells_of_surjective
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (X := deloopingSpace B)
        (show 1 < n + 2 by omega)
        (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
          fun m => (hB.2 m).2.2 0) _)
      (𝟙 _) fun c => ⟨c, SSet.mapπ₀_id_apply c⟩,
    AdmitsAdjointCells.admitsAdjoints fun _ => (hB.2 _).2.1 _⟩

/-- **Duals of the objects.**  The objects of a symmetric monoidal complete `n`-fold Segal space,
`n ≥ 1`, have duals in the sense of the proofs exactly when they have them officially. -/
theorem hasDualsForObjects_iff {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    A.HasDualsForObjects ↔ HasDualsForObjects (SegalGamma.ofSimplex ⋙ ofGammaSpace A) := by
  change _ ↔ AdmitsAdjoints 1 (deloopingSpace (ofGammaSpace A))
  have kA : ∀ p, SSet.KanComplex (A.obj p) := fun p => (hA.isNFold p.1.card).isKan p.2
  have key : ∀ (Z : Canon.GammaSpace.{0} (n + 1)) (j : A ⟶ Z), Canon.IsLevelwiseWeakEquivalence j →
      Canon.IsInjectivelyFibrant Z → (Z.HasStrictDualsForObjects ↔
        AdmitsAdjoints 1 (deloopingSpace (ofGammaSpace A))) := fun Z j hj hZ => by
    have hZ' := isComplete_of_levelwise hA hj hZ.kanComplex_obj
    rw [StrictAdjoints.hasStrictDualsForObjects_iff_admitsAdjoints hZ hZ',
      admitsAdjoints_deloopingSpace_iff (isSymmetricMonoidalComplete_ofGammaSpace hA),
      admitsAdjoints_deloopingSpace_iff (isSymmetricMonoidalComplete_ofGammaSpace hZ')]
    exact (admitsAdjointCells_cells_iff 1 ((deloopingSpaceFunctor (n + 1)).map
      (Functor.whiskerLeft toCanonGamma (Functor.curry.map j))) (fun _ => kA _)
        (fun _ => hZ.kanComplex_obj _) fun _ => (isWeakEquivalence_iff _).1 (hj _)).symm
  refine ⟨fun ⟨Z, j, hj, hZ, hd⟩ => (key Z j hj hZ).1 hd, fun h => ?_⟩
  obtain ⟨Z, j, -, hZ, hj⟩ := Canon.InjectiveReplacement.exists_replacement kA
  exact ⟨Z, j, hj, hZ, (key Z j hj hZ).2 h⟩

end Published3.Links.FullyDualizable
