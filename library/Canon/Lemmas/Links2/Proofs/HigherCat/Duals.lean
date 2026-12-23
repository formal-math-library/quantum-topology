import Canon.Lemmas.Links2.Proofs.HigherCat.Adjoints
import Canon.Lemmas.Links2.Proofs.HigherCat.DualCells
import Canon.Lemmas.Links2.Proofs.HigherCat.SymmetricMonoidalComplete
import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.Lemmas.HigherCat.DeloopingSegal

/-!
# Symmetric monoidal (∞, n)-categories with duals

The notion of a symmetric monoidal (∞, n)-category with duals has two formalizations in the library. The first,
`Canon.GammaSpace.HasDuals`, asks an injectively fibrant model for strict adjoints in its delooping
and for strict adjoints of all higher morphisms. The second, `HigherCat.HasDuals`, asks for
adjoints on 4-simplices in the delooping and in the space itself. They agree for symmetric monoidal
complete n-fold Segal spaces with n ≥ 1. For n = 0 the first notion is empty.

## Main results

* `Published2.Links.HigherCat.hasDuals_iff`
* `Published2.Links.HigherCat.hasDuals_zero`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace

namespace Published2.Links.HigherCat

variable {n : ℕ}

/-- Strict adjoints for 1-morphisms are adjoints up to paths, for spaces which need not be
injectively fibrant. -/
theorem admitsAdjointCells_of_hasAdjointsForOneMorphisms
    {X : Canon.MultiSimplicialSpace.{0} (n + 2)} (hX : X.IsNFoldSegalSpace)
    (h : HasAdjointsForOneMorphisms X) : AdmitsAdjointCells (NUpleSimplicialSpace.cells 1 X) := by
  obtain ⟨R, u, -, hR, hu⟩ := Canon.InjectiveReplacement.exists_replacement (Y := X) hX.isKan
  have hR' := hX.of_levelwise hu hR.kanComplex_obj
  refine (admitsAdjointCells_cells_iff 1 u hX.isKan hR.kanComplex_obj
    fun K => (isWeakEquivalence_iff _).1 (hu K)).2 (admitsAdjointCells_of_forall one_pos (by omega)
      hR (fun i _ => hR'.isSegal i) (fun h => absurd h (lt_irrefl 1)) fun c => ?_)
  obtain ⟨d, hd⟩ := ((isWeakEquivalence_iff _).1
    (hu (op (Canon.MultiSimplex.cell 1 (n + 2))))).bijective_mapπ₀.2 (SSet.π₀.mk c)
  obtain ⟨d, rfl⟩ := d.mk_surjective
  obtain ⟨x, y, g, rfl⟩ := exists_hom_eq (X := X) d
  replace hd := (SSet.mapπ₀_mk _ _).symm.trans hd
  obtain ⟨⟨r, hr⟩, l, hl⟩ := h x y g
  exact ⟨holdsAt_one_iff.2 ⟨_, _, Object.map (mapHom u x y) g, hd, _, hr.map u⟩,
    holdsAt_one_iff.2 ⟨_, _, Object.map (mapHom u x y) g, hd, _, hl.map u⟩⟩

/-- The official duals of a symmetric monoidal complete space are duals up to paths. -/
theorem hasDuals_iff_hasDualCells {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hA : IsSymmetricMonoidalComplete A) : HigherCat.HasDuals A ↔ HasDualCells A :=
  (hasDualCells_iff_hasMonoidalDuals hA).symm

/-- The delooping of a symmetric monoidal complete n-fold Segal space is an (n+1)-fold Segal
space. -/
theorem isNFoldSegalSpace_deloop {A : Canon.GammaSpace.{0} n}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) : A.deloop.IsNFoldSegalSpace :=
  have h := isSymmetricMonoidalCompleteNFoldSegalSpace_iff.1 hA
  have hd := isNFoldSegalSpace_iff.2 (h.1.isNFoldSegal_deloopingSpace fun m K => (h.2 m).2.1 K.unop)
  hd.of_levelwise (F := (deloopIso A).inv) (fun _ => .of_isIso _) fun _ => (hA.isNFold _).isKan _

/-- The delooping of a symmetric monoidal complete n-fold Segal space is complete in all directions
but the first. -/
theorem satisfiesCSS_deloop {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    SatisfiesCSS (show NUpleSimplicialSpace.{0} (n + 2) from A.deloop) ⟨1, by omega⟩ := by
  have h := isSymmetricMonoidalCompleteNFoldSegalSpace_iff.1 hA
  have h' := CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
    fun m => (h.2 m).2.2 0
  intro K
  exact .of_iso (Functor.isoWhiskerLeft _ (deloopIso A)).symm (h' K)

/-- Strict duals for objects give official duals. -/
theorem hasDuals_of_hasStrictDuals {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hA' : Canon.IsInjectivelyFibrant A)
    (h : A.HasStrictDuals) : HigherCat.HasDuals (ofGammaSpace A) := by
  refine ⟨?_, (hasAdjoints_iff (hA'.gammaLevel _) (hA.isComplete 1)).1 h.2⟩
  refine AdmitsAdjointCells.admitsAdjoints (fun _ => (hA.isNFold _).isKan _) ?_
  exact (admitsAdjointCells_cells_iff 1 (deloopIso A).hom (isNFoldSegalSpace_deloop hA).isKan
    (fun _ => (hA.isNFold _).isKan _) fun _ => isWeakEquivalence_of_isIso _).1
      (admitsAdjointCells_of_hasAdjointsForOneMorphisms (isNFoldSegalSpace_deloop hA) h.1)

/-- A pointed injectively fibrant model with official duals has strict duals. -/
theorem hasStrictDuals_of_hasDuals {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hA' : Canon.IsInjectivelyFibrant A)
    (h0 : ∀ k l, Nonempty (Unique (((A.level 0).obj k).obj l)))
    (h : HigherCat.HasDuals (ofGammaSpace A)) : A.HasStrictDuals := by
  refine ⟨?_, (hasAdjoints_iff (hA'.gammaLevel _) (hA.isComplete 1)).2 h.2⟩
  refine (hasAdjointsForOneMorphisms_iff (Canon.GammaSpace.isInjectivelyFibrant_deloop hA' h0)
    (isNFoldSegalSpace_deloop hA) (satisfiesCSS_deloop hA)).2 ?_
  exact (admitsAdjoints_iff_of_isWeakEquivalence (by omega) (deloopIso A).hom
    (fun _ => isWeakEquivalence_of_isIso _) (isNFoldSegalSpace_deloop hA).isKan
    (fun _ => (hA.isNFold _).isKan _) (satisfiesCSS_deloop hA)
    (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := 0)
      fun m => ((isSymmetricMonoidalCompleteNFoldSegalSpace_iff.1 hA).2 m).2.2 0)).2 h.1

/-- **The two notions of a symmetric monoidal (∞, n)-category with duals agree** for n ≥ 1. -/
theorem hasDuals_iff {A : Canon.GammaSpace.{0} (n + 1)}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    A.HasDuals ↔ HigherCat.HasDuals ((gammaSpaceEquivalence (n + 1)).functor.obj A) := by
  have key : ∀ {B : Canon.GammaSpace.{0} (n + 1)} (j : A ⟶ B),
      Canon.IsLevelwiseWeakEquivalence j → B.IsSymmetricMonoidalCompleteNFoldSegalSpace →
        (HigherCat.HasDuals (ofGammaSpace A) ↔ HigherCat.HasDuals (ofGammaSpace B)) := by
    intro B j hj hB
    refine (hasDuals_iff_hasDualCells (isSymmetricMonoidalCompleteNFoldSegalSpace_iff.1 hA)).trans
      (Iff.trans ?_
        (hasDuals_iff_hasDualCells (isSymmetricMonoidalCompleteNFoldSegalSpace_iff.1 hB)).symm)
    exact hasDualCells_ofGammaSpace_iff j (fun p => (hA.isNFold p.1.card).isKan p.2)
      (fun p => (hB.isNFold p.1.card).isKan p.2) hj
  constructor
  · rintro ⟨B, j, hj, hB, h⟩
    have hB' : B.IsSymmetricMonoidalCompleteNFoldSegalSpace :=
      ⟨hA.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hj hB.kanComplex_obj, fun m =>
        (hA.isComplete m).of_levelwise (F := (Functor.curry.map j).app (Canon.SegalGamma.mk m))
          (fun k => hj (Canon.SegalGamma.mk m, k)) fun _ => hB.kanComplex_obj _⟩
    exact (key j hj hB').2 (hasDuals_of_hasStrictDuals hB' hB h)
  · intro h
    obtain ⟨P, j, hj, hP, hP', h0⟩ := hA.exists_pointed_model
    exact ⟨P, j, hj, hP, hasStrictDuals_of_hasDuals hP' hP h0 ((key j hj hP').1 h)⟩

/-- For n = 0 the older notion holds for every diagram of Kan complexes, whereas the official one
asks every object for a dual up to paths. -/
theorem hasDuals_zero {A : Canon.GammaSpace.{0} 0} (hA : ∀ p, SSet.KanComplex (A.obj p)) :
    A.HasDuals := by
  obtain ⟨B, j, -, hB, hj⟩ := Canon.InjectiveReplacement.exists_replacement (Y := A) hA
  exact ⟨B, j, hj, hB, trivial⟩

end Published2.Links.HigherCat
