/-
Adjoints with exact faces and official adjoints agree in (∞, n)-categories.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.Completion.Rezk
import Canon.CobordismGeneral.DualPart.Proofs.Deloop
import Canon.CobordismLurie.RecursiveAdjoints.Proofs.HomStep
import Canon.Lemmas.Links3.Proofs.HigherCat.Adjoints
import Canon.Lemmas.Links3.Proofs.HigherCat.NFold
import Canon.Lemmas.Links3.Proofs.HigherCat.StrictAdjoint

/-!
# Adjoints in (∞, n)-categories

The proofs ask for adjoints of morphisms with units, counits and triangle identities whose simplices
have the required faces exactly.  The official notion `HigherCat.AdmitsAdjoints` reads an adjunction
off a 4-simplex up to paths.  In an injectively fibrant complete n-fold Segal space both ask the
same, for 1-morphisms and for morphisms of all dimensions.

## Main results

* `Published3.Links.StrictAdjoints.hasAdjointsForOneMorphisms_iff`: adjoints for 1-morphisms.
* `Published3.Links.StrictAdjoints.hasAdjoints_iff`: adjoints for morphisms of all dimensions.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (IsInjectivelyFibrant IsLevelwiseWeakEquivalence)
open Canon.MultiSimplicialSpace (Hom homι HasAdjointsAt IsAdjointPair degenerate)

namespace Published3.Links.StrictAdjoints

universe u

variable {n : ℕ}

/-- Simplices of the first direction lie in one component when their images in the bisimplicial
space of the first two directions do. -/
theorem π₀_mk_eq_of_cellVertex {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {a : ℕ}
    {s t : X.Simplices a}
    (h : SSet.π₀.mk (Bridge.cellVertex s) = SSet.π₀.mk (Bridge.cellVertex t)) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  let Y := X.slice.obj (op ⦋a⦌)
  let g : Canon.MultiSimplex.zero (n + 1) ⟶
      (Canon.MultiSimplex.cons n).obj (⦋0⦌, Canon.MultiSimplex.zero n) :=
    fun i ↦ SimplexCategory.const _ _ 0
  have hg (z : X.Simplices a) : (Y.map g.op).app (op ⦋0⦌) (Bridge.cellVertex z) = z := by
    change (Y.map (Canon.MultiSimplex.toZero _).op ≫ Y.map g.op).app (op ⦋0⦌) z = z
    rw [← Functor.map_comp, ← op_comp]
    have : g ≫ Canon.MultiSimplex.toZero _ = 𝟙 _ := funext fun i ↦
      Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _
    rw [this, op_id, Y.map_id]
    rfl
  have key (z : X.Simplices a) :
      SSet.mapπ₀ (Y.map g.op) (SSet.π₀.mk (Bridge.cellVertex z)) = SSet.π₀.mk z :=
    (SSet.mapπ₀_mk (Y.map g.op) _).trans (congrArg SSet.π₀.mk (hg z))
  exact (key s).symm.trans ((congrArg (SSet.mapπ₀ (Y.map g.op)) h).trans (key t))

/-- A 1-morphism given up to paths is a 1-morphism between two objects. -/
theorem exists_mkObject {X : Canon.MultiSimplicialSpace.{0} (n + 2)} (c : X.Simplices 1) :
    ∃ (x y : X.Object) (f : (Hom x y).Object), f.1 = c := by
  obtain ⟨x, hx⟩ := Canon.MultiSimplicialSpace.objectSimplex_surjective
    (Canon.MultiSimplicialSpace.face 1 c)
  obtain ⟨y, hy⟩ := Canon.MultiSimplicialSpace.objectSimplex_surjective
    (Canon.MultiSimplicialSpace.face 0 c)
  exact ⟨x, y, Canon.MultiSimplicialSpace.Hom.mkObject c hx.symm hy.symm, rfl⟩

/-- **Adjoints for 1-morphisms with exact faces are adjoints for 1-morphisms up to paths** in an
injectively fibrant n-fold Segal space that is complete in the second direction. -/
theorem hasAdjointsForOneMorphisms_iff_cells {X : Canon.MultiSimplicialSpace.{0} (n + 2)}
    (hX : IsInjectivelyFibrant X) (hS : X.IsNFoldSegalSpace)
    (hR : ∀ a, IsCompleteSegalSpace ((NUpleSimplicialSpace.cells 1 X).obj a)) :
    X.HasAdjointsForOneMorphisms ↔
      Bridge.AdmitsAdjointCells (NUpleSimplicialSpace.cells 1 X) := by
  refine ⟨fun h => Bridge.admitsAdjointCells_of_forall one_pos (by omega) hX
    (fun i _ => hS.isSegal i) (fun h => absurd h (lt_irrefl 1)) fun c => ?_, fun h x y f => ?_⟩
  · obtain ⟨x, y, f, rfl⟩ := exists_mkObject c
    exact ⟨Canon.MultiSimplicialSpace.holdsAt_one_iff.2 ⟨x, y, f, rfl, (h x y f).1⟩,
      Canon.MultiSimplicialSpace.holdsAt_one_iff.2 ⟨x, y, f, rfl, (h x y f).2⟩⟩
  · refine HasAdjointsAt.exists_adjoints hX ?_
    have e : ((((Bridge.firstTwoIso X).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((Bridge.firstTwoIso X).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (Bridge.cellVertex f.1))) = Bridge.cellVertex f.1 :=
      congrArg (fun φ => ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (Bridge.cellVertex f.1))
        (Bridge.firstTwoIso X).hom_inv_id
    obtain ⟨⟨ω, hω, h₁⟩, ω', hω', h₂⟩ :=
      (congrArg (Bridge.HasAdjointCells (Bridge.firstTwo X)) e).mp
        ((h _).map (φ := (Bridge.firstTwoIso X).inv))
    have hR' (a) : IsCompleteSegalSpace ((Bridge.firstTwo X).obj a) :=
      .of_iso ((Bridge.firstTwoIso X).symm.app a) (hR a)
    obtain ⟨x₁, y₁, f₁, g₁, a₁, e₁, -⟩ :=
      StrictAdjoint.exists_isAdjointPair_of_rows hX hS hR' hω
    obtain ⟨x₂, y₂, f₂, g₂, a₂, -, e₂⟩ :=
      StrictAdjoint.exists_isAdjointPair_of_rows hX hS hR' hω'
    exact ⟨Canon.MultiSimplicialSpace.holdsAt_one_iff.2
        ⟨_, _, f₁, π₀_mk_eq_of_cellVertex (e₁.trans h₁), g₁, a₁⟩,
      Canon.MultiSimplicialSpace.holdsAt_one_iff.2
        ⟨_, _, g₂, π₀_mk_eq_of_cellVertex (e₂.trans h₂), f₂, a₂⟩⟩

/-- Adjoints for `j`-morphisms are invariant under levelwise weak equivalences of
`(∞, n)`-categories, for `j < n`. -/
theorem admitsAdjoints_iff_of_isWeakEquivalence {N j : ℕ} (hj : j < N)
    {X X' : NUpleSimplicialSpace.{u} N} (F : X ⟶ X') (hX : IsInftyNCategory X)
    (hX' : IsInftyNCategory X') (hF : ∀ k, IsWeakEquivalence (F.app k)) :
    AdmitsAdjoints j X ↔ AdmitsAdjoints j X' := by
  rw [← admitsAdjointCells_iff_of_isInftyNCategory hj hX,
    ← admitsAdjointCells_iff_of_isInftyNCategory hj hX']
  exact Bridge.admitsAdjointCells_cells_iff j F (fun k => hX.2.1 k.unop)
    (fun k => hX'.2.1 k.unop) hF

/-- **Adjoints for 1-morphisms with exact faces are the official ones** in an injectively fibrant
complete n-fold Segal space. -/
theorem hasAdjointsForOneMorphisms_iff {X : Canon.MultiSimplicialSpace.{0} (n + 2)}
    (hX : IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace) :
    X.HasAdjointsForOneMorphisms ↔ AdmitsAdjoints 1 X :=
  have hI := (NFoldSegal.isCompleteNFoldSegalSpace_iff X).1 hC
  (hasAdjointsForOneMorphisms_iff_cells hX hC.toIsNFoldSegalSpace
    (CobordismLurie.HomotopyBicategory.isCompleteSegalSpace_cellsOne_row hI)).trans
      (admitsAdjointCells_iff_of_isInftyNCategory (by omega) hI)

/-- **Adjoints for morphisms of all dimensions with exact faces are the official ones** in an
injectively fibrant complete n-fold Segal space. -/
theorem hasAdjoints_iff {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} n}
    (hX : IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace) :
    X.HasAdjoints ↔ HigherCat.HasAdjoints X := by
  match n, X, hX, hC with
  | 0, _, _, _ => exact ⟨fun _ _ _ h => absurd h (by omega), fun _ => trivial⟩
  | 1, _, _, _ => exact ⟨fun _ _ _ h => absurd h (by omega), fun _ => trivial⟩
  | n + 2, X, hX, hC =>
    have hI := (NFoldSegal.isCompleteNFoldSegalSpace_iff X).1 hC
    have key (x y : X.Object) :
        (Hom x y).HasAdjoints ↔ HigherCat.HasAdjoints (NUpleSimplicialSpace.homSpace X x y) := by
      have hH := hC.hom hX x y
      refine (hasAdjoints_iff (Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom x y hX)
        hH).trans (forall₃_congr fun j _ hj => ?_)
      exact admitsAdjoints_iff_of_isWeakEquivalence hj (homTo X x y)
        ((NFoldSegal.isCompleteNFoldSegalSpace_iff _).1 hH)
        (CobordismLurie.RecursiveAdjoints.isCompleteNFoldSegal_homSpace hI x y)
        (isWeakEquivalence_homTo hX x y)
    refine (and_congr (hasAdjointsForOneMorphisms_iff hX hC)
      (forall₂_congr key)).trans ⟨fun h j hj hjn => ?_, fun h => ⟨h 1 one_pos (by omega),
        fun x y j hj hjn => ?_⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact h.1
      · exact (CobordismLurie.RecursiveAdjoints.admitsAdjoints_succ_iff hI hj' (by omega)).2
          fun a b => h.2 a b j hj' (by omega)
    · exact (CobordismLurie.RecursiveAdjoints.admitsAdjoints_succ_iff hI hj (by omega)).1
        (h (j + 1) (by omega) (by omega)) x y

end Published3.Links.StrictAdjoints
