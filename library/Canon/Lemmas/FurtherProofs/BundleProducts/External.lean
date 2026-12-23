/-
Powers and restrictions of external products of line bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleProducts.InducedMaps
import Canon.StatementNotions.AmpleGeneratorProduct

/-!
# External products of line bundles

## Main results

* `ClassicalLanglands.Bun.nonempty_tensorPow_externalProduct`: powers of an external product.
* `ClassicalLanglands.Bun.nonempty_pullbackAlong_externalProduct`: its restriction to a factor.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry StatementNotions
open StackModule

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y Z : Type*} [Category* Y] [Category* Z] {π : Y ⥤ Over B}
  {q : Z ⥤ Over B} {F : Z ⥤ Y} (h : F ⋙ π = q)

/-- The class of an inverse image of a power. -/
theorem class_pullbackAlong_tensorPow {L : StackModule π} (hL : L.IsLineBundle) (m : ℕ) :
    ((hL.tensorPow m).pullbackAlong F h).class = (hL.pullbackAlong F h).class ^ m := by
  rw [hL.class_pullbackAlong, ← map_pow, ← hL.class_tensorPow]
  exact (hL.tensorPow m).class_pullbackAlong F h

/-- The class of an inverse image of a tensor product. -/
theorem class_pullbackAlong_tensor {L M : StackModule π} (hL : L.IsLineBundle)
    (hM : M.IsLineBundle) : ((hL.tensor hM).pullbackAlong F h).class =
      (hL.pullbackAlong F h).class * (hM.pullbackAlong F h).class := by
  rw [hL.class_pullbackAlong, hM.class_pullbackAlong, ← map_mul,
    ← IsLineBundle.class_eq_mul (hL.tensor hM) hL hM (Iso.refl _)]
  exact (hL.tensor hM).class_pullbackAlong F h

variable {r : ℕ} {L : Fin r → StackModule π} (hL : ∀ j, (L j).IsLineBundle)
  (hL' : ((List.ofFn L).foldr tensor (const π (Scheme.Modules.structureModule B))).IsLineBundle)

include hL

/-- The class of the tensor product of a list of line bundles. -/
theorem class_foldr_tensor : hL'.class = ∏ j, (hL j).class := by
  induction r with
  | zero => exact constClass_structureModule π
  | succ r ih =>
    have h' := isLineBundle_foldr_tensor (List.ofFn fun j ↦ L j.succ) fun M hM ↦ by
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ M).1 hM
      exact hL j.succ
    rw [Fin.prod_univ_succ, ← ih _ h']
    exact hL'.class_eq_mul (hL 0) h' (eqToIso (by rw [List.ofFn_succ, List.foldr_cons]))

/-- The class of an inverse image of the tensor product of a list of line bundles. -/
theorem class_pullbackAlong_foldr_tensor :
    (hL'.pullbackAlong F h).class = ∏ j, ((hL j).pullbackAlong F h).class := by
  rw [hL'.class_pullbackAlong, class_foldr_tensor hL, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ((hL j).class_pullbackAlong F h).symm

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.Bun

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] {C G : Over (Spec (CommRingCat.of k))} [GrpObj G] {r : ℕ}

section

variable {A : Fin r → Type u} [∀ j, CommRing (A j)] [∀ j, HopfAlgebra k (A j)]
  [∀ j, Algebra.FiniteType k (A j)]
  {p : ∀ j, G ⟶ (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))}
  [∀ j, IsMonHom (p j)] {N : ∀ j, StackModule (toBase (C := C)
      (G := (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))))}

/-- The external product of line bundles is a line bundle. -/
theorem isLineBundle_externalProduct (hN : ∀ j, (N j).IsLineBundle) :
    (externalProduct p N).IsLineBundle :=
  isLineBundle_foldr_tensor _ fun L hL ↦ by
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ L).1 hL
    exact (hN j).pullbackAlong (π' := toBase) (inducedBundle C (p j)) rfl

/-- **Powers of an external product** of line bundles. -/
theorem nonempty_tensorPow_externalProduct (hN : ∀ j, (N j).IsLineBundle) (m : ℕ) :
    Nonempty ((externalProduct p N).tensorPow m ≅ externalProduct p fun j ↦ (N j).tensorPow m) := by
  have h := isLineBundle_externalProduct (p := p) hN
  refine ((h.tensorPow m).class_eq_iff
    (isLineBundle_externalProduct fun j ↦ (hN j).tensorPow m)).1 ((h.class_tensorPow m).trans ?_)
  refine (congrArg (· ^ m) (class_foldr_tensor
    (fun j ↦ (hN j).pullbackAlong (π' := toBase) (inducedBundle C (p j)) rfl) h)).trans
      ((Finset.prod_pow _ _ _).symm.trans (Eq.trans ?_ (class_foldr_tensor (fun j ↦
        ((hN j).tensorPow m).pullbackAlong (π' := toBase) (inducedBundle C (p j)) rfl) _).symm))
  exact Finset.prod_congr rfl fun j _ ↦ (class_pullbackAlong_tensorPow _ (hN j) m).symm

/-- **Restrictions of an external product** of line bundles to a factor. -/
theorem nonempty_pullbackAlong_externalProduct [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (hN : ∀ j, (N j).IsLineBundle) {j : Fin r}
    {i : (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k)) ⟶ G} [IsMonHom i]
    (hi : i ≫ p j = 𝟙 _) (hi' : ∀ l, l ≠ j → i ≫ p l = toUnit _ ≫ MonObj.one) :
    Nonempty ((externalProduct p N).pullbackAlong (π' := toBase) (inducedBundle C i) rfl ≅
      N j) := by
  have h := isLineBundle_externalProduct (p := p) hN
  refine ((h.pullbackAlong _ _).class_eq_iff (hN j)).1 ((class_pullbackAlong_foldr_tensor _
    (fun l ↦ (hN l).pullbackAlong (π' := toBase) (inducedBundle C (p l)) rfl) h).trans
      ((Finset.prod_eq_single j ?_ ?_).trans ?_))
  · intro l _ hl
    exact ((((hN l).pullbackAlong _ _).pullbackAlong _ _).class_eq_iff
      (isLineBundle_const _ (isLocallyFreeOfRank_one_structureModule _))).2
        (nonempty_pullbackAlong_comp_const (hi' l hl) (hN l)) |>.trans
          (constClass_structureModule _)
  · exact fun h ↦ absurd (Finset.mem_univ j) h
  · exact (((hN j).pullbackAlong _ _).pullbackAlong _ _ |>.class_eq_iff (hN j)).2
      (nonempty_pullbackAlong_comp_iso hi (hN j))

end

/-- The external product over a product of groups is that of the first factor and of the others. -/
theorem nonempty_externalProduct_succ_iso {A : Fin (r + 1) → Type u} [∀ j, CommRing (A j)]
    [∀ j, HopfAlgebra k (A j)] [∀ j, Algebra.FiniteType k (A j)]
    {p : ∀ j, G ⟶ (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))}
    [∀ j, IsMonHom (p j)] {N : ∀ j, StackModule (toBase (C := C)
      (G := (Spec (CommRingCat.of (A j))).asOver (Spec (CommRingCat.of k))))}
    (hN : ∀ j, (N j).IsLineBundle) {G' : Over (Spec (CommRingCat.of k))} [GrpObj G']
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {q : G ⟶ G'}
    [IsMonHom q]
    {p' : ∀ j : Fin r, G' ⟶ (Spec (CommRingCat.of (A j.succ))).asOver (Spec (CommRingCat.of k))}
    [∀ j, IsMonHom (p' j)] (h : ∀ j, q ≫ p' j = p j.succ) :
    Nonempty (externalProduct p N ≅
      ((N 0).pullbackAlong (π' := toBase) (inducedBundle C (p 0)) rfl).tensor
        ((externalProduct p' fun j ↦ N j.succ).pullbackAlong (π' := toBase)
          (inducedBundle C q) rfl)) := by
  have h₀ := (hN 0).pullbackAlong (π' := toBase) (inducedBundle C (p 0)) rfl
  have h' := isLineBundle_externalProduct (p := p') fun j ↦ hN j.succ
  have h₁ := h'.pullbackAlong (π' := toBase) (inducedBundle C q) rfl
  refine ((isLineBundle_externalProduct hN).class_eq_iff (h₀.tensor h₁)).1 ?_
  refine (class_foldr_tensor
    (fun j ↦ (hN j).pullbackAlong (π' := toBase) (inducedBundle C (p j)) rfl) _).trans
      ((Fin.prod_univ_succ _).trans (Eq.trans ?_
        (IsLineBundle.class_eq_mul (h₀.tensor h₁) h₀ h₁ (Iso.refl _)).symm))
  refine congrArg (h₀.class * ·) (Eq.trans ?_
    (class_pullbackAlong_foldr_tensor _
      (fun j ↦ (hN j.succ).pullbackAlong (π' := toBase) (inducedBundle C (p' j)) rfl) h').symm)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (((hN j.succ).pullbackAlong _ _).class_eq_iff
    (((hN j.succ).pullbackAlong _ _).pullbackAlong _ _)).2
      ((nonempty_pullbackAlong_comp (h j) (hN j.succ)).map Iso.symm)

end ClassicalLanglands.Bun
