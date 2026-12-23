import Canon.Lemmas.HigherCat.AdjunctionReflection

/-!
# Adjoints along levelwise weak equivalences

A levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan levels preserves
and reflects adjoint pairs, and it meets every path component of cells. So one of the two has
adjoints exactly when the other has.

## Main results

* `HigherCat.admitsAdjoints_iff_of_levelwise`: adjoints for morphisms of one dimension.
* `HigherCat.hasAdjoints_iff_of_levelwise`: adjoints in all dimensions.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ} {X Y : NUpleSimplicialSpace.{u} N}

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan levels carries
adjoints for `j`-morphisms over, in both directions. -/
theorem admitsAdjoints_iff_of_levelwise (j : ℕ) (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) : AdmitsAdjoints j X ↔ AdmitsAdjoints j Y := by
  let φ : X.cells j ⟶ Y.cells j :=
    Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ f))
  have kX' : ∀ a b, SSet.KanComplex (((X.cells j).obj a).obj b) := fun a b => kX _
  have kY' : ∀ a b, SSet.KanComplex (((Y.cells j).obj a).obj b) := fun a b => kY _
  have hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b) := fun a b => hf _
  let F := ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
  have lift : ∀ y, ∃ x, SSet.π₀.mk (F x) = SSet.π₀.mk y := fun y => by
    obtain ⟨c, hc⟩ := (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  have map : ∀ {l r}, AdmitsAdjoints.IsAdjointPair (X.cells j) l r →
      AdmitsAdjoints.IsAdjointPair (Y.cells j) (F l) (F r) := fun h =>
    exists_simplex_edges_map φ (fun _ hω => UnitCounitCell.map φ hω) 1 2 2 3 _ _ h
  refine ⟨fun h y => ?_, fun h x => ?_⟩
  · obtain ⟨x, hx⟩ := lift y
    obtain ⟨⟨l, hl⟩, r, hr⟩ := h x
    exact ⟨⟨F l, Bridge.isAdjointPair_of_π₀_eq (kY' _) rfl hx (map hl)⟩,
      ⟨F r, Bridge.isAdjointPair_of_π₀_eq (kY' _) hx rfl (map hr)⟩⟩
  · obtain ⟨⟨l, hl⟩, r, hr⟩ := h (F x)
    obtain ⟨l', hl'⟩ := lift l
    obtain ⟨r', hr'⟩ := lift r
    exact ⟨⟨l', Bridge.isAdjointPair_of_map φ kX' kY' hφ
        (Bridge.isAdjointPair_of_π₀_eq (kY' _) hl'.symm rfl hl)⟩,
      ⟨r', Bridge.isAdjointPair_of_map φ kX' kY' hφ
        (Bridge.isAdjointPair_of_π₀_eq (kY' _) rfl hr'.symm hr)⟩⟩

/-- A levelwise weak homotopy equivalence between n-uple simplicial spaces with Kan levels carries
adjoints in all dimensions over, in both directions. -/
theorem hasAdjoints_iff_of_levelwise (f : X ⟶ Y) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    HasAdjoints X ↔ HasAdjoints Y :=
  forall₃_congr fun j _ _ => admitsAdjoints_iff_of_levelwise j f kX kY hf

end HigherCat
