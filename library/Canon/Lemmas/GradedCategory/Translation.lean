/-
Translates in graded preadditive categories: the inverse of a homogeneous isomorphism is
homogeneous, and the free abelian groups with a degree label have translates.
-/
import Canon.Lemmas.GradedCategory.Gradings

/-!
# Translates in graded preadditive categories

A translate by `m` of an object `X` of a category with graded hom groups is an object `Y` with an
isomorphism from `X` to `Y` that is homogeneous of degree `m`.

* `CategoryTheory.GradedPreadditive.mem_iSup_homDeg`: every morphism is a sum of homogeneous
  morphisms.
* `CategoryTheory.GradedPreadditive.inv_mem_homDeg`: the inverse of an isomorphism that is
  homogeneous of degree `m` is homogeneous of degree `-m`.
* `ShiftedLattice.exists_translate`: in `ShiftedLattice P` every object has a translate by every
  integer, the same group with the label raised.
* `ShiftedLattice.label_eq_of_iso`: a translate by `m` of an object with an index has the label
  raised by `m`.
-/

universe v u

open CategoryTheory Limits

namespace CategoryTheory.GradedPreadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [GradedPreadditive C]

/-- Every morphism is a sum of homogeneous morphisms: it lies in the subgroup spanned by the
degrees. -/
theorem mem_iSup_homDeg {X Y : C} (f : X ⟶ Y) : f ∈ ⨆ s, homDeg X Y s := by
  obtain ⟨x, rfl⟩ := (isInternal X Y).2 f
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | of i a => rw [DirectSum.coeAddMonoidHom_of]; exact AddSubgroup.mem_iSup_of_mem i a.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The inverse of an isomorphism that is homogeneous of degree `m` is homogeneous of degree
`-m`. -/
theorem inv_mem_homDeg {X Y : C} {m : ℤ} (e : X ≅ Y) (he : e.hom ∈ homDeg X Y m) :
    e.inv ∈ homDeg Y X (-m) := by
  have hind := (isInternal X X).addSubgroup_iSupIndep
  have hinv : e.inv ∈ homDeg Y X (-m) ⊔ ⨆ (t) (_ : t ≠ -m), homDeg Y X t := by
    rw [← iSup_split_single]
    exact mem_iSup_homDeg e.inv
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hinv
  have hmap : AddSubgroup.map (Preadditive.leftComp X e.hom)
      (⨆ (t) (_ : t ≠ -m), homDeg Y X t) ≤ ⨆ (s) (_ : s ≠ 0), homDeg X X s := by
    simp only [AddSubgroup.map_iSup]
    refine iSup₂_le fun t ht => le_trans ?_ (le_iSup₂ (m + t) (fun h => ht (by omega)))
    rintro _ ⟨g, hg, rfl⟩
    exact comp_mem he hg
  have hb' : e.hom ≫ b ∈ ⨆ (s) (_ : s ≠ 0), homDeg X X s := hmap ⟨b, hb, rfl⟩
  have ha' : e.hom ≫ b ∈ homDeg X X 0 := by
    have h1 : e.hom ≫ b = 𝟙 X - e.hom ≫ a := by
      rw [eq_sub_iff_add_eq, add_comm, ← Preadditive.comp_add, hab, e.hom_inv_id]
    rw [h1]
    refine sub_mem (id_mem X) ?_
    have h2 := comp_mem he ha
    rwa [add_neg_cancel] at h2
  have h0 : e.hom ≫ b = 0 := AddSubgroup.disjoint_def.1 (hind 0) ha' hb'
  have hb0 : b = 0 := by
    rw [← Category.id_comp b, ← e.inv_hom_id, Category.assoc, h0, comp_zero]
  rw [← hab, hb0, add_zero]
  exact ha

end CategoryTheory.GradedPreadditive

namespace ShiftedLattice

open CategoryTheory.GradedPreadditive

variable {P : Prop}

/-- Every object of `ShiftedLattice P` has a translate by every integer `m`: the same group with
the label raised by `m`, the identity matrix being an isomorphism of degree `m`. -/
theorem exists_translate (X : ShiftedLattice P) (m : ℤ) :
    ∃ (Y : ShiftedLattice P) (e : X ≅ Y), e.hom ∈ homDeg X Y m := by
  let Y : ShiftedLattice P := { ι := X.ι, n := X.n + m, nonempty := X.nonempty }
  refine ⟨Y, ⟨(1 : Matrix X.ι X.ι ℤ), (1 : Matrix X.ι X.ι ℤ), Matrix.one_mul _,
    Matrix.one_mul _⟩, mem_deg_iff.2 (Or.inl ?_)⟩
  change m = X.n + m - X.n
  ring

/-- A translate by `m` of an object with an index has the label raised by `m`. -/
theorem label_eq_of_iso {X Y : ShiftedLattice P} (i : X.ι) {m : ℤ} (e : X ≅ Y)
    (he : e.hom ∈ homDeg X Y m) : Y.n = X.n + m := by
  rcases mem_deg_iff.1 he with h | h
  · rw [h]
    ring
  · exact absurd (by rw [← e.hom_inv_id, h, zero_comp]) (id_ne_zero X i)

end ShiftedLattice
