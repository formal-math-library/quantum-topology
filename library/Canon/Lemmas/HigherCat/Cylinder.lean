import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The cylinder on a simplicial set

The cylinder `X ⊗ Δ[1]` on a simplicial set `X` deforms onto its end `X × {1}`, so the inclusion
of that end is a weak homotopy equivalence.  When `X` has a vertex the cylinder is not a Kan
complex: the edge along the interval at that vertex cannot be reversed.  Taken levelwise this
gives, for a space `X` (an uple simplicial space without any direction), a Dwyer–Kan
equivalence from `X` to a space that is not complete.

## Main statements

* `HigherCat.isWeakEquivalence_ι₁`: the inclusion of the end `1` of a cylinder is a weak
  homotopy equivalence.
* `HigherCat.not_kanComplex_tensor_stdSimplex_one`: the cylinder on a simplicial set with a
  vertex is not a Kan complex.
* `HigherCat.NUpleSimplicialSpace.cylinder`, `HigherCat.NUpleSimplicialSpace.cylinderIncl`: the
  levelwise cylinder on uple simplicial spaces, and the inclusion of its end `1`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

/-- The deformation of the cylinder on `X` onto its end `1`: at time `t` it sends `(x, s)` to
`(x, max s t)`. -/
noncomputable def cylinderDeformation (X : SSet.{u}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)

/-- At time `0` the deformation of the cylinder is the identity. -/
theorem ι₀_cylinderDeformation (X : SSet.{u}) :
    SSet.ι₀ ≫ cylinderDeformation X = 𝟙 (X ⊗ Δ[1]) := by
  have h : (SSet.ι₀ : X ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd X Δ[1] ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    ext : 1 <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderDeformation]
  · rw [cylinderDeformation, Category.assoc, lift_snd, reassoc_of% h,
      lift_id_const_zero_intervalMax, Category.comp_id, Category.id_comp]

/-- At time `1` the deformation of the cylinder is the projection to `X` followed by the
inclusion of the end `1`. -/
theorem ι₁_cylinderDeformation (X : SSet.{u}) :
    SSet.ι₁ ≫ cylinderDeformation X = fst X Δ[1] ≫ SSet.ι₁ := by
  have h : (SSet.ι₁ : X ⊗ Δ[1] ⟶ _) ≫ lift (fst _ _ ≫ snd _ _) (snd _ _) =
      snd X Δ[1] ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
    ext : 1 <;> simp
  apply CartesianMonoidalCategory.hom_ext
  · simp [cylinderDeformation]
  · rw [cylinderDeformation, Category.assoc, lift_snd, reassoc_of% h,
      lift_id_const_one_intervalMax, Category.assoc, SSet.ι₁_snd]
    rfl

/-- The inclusion of a simplicial set at the end `1` of its cylinder is a weak homotopy
equivalence: the projection is a homotopy inverse. -/
theorem isWeakEquivalence_ι₁ (X : SSet.{u}) :
    IsWeakEquivalence (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) :=
  isWeakEquivalence_of_homotopyInverse _ (fst X Δ[1]) (by rw [SSet.ι₁_fst])
    (HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds (cylinderDeformation X)
      (ι₀_cylinderDeformation X) (ι₁_cylinderDeformation X))).symm

/-- The cylinder on a simplicial set with a vertex is not a Kan complex: the edge along the
interval at that vertex cannot be reversed. -/
theorem not_kanComplex_tensor_stdSimplex_one {X : SSet.{u}} (x : X _⦋0⦌) :
    ¬ SSet.KanComplex (X ⊗ Δ[1]) := by
  intro h
  obtain ⟨e', h1, h0⟩ := exists_reverse_edge (X ⊗ Δ[1]) (lift (SSet.const x) (𝟙 Δ[1]))
  have h1' := congrArg (· ≫ snd X Δ[1]) h1
  have h0' := congrArg (· ≫ snd X Δ[1]) h0
  simp only [Category.assoc, lift_snd, Category.comp_id] at h1' h0'
  obtain ⟨g, hg⟩ := SSet.stdSimplex.{u}.map_surjective (e' ≫ snd X Δ[1])
  rw [← hg] at h1' h0'
  have a : SimplexCategory.δ 1 ≫ g = SimplexCategory.δ 0 :=
    SSet.stdSimplex.{u}.map_injective ((SSet.stdSimplex.{u}.map_comp _ _).trans h1')
  have b : SimplexCategory.δ 0 ≫ g = SimplexCategory.δ 1 :=
    SSet.stdSimplex.{u}.map_injective ((SSet.stdSimplex.{u}.map_comp _ _).trans h0')
  have a' : g.toOrderHom 0 = 1 :=
    congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 0) a
  have b' : g.toOrderHom 1 = 0 :=
    congrArg (fun t : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => t.toOrderHom 0) b
  have m := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [a', b'] at m
  exact absurd m (by decide)

namespace NUpleSimplicialSpace

variable (n : ℕ)

/-- The levelwise cylinder on uple simplicial spaces: every level is replaced by its product
with the interval `Δ[1]`. -/
noncomputable def cylinder : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringRight _ _ _).obj (tensorRight (Δ[1] : SSet.{u}))

/-- The inclusion of an uple simplicial space at the end `1` of its levelwise cylinder. -/
noncomputable def cylinderIncl : 𝟭 (NUpleSimplicialSpace.{u} n) ⟶ cylinder n where
  app X :=
    { app := fun _ => SSet.ι₁
      naturality := fun _ _ f => (SSet.ι₁_comp (X.map f)).symm }
  naturality X Y f := by
    ext k : 2
    exact (SSet.ι₁_comp (f.app k)).symm

end NUpleSimplicialSpace

/-- Without any direction, the inclusion of a space at the end of its cylinder is a Dwyer–Kan
equivalence. -/
theorem isDwyerKanEquivalence_cylinderIncl_zero (X : NUpleSimplicialSpace.{u} 0) :
    IsDwyerKanEquivalence ((NUpleSimplicialSpace.cylinderIncl 0).app X) :=
  isWeakEquivalence_ι₁ (X.obj (op (zeroIndex 0)))

/-- Without any direction, the cylinder on a space with a point is not complete: it is not a
Kan complex. -/
theorem not_isCompleteNFoldSegal_cylinder_zero (X : NUpleSimplicialSpace.{u} 0) (x : X.Obj) :
    ¬ IsCompleteNFoldSegal ((NUpleSimplicialSpace.cylinder 0).obj X) :=
  fun h => not_kanComplex_tensor_stdSimplex_one x (h.2.1 (zeroIndex 0))

end HigherCat
