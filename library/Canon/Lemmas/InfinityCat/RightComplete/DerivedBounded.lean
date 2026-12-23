import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.DerivedCategory.GeneratorCompact.Detection
import Canon.Lemmas.InfinityCat.RightComplete.RightBounded
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge

/-!
# The right bounded part of a derived infinity-category is not right complete

Let `A` be a Grothendieck abelian category with an object that is not zero.  Some object of its
derived infinity-category has homology in all degrees, and its covers are a tower of right bounded
objects that are not the covers of a right bounded object.

## Main results

* `InfinityCat.exists_constant_vertex`: an object with the same homology in all degrees.
* `InfinityCat.exists_tower_rightBounded`: the tower.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial SSet Opposite
  FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace InfinityCat

open DerivedHo EnrichedDGCategory RightCompleteness

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Every object `X` of `A` gives an object whose homology is `X` in every degree. -/
theorem exists_constant_vertex [IsGrothendieckAbelian.{w} A] (X : A) :
    ∃ x : (derivedInfinityCategory A) _⦋0⦌,
      ∀ i, Nonempty ((derivedUnderlying A x).homology i ≅ X) := by
  let K : CochainComplex A ℤ := { X := fun _ => X, d := fun _ _ => 0 }
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{w} K
  exact ⟨x, fun j => ⟨(homologyReindexIso _ (-j) j (neg_neg j)).symm ≪≫
    (asIso (HomologicalComplex.homologyMap i (-j))).symm ≪≫
      (ShortComplex.HomologyData.ofZeros (K.sc (-j)) rfl rfl).left.homologyIso⟩⟩

/-- A cover in degrees at least `-k` has the homology of its target in these degrees. -/
theorem IsTruncationEdge.nonempty_homology_iso {x y : (derivedInfinityCategory A) _⦋0⦌} {k : ℤ}
    {e : Edge y x} (he : IsTruncationEdge _ (derivedGE A 0) (derivedLE A 0) k
      (yonedaEquiv.symm e.edge)) {i : ℤ} (hi : -k ≤ i) :
    Nonempty ((derivedUnderlying A y).homology i ≅ (derivedUnderlying A x).homology i) := by
  rw [isTruncationEdge_iff_cover (hasConeCofibres_derived A)
    (isStableCategory_derivedInfinityCategory A), Equiv.apply_symm_apply, cover_iff] at he
  obtain ⟨φ, hφ⟩ := DerivedHo.exists_eq_chainEdge e
  have := (isIso_homologyAt_iff e hφ (-i)).1 (he.2 (-i) (by omega))
  exact ⟨(homologyReindexIso _ (-i) i (neg_neg i)).symm ≪≫
    asIso (HomologicalComplex.homologyMap φ (-i)) ≪≫ homologyReindexIso _ (-i) i (neg_neg i)⟩

/-- **A tower of right bounded objects without a right bounded colimit.** -/
theorem exists_tower_rightBounded [IsGrothendieckAbelian.{w} A] {X : A} (hX : ¬ IsZero X) :
    ∃ T : nerve (ULift.{max u v} ℤ) ⟶
        (fullSubcomplex _ (rightBounded _ (derivedGE A 0)) : SSet.{max u v}),
      diagramVertex T ∈ (rightCompletion (fullSubcomplex _ (rightBounded _ (derivedGE A 0)) :
        SSet.{max u v}) {v | v.1 ∈ derivedGE A 0} {v | v.1 ∈ derivedLE A 0}).obj (op ⦋0⦌) ∧
      ∀ x, ∃ k : ℤ, ∀ e : Edge (T.app _ (nerveEquiv.symm (ULift.up k))) x,
        ¬ IsTruncationEdge (fullSubcomplex _ (rightBounded _ (derivedGE A 0)) : SSet.{max u v})
          {v | v.1 ∈ derivedGE A 0} {v | v.1 ∈ derivedLE A 0} k (yonedaEquiv.symm e.edge) := by
  by_contra! H
  have hC := isStableCategory_derivedInfinityCategory A
  have h := isTStructure_derived A hC (hasConeCofibres_derived A)
  obtain ⟨x, hx⟩ := exists_constant_vertex.{w} X
  obtain ⟨n, hn⟩ := exists_forall_mem_connectiveFrom h H x
  obtain ⟨y, e, he⟩ := exists_isTruncationEdge h (1 - n) x
  have hy := hn _ y e he
  rw [← neg_neg n, RightCompleteness.mem_connectiveFrom_iff (hasConeCofibres_derived A) hC,
    ← mem_derivedGE_iff y n (-n) rfl] at hy
  exact hX ((hy (n - 1) (by omega)).of_iso ((hx (n - 1)).some.symm ≪≫
    (he.nonempty_homology_iso (by omega)).some.symm))

end InfinityCat

end
