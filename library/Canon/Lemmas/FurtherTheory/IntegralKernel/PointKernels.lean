import Canon.Lemmas.DerivedGeometry.SimplicialModules.EmptySheaves
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.Operators.TensorIso

/-!
# Kernels on the point and on a prestack without points

Every free sheaf is a kernel.  Over a nonzero ring the structure sheaf and the zero sheaf of the
point are not equivalent, so the identity is not equivalent to a constant functor.  A prestack
without points has one kernel.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.SimplicialModuleTuple

namespace FurtherTheory.IntegralKernel

variable {k : Type u} [CommRing k]

/-- A free sheaf as a kernel. -/
theorem exists_freeKernel (σ : Type u) (W : Prestack k) :
    ∃ a : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj W)) : SSet.{u + 1}) _⦋0⦌,
      (Limits.pullback.fst (Prestack.qcProj W) (NDelta.cut.{u + 1} 1)).app _ a.1 =
        (freeSheaf σ W).1 := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (Prestack.qcProj W)
    (NDelta.cut.{u + 1} 1)) (Δ := op ⦋0⦌) (freeSheaf σ W).1 (NDelta.corolla 1)
    (((vertex_mem_fibre_iff _ _ _).1 (freeSheaf σ W).2).trans (NDelta.cut_corolla 1).symm)
  exact ⟨⟨a, (vertex_mem_fibre_iff _ _ _).2 ha₂⟩, ha₁⟩

/-- A prestack without points has one kernel. -/
noncomputable def isTerminalKernels {W : Prestack k} (hW : ∀ n, IsEmpty (W.points _⦋n⦌)) :
    Limits.IsTerminal
      (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj W)) : SSet.{u + 1}) := by
  have := Prestack.isIso_qcProj_of_isEmpty W hW
  have : IsIso (associativeMonoidal (Prestack.qcProj W)) :=
    inferInstanceAs (IsIso (Limits.pullback.snd (Prestack.qcProj W) (NDelta.cut.{u + 1} 1)))
  refine Limits.IsTerminal.ofUniqueHom (fun T => Subcomplex.lift
    (SSet.const (NDelta.corolla 1) ≫ inv (associativeMonoidal (Prestack.qcProj W)))
      (range_le_fibre _ _ _ (by simp))) fun T m => ?_
  refine (cancel_mono (Subcomplex.ι _)).1
    ((cancel_mono (associativeMonoidal (Prestack.qcProj W))).1 ?_)
  rw [Subcomplex.lift_ι, Category.assoc, Category.assoc, fibre_ι_comp, IsIso.inv_hom_id,
    Category.comp_id, comp_const]

/-- A kernel equivalent to a unit is a unit. -/
theorem isUnitVertex_of_iso {W : Prestack k}
    {a b : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj W)) : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj a ≅ hoObj b)
    (hb : IsUnitVertex (Prestack.qcProj W)
      ((Limits.pullback.fst (Prestack.qcProj W) _).app _ b.1)) :
    IsUnitVertex (Prestack.qcProj W) ((Limits.pullback.fst (Prestack.qcProj W) _).app _ a.1) := by
  have hW := Prestack.isSymmetricMonoidal_qcProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k) W
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcProj W, hW⟩
  let π : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj W)) : SSet.{u + 1}) ⟶
      (Prestack.QC W : SSet.{u + 1}) :=
    Subcomplex.lift ((deltaUnderlying 1 _).ι ≫ Limits.pullback.fst _ _) (range_le_fibre _ _ _ (by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
      erw [fibre_ι_comp, const_comp, NDelta.cut_corolla]))
  obtain ⟨g, hg⟩ := Operators.exists_isInvertibleEdge_of_iso (C := C) (x := π.app _ a)
    (y := π.app _ b) ((hoFunctor.map π).toFunctor.mapIso i)
  exact IsUnitVertex.of_isInvertibleEdge hW.isCoCartesianFibration.1 hb hg

/-- Over a nonzero ring the structure sheaf and the zero sheaf are kernels on the point that are not
equivalent. -/
theorem exists_isEmpty_iso_kernels [Nontrivial k] :
    ∃ a b : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj (Prestack.point k))) :
      SSet.{u + 1}) _⦋0⦌, IsEmpty (hoObj a ≅ hoObj b) := by
  obtain ⟨a, ha⟩ := exists_freeKernel PEmpty.{u + 1} (Prestack.point k)
  obtain ⟨b, hb⟩ := exists_freeKernel PUnit.{u + 1} (Prestack.point k)
  exact ⟨a, b, ⟨fun i => not_isUnitVertex_zero_point (k := k)
    (ha ▸ isUnitVertex_of_iso i (hb ▸ isUnitVertex_freeSheaves _))⟩⟩

/-- Over a nonzero ring the identity of the kernels on the point is not equivalent to a constant
functor. -/
theorem not_areNaturallyEquivalent_id_const [Nontrivial k]
    (c : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcProj (Prestack.point k))) :
      SSet.{u + 1}) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (𝟙 _) (SSet.const c : _ ⟶ (deltaUnderlying 1
      (associativeMonoidal (Prestack.qcProj (Prestack.point k))) : SSet.{u + 1})) := fun h => by
  have := Prestack.isSymmetricMonoidal_qcProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k) (Prestack.point k)
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal
    (Prestack.qcProj (Prestack.point k))).isCoCartesianFibration.1
  have := quasicategory_fibre (associativeMonoidal (Prestack.qcProj (Prestack.point k)))
    (NDelta.corolla 1)
  have hi : ∀ x, Nonempty (hoObj x ≅ hoObj c) := fun x =>
    (nonempty_hoObj_iso_of_areNaturallyEquivalent h x).map
      (· ≪≫ eqToIso (congrArg hoObj (SSet.const_app_vertex c x)))
  obtain ⟨a, b, hab⟩ := exists_isEmpty_iso_kernels (k := k)
  obtain ⟨i⟩ := hi a
  obtain ⟨j⟩ := hi b
  exact hab.false (i ≪≫ j.symm)

end FurtherTheory.IntegralKernel
