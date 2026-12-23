import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Model.DiskVertex
import Canon.Lemmas.InfinityCat.OperadicNerveSegal

/-!
# The disks over the members of a family of manifolds

The fibre over `⟨k⟩` of the finite families of manifolds of a class is the product of `k` copies of
the underlying ∞-category, by the members.  So in the disks over a family those over the identity
of the index set are the product of the disks over the members.

## Main definitions and results

* `FurtherTheory.GluedHomology.memberSlice`: the disks over one manifold.
* `FurtherTheory.GluedHomology.memberMap`: the member of a given index.
* `FurtherTheory.GluedHomology.nonempty_disksFibreIso`: the product decomposition.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat InfinityCat.OperadicNerve
open SSet.overVertex (forget idVertex)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} {P : ManifoldClass.{u} n}

variable (P) in
/-- The disks in the underlying ∞-category of the manifolds of a class. -/
abbrev disksPart : (underlying (MfldOp.proj P) : SSet.{u + 1}).Subcomplex :=
  (DiskOp P).preimage (underlying (MfldOp.proj P)).ι

/-- The slice of disks over a manifold in the underlying ∞-category. -/
abbrev memberSlice (M : Mfld P) : (SSet.overVertex (mfldVertex M)).Subcomplex :=
  (disksPart P).preimage (forget (mfldVertex M))

variable (P) in
/-- The member of index `i` of the families with `k` members. -/
def memberMap {k : ℕ} (i : Fin k) :
    (fibre (MfldOp.proj P) (NFin.pt k) : SSet.{u + 1}) ⟶
      (underlying (MfldOp.proj P) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformation (Mfld.forget P) _ k i)
    (range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) (memberTransformation_comp_proj _ _ k i)).trans
        ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (NFin.rho k i).tgt_eq)))))

/-- A simplex over `⟨k⟩` is given by its simplices of members. -/
theorem isIso_pi_lift_memberMap (k : ℕ) :
    IsIso (Pi.lift fun i : Fin k => memberMap P i) := by
  refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) (fun d z => ?_)
  · refine Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2)
      (isOver_of_mem_ofSimplex y.2) fun i => ?_)
    exact congrArg Subtype.val (h i)
  · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
      (fun i => isOver_of_mem_ofSimplex (z i).2)
    exact ⟨⟨σ, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hτ i)⟩

/-- A simplex of families consists of disks exactly when its simplices of members do. -/
theorem mem_disks_iff_memberMap {k : ℕ} {m : SimplexCategoryᵒᵖ}
    (σ : (fibre (MfldOp.proj P) (NFin.pt k) : SSet.{u + 1}).obj m) :
    σ ∈ (((MfldOp P).fullSubcomplex_o (IsDiskVertex P)).preimage
        (fibre (MfldOp.proj P) (NFin.pt k)).ι).obj m ↔
      ∀ i, (memberMap P i).app m σ ∈ (disksPart P).obj m := by
  have hc := (isOver_of_mem_ofSimplex σ.2).card
  refine ⟨fun h i v => fun _ => h (v.toOrderHom 0) _, fun h a j => ?_⟩
  exact h (Fin.cast (hc ⟨a⟩) j) (SimplexCategory.const ⦋0⦌ m.unop a) (0 : Fin 1)

variable (x : (MfldOp P) _⦋0⦌)

/-- A vertex in the fibre over its index set. -/
abbrev inFibre : (fibre (MfldOp.proj P) (NFin.pt (family x).1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨x, (vertex_mem_fibre_iff _ _ _).2 (proj_app_eq x)⟩

/-- The members of a vertex. -/
theorem memberMap_inFibre (i : Fin (family x).1) :
    (memberMap P i).app _ (inFibre x) = mfldVertex ((family x).2 i) :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- In the disks over a family those over the identity of the index set are the product of the
disks over the members. -/
theorem nonempty_disksFibreIso :
    Nonempty ((∏ᶜ fun i : Fin (family x).1 => (memberSlice ((family x).2 i) : SSet.{u + 1})) ≅
      (fibre (slicePart (MfldOp.proj P) x (IsDiskVertex P))
        (idVertex ((MfldOp.proj P).app _ x)) : SSet.{u + 1})) := by
  have := isIso_pi_lift_memberMap (P := P) (family x).1
  let G := fun i : Fin (family x).1 => memberMap P i
  let D := ((MfldOp P).fullSubcomplex_o (IsDiskVertex P)).preimage
    (fibre (MfldOp.proj P) (NFin.pt (family x).1)).ι
  have := isIso_pi_lift_sliceProj G (inFibre x) D (fun _ => disksPart P) mem_disks_iff_memberMap
  let e : ∀ i, ((disksPart P).preimage (forget ((G i).app _ (inFibre x))) : SSet.{u + 1}) ≅
      (memberSlice ((family x).2 i) : SSet.{u + 1}) := fun i =>
    eqToIso (congrArg (fun v => ((disksPart P).preimage (forget v) : SSet.{u + 1}))
      (memberMap_inFibre x i))
  exact ⟨(Pi.mapIso e).symm ≪≫
    (asIso (Pi.lift (sliceProj G (inFibre x) D (fun _ => disksPart P)
      mem_disks_iff_memberMap))).symm ≪≫
    fibreSlicePartIso (MfldOp.proj P) (IsDiskVertex P) (inFibre x) (proj_app_eq x)⟩

end FurtherTheory.GluedHomology
