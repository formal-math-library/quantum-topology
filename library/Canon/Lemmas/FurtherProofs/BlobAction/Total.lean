/-
The total complex of a simplicial complex of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The total complex of a simplicial complex of modules

## Main definitions

* `FurtherProofs.BlobAction.total M`: the total complex of `M`.
* `FurtherProofs.BlobAction.incl M q s n`: the inclusion of the part of bidegree `(q, s)`.
* `FurtherProofs.BlobAction.mapTotal f`: the map of total complexes of a map of simplicial
  complexes.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace FurtherProofs.BlobAction

variable {R : Type u} [CommRing R] (M : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ))

/-- The bicomplex of a simplicial complex: simplicial degree, then internal degree. -/
abbrev faceBicomplex :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj M

/-- The total complex of a simplicial complex. -/
def total : ChainComplex (ModuleCat.{u} R) ℕ :=
  (faceBicomplex M).total (ComplexShape.down ℕ)

/-- The inclusion of the part of bidegree `(q, s)`, zero outside the degree `q + s`. -/
def incl (q s n : ℕ) : (M _⦋q⦌).X s →ₗ[R] (total M).X n :=
  ((faceBicomplex M).ιTotalOrZero (ComplexShape.down ℕ) q s n).hom

theorem incl_eq_zero {q s n : ℕ} (h : q + s ≠ n) : incl M q s n = 0 :=
  congrArg ModuleCat.Hom.hom ((faceBicomplex M).ιTotalOrZero_eq_zero _ q s n h)

variable {M}

/-- Linear maps out of the total complex agree if they do on each part. -/
theorem total_ext {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    {f g : (total M).X n →ₗ[R] A}
    (h : ∀ q s, q + s = n → ∀ y, f (incl M q s n y) = g (incl M q s n y)) : f = g := by
  have key : ModuleCat.ofHom f = ModuleCat.ofHom g :=
    HomologicalComplex₂.total.hom_ext _ fun q s hq => ModuleCat.hom_ext (LinearMap.ext fun y => by
      have e := (faceBicomplex M).ιTotalOrZero_eq (ComplexShape.down ℕ) q s n hq
      have := h q s hq y
      unfold incl at this
      rw [e] at this
      exact this)
  exact congrArg ModuleCat.Hom.hom key

/-- The linear map out of the total complex with given parts. -/
def totalLift {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    (f : ∀ q s, (M _⦋q⦌).X s →ₗ[R] A) : (total M).X n →ₗ[R] A :=
  ((faceBicomplex M).totalDesc (c₁₂ := ComplexShape.down ℕ) (A := ModuleCat.of R A)
    fun q s _ => ModuleCat.ofHom (f q s)).hom

theorem totalLift_incl {n : ℕ} {A : Type u} [AddCommGroup A] [Module R A]
    (f : ∀ q s, (M _⦋q⦌).X s →ₗ[R] A) {q s : ℕ} (h : q + s = n) (y : (M _⦋q⦌).X s) :
    totalLift f (incl M q s n y) = f q s y := by
  unfold incl
  rw [(faceBicomplex M).ιTotalOrZero_eq (ComplexShape.down ℕ) q s n h]
  exact congr(ModuleCat.Hom.hom $((faceBicomplex M).ι_totalDesc (c₁₂ := ComplexShape.down ℕ)
    (A := ModuleCat.of R A) (fun q s _ => ModuleCat.ofHom (f q s)) q s h) y)

/-- The alternating sum of the faces, zero in simplicial degree zero. -/
def faceSum (M : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)) (q s : ℕ) :
    (M _⦋q⦌).X s →ₗ[R] (M _⦋q - 1⦌).X s :=
  (((faceBicomplex M).d q (q - 1)).f s).hom

theorem faceSum_succ (q s : ℕ) (y : (M _⦋q + 1⦌).X s) :
    faceSum M (q + 1) s y = ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • ((M.δ i).f s).hom y := by
  have e : (faceBicomplex M).d (q + 1) q =
      ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • M.δ i :=
    AlgebraicTopology.alternatingFaceMapComplex_obj_d M q
  let φ : (M _⦋q + 1⦌ ⟶ M _⦋q⦌) →+ (M _⦋q⦌).X s :=
    AddMonoidHom.mk' (fun f => (f.f s).hom y) fun _ _ => rfl
  refine (congrArg φ e).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_zsmul φ _ _

/-- The differential of the total complex on one part. -/
theorem d_incl (q s n : ℕ) (y : (M _⦋q⦌).X s) (h : q + s = n + 1) :
    ((total M).d (n + 1) n).hom (incl M q s (n + 1) y) =
      incl M (q - 1) s n (faceSum M q s y) +
        (-1 : R) ^ q • incl M q (s - 1) n (((M _⦋q⦌).d s (s - 1)).hom y) := by
  have e := (faceBicomplex M).ιTotalOrZero_eq (ComplexShape.down ℕ) q s (n + 1) h
  have key : (faceBicomplex M).ιTotal (ComplexShape.down ℕ) q s (n + 1) h ≫
      (total M).d (n + 1) n =
      ((faceBicomplex M).d q (q - 1)).f s ≫
          (faceBicomplex M).ιTotalOrZero (ComplexShape.down ℕ) (q - 1) s n +
        ((-1 : ℤ) ^ q) • (((faceBicomplex M).X q).d s (s - 1) ≫
          (faceBicomplex M).ιTotalOrZero (ComplexShape.down ℕ) q (s - 1) n) := by
    refine (Preadditive.comp_add _ _ _ _ ((faceBicomplex M).D₁ (ComplexShape.down ℕ) (n + 1) n)
      ((faceBicomplex M).D₂ (ComplexShape.down ℕ) (n + 1) n)).trans ?_
    rw [HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    congr 1
    · rcases q with _ | q
      · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp),
          (faceBicomplex M).shape 0 (0 - 1) (by simp)]
        simp
      · rw [HomologicalComplex₂.d₁_eq' _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl)]
        exact one_smul _ _
    · rcases s with _ | s
      · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp),
          ((faceBicomplex M).X q).shape 0 (0 - 1) (by simp)]
        simp
      · rw [HomologicalComplex₂.d₂_eq' _ _ _ (show (ComplexShape.down ℕ).Rel (s + 1) s from rfl)]
        show ((-1 : ℤˣ) ^ q) • _ = _
        rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
        rfl
  unfold incl
  rw [e]
  refine congr(ModuleCat.Hom.hom $key y).trans ?_
  rw [ModuleCat.hom_add, ModuleCat.hom_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- The map of total complexes of a map of simplicial complexes. -/
def mapTotal {M' : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)} (f : M ⟶ M') :
    total M ⟶ total M' :=
  HomologicalComplex₂.total.map ((AlgebraicTopology.alternatingFaceMapComplex _).map f) _

theorem mapTotal_incl {M' : SimplicialObject (ChainComplex (ModuleCat.{u} R) ℕ)} (f : M ⟶ M')
    (q s n : ℕ) (y : (M _⦋q⦌).X s) :
    ((mapTotal f).f n).hom (incl M q s n y) =
      incl M' q s n (((f.app (op ⦋q⦌)).f s).hom y) :=
  congr(ModuleCat.Hom.hom $(HomologicalComplex₂.ιTotalOrZero_map _ _
    ((AlgebraicTopology.alternatingFaceMapComplex _).map f) (ComplexShape.down ℕ) q s n) y)

end FurtherProofs.BlobAction

end
