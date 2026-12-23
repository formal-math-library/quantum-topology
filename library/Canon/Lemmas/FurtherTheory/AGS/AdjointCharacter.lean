import Canon.Lemmas.AGS.ModuliEndomorphisms
import Canon.Lemmas.FurtherTheory.AGS.JointlyFaithful
import Canon.Lemmas.FurtherTheory.AGS.StarOperation
import Canon.Lemmas.TensorCat.ConjSMatrix
import Canon.Lemmas.TensorCat.Unitary

/-!
# The `*` of the quantum characters

Over `ℂ`, conjugating the S-matrix passes to the dual class.  So in a category with a dagger the
adjoint of the loop coloured by a class is the loop coloured by the dual class, and the invariant
elements of an algebra that acts jointly faithfully carry a `*`, the adjoint of operators.  The
projections on a class of holonomies are self-adjoint for every `*` with `(c^a)^* = c^ā`.

## Main results

* `FurtherTheory.AGS.dagger_loopAround`: the adjoint of a loop.
* `FurtherTheory.AGS.exists_starOperation`: the `*` of the invariant elements of an algebra that
  acts jointly faithfully.
* `FurtherTheory.AGS.star_characterProjection`: the projections are self-adjoint.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open CategoryTheory.Semisimple
open _root_.AGS

namespace FurtherTheory.AGS

/-- The invariant elements of an algebra that acts jointly faithfully are all families of operators. -/
theorem IsJointlyFaithful.invariantOperator {C : Type*} [Category C] [MonoidalCategory C]
    {ι : Type*} {A : C} {W : ι → C} {act : ∀ i, A ⊗ W i ⟶ W i} (h : IsJointlyFaithful act) :
    Function.Bijective fun x i => invariantOperator (act i) x :=
  Function.Bijective.comp (g := fun (f : ∀ i, 𝟙_ C ⊗ W i ⟶ W i) i => (λ_ (W i)).inv ≫ f i)
    ⟨fun _ _ e => funext fun i => (cancel_epi (λ_ (W i)).inv).1 (congrFun e i),
      fun y => ⟨fun i => (λ_ (W i)).hom ≫ y i, funext fun _ => Iso.inv_hom_id_assoc _ _⟩⟩
    (h (𝟙_ C))

section Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The adjoints of the maps of a decomposition into summands decompose the object too. -/
def daggerDecomposition {I : Type*} {S : I → C} {W : C} (D : Decomposition S W) :
    Decomposition S W where
  n := D.n
  idx := D.idx
  ι j := dagger (D.π j)
  π j := dagger (D.ι j)
  ι_π j := by rw [← dagger_comp, D.ι_π, dagger_id]
  ι_π_ne j j' h := by rw [← dagger_comp, D.ι_π_ne j' j h.symm, map_zero]
  total := by
    rw [← dagger_id, ← D.total, map_sum]
    exact Finset.sum_congr rfl fun j _ => (dagger_comp _ _).symm

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The adjoint of the loop of a class is the loop of the dual class.** -/
theorem dagger_loopAround (h : IsPremodular ℂ θ) (a : TensorCat.SimpleClass C) (W : C) :
    dagger (loopAround θ a.out W) = loopAround θ (SimpleClass.dual ℂ a).out W := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ (C := C) W
  rw [loopAround_eq_sum (k := ℂ) h.2.1 D,
    loopAround_eq_sum (k := ℂ) h.2.1 (daggerDecomposition D), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dagger_smul, dagger_comp, map_div₀, h.conj_sMatrix, h.conj_ribbonScalarDim]
  rfl

omit [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [Fintype (TensorCat.SimpleClass C)] in
/-- **The `*` of the invariant elements.** When the algebra `A` acts jointly faithfully on the objects
`W i`, its invariant elements carry a `*` for which two elements are adjoint when their operators
are. -/
theorem exists_starOperation {ι : Type*} {A : C} [MonObj A] {W : ι → C}
    {act : ∀ i, A ⊗ W i ⟶ W i}
    (hmul : ∀ i, μ[A] ▷ W i ≫ act i = (α_ A A (W i)).hom ≫ A ◁ act i ≫ act i)
    (hact : IsJointlyFaithful act) :
    ∃ s : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A), IsStarOperation ℂ s ∧ ∀ {x y}, s x = y ↔
      ∀ i, invariantOperator (act i) y = dagger (invariantOperator (act i) x) := by
  let T : ∀ i, (𝟙_ C ⟶ A) →ₗ[ℂ] (W i ⟶ W i) :=
    fun i => IsLinearMap.mk' _ (isLinearMap_invariantOperator (act i))
  have hT : ∀ {x y}, (∀ i, T i x = T i y) → x = y := fun h => hact.invariantOperator.1 (funext h)
  have hTm : ∀ x y i, T i (invariantMul x y) = T i y ≫ T i x :=
    fun x y i => invariantOperator_invariantMul (act i) (hmul i) x y
  choose s hs using fun x => hact.invariantOperator.2 fun i => dagger (T i x)
  have hs' : ∀ x i, T i (s x) = dagger (T i x) := fun x i => congrFun (hs x) i
  refine ⟨s, ⟨fun x y => hT fun i => ?_, fun a x => hT fun i => ?_, fun x => hT fun i => ?_,
    fun x y => hT fun i => ?_⟩, fun {x y} => ⟨fun h i => ?_, fun h => hT fun i => ?_⟩⟩
  · rw [hs', map_add, map_add, map_add, hs', hs']
  · rw [hs', (T i).map_smul, (T i).map_smul, dagger_smul, hs']
    rfl
  · rw [hs', hs', dagger_dagger]
  · rw [hs', hTm, dagger_comp, hTm, hs', hs']
  · rw [← h]
    exact hs' x i
  · rw [hs']
    exact (h i).symm

end Dagger

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)]
  {θ : 𝟭 C ≅ 𝟭 C} {A : C}

/-- The dimension of a pre-modular category over `ℂ` is real. -/
theorem star_premodularDim (h : IsPremodular ℂ θ) :
    star (premodularDim ℂ θ) = premodularDim ℂ θ := by
  rw [premodularDim, if_pos h, premodularDimAux, finsum_eq_sum_of_fintype, star_sum]
  exact Finset.sum_congr rfl fun a _ => (star_pow _ _).trans
    (congrArg (· ^ 2) (h.conj_ribbonScalarDim a))

/-- **The projections are self-adjoint** for every conjugate-linear `s` that carries the q-traces
of the monodromy to those at the dual classes, as the `*` of the source does: `(χ^a)^* = χ^a`. -/
theorem star_characterProjection [IsFusion ℂ C] (h : IsPremodular ℂ θ) (M : Monodromy A)
    {s : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A)} (hadd : ∀ x y, s (x + y) = s x + s y)
    (hsmul : ∀ (a : ℂ) x, s (a • x) = star a • s x)
    (hs : ∀ a : TensorCat.SimpleClass C,
      s (quantumTrace θ M a.out) = quantumTrace θ M (SimpleClass.dual ℂ a).out)
    (a : TensorCat.SimpleClass C) :
    s (DefectTQFT.characterProjection ℂ θ M a) = DefectTQFT.characterProjection ℂ θ M a := by
  let S : (𝟙_ C ⟶ A) →+ (𝟙_ C ⟶ A) := AddMonoidHom.mk' s hadd
  have hS : ∀ x, s x = S x := fun _ => rfl
  have hp : ∀ b : TensorCat.SimpleClass C, endScalar ℂ (sPairing θ a.out ((b.out)ᘁ : C)) =
      sMatrix ℂ θ a (SimpleClass.dual ℂ b) := fun b => by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso ℂ b ((b.out)ᘁ : C)
    rw [sMatrix, sPairing_congr θ (Iso.refl _) j]
  simp only [DefectTQFT.characterProjection, finsum_eq_sum_of_fintype, hp]
  rw [hsmul, hsmul, star_inv₀, star_premodularDim h,
    show star (ribbonScalarDim ℂ θ a.out) = _ from h.conj_ribbonScalarDim a, hS, map_sum]
  congr 2
  refine Fintype.sum_equiv (SimpleClass.dual_involutive ℂ).toPerm _ _ fun b => ?_
  rw [← hS, hsmul, hs, show star (sMatrix ℂ θ a _) = _ from h.conj_sMatrix a _]
  rfl

/-- The same for the projection on trivial holonomy. -/
theorem star_traceProjection [IsFusion ℂ C] (h : IsPremodular ℂ θ) (M : Monodromy A)
    {s : (𝟙_ C ⟶ A) → (𝟙_ C ⟶ A)} (hadd : ∀ x y, s (x + y) = s x + s y)
    (hsmul : ∀ (a : ℂ) x, s (a • x) = star a • s x)
    (hs : ∀ a : TensorCat.SimpleClass C,
      s (quantumTrace θ M a.out) = quantumTrace θ M (SimpleClass.dual ℂ a).out) :
    s (traceProjection ℂ θ M) = traceProjection ℂ θ M := by
  let S : (𝟙_ C ⟶ A) →+ (𝟙_ C ⟶ A) := AddMonoidHom.mk' s hadd
  have hS : ∀ x, s x = S x := fun _ => rfl
  simp only [traceProjection, finsum_eq_sum_of_fintype]
  rw [hsmul, star_inv₀, star_premodularDim h, hS, map_sum]
  refine congrArg _ (Fintype.sum_equiv (SimpleClass.dual_involutive ℂ).toPerm _ _ fun a => ?_)
  rw [← hS, hsmul, hs, show star (ribbonScalarDim ℂ θ a.out) = _ from h.conj_ribbonScalarDim a,
    ← h.2.ribbonScalarDim_dual_out ℂ a]
  rfl

end FurtherTheory.AGS
