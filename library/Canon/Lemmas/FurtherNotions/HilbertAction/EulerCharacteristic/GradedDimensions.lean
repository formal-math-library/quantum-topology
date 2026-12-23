/-
The characters of finitely generated graded modules.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.SeriesValues
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedCharacter

/-!
# The characters of graded modules

The dimensions of the parts of a finitely generated graded module are the coefficients of a rational
function.

## Main results

* `Supplements.GradedModule.exists_hasCharacter`: the character has a value.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.GradedModule

open Degree HilbertKTheory

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] {𝒜 : ℤ × ℤ → Submodule k R}
  [GradedAlgebra 𝒜] {V W : Degree 𝒜 ⥤ ModuleCat.{0} k}

/-- The dimensions of the parts of a graded module. -/
def dimension (V : Degree 𝒜 ⥤ ModuleCat.{0} k) (w : ℤ × ℤ) : ℤ := Module.finrank k (V.obj ⟨w⟩)

/-- The parts of a finitely generated graded module have finite dimension. -/
theorem IsFinite.finite_obj (hV : IsFinite V) (h𝒜 : ∀ w, Module.Finite k (𝒜 w)) (v : Degree 𝒜) :
    Module.Finite k (V.obj v) := by
  obtain ⟨n, w, x, hx⟩ := hV.finite
  let φ : (∀ i, 𝒜 (v.val - (w i).val)) →ₗ[k] V.obj v :=
    { toFun := fun f => ∑ i, V.map (hom (f i).1 (f i).2) (x i)
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hV.map_add rfl (x i)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => hV.map_smul rfl (x i) }
  refine Module.Finite.of_surjective φ fun y => ?_
  obtain ⟨f, rfl⟩ := hx v y
  exact ⟨fun i => ⟨elt (f i), elt_mem (f i)⟩, rfl⟩

/-- The dimensions of the kernel and the cokernel of a map. -/
theorem dimension_cokernel_sub_dimension_kernel (φ : V ⟶ W) (w : ℤ × ℤ)
    [Module.Finite k (V.obj ⟨w⟩)] [Module.Finite k (W.obj ⟨w⟩)] :
    dimension (cokernel φ) w - dimension (kernel φ) w = dimension W w - dimension V w := by
  have hK := LinearMap.finrank_range_add_finrank_ker (φ.app ⟨w⟩).hom
  have hC := LinearMap.finrank_range_add_finrank_ker ((cokernel.π φ).app ⟨w⟩).hom
  have e1 : LinearMap.ker (φ.app ⟨w⟩).hom = LinearMap.range ((kernel.ι φ).app ⟨w⟩).hom :=
    (((exact_kernel φ).map ((evaluation _ _).obj ⟨w⟩)).moduleCat_range_eq_ker).symm
  have e2 : LinearMap.ker ((cokernel.π φ).app ⟨w⟩).hom = LinearMap.range (φ.app ⟨w⟩).hom :=
    (((exact_cokernel φ).map ((evaluation _ _).obj ⟨w⟩)).moduleCat_range_eq_ker).symm
  rw [e1, LinearMap.finrank_range_of_inj (injective_app (kernel.ι φ) _)] at hK
  rw [e2, LinearMap.range_eq_top.2 (surjective_app (cokernel.π φ) _), finrank_top] at hC
  rw [dimension, dimension, dimension, dimension, ← hC, ← hK]
  push_cast
  ring

variable {K : Type*} [Field K] {q t : K}

/-- The character of a graded module has a value if those of the kernel and the cokernel of the
multiplication with an element have one. -/
theorem hasCharacter_of_mul (hq : q ≠ 0) (ht : t ≠ 0) [∀ v, Module.Finite k (V.obj v)] {x : R}
    {χ : ℤ × ℤ} (hx : x ∈ 𝒜 χ) (hχ : q ^ χ.1 * t ^ χ.2 ≠ 1) {a b : K}
    (ha : HasCharacter q t (dimension (kernel (mul V hx))) a)
    (hb : HasCharacter q t (dimension (cokernel (mul V hx))) b) :
    ∃ c, HasCharacter q t (dimension V) c := by
  have (v : Degree 𝒜) : Module.Finite k ((up χ ⋙ V).obj v) :=
    inferInstanceAs (Module.Finite k (V.obj ((up χ).obj v)))
  have h1 : mulSeries (1 - .single χ 1) (dimension V) = mulSeries (.single χ 1)
      (dimension (cokernel (mul V hx)) + (-1 : ℤ) • dimension (kernel (mul V hx))) := by
    funext w
    have h2 := dimension_cokernel_sub_dimension_kernel (mul V hx) (w - χ)
    have h3 : dimension (up χ ⋙ V) (w - χ) = dimension V w :=
      congrArg (dimension V) (sub_add_cancel w χ)
    rw [h3] at h2
    rw [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply, mulSeries_single, mulSeries_single,
      Pi.add_apply, Pi.smul_apply, Module.End.one_apply, one_mul, one_mul, ← h2]
    simp [sub_eq_add_neg]
  refine ⟨_, .of_mulSeries hq ht (D := 1 - .single χ 1) ?_
    (h1 ▸ (hb.add hq ht (ha.smul (-1))).mulSeries hq ht (.single χ 1))⟩
  rw [map_sub, AddMonoidAlgebra.one_def, laurentValue_single, laurentValue_single]
  simp only [Int.cast_one, Prod.fst_zero, Prod.snd_zero, neg_zero, zpow_zero, one_mul, zpow_neg,
    ← mul_inv, sub_ne_zero]
  exact fun h => hχ (inv_eq_one.1 h.symm)

/-- **The character of a finitely generated graded module has a value.** -/
theorem exists_hasCharacter [IsNoetherianRing R] (h𝒜 : ∀ w, Module.Finite k (𝒜 w)) (hq : q ≠ 0)
    (ht : t ≠ 0) {ε : R →ₐ[k] k} (s : Finset R) (T : Set R) (hgen : Algebra.adjoin k (s ∪ T) = ⊤)
    (hs : ∀ x ∈ (s ∪ T : Set R), ε x = 0 ∧ ∃ χ, x ∈ 𝒜 χ ∧ q ^ χ.1 * t ^ χ.2 ≠ 1)
    (hV : IsKilled T V) : ∃ c, HasCharacter q t (dimension V) c := by
  classical
  induction s using Finset.induction_on generalizing T V with
  | empty =>
    rw [Finset.coe_empty, Set.empty_union] at hgen hs
    obtain ⟨-, h⟩ := exists_finite_support hgen
      (fun x hx => ⟨(hs x hx).2.imp fun _ h => h.1, (hs x hx).1⟩) hV
    have h1 : (dimension V).support.Finite := h.subset fun w hw hsub => hw <| by
      rw [dimension, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    exact ⟨_, .of_finsupp (.ofCoeff (.ofSupportFinite _ h1))⟩
  | insert x s _ ih =>
    have h1 : ((insert x s : Finset R) : Set R) ∪ T = (s : Set R) ∪ insert x T := by
      rw [Finset.coe_insert, Set.insert_union, Set.union_insert]
    rw [h1] at hgen hs
    obtain ⟨-, χ, hx, hχ⟩ := hs x (Or.inr (Set.mem_insert x T))
    obtain ⟨a, ha⟩ := ih (insert x T) hgen hs (isKilled_kernel hV hx)
    obtain ⟨b, hb⟩ := ih (insert x T) hgen hs (isKilled_cokernel hV hx)
    have := hV.1.finite_obj h𝒜
    exact hasCharacter_of_mul hq ht hx hχ ha hb

end Supplements.GradedModule

end
