import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Lemmas.CategoryTheory.FibreFunctor.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Objects with one-dimensional image under a graded fibre functor

Let a monoidal functor `ω` to vector spaces add the degrees of a grading by a group.  An object
with one-dimensional image has one degree.  If such objects of one degree are isomorphic and
with each degree its negative occurs, they are invertible for the tensor product; this is the
hypothesis of the criterion for a neutral Tannakian category.

## Main results

* `LanglandsSatake.exists_tensor_inverse_of_degrees`: invertibility.
* `LanglandsSatake.finrank_obj_bicone`: the dimension of the image of a finite biproduct.
-/

universe w v u t

open CategoryTheory MonoidalCategory Limits

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] {ω : C ⥤ ModuleCat.{w} k}
  {Λ : Type t}

/-- A line has only one degree. -/
theorem degree_unique_of_finrank_eq_one (g : ω.Grading Λ) {L : C}
    (hL : Module.finrank k (ω.obj L) = 1) {a b : Λ} (ha : g.part L a ≠ ⊥)
    (hb : g.part L b ≠ ⊥) : a = b := by
  have : _root_.Module.Finite k (ω.obj L) := Module.finite_of_finrank_eq_succ hL
  by_contra hab
  have htop : ∀ c, g.part L c ≠ ⊥ → g.part L c = ⊤ := fun c hc =>
    Submodule.eq_top_of_finrank_eq (le_antisymm ((g.part L c).finrank_le)
      (hL ▸ Submodule.one_le_finrank_iff.2 hc))
  have h := (g.independent L).pairwiseDisjoint hab
  rw [Function.onFun, htop a ha, htop b hb, disjoint_self] at h
  exact hb (eq_bot_iff.2 (h ▸ le_top))

/-- A line has a degree. -/
theorem exists_degree_of_finrank_eq_one (g : ω.Grading Λ) {L : C}
    (hL : Module.finrank k (ω.obj L) = 1) : ∃ a, g.part L a ≠ ⊥ := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have h0 : (⊤ : Submodule k (ω.obj L)) = ⊥ := by rw [← g.iSup_eq_top L]; simp [h]
  have : Subsingleton (ω.obj L) :=
    (Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top h0.symm)
  simp [Module.finrank_zero_of_subsingleton] at hL

variable [MonoidalCategory C] [ω.Monoidal]

/-- The image of a tensor product has the product of the dimensions. -/
theorem finrank_obj_tensor (A B : C) : Module.finrank k (ω.obj (A ⊗ B)) =
    Module.finrank k (ω.obj A) * Module.finrank k (ω.obj B) := by
  rw [← Module.finrank_tensorProduct]
  exact (Functor.Monoidal.μIso ω A B).toLinearEquiv.finrank_eq.symm

/-- The image of the unit is a line. -/
theorem finrank_obj_unit : Module.finrank k (ω.obj (𝟙_ C)) = 1 :=
  (Functor.Monoidal.εIso ω).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k)

/-- The unit has degree zero. -/
theorem unit_degree_ne_bot [AddMonoid Λ] (g : ω.Grading Λ) (hg : g.IsMonoidal) :
    g.part (𝟙_ C) 0 ≠ ⊥ := fun h => by
  have h0 := hg.ε_mem
  rw [h, Submodule.mem_bot] at h0
  have h1 := FibreFunctor.η_unitVector ω
  rw [FibreFunctor.unitVector, h0, map_zero] at h1
  exact zero_ne_one h1

/-- Non-zero degrees of two objects add to a non-zero degree of their tensor product. -/
theorem tensor_degree_ne_bot [AddMonoid Λ] (g : ω.Grading Λ) (hg : g.IsMonoidal) {A B : C}
    {a b : Λ} (ha : g.part A a ≠ ⊥) (hb : g.part B b ≠ ⊥) : g.part (A ⊗ B) (a + b) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  intro h
  have h0 := hg.μ_mem hx hy
  rw [h, Submodule.mem_bot] at h0
  have h1 := FibreFunctor.tensorSplit_tensorImage ω A B x y
  rw [FibreFunctor.tensorImage_apply, h0, map_zero] at h1
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx0)
  obtain ⟨f', hf'⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k y).1 hy0)
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f f')) h1
  simp only [map_zero, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply'] at h2
  exact mul_ne_zero hf hf' h2.symm

/-- **Lines are invertible** when lines of one degree are isomorphic and the degrees of lines
are closed under negatives. -/
theorem exists_tensor_inverse_of_degrees [AddGroup Λ] (g : ω.Grading Λ) (hg : g.IsMonoidal)
    (hiso : ∀ (L L' : C) (a : Λ), Module.finrank k (ω.obj L) = 1 →
      Module.finrank k (ω.obj L') = 1 → g.part L a ≠ ⊥ → g.part L' a ≠ ⊥ → Nonempty (L ≅ L'))
    (hneg : ∀ (L : C) (a : Λ), Module.finrank k (ω.obj L) = 1 → g.part L a ≠ ⊥ →
      ∃ L' : C, Module.finrank k (ω.obj L') = 1 ∧ g.part L' (-a) ≠ ⊥)
    (L : C) (hL : Module.finrank k (ω.obj L) = 1) : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C) := by
  obtain ⟨a, ha⟩ := exists_degree_of_finrank_eq_one g hL
  obtain ⟨L', hL', ha'⟩ := hneg L a hL ha
  refine ⟨L', hiso _ _ 0 ?_ finrank_obj_unit ?_ (unit_degree_ne_bot g hg)⟩
  · rw [finrank_obj_tensor, hL, hL']
  · exact add_neg_cancel a ▸ tensor_degree_ne_bot g hg ha ha'

omit [MonoidalCategory C] [ω.Monoidal] in
/-- An additive functor takes a finite biproduct to a space with the sum of the dimensions. -/
theorem finrank_obj_bicone [Preadditive C] [ω.Additive]
    [∀ A, _root_.Module.Finite k (ω.obj A)] {I : Type} [Fintype I] {B : I → C} {b : Bicone B}
    (hb : b.IsBilimit) : Module.finrank k (ω.obj b.pt) = ∑ i, Module.finrank k (ω.obj (B i)) := by
  classical
  have hid : ∀ {A : C} (x : ω.obj A), (ω.map (𝟙 A)).hom x = x := fun x => by
    rw [ω.map_id]; rfl
  have h0 : ∀ {i j : I}, i ≠ j → ∀ x : ω.obj (B i),
      (ω.map (b.π j)).hom ((ω.map (b.ι i)).hom x) = 0 := fun hij x => by
    rw [← ModuleCat.comp_apply, ← ω.map_comp, b.ι_π, dif_neg hij, ω.map_zero]; rfl
  have h1 : ∀ (i : I) (x : ω.obj (B i)),
      (ω.map (b.π i)).hom ((ω.map (b.ι i)).hom x) = x := fun i x => by
    rw [← ModuleCat.comp_apply, ← ω.map_comp, b.ι_π, dif_pos rfl, eqToHom_refl, hid]
  have htot : ∀ x : ω.obj b.pt, ∑ i, (ω.map (b.ι i)).hom ((ω.map (b.π i)).hom x) = x := fun x => by
    conv_rhs => rw [← hid x, ← IsBilimit.total hb, ω.map_sum, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    simp only [ω.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  let e : ω.obj b.pt ≃ₗ[k] ((i : I) → ω.obj (B i)) :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun i => (ω.map (b.π i)).hom)
      (∑ i, (ω.map (b.ι i)).hom ∘ₗ LinearMap.proj i)
      (LinearMap.ext fun f => funext fun j => by
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, map_sum, LinearMap.id_apply]
        rw [Finset.sum_eq_single j (fun i _ hij => h0 hij _) (by simp), h1])
      (LinearMap.ext fun x => by
        simpa only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, LinearMap.id_apply] using htot x)
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end LanglandsSatake
