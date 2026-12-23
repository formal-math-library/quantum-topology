import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.Restriction
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Cokernels of morphisms of graded modules and projective objects

The quotient of a graded module by the image of a morphism of graded modules is graded by the
images of the homogeneous components. It follows that, in a full subcategory of graded modules
that contains these quotients, the epimorphisms are the surjective morphisms, and that the
projective objects of the category of finitely generated graded modules are the finitely
generated graded modules that are projective as modules over the ring.

* `GradedModule.isInternal_quotientDeg`: the quotient of an internal direct sum by a submodule
  that is stable under the components is the internal direct sum of the images of the summands.
* `GradedModuleCatB.cokernelObj f`, `GradedModuleCatB.cokernelπ f`: the quotient of the target
  of `f` by the image of `f`, and the quotient map.
* `GradedModuleCatB.epi_iff_surjective`: epimorphisms in a full subcategory closed under these
  quotients are the surjective morphisms.
* `GradedModuleCatB.projective_iff_of_forall_iff_finite`: the projective objects of the
  category of finitely generated graded modules.
-/

universe u w

open CategoryTheory DirectSum

namespace GradedModule

section Quotient

variable {A : Type*} [Ring A] {X : Type*} [AddCommGroup X] [Module A X] {𝒳 : ℤ → AddSubgroup X}
  (h𝒳 : IsInternal 𝒳) (S : Submodule A X)

/-- The image in the quotient by a submodule of the summand of index `n`. -/
def quotientDeg (𝒳 : ℤ → AddSubgroup X) (n : ℤ) : AddSubgroup (X ⧸ S) :=
  (𝒳 n).map S.mkQ.toAddMonoidHom

variable (hS : ∀ n, ∀ x ∈ S, component h𝒳 n x ∈ S)

/-- The component of degree `n` of an element of the quotient of an internal direct sum by a
submodule that is stable under the components, as an additive map. -/
noncomputable def quotientComponent (n : ℤ) : X ⧸ S →+ X ⧸ S :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ S).toLinearMap ∘ₗ
    Submodule.mapQ (S.restrictScalars ℤ) (S.restrictScalars ℤ)
      (component h𝒳 n).toIntLinearMap (fun t ht => hS n t ht) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℤ S).symm.toLinearMap).toAddMonoidHom

include h𝒳 hS in
/-- The quotient of an internal direct sum by a submodule that is stable under the components
is the internal direct sum of the images of the summands. -/
theorem isInternal_quotientDeg : IsInternal (quotientDeg S 𝒳) := by
  classical
  refine IdemModule.isInternal_of_proj _ (quotientComponent h𝒳 S hS) (fun n y => ?_) ?_ ?_
    (fun y => ?_)
  · induction y using Submodule.Quotient.induction_on with
    | H x => exact ⟨component h𝒳 n x, component_mem h𝒳 n x, rfl⟩
  · rintro n _ ⟨x, hx, rfl⟩
    exact congrArg Submodule.Quotient.mk (component_of_mem h𝒳 hx)
  · rintro i j hij _ ⟨x, hx, rfl⟩
    exact (congrArg Submodule.Quotient.mk (component_of_mem_ne h𝒳 hx hij)).trans
      (Submodule.Quotient.mk_zero S)
  · induction y using Submodule.Quotient.induction_on with
    | H x =>
      obtain ⟨s, hs⟩ := exists_sum_component h𝒳 x
      refine ⟨s, ?_⟩
      have h1 : ∀ n ∈ s, quotientComponent h𝒳 S hS n (Submodule.Quotient.mk x) =
          S.mkQ (component h𝒳 n x) := fun n _ => rfl
      rw [Finset.sum_congr rfl h1, ← map_sum, hs]
      rfl

end Quotient

end GradedModule

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

section Cokernel

variable {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)

/-- The image of a morphism of graded modules is stable under the homogeneous components. -/
theorem component_mem_range (n : ℤ) (y : N) (hy : y ∈ LinearMap.range f.1) :
    GradedModule.component N.isInternal n y ∈ LinearMap.range f.1 := by
  obtain ⟨x, rfl⟩ := hy
  induction x using GradedModule.induction_of_isInternal M.isInternal with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | homogeneous l x hx =>
    by_cases h : l = n
    · subst h
      rw [GradedModule.component_of_mem N.isInternal (hom_mem_deg f hx)]
      exact ⟨x, rfl⟩
    · rw [GradedModule.component_of_mem_ne N.isInternal (hom_mem_deg f hx) h]
      exact zero_mem _
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- The cokernel of a morphism `f : M ⟶ N` of graded modules: the quotient of `N` by the image
of `f`, whose component of degree `n` is the image of the component of degree `n` of `N`. -/
noncomputable def cokernelObj : GradedModuleCatB 𝒜 where
  carrier := N ⧸ LinearMap.range f.1
  deg := GradedModule.quotientDeg (LinearMap.range f.1) N.deg
  isInternal := GradedModule.isInternal_quotientDeg N.isInternal (LinearMap.range f.1)
    (component_mem_range f)
  smul_mem := by
    rintro i j a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, N.smul_mem ha hx, rfl⟩

/-- The quotient map from the target of a morphism onto its cokernel. -/
noncomputable def cokernelπ : N ⟶ cokernelObj f :=
  ofLinearMap (LinearMap.range f.1).mkQ fun _ x hx => ⟨x, hx, rfl⟩

/-- The quotient map onto the cokernel sends an element to `0` exactly when it lies in the
image. -/
theorem cokernelπ_apply_eq_zero_iff (y : N) :
    (cokernelπ f).1 y = 0 ↔ y ∈ LinearMap.range f.1 :=
  Submodule.Quotient.mk_eq_zero _

/-- The cokernel of a morphism into a finitely generated module is finitely generated. -/
theorem finite_cokernelObj [Module.Finite A N] : Module.Finite A (cokernelObj f) :=
  Module.Finite.of_surjective (LinearMap.range f.1).mkQ (Submodule.mkQ_surjective _)

end Cokernel

section Epi

variable {P : ObjectProperty (GradedModuleCatB 𝒜)}

/-- A surjective morphism in a full subcategory of graded modules is an epimorphism. -/
theorem epi_of_surjective {X Y : P.FullSubcategory} (f : X ⟶ Y)
    (hf : Function.Surjective f.hom.1) : Epi f :=
  ⟨fun g h hgh => ObjectProperty.hom_ext _ (hom_ext_apply fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun t : X ⟶ _ => t.hom.1 x) hgh)⟩

/-- An epimorphism in a full subcategory of graded modules that contains the cokernels of its
morphisms is surjective. -/
theorem surjective_of_epi
    (hP : ∀ {M N : GradedModuleCatB 𝒜} (f : M ⟶ N), P N → P (cokernelObj f))
    {X Y : P.FullSubcategory} (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom.1 := by
  let C : P.FullSubcategory := ⟨cokernelObj f.hom, hP f.hom Y.2⟩
  have h : (ObjectProperty.homMk (cokernelπ f.hom) : Y ⟶ C) = ObjectProperty.homMk 0 := by
    rw [← cancel_epi f]
    refine ObjectProperty.hom_ext _ (hom_ext_apply fun x => ?_)
    exact (cokernelπ_apply_eq_zero_iff f.hom _).2 ⟨x, rfl⟩
  intro y
  exact (cokernelπ_apply_eq_zero_iff f.hom y).1 (congrArg (fun t : Y ⟶ C => t.hom.1 y) h)

/-- In a full subcategory of graded modules that contains the cokernels of its morphisms, the
epimorphisms are the surjective morphisms. -/
theorem epi_iff_surjective
    (hP : ∀ {M N : GradedModuleCatB 𝒜} (f : M ⟶ N), P N → P (cokernelObj f))
    {X Y : P.FullSubcategory} (f : X ⟶ Y) : Epi f ↔ Function.Surjective f.hom.1 :=
  ⟨fun _ => surjective_of_epi hP f, epi_of_surjective f⟩

/-- The projective objects of the category of finitely generated graded modules are the
finitely generated graded modules that are projective as modules over the ring. -/
theorem projective_iff_of_forall_iff_finite (hP : ∀ M, P M ↔ Module.Finite A M)
    (X : P.FullSubcategory) : Projective X ↔ Module.Projective A X.obj := by
  have hfin : Module.Finite A X.obj := (hP _).1 X.2
  have hcok : ∀ {M N : GradedModuleCatB 𝒜} (f : M ⟶ N), P N → P (cokernelObj f) :=
    fun f hN => (hP _).2 (by
      have := (hP _).1 hN
      exact finite_cokernelObj f)
  constructor
  · intro hX
    refine (isFGProjective_of_exists_section X.obj fun M hM g hg => ?_).2
    let M' : P.FullSubcategory := ⟨M, (hP M).2 hM⟩
    have : Epi (ObjectProperty.homMk g : M' ⟶ X) := epi_of_surjective _ hg
    obtain ⟨s, hs⟩ := hX.factors (𝟙 X) (ObjectProperty.homMk g : M' ⟶ X)
    exact ⟨s.hom, congrArg (fun t : X ⟶ X => t.hom) hs⟩
  · intro hX
    refine ⟨fun {E Y} f e _ => ?_⟩
    obtain ⟨h, hh⟩ := exists_lift_of_isFGProjective ⟨hfin, hX⟩ e.hom f.hom
      (surjective_of_epi hcok e)
    exact ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ hh⟩

end Epi

end GradedModuleCatB
