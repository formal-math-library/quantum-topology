import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.Free
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Graded modules have enough projectives

The free graded modules are projective, and every graded module is a quotient of one. So `Ext`
groups of graded modules, for the maps that preserve the degree, exist and are small. A short
complex of graded modules is exact if and only if every element that the second map kills is in the
image of the first.

## Main definitions

* `GradedModuleCatB.freeOn 𝒜 d`: the free graded module on homogeneous generators.
* `GradedModuleCatB.freeOnLift`: the morphism with given homogeneous values at the generators.

## Main results

* `GradedModuleCatB.enoughProjectives`, `GradedModuleCatB.hasExt`.
* `GradedModuleCatB.projective_free`: the free graded modules on finitely many generators are
  projective.
* `GradedModuleCatB.exact_iff`: exactness by elements.
-/

universe u w

open CategoryTheory CategoryTheory.Limits DirectSum

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-! ### Exactness by elements -/

section Exact

variable {M N : GradedModuleCatB 𝒜} (f : M ⟶ N)

/-- A surjective morphism of graded modules is an epimorphism. -/
theorem epi_of_surjective_val (hf : Function.Surjective f.1) : Epi f :=
  ⟨fun _ _ h => hom_ext_apply fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun t : M ⟶ _ => t.1 x) h⟩

/-- The epimorphisms of graded modules are the surjective morphisms. -/
theorem epi_iff_surjective_val : Epi f ↔ Function.Surjective f.1 :=
  ⟨fun _ => surjective_of_epi_hom f, epi_of_surjective_val f⟩

/-- An injective morphism of graded modules is a monomorphism. -/
theorem mono_of_injective_val (hf : Function.Injective f.1) : Mono f :=
  ⟨fun _ _ h => hom_ext_apply fun x => hf (congrArg (fun t : _ ⟶ N => t.1 x) h)⟩

/-- A short complex of graded modules is exact if and only if every element that the second map
kills is in the image of the first. -/
theorem exact_iff (S : ShortComplex (GradedModuleCatB 𝒜)) :
    S.Exact ↔ ∀ x, S.g.1 x = 0 → ∃ y, S.f.1 y = x := by
  let l : S.X₁ ⟶ kernelObj S.g :=
    ofLinearMap (S.f.1.codRestrict _ fun y => congrArg (fun t : S.X₁ ⟶ S.X₃ => t.1 y) S.zero)
      fun n y hy => S.f.2 n y hy
  have hl : l ≫ kernelι S.g = S.f := rfl
  have h : S.Exact ↔ Epi l := by
    rw [S.exact_iff_epi_kernel_lift]
    let e := (kernelIsKernel S.g).conePointUniqueUpToIso (kernelIsLimit S.g)
    have he : e.hom ≫ kernelι S.g = kernel.ι S.g :=
      (kernelIsKernel S.g).conePointUniqueUpToIso_hom_comp (kernelIsLimit S.g)
        WalkingParallelPair.zero
    have h1 : kernel.lift S.g S.f S.zero ≫ e.hom = l := by
      have : Mono (kernelι S.g) := mono_of_injective_val _ Subtype.val_injective
      rw [← cancel_mono (kernelι S.g), Category.assoc, he, kernel.lift_ι, hl]
    rw [← h1, epi_comp_iff_of_isIso]
  rw [h, epi_iff_surjective_val]
  refine ⟨fun hs x hx => ?_, fun hs x => ?_⟩
  · obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · obtain ⟨y, hy⟩ := hs x.1 x.2
    exact ⟨y, Subtype.ext hy⟩

end Exact

/-! ### Free modules on any set of generators -/

section FreeOn

variable (𝒜) {X : Type u} (d : X → ℤ)

/-- The finitely supported functions `X → A` that are homogeneous of degree `n` for the degrees `d`
of the generators: those whose value at each `x` is homogeneous of degree `n - d x`. -/
def freeOnDeg (n : ℤ) : AddSubgroup (X →₀ A) where
  carrier := {f | ∀ x, f x ∈ 𝒜 (n - d x)}
  add_mem' hf hg x := add_mem (hf x) (hg x)
  zero_mem' _ := zero_mem _
  neg_mem' hf x := neg_mem (hf x)

/-- The component of degree `n` of a finitely supported function. -/
noncomputable def freeOnProj (n : ℤ) : (X →₀ A) →+ (X →₀ A) where
  toFun f := Finsupp.onFinset f.support (fun x => GradedRing.proj 𝒜 (n - d x) (f x)) fun x hx =>
    Finsupp.mem_support_iff.2 fun h => hx (by rw [h, map_zero])
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

/-- The value of the component of degree `n`. -/
theorem freeOnProj_apply (n : ℤ) (f : X →₀ A) (x : X) :
    freeOnProj 𝒜 d n f x = GradedRing.proj 𝒜 (n - d x) (f x) :=
  rfl

/-- The homogeneous components of the finitely supported functions form an internal direct sum. -/
theorem isInternal_freeOnDeg : IsInternal (freeOnDeg 𝒜 d) := by
  classical
  refine IdemModule.isInternal_of_proj _ (freeOnProj 𝒜 d) (fun n f x => ?_) (fun n f hf => ?_)
    (fun i j hij f hf => ?_) fun f => ?_
  · exact SetLike.coe_mem _
  · exact Finsupp.ext fun x => decompose_of_mem_same 𝒜 (hf x)
  · exact Finsupp.ext fun x => decompose_of_mem_ne 𝒜 (hf x) fun h => hij (by lia)
  · refine ⟨f.support.biUnion fun x => (decompose 𝒜 (f x)).support.image (· + d x),
      Finsupp.ext fun x => ?_⟩
    rw [Finsupp.finsetSum_apply]
    simp only [freeOnProj_apply, GradedRing.proj_apply]
    by_cases hx : f x = 0
    · rw [hx]
      exact Finset.sum_eq_zero fun n _ => by rw [decompose_zero]; rfl
    · conv_rhs => rw [← sum_support_decompose 𝒜 (f x)]
      refine (Finset.sum_subset_zero_on_sdiff (s₁ := (decompose 𝒜 (f x)).support.image (· + d x))
        (Finset.subset_biUnion_of_mem
          (fun x => (decompose 𝒜 (f x)).support.image (· + d x)) (Finsupp.mem_support_iff.2 hx))
        (fun n hn => ?_) fun _ _ => rfl).symm.trans ?_
      · rw [Finset.mem_sdiff, Finset.mem_image] at hn
        have h : n - d x ∉ (decompose 𝒜 (f x)).support := fun h =>
          hn.2 ⟨_, h, sub_add_cancel _ _⟩
        rw [DFinsupp.notMem_support_iff.1 h]
        rfl
      · rw [Finset.sum_image fun i _ j _ h => add_right_cancel h]
        exact Finset.sum_congr rfl fun i _ => by rw [add_sub_cancel_right]

/-- The free graded module on the generators `x : X` of the degrees `d x`. -/
noncomputable def freeOn : GradedModuleCatB 𝒜 where
  carrier := X →₀ A
  deg := freeOnDeg 𝒜 d
  isInternal := isInternal_freeOnDeg 𝒜 d
  smul_mem ha hm x := by
    have h := SetLike.mul_mem_graded ha (hm x)
    rwa [← add_sub_assoc] at h

variable {𝒜 d}

/-- The linear map with given homogeneous values at the generators preserves the degree. -/
theorem linearCombination_mem_deg {M : GradedModuleCatB 𝒜} {m : X → M}
    (hm : ∀ x, m x ∈ M.deg (d x)) {n : ℤ} {f : X →₀ A} (hf : f ∈ freeOnDeg 𝒜 d n) :
    Finsupp.linearCombination A m f ∈ M.deg n := by
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun x _ => ?_
  have h := M.smul_mem (hf x) (hm x)
  rwa [sub_add_cancel] at h

/-- The morphism from a free graded module with given homogeneous values at the generators. -/
noncomputable def freeOnLift {M : GradedModuleCatB 𝒜} (m : X → M) (hm : ∀ x, m x ∈ M.deg (d x)) :
    freeOn 𝒜 d ⟶ M :=
  ofLinearMap (Finsupp.linearCombination A m) fun _ _ => linearCombination_mem_deg hm

/-- The value of `freeOnLift` at a multiple of a generator. -/
theorem freeOnLift_single {M : GradedModuleCatB 𝒜} (m : X → M) (hm : ∀ x, m x ∈ M.deg (d x))
    (x : X) (a : A) : (freeOnLift m hm).1 (Finsupp.single x a) = a • m x :=
  Finsupp.linearCombination_single A a x

/-- The generator `x` has the degree `d x`. -/
theorem single_one_mem_freeOnDeg (x : X) : Finsupp.single x (1 : A) ∈ freeOnDeg 𝒜 d (d x) := by
  classical
  intro y
  rw [Finsupp.single_apply]
  split_ifs with h
  · rw [h, sub_self]
    exact SetLike.GradedOne.one_mem
  · exact zero_mem _

/-- The free graded modules are projective. -/
instance projective_freeOn : Projective (freeOn 𝒜 d) where
  factors {E N} f e _ := by
    choose p hp using fun x => surjective_of_epi_hom e (f.1 (Finsupp.single x 1))
    refine ⟨freeOnLift (fun x => GradedModule.component E.isInternal (d x) (p x))
      fun x => GradedModule.component_mem _ _ _, Subtype.ext (Finsupp.lhom_ext' fun x =>
        LinearMap.ext_ring ?_)⟩
    change e.1 ((freeOnLift _ _).1 (Finsupp.single x 1)) = f.1 (Finsupp.single x 1)
    rw [freeOnLift_single, one_smul, map_component, hp]
    exact GradedModule.component_of_mem N.isInternal (hom_mem_deg f (single_one_mem_freeOnDeg x))

end FreeOn

/-- Every graded module is a quotient of a free one, so there are enough projectives. -/
instance enoughProjectives : EnoughProjectives (GradedModuleCatB 𝒜) where
  presentation M :=
    let d : ULift.{u} ℤ × M → ℤ := fun x => x.1.down
    let e : freeOn 𝒜 d ⟶ M := freeOnLift (fun x => GradedModule.component M.isInternal (d x) x.2)
      fun x => GradedModule.component_mem _ _ _
    haveI : Epi e := epi_of_surjective_val e fun y => by
      induction y using GradedModule.induction_of_isInternal M.isInternal with
      | zero => exact ⟨0, map_zero _⟩
      | homogeneous n y hy =>
        refine ⟨Finsupp.single (⟨n⟩, y) 1, (freeOnLift_single _ _ _ _).trans ?_⟩
        rw [one_smul]
        exact GradedModule.component_of_mem M.isInternal hy
      | add a b ha hb =>
        obtain ⟨p, rfl⟩ := ha
        obtain ⟨q, rfl⟩ := hb
        exact ⟨p + q, map_add _ _ _⟩
    ⟨{ p := freeOn 𝒜 d, f := e }⟩

/-- The `Ext` groups of graded modules, for the maps that preserve the degree, are small. -/
theorem hasExt : HasExt.{u} (GradedModuleCatB 𝒜) :=
  hasExt_of_enoughProjectives _

/-! ### Free modules on finitely many generators -/

section Free

variable {T : Type} [Fintype T] {d : T → ℤ}

/-- The linear map with given homogeneous values at finitely many generators preserves the
degree. -/
theorem fintypeLinearCombination_mem_deg {M : GradedModuleCatB 𝒜} {m : T → M}
    (hm : ∀ t, m t ∈ M.deg (d t)) {n : ℤ} {f : T → A} (hf : f ∈ freeDeg 𝒜 d n) :
    Fintype.linearCombination A m f ∈ M.deg n := by
  rw [Fintype.linearCombination_apply]
  refine sum_mem fun t _ => ?_
  have h := M.smul_mem (hf t) (hm t)
  rwa [sub_add_cancel] at h

/-- The morphism from a free graded module on finitely many generators with given homogeneous values
at the generators. -/
def freeLift {M : GradedModuleCatB 𝒜} (m : T → M) (hm : ∀ t, m t ∈ M.deg (d t)) :
    free 𝒜 d ⟶ M :=
  ofLinearMap (Fintype.linearCombination A m) fun _ _ => fintypeLinearCombination_mem_deg hm

/-- The value of `freeLift` at a function. -/
theorem freeLift_apply {M : GradedModuleCatB 𝒜} (m : T → M) (hm : ∀ t, m t ∈ M.deg (d t))
    (f : T → A) : (freeLift m hm).1 f = ∑ t, f t • m t :=
  Fintype.linearCombination_apply A m f

variable [DecidableEq T]

/-- The value of `freeLift` at a multiple of a generator. -/
theorem freeLift_single {M : GradedModuleCatB 𝒜} (m : T → M) (hm : ∀ t, m t ∈ M.deg (d t))
    (t : T) (a : A) : (freeLift m hm).1 (Pi.single t a : T → A) = a • m t :=
  Fintype.linearCombination_apply_single A m t a

omit [Fintype T] in
/-- The generator `t` has the degree `d t`. -/
theorem single_one_mem_freeDeg (t : T) : (Pi.single t 1 : T → A) ∈ freeDeg 𝒜 d (d t) := by
  have h := single_mem_freeDeg 𝒜 d t (SetLike.GradedOne.one_mem (A := 𝒜))
  rwa [zero_add] at h

/-- Two morphisms from a free graded module on finitely many generators agree if they agree at the
generators. -/
theorem free_hom_ext {M : GradedModuleCatB 𝒜} {f g : free 𝒜 d ⟶ M}
    (h : ∀ t, f.1 (Pi.single t 1 : T → A) = g.1 (Pi.single t 1 : T → A)) : f = g :=
  Subtype.ext ((Pi.basisFun A T).ext fun t => by
    rw [Pi.basisFun_apply]
    exact h t)

omit [DecidableEq T] in
/-- The free graded modules on finitely many generators are projective. -/
instance projective_free : Projective (free 𝒜 d) where
  factors {E N} f e _ := by
    classical
    choose p hp using fun t => surjective_of_epi_hom e (f.1 (Pi.single t 1 : T → A))
    refine ⟨freeLift (fun t => GradedModule.component E.isInternal (d t) (p t))
      fun t => GradedModule.component_mem _ _ _, free_hom_ext fun t => ?_⟩
    change e.1 ((freeLift _ _).1 (Pi.single t 1 : T → A)) = _
    rw [freeLift_single, one_smul, map_component, hp]
    exact GradedModule.component_of_mem N.isInternal (hom_mem_deg f (single_one_mem_freeDeg t))

end Free

end GradedModuleCatB
