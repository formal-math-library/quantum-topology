import Canon.GradedModule.RightByGroup
import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Small.Basic

/-!
# Graded right modules form an abelian category with enough projectives

Kernels and cokernels are those of the underlying modules with the induced gradings. The free
module on homogeneous generators is projective and every module is a quotient of one.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace RightGradedModuleCat

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-- The graded submodule of a submodule that contains the components of its elements. -/
noncomputable def sub (M : RightGradedModuleCat 𝒜 Λ) (S : Submodule Aᵐᵒᵖ M)
    (h : ∀ z, ∀ x ∈ S, M.proj z x ∈ S) : RightGradedModuleCat 𝒜 Λ where
  carrier := S
  deg z := (M.deg z).comap S.subtype.toAddMonoidHom
  isInternal := IdemModule.isInternal_of_proj _
    (fun z =>
      { toFun := fun x => ⟨M.proj z x, h z x x.2⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun x y => Subtype.ext (by simp) })
    (fun z x => M.proj_mem z x) (fun z x hx => Subtype.ext (M.proj_of_mem hx))
    (fun i j hij x hx => Subtype.ext (M.proj_of_mem_ne hx hij))
    (fun x => by
      obtain ⟨s, hs⟩ := M.exists_sum_proj x
      refine ⟨s, Subtype.ext ?_⟩
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hs s subset_rfl)
  smul_mem ha hm := M.smul_mem ha hm

/-- The graded quotient by a submodule that contains the components of its elements. -/
noncomputable def quot (M : RightGradedModuleCat 𝒜 Λ) (S : Submodule Aᵐᵒᵖ M)
    (h : ∀ z, ∀ x ∈ S, M.proj z x ∈ S) : RightGradedModuleCat 𝒜 Λ where
  carrier := M ⧸ S
  deg z := (M.deg z).map S.mkQ.toAddMonoidHom
  isInternal := IdemModule.isInternal_of_proj _
    (fun z => QuotientAddGroup.lift S.toAddSubgroup (S.mkQ.toAddMonoidHom.comp (M.proj z))
      fun x hx => (Submodule.Quotient.mk_eq_zero S).2 (h z x hx))
    (fun z x => by
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      exact ⟨M.proj z x, M.proj_mem z x, rfl⟩)
    (fun z x hx => by
      obtain ⟨x, hx, rfl⟩ := hx
      exact congrArg S.mkQ (M.proj_of_mem hx))
    (fun i j hij x hx => by
      obtain ⟨x, hx, rfl⟩ := hx
      exact (congrArg S.mkQ (M.proj_of_mem_ne hx hij)).trans (map_zero _))
    (fun x => by
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      obtain ⟨s, hs⟩ := M.exists_sum_proj x
      refine ⟨s, ?_⟩
      show ∑ z ∈ s, S.mkQ (M.proj z x) = S.mkQ x
      rw [← map_sum, hs s subset_rfl])
  smul_mem {n z a x} ha hx := by
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨op a • x, M.smul_mem ha hx, rfl⟩

section Kernel

variable {M N : RightGradedModuleCat 𝒜 Λ} (f : M ⟶ N)

/-- The kernel contains the components of its elements. -/
theorem proj_mem_ker (z : Λ) (x : M) (hx : x ∈ f.1.ker) : M.proj z x ∈ f.1.ker := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [map_proj, hx, map_zero]

/-- The image contains the components of its elements. -/
theorem proj_mem_range (z : Λ) (y : N) (hy : y ∈ f.1.range) : N.proj z y ∈ f.1.range := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨M.proj z x, M.map_proj f z x⟩

/-- The inclusion of the kernel. -/
noncomputable def kerι : M.sub f.1.ker (proj_mem_ker f) ⟶ M :=
  ⟨f.1.ker.subtype, fun _ _ hx => hx⟩

/-- The inclusion of the kernel followed by the morphism is zero. -/
theorem kerι_comp : kerι f ≫ f = 0 :=
  hom_ext fun x => x.2

/-- The kernel is a kernel. -/
noncomputable def kerIsLimit : IsLimit (KernelFork.ofι (kerι f) (kerι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => ⟨g.1.codRestrict _ fun x => congrArg (fun j : _ ⟶ N => j.1 x) hg,
      fun z x hx => g.2 z x hx⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext fun x => Subtype.ext (congrArg (fun j : _ ⟶ M => j.1 x) hm))

/-- The projection to the cokernel. -/
noncomputable def cokerπ : N ⟶ N.quot f.1.range (proj_mem_range f) :=
  ⟨f.1.range.mkQ, fun _ x hx => ⟨x, hx, rfl⟩⟩

/-- The morphism followed by the projection to the cokernel is zero. -/
theorem comp_cokerπ : f ≫ cokerπ f = 0 :=
  hom_ext fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

/-- The cokernel is a cokernel. -/
noncomputable def cokerIsColimit :
    IsColimit (CokernelCofork.ofπ (cokerπ f) (comp_cokerπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => ⟨f.1.range.liftQ g.1 (by
      rintro _ ⟨x, rfl⟩
      exact congrArg (fun j : M ⟶ _ => j.1 x) hg), fun z x hx => by
        obtain ⟨x, hx', rfl⟩ := hx
        exact g.2 z x hx'⟩)
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext fun x => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (fun j : N ⟶ _ => j.1 x) hm)

/-- A monomorphism is injective. -/
theorem injective_of_mono [Mono f] : Function.Injective f.1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : kerι f = 0 := (cancel_mono f).1 ((kerι_comp f).trans zero_comp.symm)
  exact congrArg (fun j : M.sub f.1.ker (proj_mem_ker f) ⟶ M => j.1 ⟨x, hx⟩) h

/-- An epimorphism is surjective. -/
theorem surjective_of_epi [Epi f] : Function.Surjective f.1 := by
  intro y
  have h : cokerπ f = 0 := (cancel_epi f).1 ((comp_cokerπ f).trans comp_zero.symm)
  exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun j : N ⟶ _ => j.1 y) h)

/-- A surjective morphism is an epimorphism. -/
theorem epi_of_surjective (hf : Function.Surjective f.1) : Epi f :=
  ⟨fun _ _ h => hom_ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun j : M ⟶ _ => j.1 x) h⟩

/-- A morphism with values in the image of a monomorphism factors through it. -/
theorem exists_lift [Mono f] {W : RightGradedModuleCat 𝒜 Λ} (g : W ⟶ N)
    (hg : ∀ x, g.1 x ∈ f.1.range) : ∃ l : W ⟶ M, l ≫ f = g := by
  let e := LinearEquiv.ofInjective f.1 (injective_of_mono f)
  let l : W →ₗ[Aᵐᵒᵖ] M := e.symm.toLinearMap.comp (g.1.codRestrict f.1.range hg)
  have hl : ∀ x, f.1 (l x) = g.1 x := fun x =>
    LinearEquiv.ofInjective_symm_apply (h := injective_of_mono f) f.1 _
  refine ⟨⟨l, fun z x hx => ?_⟩, hom_ext hl⟩
  have h : M.proj z (l x) = l x := injective_of_mono f (by
    rw [map_proj, hl, N.proj_of_mem (g.2 z x hx)])
  exact h ▸ M.proj_mem z (l x)

/-- A morphism that vanishes on the kernel of an epimorphism factors through it. -/
theorem exists_desc [Epi f] {W : RightGradedModuleCat 𝒜 Λ} (g : M ⟶ W)
    (hg : ∀ x, f.1 x = 0 → g.1 x = 0) : ∃ d : N ⟶ W, f ≫ d = g := by
  let e := f.1.quotKerEquivOfSurjective (surjective_of_epi f)
  let d : N →ₗ[Aᵐᵒᵖ] W :=
    (f.1.ker.liftQ g.1 fun x hx => hg x hx).comp e.symm.toLinearMap
  have hd : ∀ x, d (f.1 x) = g.1 x := fun x => by
    show f.1.ker.liftQ g.1 (fun x hx => hg x hx) (e.symm (f.1 x)) = g.1 x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨⟨d, fun z y hy => ?_⟩, hom_ext hd⟩
  obtain ⟨x, rfl⟩ := surjective_of_epi f y
  have hx : f.1 (M.proj z x) = f.1 x := by rw [map_proj, N.proj_of_mem hy]
  rw [← hx, hd]
  exact g.2 z _ (M.proj_mem z x)

/-- A monomorphism is the kernel of the projection onto its cokernel. -/
@[instance_reducible]
noncomputable def normalMono [Mono f] : NormalMono f where
  Z := N.quot f.1.range (proj_mem_range f)
  g := cokerπ f
  w := comp_cokerπ f
  isLimit := KernelFork.IsLimit.ofι _ _
    (fun g hg => (exists_lift f g fun x => (Submodule.Quotient.mk_eq_zero _).1
      (congrArg (fun j : _ ⟶ N.quot f.1.range (proj_mem_range f) => j.1 x) hg)).choose)
    (fun g hg => (exists_lift f g fun x => (Submodule.Quotient.mk_eq_zero _).1
      (congrArg (fun j : _ ⟶ N.quot f.1.range (proj_mem_range f) => j.1 x) hg)).choose_spec)
    (fun g hg _ hm => (cancel_mono f).1 (hm.trans (exists_lift f g fun x =>
      (Submodule.Quotient.mk_eq_zero _).1
        (congrArg (fun j : _ ⟶ N.quot f.1.range (proj_mem_range f) => j.1 x) hg)).choose_spec.symm))

/-- An epimorphism is the cokernel of the inclusion of its kernel. -/
@[instance_reducible]
noncomputable def normalEpi [Epi f] : NormalEpi f where
  W := M.sub f.1.ker (proj_mem_ker f)
  g := kerι f
  w := kerι_comp f
  isColimit := CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => (exists_desc f g fun x hx =>
      congrArg (fun j : M.sub f.1.ker (proj_mem_ker f) ⟶ _ => j.1 ⟨x, hx⟩) hg).choose)
    (fun g hg => (exists_desc f g fun x hx =>
      congrArg (fun j : M.sub f.1.ker (proj_mem_ker f) ⟶ _ => j.1 ⟨x, hx⟩) hg).choose_spec)
    (fun g hg _ hm => (cancel_epi f).1 (hm.trans (exists_desc f g fun x hx =>
      congrArg (fun j : M.sub f.1.ker (proj_mem_ker f) ⟶ _ => j.1 ⟨x, hx⟩) hg).choose_spec.symm))

end Kernel

section Prod

variable (M N : RightGradedModuleCat 𝒜 Λ)

/-- The direct sum of two modules. -/
noncomputable def prod : RightGradedModuleCat 𝒜 Λ where
  carrier := M × N
  deg z := (M.deg z).prod (N.deg z)
  isInternal := IdemModule.isInternal_of_proj _ (fun z => (M.proj z).prodMap (N.proj z))
    (fun z x => ⟨M.proj_mem z x.1, N.proj_mem z x.2⟩)
    (fun z x hx => Prod.ext (M.proj_of_mem hx.1) (N.proj_of_mem hx.2))
    (fun i j hij x hx => Prod.ext (M.proj_of_mem_ne hx.1 hij) (N.proj_of_mem_ne hx.2 hij))
    (fun x => by
      obtain ⟨s, hs⟩ := M.exists_sum_proj x.1
      obtain ⟨t, ht⟩ := N.exists_sum_proj x.2
      refine ⟨s ∪ t, Prod.ext ?_ ?_⟩
      · rw [Prod.fst_sum]
        exact hs _ Finset.subset_union_left
      · rw [Prod.snd_sum]
        exact ht _ Finset.subset_union_right)
  smul_mem ha hm := ⟨M.smul_mem ha hm.1, N.smul_mem ha hm.2⟩

/-- The direct sum with its injections and projections. -/
noncomputable def prodBicone : BinaryBicone M N where
  pt := M.prod N
  fst := ⟨LinearMap.fst _ _ _, fun _ _ hx => hx.1⟩
  snd := ⟨LinearMap.snd _ _ _, fun _ _ hx => hx.2⟩
  inl := ⟨LinearMap.inl _ _ _, fun _ _ hx => ⟨hx, zero_mem _⟩⟩
  inr := ⟨LinearMap.inr _ _ _, fun _ _ hx => ⟨zero_mem _, hx⟩⟩
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

/-- The projections followed by the injections add up to the identity. -/
theorem prodBicone_total : (prodBicone M N).fst ≫ (prodBicone M N).inl +
    (prodBicone M N).snd ≫ (prodBicone M N).inr = 𝟙 (prodBicone M N).pt :=
  hom_ext fun (x : M × N) => Prod.ext (add_zero x.1) (zero_add x.2)

end Prod

instance : HasBinaryBiproducts (RightGradedModuleCat 𝒜 Λ) :=
  ⟨fun M N => HasBinaryBiproduct.mk
    ⟨prodBicone M N, isBinaryBilimitOfTotal _ (prodBicone_total M N)⟩⟩

/-- The zero module. -/
noncomputable def zeroObj : RightGradedModuleCat 𝒜 Λ where
  carrier := PUnit.{u + 1}
  deg _ := ⊤
  isInternal := IdemModule.isInternal_of_proj _ (fun _ => 0) (fun _ _ => trivial)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨∅, Subsingleton.elim _ _⟩)
  smul_mem _ _ := trivial

instance : HasZeroObject (RightGradedModuleCat 𝒜 Λ) :=
  ⟨⟨zeroObj, fun M => ⟨⟨⟨(0 : zeroObj ⟶ M)⟩, fun g => hom_ext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim (α := PUnit.{u + 1}) x 0
      exact (map_zero g.1).trans (map_zero (0 : zeroObj ⟶ M).1).symm⟩⟩,
    fun M => ⟨⟨⟨(0 : M ⟶ zeroObj)⟩, fun g => hom_ext fun _ =>
      Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩⟩⟩⟩

/-- Graded right modules form an abelian category. -/
noncomputable instance abelian : Abelian (RightGradedModuleCat 𝒜 Λ) where
  has_finite_products := hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => ⟨⟨⟨_, kerIsLimit f⟩⟩⟩⟩
  has_cokernels := ⟨fun f => ⟨⟨⟨_, cokerIsColimit f⟩⟩⟩⟩
  normalMonoOfMono f _ := ⟨normalMono f⟩
  normalEpiOfEpi f _ := ⟨normalEpi f⟩

/-! ### Free modules -/

section Free

variable [GradedAlgebra 𝒜] {X : Type u} (d : X → Λ)

/-- The pieces of the free module with generators in the degrees `d x`. -/
noncomputable def freeDeg (z : Λ) : AddSubgroup (X →₀ A) :=
  AddSubgroup.closure {v | ∃ (x : X) (n : ℤ) (a : A), a ∈ 𝒜 n ∧ d x + (n : Λ) = z ∧
    v = Finsupp.single x a}

/-- The component of degree `z` of a free module, summand by summand. -/
noncomputable def freeProj (z : Λ) : (X →₀ A) →+ (X →₀ A) :=
  letI : DirectSum.Decomposition 𝒜 := inferInstance
  Finsupp.liftAddHom fun x => (DirectSum.toAddMonoid fun n : ℤ =>
    if d x + (n : Λ) = z then (Finsupp.singleAddHom x).comp (𝒜 n).subtype.toAddMonoidHom
    else 0).comp (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

/-- The component of degree `z` of a generator times a homogeneous element. -/
theorem freeProj_single {z : Λ} {x : X} {n : ℤ} {a : A} (ha : a ∈ 𝒜 n) :
    freeProj (𝒜 := 𝒜) d z (Finsupp.single x a) = if d x + (n : Λ) = z then Finsupp.single x a else 0 := by
  rw [freeProj, Finsupp.liftAddHom_apply_single]
  show DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 a) = _
  rw [DirectSum.decompose_of_mem 𝒜 ha, DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

/-- The free graded right module with a generator of degree `d x` for each `x`. -/
noncomputable def free : RightGradedModuleCat 𝒜 Λ where
  carrier := X →₀ A
  deg := freeDeg (𝒜 := 𝒜) d
  isInternal := by
    have key : ∀ v : X →₀ A, ∀ motive : (X →₀ A) → Prop, motive 0 →
        (∀ p q, motive p → motive q → motive (p + q)) →
        (∀ x n, ∀ a ∈ 𝒜 n, motive (Finsupp.single x a)) → motive v := by
      intro v motive h0 hadd hs
      induction v using Finsupp.induction_linear with
      | zero => exact h0
      | add p q hp hq => exact hadd p q hp hq
      | single x a =>
        induction a using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => rw [Finsupp.single_zero]; exact h0
        | homogeneous a => exact hs x _ a a.2
        | add a a' ha ha' => rw [Finsupp.single_add]; exact hadd _ _ ha ha'
    refine IdemModule.isInternal_of_proj _ (freeProj (𝒜 := 𝒜) d) (fun z v => ?_) (fun z v hv => ?_)
      (fun i j hij v hv => ?_) (fun v => ?_)
    · refine key v (fun v => freeProj (𝒜 := 𝒜) d z v ∈ freeDeg (𝒜 := 𝒜) d z) ?_ ?_ ?_
      · simp [zero_mem]
      · intro p q hp hq
        rw [map_add]
        exact add_mem hp hq
      · intro x n a ha
        rw [freeProj_single d ha]
        split_ifs with h
        · exact AddSubgroup.subset_closure ⟨x, n, a, ha, h, rfl⟩
        · exact zero_mem _
    · induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨x, n, a, ha, hz, rfl⟩ := hv
        rw [freeProj_single d ha, if_pos hz]
      | zero => exact map_zero _
      | add p q _ _ hp hq => rw [map_add, hp, hq]
      | neg p _ hp => rw [map_neg, hp]
    · induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨x, n, a, ha, hz, rfl⟩ := hv
        rw [freeProj_single d ha, if_neg (hz ▸ hij)]
      | zero => exact map_zero _
      | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
      | neg p _ hp => rw [map_neg, hp, neg_zero]
    · suffices ∃ s : Finset Λ, ∀ t, s ⊆ t → ∑ z ∈ t, freeProj (𝒜 := 𝒜) d z v = v from
        ⟨this.choose, this.choose_spec _ subset_rfl⟩
      refine key v (fun v => ∃ s : Finset Λ, ∀ t, s ⊆ t → ∑ z ∈ t, freeProj (𝒜 := 𝒜) d z v = v) ?_ ?_ ?_
      · exact ⟨∅, fun t _ => by simp⟩
      · rintro p q ⟨s, hs⟩ ⟨s', hs'⟩
        refine ⟨s ∪ s', fun t ht => ?_⟩
        simp only [map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_left ht),
          hs' t (Finset.union_subset_right ht)]
      · intro x n a ha
        refine ⟨{d x + (n : Λ)}, fun t ht => ?_⟩
        simp only [freeProj_single d ha]
        rw [Finset.sum_ite_eq, if_pos (ht (Finset.mem_singleton_self _))]
  smul_mem {n z a v} ha hv := by
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨x, m, b, hb, hz, rfl⟩ := hv
      refine AddSubgroup.subset_closure ⟨x, m + n, b * a, SetLike.mul_mem_graded hb ha, ?_, ?_⟩
      · rw [Int.cast_add, ← add_assoc, hz]
      · rw [Finsupp.smul_single, op_smul_eq_mul]
    | zero => rw [smul_zero]; exact zero_mem _
    | add p q _ _ hp hq => rw [smul_add]; exact add_mem hp hq
    | neg p _ hp => rw [smul_neg]; exact neg_mem hp

/-- The linear map on `X →₀ A` with given values at the generators. -/
noncomputable def freeMap {M : RightGradedModuleCat 𝒜 Λ} (m : X → M) :
    (X →₀ A) →ₗ[Aᵐᵒᵖ] M :=
  Finsupp.lsum ℕ fun x =>
    ({ toFun := fun a => op a • m x
       map_add' := fun a b => by rw [op_add, add_smul]
       map_smul' := fun c a => by
         rw [RingHom.id_apply, ← mul_smul, MulOpposite.smul_eq_mul_unop]
         rfl } : A →ₗ[Aᵐᵒᵖ] M)

omit [GradedAlgebra 𝒜] in
/-- The linear map with given values at a multiple of a generator. -/
theorem freeMap_single {M : RightGradedModuleCat 𝒜 Λ} (m : X → M) (x : X) (a : A) :
    freeMap m (Finsupp.single x a) = op a • m x :=
  Finsupp.sum_single_index (by simp)

omit [GradedAlgebra 𝒜] in
/-- With homogeneous values at the generators the linear map preserves the degree. -/
theorem freeMap_mem {M : RightGradedModuleCat 𝒜 Λ} (m : X → M) (hm : ∀ x, m x ∈ M.deg (d x))
    (z : Λ) (v : X →₀ A) (hv : v ∈ freeDeg (𝒜 := 𝒜) d z) : freeMap m v ∈ M.deg z := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨x, n, a, ha, hz, rfl⟩ := hv
    rw [freeMap_single]
    exact hz ▸ M.smul_mem ha (hm x)
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | neg p _ hp => rw [map_neg]; exact neg_mem hp

/-- The map out of a free module with given homogeneous values at the generators. -/
noncomputable def freeLift {M : RightGradedModuleCat 𝒜 Λ} (m : X → M)
    (hm : ∀ x, m x ∈ M.deg (d x)) : free d ⟶ M :=
  ⟨freeMap m, fun z v hv => freeMap_mem d m hm z v hv⟩

/-- The value of `freeLift` at a multiple of a generator. -/
@[simp]
theorem freeLift_single {M : RightGradedModuleCat 𝒜 Λ} (m : X → M)
    (hm : ∀ x, m x ∈ M.deg (d x)) (x : X) (a : A) :
    (freeLift d m hm).1 (Finsupp.single x a) = op a • m x :=
  freeMap_single m x a

/-- Free modules are projective. -/
instance : Projective (free (𝒜 := 𝒜) d) where
  factors {E N} f e _ := by
    have he := surjective_of_epi e
    choose p hp using fun x => he (f.1 (Finsupp.single x 1))
    let g : free d ⟶ E := freeLift d (fun x => E.proj (d x) (p x)) fun x => E.proj_mem _ _
    have hx : ∀ x, Finsupp.single x (1 : A) ∈ freeDeg (𝒜 := 𝒜) d (d x) := fun x =>
      AddSubgroup.subset_closure ⟨x, 0, 1, SetLike.GradedOne.one_mem, by simp, rfl⟩
    let F : (X →₀ A) →ₗ[Aᵐᵒᵖ] N := f.1
    let G : (X →₀ A) →ₗ[Aᵐᵒᵖ] N := e.1.comp g.1
    have key : ∀ v, G v = F v := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | single x a =>
        have h1 : Finsupp.single x a = op a • Finsupp.single x (1 : A) := by
          rw [Finsupp.smul_single, op_smul_eq_mul, one_mul]
        rw [h1, map_smul, map_smul]
        refine congrArg (op a • ·) ?_
        show e.1 ((freeLift d _ _).1 (Finsupp.single x 1)) = f.1 (Finsupp.single x 1)
        rw [freeLift_single, op_one, one_smul, map_proj, hp]
        exact N.proj_of_mem (f.2 _ _ (hx x))
    exact ⟨g, hom_ext key⟩

end Free

instance [GradedAlgebra 𝒜] [Small.{u} Λ] : EnoughProjectives (RightGradedModuleCat 𝒜 Λ) where
  presentation M :=
    let d : Shrink.{u} Λ × M → Λ := fun x => (equivShrink Λ).symm x.1
    let e : free d ⟶ M := freeLift d (fun x => M.proj (d x) x.2) fun x => M.proj_mem _ _
    haveI : Epi e := epi_of_surjective e fun y => by
      induction y using M.induction_deg with
      | zero => exact ⟨0, map_zero _⟩
      | homogeneous z y hy =>
        refine ⟨Finsupp.single (equivShrink Λ z, y) 1, ?_⟩
        show (freeLift d _ _).1 _ = _
        rw [freeLift_single, op_one, one_smul]
        simp only [d, Equiv.symm_apply_apply, M.proj_of_mem hy]
      | add a b ha hb =>
        obtain ⟨p, rfl⟩ := ha
        obtain ⟨q, rfl⟩ := hb
        exact ⟨p + q, map_add _ _ _⟩
    ⟨{ p := free d, f := e }⟩

end RightGradedModuleCat
