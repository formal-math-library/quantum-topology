/-
Modules over a tensor product of graded algebras, one of them split.
-/
import Canon.Lemmas.GradedModule.OuterProduct
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.GradedModule.SimpleRestrict
import Canon.GradedModule.Restriction
import Canon.GradedModule.Shift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Artinian.Module

/-!
# Modules over a tensor product with a split factor

Let `A` and `B` be graded algebras over a field, `B` split. The elements of degree `0` of `B`
separate independent homogeneous elements of a graded simple module of finite dimension. So a
nonzero finite-dimensional graded module over `A ⊗ B` contains an outer product `X ⊠ Y` with `Y`
simple.

## Main results

* `FloerLinks.Webster.exists_separating`
* `FloerLinks.Webster.exists_outer_injective`
-/

universe u v

open CategoryTheory GradedModuleCatB

open scoped TensorProduct Classical

noncomputable section

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- When `b • x` is homogeneous, for a homogeneous `x`, the component of `b` of the difference of
the degrees acts on `x` as `b` does. -/
theorem decompose_smul_eq {M : GradedModuleCatB ℬ} {d : ℤ} {x : M} (hx : x ∈ M.deg d) {n : ℤ}
    {b : B} (hb : b • x ∈ M.deg n) :
    (DirectSum.decompose ℬ b (n - d) : B) • x = b • x := by
  let _ : DirectSum.Decomposition M.deg := M.isInternal.chooseDecomposition
  have : SetLike.GradedSMul ℬ M.deg := ⟨fun _ _ _ _ ha hm => M.smul_mem ha hm⟩
  rw [← IdemModule.decompose_smul_of_mem ℬ M.deg hx b n, DirectSum.decompose_of_mem_same M.deg hb]

/-- A degree-preserving map of a graded simple module of finite dimension to a proper shift of
itself is zero. -/
theorem hom_shift_eq_zero {Y : GradedModuleCatB ℬ} (hY : Y.IsSimple)
    [Module.Finite k (Base Y)] {a : ℤ} (ha : a ≠ 0) (f : Y ⟶ Y.shift a) (x : Y) : f.1 x = 0 := by
  rcases hY.2 _ (isHomogeneous_ker f) with h | h
  swap
  · exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
  exfalso
  have hinj : Function.Injective f.1 := LinearMap.ker_eq_bot.1 h
  have hfin : {n | Base.deg Y n ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (Base.isInternal_deg Y).submodule_iSupIndep
  obtain ⟨n₀, y, hy, hy0⟩ := hY.exists_mem_deg_ne_zero
  have hmem : ∀ n, ∀ y ∈ Y.deg n, y ≠ 0 → n ∈ hfin.toFinset := fun n y hy hy0 =>
    hfin.mem_toFinset.2 fun h0 => hy0 (show (show Base Y from y) = 0 from
      (Submodule.mem_bot k).1 (h0 ▸ hy))
  have hne : hfin.toFinset.Nonempty := ⟨n₀, hmem n₀ y hy hy0⟩
  have hstep : ∀ n ∈ hfin.toFinset, n - a ∈ hfin.toFinset := fun n hn => by
    obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Y.deg n, z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hfin.mem_toFinset.1 hn ((Submodule.eq_bot_iff _).2 fun z hz => hcon z hz)
    exact hmem (n - a) (f.1 z) (hom_mem_deg f hz) fun h0 => hz0 (hinj (h0.trans (map_zero _).symm))
  rcases lt_or_gt_of_ne ha with h | h
  · have := Finset.le_max' _ _ (hstep _ (Finset.max'_mem _ hne))
    omega
  · have := Finset.min'_le _ _ (hstep _ (Finset.min'_mem _ hne))
    omega

/-- **Separation.** Over a split algebra the elements of degree `0` separate independent
homogeneous elements of a graded simple module of finite dimension. -/
theorem exists_separating (hsplit : IsSplit k ℬ) {Y : GradedModuleCatB ℬ} (hY : Y.IsSimple)
    [Module.Finite k (Base Y)] {ι : Type*} (y : ι → Y) {n : ι → ℤ}
    (hy : ∀ i, y i ∈ Y.deg (n i)) (hindep : LinearIndependent k (show ι → Base Y from y))
    (s : Finset ι) :
    ∀ j ∈ s, ∃ e ∈ ℬ 0, e • y j = y j ∧ ∀ i ∈ s, i ≠ j → e • y i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    choose! e he hej hei using ih
    have hcomp : ∀ (b : B) (i : ι), b • y i = 0 → ∀ l, (DirectSum.decompose ℬ b l : B) • y i = 0 :=
      fun b i hb l => by
        have h := decompose_smul_eq (hy i) (n := l + n i) (b := b) (hb ▸ zero_mem _)
        rw [add_sub_cancel_right] at h
        exact h.trans hb
    obtain ⟨d, hd0, hdm, hds⟩ : ∃ d ∈ ℬ 0, d • y m = y m ∧ ∀ i ∈ s, d • y i = 0 := by
      by_cases hex : ∃ b : B, (∀ i ∈ s, b • y i = 0) ∧ b • y m ≠ 0
      · obtain ⟨b, hb, hbm⟩ := hex
        obtain ⟨l, hl⟩ : ∃ l, (DirectSum.decompose ℬ b l : B) • y m ≠ 0 := by
          by_contra hcon
          push Not at hcon
          refine hbm ?_
          rw [← DirectSum.sum_support_decompose ℬ b, Finset.sum_smul]
          exact Finset.sum_eq_zero fun l _ => hcon l
        obtain ⟨c, hc, hcm⟩ := exists_mem_smul_eq_of_span_eq_top (M := Y)
          (Y.smul_mem (DirectSum.decompose ℬ b l).2 (hy m))
          (hY.span_singleton_eq_top (Y.smul_mem (DirectSum.decompose ℬ b l).2 (hy m)) hl) (hy m)
        refine ⟨c * DirectSum.decompose ℬ b l, ?_, (mul_smul _ _ _).trans hcm, fun i hi => ?_⟩
        · have h := SetLike.mul_mem_graded hc (DirectSum.decompose ℬ b l).2
          rwa [show n m - (l + n m) + l = 0 by omega] at h
        · rw [mul_smul, hcomp b i (hb i hi) l, smul_zero]
      · push Not at hex
        exfalso
        -- the action on `y m` factors through those on the others
        have hrel : ∀ b : B, b • y m = ∑ j ∈ s, (b * e j) • y m := fun b => by
          have h := hex (b - ∑ j ∈ s, b * e j) fun i hi => by
            rw [sub_smul, Finset.sum_smul, Finset.sum_eq_single i (fun j hj hji => by
              rw [mul_smul, hei j hj i hi hji.symm, smul_zero]) (fun h => absurd hi h),
              mul_smul, hej i hi, sub_self]
          rwa [sub_smul, Finset.sum_smul, sub_eq_zero] at h
        have hmem : ∀ j ∈ s,
            e j • y m ∈ Submodule.span k ((show ι → Base Y from y) '' (s : Set ι)) := by
          intro j hj
          have hj0 : y j ≠ 0 := hindep.ne_zero j
          have htop := hY.span_singleton_eq_top (hy j) hj0
          have hann : LinearMap.ker (LinearMap.toSpanSingleton B Y (y j)) ≤
              LinearMap.ker (LinearMap.toSpanSingleton B Y (e j • y m)) := fun b hb => by
            have hb' : b • y j = 0 := hb
            refine (mul_smul b (e j) (y m)).symm.trans (hex _ fun i hi => ?_)
            rw [mul_smul]
            rcases eq_or_ne i j with rfl | hij
            · rw [hej i hi, hb']
            · rw [hei j hj i hi hij, smul_zero]
          have hsurj : Function.Surjective (LinearMap.toSpanSingleton B Y (y j)) := fun z =>
            Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : z ∈ Submodule.span B {y j})
          let g : Y →ₗ[B] Y := ((LinearMap.toSpanSingleton B Y (y j)).ker.liftQ _ hann).comp
            (LinearMap.quotKerEquivOfSurjective _ hsurj).symm.toLinearMap
          have hg : ∀ b : B, g (b • y j) = b • e j • y m := fun b => by
            show ((LinearMap.toSpanSingleton B Y (y j)).ker.liftQ _ hann)
              ((LinearMap.quotKerEquivOfSurjective _ hsurj).symm
                (LinearMap.toSpanSingleton B Y (y j) b)) = _
            rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
            rfl
          have hg1 : g (y j) = e j • y m := by simpa using hg 1
          have hdeg : ∀ l, ∀ z ∈ Y.deg l, g z ∈ Y.deg (l - (n j - n m)) := fun l z hz => by
            obtain ⟨b, hb, rfl⟩ := exists_mem_smul_eq_of_span_eq_top (hy j) htop hz
            rw [hg]
            have h := Y.smul_mem hb (Y.smul_mem (he j hj) (hy m))
            rwa [show l - n j + (0 + n m) = l - (n j - n m) by omega] at h
          rcases eq_or_ne (n j - n m) 0 with hδ | hδ
          · obtain ⟨c, hc⟩ := hsplit Y hY (ofLinearMap g fun l z hz => by
              have h := hdeg l z hz
              rwa [hδ, sub_zero] at h)
            rw [← hg1, show g (y j) = algebraMap k B c • y j from hc (y j)]
            exact Submodule.smul_mem (Submodule.span k ((show ι → Base Y from y) '' (s : Set ι))) c
              (Submodule.subset_span ⟨j, hj, rfl⟩)
          · rw [← hg1, show g (y j) = 0 from
              hom_shift_eq_zero hY hδ (ofLinearMap (N := Y.shift _) g hdeg) (y j)]
            exact zero_mem _
        refine hindep.notMem_span_image (s := (s : Set ι)) (x := m) hm ?_
        show (y m : Y) ∈ _
        rw [← one_smul B (y m), hrel 1]
        exact sum_mem fun j hj => by rw [one_mul]; exact hmem j hj
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hjs
    · exact ⟨d, hd0, hdm, fun i hi hij => hds i ((Finset.mem_insert.1 hi).resolve_left hij)⟩
    · refine ⟨e j - e j * d, sub_mem (he j hjs) ?_, ?_, fun i hi hij => ?_⟩
      · simpa using SetLike.mul_mem_graded (he j hjs) hd0
      · rw [sub_smul, mul_smul, hds j hjs, smul_zero, sub_zero, hej j hjs]
      · rcases Finset.mem_insert.1 hi with rfl | his
        · rw [sub_smul, mul_smul, hdm, sub_self]
        · rw [sub_smul, mul_smul, hds i his, smul_zero, sub_zero, hei j hjs i his hij]

omit [GradedAlgebra 𝒜] in
/-- The inclusion of the first factor keeps the degrees. -/
theorem includeLeft_mem {i : ℤ} {a : A} (ha : a ∈ 𝒜 i) :
    (a ⊗ₜ[k] (1 : B)) ∈ Submodule.tensorGrading 𝒜 ℬ i := by
  simpa using Submodule.tmul_mem_tensorGrading ha (SetLike.GradedOne.one_mem (A := ℬ))

omit [GradedAlgebra ℬ] in
/-- The inclusion of the second factor keeps the degrees. -/
theorem includeRight_mem {i : ℤ} {b : B} (hb : b ∈ ℬ i) :
    ((1 : A) ⊗ₜ[k] b) ∈ Submodule.tensorGrading 𝒜 ℬ i := by
  simpa using Submodule.tmul_mem_tensorGrading (SetLike.GradedOne.one_mem (A := 𝒜)) hb

/-- A graded module that is not zero and has finite dimension has a simple submodule. -/
theorem exists_isSimple_mono {M : GradedModuleCatB ℬ} [Module.Finite k (Base M)]
    (hM : ∃ x : M, x ≠ 0) :
    ∃ (Y : GradedModuleCatB ℬ) (f : Y ⟶ M), Y.IsSimple ∧ Module.Finite k (Base Y) ∧
      Function.Injective f.1 := by
  have : IsArtinian k (Base M) := inferInstance
  have : IsArtinian B (Base M) := isArtinian_of_tower k inferInstance
  have : IsArtinian B M := this
  obtain ⟨N, ⟨hN, hN0⟩, hmin⟩ := IsArtinian.set_has_minimal
    {N : Submodule B M | M.IsHomogeneous N ∧ N ≠ ⊥} ⟨⊤, fun x _ => by
      obtain ⟨s, hs⟩ := GradedModule.exists_sum_component M.isInternal x
      rw [← hs]
      exact sum_mem fun n _ => AddSubgroup.subset_closure
        ⟨Submodule.mem_top, n, GradedModule.component_mem M.isInternal n x⟩, fun h => by
      obtain ⟨x, hx⟩ := hM
      exact hx ((Submodule.mem_bot B).1 (h ▸ Submodule.mem_top))⟩
  refine ⟨subObj N hN, subObjι N hN, ⟨?_, fun K hK => ?_⟩, ?_, Subtype.val_injective⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hN0
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  · by_cases h0 : K = ⊥
    · exact Or.inl h0
    right
    have hK' : M.IsHomogeneous (K.map (subObjι N hN).1) := hK.map (subObjι N hN)
    have hle : K.map (subObjι N hN).1 ≤ N := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have heq : K.map (subObjι N hN).1 = N := (hle.lt_or_eq).resolve_left fun hlt =>
      hmin _ ⟨hK', fun hb => h0 (Submodule.map_injective_of_injective
        (f := (subObjι N hN).1) Subtype.val_injective (hb.trans (Submodule.map_bot _).symm))⟩ hlt
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨x', hx', hxx⟩ := heq.ge x.2
    rwa [← show x' = x from Subtype.ext hxx]
  · exact Module.Finite.of_injective (Base.map (subObjι N hN)) Subtype.val_injective

variable (𝒜 ℬ)

/-- The inclusion `a ↦ a ⊗ 1`, as a map of rings that need not preserve `1`. -/
def leftFactor : A →ₙ+* A ⊗[k] B :=
  ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) : A →+* A ⊗[k] B).toNonUnitalRingHom

/-- The inclusion `b ↦ 1 ⊗ b`, as a map of rings that need not preserve `1`. -/
def rightFactor : B →ₙ+* A ⊗[k] B :=
  ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) : B →+* A ⊗[k] B).toNonUnitalRingHom

variable {𝒜 ℬ}

/-- **A split factor.** A nonzero finite-dimensional graded module over `A ⊗ B`, `B` split,
contains an outer product `X ⊠ Y` with `Y` simple and generated in a degree `d` in which the
module is not zero, the degrees of `X` being those of the module minus `d`. -/
theorem exists_outer_injective (hsplit : IsSplit k ℬ)
    (V : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) [Module.Finite k (Base V)]
    (hV : ∃ x : V, x ≠ 0) :
    ∃ (X : GradedModuleCatB 𝒜) (Y : GradedModuleCatB ℬ) (d : ℤ) (y : Y) (ψ : outer X Y ⟶ V),
      Module.Finite k (Base X) ∧ Module.Finite k (Base Y) ∧
      (y ∈ Y.deg d ∧ y ≠ 0 ∧ Submodule.span B {y} = ⊤) ∧ V.deg d ≠ ⊥ ∧
      (∀ n, V.deg (n + d) = ⊥ → X.deg n = ⊥) ∧ (∀ n, V.deg n = ⊥ → Y.deg n = ⊥) ∧
      Function.Injective ψ.1 ∧ ∃ z, ψ.1 z ≠ 0 := by
  -- the module over the second factor and a simple submodule of it
  let R := (restrict (rightFactor : B →ₙ+* A ⊗[k] B) fun _ _ hb =>
    includeRight_mem (𝒜 := 𝒜) hb).obj V
  let toV : Base R →ₗ[k] Base V :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        show ((1 : A) ⊗ₜ[k] algebraMap k B r) • (x.1 : V) = algebraMap k (A ⊗[k] B) r • (x.1 : V)
        refine congrArg (· • (x.1 : V)) ?_
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul]
        rfl }
  have hR : Module.Finite k (Base R) := Module.Finite.of_injective toV Subtype.val_injective
  have hR0 : ∃ x : R, x ≠ 0 := by
    obtain ⟨x, hx⟩ := hV
    exact ⟨⟨x, show ((1 : A) ⊗ₜ[k] (1 : B)) • x = x from one_smul _ x⟩,
      fun h => hx (congrArg Subtype.val h)⟩
  obtain ⟨Y, f, hY, hYfin, hf⟩ := exists_isSimple_mono hR0
  obtain ⟨d, y₀, hy₀, hy₀0⟩ := hY.exists_mem_deg_ne_zero
  have htop := hY.span_singleton_eq_top hy₀ hy₀0
  -- the elements on which the second factor acts as on `y₀`
  let L := (restrict (leftFactor : A →ₙ+* A ⊗[k] B) fun _ _ ha =>
    includeLeft_mem (ℬ := ℬ) ha).obj V
  have hcomm : ∀ (a : A) (b : B) (v : V), ((1 : A) ⊗ₜ[k] b) • (a ⊗ₜ[k] (1 : B)) • v =
      (a ⊗ₜ[k] (1 : B)) • ((1 : A) ⊗ₜ[k] b) • v := fun a b v => by
    rw [← mul_smul, ← mul_smul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  let X₀ : Submodule A L :=
    { carrier := {v | ∀ b : B, b • y₀ = 0 → ((1 : A) ⊗ₜ[k] b) • (v.1 : V) = 0}
      add_mem' := fun hv hw b hb => (smul_add _ _ _).trans (by rw [hv b hb, hw b hb, add_zero])
      zero_mem' := fun b _ => smul_zero _
      smul_mem' := fun a v hv b hb => (hcomm a b v.1).trans (by rw [hv b hb, smul_zero]) }
  have hX₀ : L.IsHomogeneous X₀ := by
    refine (isHomogeneous_iff_component_mem X₀).2 fun l v hv b hb => ?_
    let _ : DirectSum.Decomposition L.deg := L.isInternal.chooseDecomposition
    let _ : DirectSum.Decomposition V.deg := V.isInternal.chooseDecomposition
    have hmem := GradedModule.component_mem L.isInternal l v
    set w := GradedModule.component L.isInternal l v with hw
    rw [← DirectSum.sum_support_decompose ℬ b, TensorProduct.tmul_sum, Finset.sum_smul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hbi : (DirectSum.decompose ℬ b i : B) • y₀ = 0 := by
      have h := decompose_smul_eq hy₀ (n := i + d) (b := b) (hb ▸ zero_mem _)
      rw [add_sub_cancel_right] at h
      exact h.trans hb
    -- a homogeneous element of `B` commutes with taking components
    have key : ∀ u : V, ((1 : A) ⊗ₜ[k] (DirectSum.decompose ℬ b i : B)) •
        GradedModule.component V.isInternal l u = GradedModule.component V.isInternal (i + l)
          (((1 : A) ⊗ₜ[k] (DirectSum.decompose ℬ b i : B)) • u) := fun u => by
      induction u using GradedModule.induction_of_isInternal V.isInternal with
      | zero => simp
      | homogeneous j u hu =>
        have hbu := V.smul_mem (includeRight_mem (𝒜 := 𝒜) (DirectSum.decompose ℬ b i).2) hu
        by_cases hjl : j = l
        · subst hjl
          rw [GradedModule.component_of_mem V.isInternal hu,
            GradedModule.component_of_mem V.isInternal hbu]
        · rw [GradedModule.component_of_mem_ne V.isInternal hu hjl,
            GradedModule.component_of_mem_ne V.isInternal hbu (by omega), smul_zero]
      | add u u' hu hu' => simp only [map_add, smul_add, hu, hu']
    let ι : L →+ V := { toFun := fun u => u.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hι : ∀ u : L, ι (GradedModule.component L.isInternal l u) =
        GradedModule.component V.isInternal l (ι u) := fun u => by
      induction u using GradedModule.induction_of_isInternal L.isInternal with
      | zero => simp only [map_zero]
      | homogeneous j u hu =>
        have hu' : ι u ∈ V.deg j := hu
        by_cases hjl : j = l
        · subst hjl
          rw [GradedModule.component_of_mem L.isInternal hu,
            GradedModule.component_of_mem V.isInternal hu']
        · rw [GradedModule.component_of_mem_ne L.isInternal hu hjl,
            GradedModule.component_of_mem_ne V.isInternal hu' hjl, map_zero]
      | add u u' hu hu' => simp only [map_add, hu, hu']
    show _ • ι w = 0
    rw [hw, hι v, key (ι v), show ((1 : A) ⊗ₜ[k] (DirectSum.decompose ℬ b i : B)) • ι v = 0 from
      hv _ hbi, map_zero]
  let X := (subObj X₀ hX₀).shift (-d)
  have hmemX : ∀ n, ∀ x ∈ X.deg n, (x.1.1 : V) ∈ V.deg (n + d) := fun n x hx => by
    have h : (x.1.1 : V) ∈ V.deg (n - -d) := hx
    rwa [sub_neg_eq_add] at h
  -- the pairing
  have hrep : ∀ y : Y, ∃ b : B, b • y₀ = y := fun y =>
    Submodule.mem_span_singleton.1 (htop ▸ Submodule.mem_top : y ∈ Submodule.span B {y₀})
  choose σ hσ using hrep
  let pr : X →+ V := { toFun := fun x => x.1.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hpr : ∀ (a : A) (x : X), pr (a • x) = (a ⊗ₜ[k] (1 : B)) • pr x := fun _ _ => rfl
  have hwd : ∀ (x : X) (b : B) (y : Y), b • y₀ = y →
      ((1 : A) ⊗ₜ[k] σ y) • pr x = ((1 : A) ⊗ₜ[k] b) • pr x := fun x b y hb => by
    have h0 : ((1 : A) ⊗ₜ[k] (σ y - b)) • pr x = 0 :=
      x.2 _ (by rw [sub_smul, hσ, hb, sub_self])
    rw [← sub_eq_zero, ← sub_smul, ← TensorProduct.tmul_sub]
    exact h0
  have hrA : ∀ r : k, algebraMap k (A ⊗[k] B) r = algebraMap k A r ⊗ₜ[k] (1 : B) := fun r =>
    Algebra.TensorProduct.algebraMap_apply r
  have hprk : ∀ (r : k) (x : X),
      pr (algebraMap k A r • x) = algebraMap k (A ⊗[k] B) r • pr x := fun r x => by
    rw [hpr, hrA]
  have hleft : ∀ (r : k) (x : X) (y : Y), ((1 : A) ⊗ₜ[k] σ y) • pr (algebraMap k A r • x) =
      algebraMap k (A ⊗[k] B) r • ((1 : A) ⊗ₜ[k] σ y) • pr x := fun r x y => by
    rw [hprk, smul_smul, smul_smul, Algebra.commutes]
  have hadd : ∀ (x : X) (y y' : Y), ((1 : A) ⊗ₜ[k] σ (y + y')) • pr x =
      ((1 : A) ⊗ₜ[k] σ y) • pr x + ((1 : A) ⊗ₜ[k] σ y') • pr x := fun x y y' => by
    rw [hwd x (σ y + σ y') _ (by rw [add_smul, hσ, hσ]), TensorProduct.tmul_add, add_smul]
  have hright : ∀ (r : k) (x : X) (y : Y), ((1 : A) ⊗ₜ[k] σ (algebraMap k B r • y)) • pr x =
      algebraMap k (A ⊗[k] B) r • ((1 : A) ⊗ₜ[k] σ y) • pr x := fun r x y => by
    rw [hwd x (algebraMap k B r * σ y) _ (by rw [mul_smul, hσ]), smul_smul]
    refine congrArg (· • pr x) ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      TensorProduct.tmul_smul, smul_mul_assoc, one_mul]
  let β : Base X →ₗ[k] Base Y →ₗ[k] Base V :=
    LinearMap.mk₂ k (fun x y => ((1 : A) ⊗ₜ[k] σ y) • pr x)
      (fun x x' y => (congrArg _ (map_add pr x x')).trans (smul_add _ (pr x) (pr x')))
      (fun r x y => hleft r x y) (fun x y y' => hadd x y y') fun r x y => hright r x y
  let ψ₀ : Base X ⊗[k] Base Y →ₗ[k] Base V := TensorProduct.lift β
  have hψ₀ : ∀ (x : X) (y : Y) (b : B), b • y₀ = y →
      ψ₀ (outerMk X Y x y) = ((1 : A) ⊗ₜ[k] b) • pr x := fun x y b hb => hwd x b y hb
  have htm : ∀ (a : A) (b : B) (x : X) (y : Y), ((1 : A) ⊗ₜ[k] (b * σ y)) • pr (a • x) =
      (a ⊗ₜ[k] b) • ((1 : A) ⊗ₜ[k] σ y) • pr x := fun a b x y => by
    rw [hpr, smul_smul, smul_smul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hsmul : ∀ (t : A ⊗[k] B) (z : outer X Y), ψ₀ (t • z : outer X Y) = t • (ψ₀ z : V) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_smul, zero_smul]; exact map_zero ψ₀
    | add t t' ht ht' => rw [add_smul, add_smul, ← ht, ← ht']; exact map_add ψ₀ _ _
    | tmul a b =>
      induction z using outer_induction_mk with
      | zero => rw [smul_zero]; exact (map_zero ψ₀).trans ((smul_zero _).symm.trans
          (congrArg _ (map_zero ψ₀).symm))
      | add z z' hz hz' =>
        rw [smul_add]
        exact (map_add ψ₀ _ _).trans ((congrArg₂ (· + ·) hz hz').trans
          ((smul_add _ _ _).symm.trans (congrArg _ (map_add ψ₀ z z').symm)))
      | mk x y =>
        rw [outerMk_smul, hψ₀ _ _ (b * σ y) (by rw [mul_smul, hσ]), hψ₀ x y _ (hσ y)]
        exact htm a b x y
  have hdeg : ∀ l, ∀ z ∈ (outer X Y).deg l, (ψ₀ z : V) ∈ V.deg l := fun l z hz =>
    Submodule.tensorGrading_induction_add (p := fun z => (ψ₀ z : V) ∈ V.deg l)
      ((map_zero ψ₀).symm ▸ zero_mem _)
      (fun i j hij x hx y hy => by
        obtain ⟨b, hb, hby⟩ := exists_mem_smul_eq_of_span_eq_top hy₀ htop hy
        show (ψ₀ (outerMk X Y x y) : V) ∈ _
        rw [hψ₀ x y b hby]
        have h := V.smul_mem (includeRight_mem (𝒜 := 𝒜) hb) (hmemX i x hx)
        rwa [show j - d + (i + d) = l by omega] at h)
      (fun s t hs ht => (map_add ψ₀ s t).symm ▸ add_mem hs ht) hz
  -- a homogeneous basis of `Y`
  let bY := (Base.isInternal_deg Y).collectedBasis fun n => Module.Free.chooseBasis k (Base.deg Y n)
  have hinj : Function.Injective ψ₀ := by
    refine (injective_iff_map_eq_zero ψ₀).2 fun t ht => ?_
    obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right bY t
    rw [← hc]
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨e, -, hej, hei⟩ := exists_separating hsplit hY (fun i => (bY i : Y))
      (fun i => (Base.isInternal_deg Y).collectedBasis_mem _ i) bY.linearIndependent c.support j hj
    obtain ⟨g, hg⟩ : ∃ g : B, g • (bY j : Y) = y₀ := by
      obtain ⟨g, -, hg⟩ := exists_mem_smul_eq_of_span_eq_top
        ((Base.isInternal_deg Y).collectedBasis_mem _ j : (bY j : Y) ∈ Y.deg j.1)
        (hY.span_singleton_eq_top ((Base.isInternal_deg Y).collectedBasis_mem _ j)
          (bY.ne_zero j)) hy₀
      exact ⟨g, hg⟩
    have h0 : c j = 0 := by
      have h1 : ((1 : A) ⊗ₜ[k] (g * e)) • (ψ₀ t : V) = 0 := by rw [ht]; exact smul_zero _
      rw [← hc, Finsupp.sum, map_sum] at h1
      have hrσ : ∀ (x : X) (y : Y) (r : B), ((1 : A) ⊗ₜ[k] r) • ((1 : A) ⊗ₜ[k] σ y) • pr x =
          ((1 : A) ⊗ₜ[k] σ (r • y)) • pr x := fun x y r => by
        rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          hwd x (r * σ y) (r • y) (by rw [mul_smul, hσ])]
      have h2 : ∀ (x : X) (y : Y) (r : B), r • y = y₀ →
          ((1 : A) ⊗ₜ[k] r) • (ψ₀ (outerMk X Y x y) : V) = pr x := fun x y r hr => by
        refine ((congrArg _ (hψ₀ x y _ (hσ y))).trans (hrσ x y r)).trans ?_
        rw [hr, hwd x 1 y₀ (one_smul _ _)]
        exact one_smul _ _
      have h3 : ∀ (x : X) (y : Y) (r : B), r • y = 0 →
          ((1 : A) ⊗ₜ[k] r) • (ψ₀ (outerMk X Y x y) : V) = 0 := fun x y r hr => by
        refine ((congrArg _ (hψ₀ x y _ (hσ y))).trans (hrσ x y r)).trans ?_
        rw [hr, hwd x 0 0 (zero_smul _ _), TensorProduct.tmul_zero, zero_smul]
        rfl
      have h4 : ∑ i ∈ c.support, ((1 : A) ⊗ₜ[k] (g * e)) • (ψ₀ (c i ⊗ₜ[k] bY i) : V) = 0 :=
        (Finset.smul_sum).symm.trans h1
      refine Subtype.ext (Subtype.ext (((h2 (c j) (bY j) (g * e) ?_).symm.trans
        ((Finset.sum_eq_single_of_mem (f := fun i =>
          ((1 : A) ⊗ₜ[k] (g * e)) • (ψ₀ (c i ⊗ₜ[k] bY i) : V)) j hj
          fun i hi hij => h3 (c i) (bY i) (g * e) ?_).symm.trans h4))))
      · exact (mul_smul g e (bY j : Y)).trans ((congrArg (g • ·) hej).trans hg)
      · exact (mul_smul g e (bY i : Y)).trans
          ((congrArg (g • ·) (hei i hi hij)).trans (smul_zero g : g • (0 : Y) = 0))
    simp [h0]
  -- the element `y₀` itself lies in `X₀`
  have hy₀V : ((f.1 y₀).1 : V) ∈ V.deg d := hom_mem_deg f hy₀
  let v₀ : X := ⟨⟨(f.1 y₀).1, show ((1 : A) ⊗ₜ[k] (1 : B)) • ((f.1 y₀).1 : V) = _ from
    one_smul _ _⟩, fun b hb => by
      show ((b • f.1 y₀ : R).1 : V) = 0
      rw [← map_smul, hb, map_zero]
      rfl⟩
  refine ⟨X, Y, d, y₀, ⟨{ toFun := ψ₀, map_add' := map_add ψ₀, map_smul' := hsmul }, hdeg⟩,
    ?_, hYfin, ⟨hy₀, hy₀0, htop⟩, ?_, fun n hn => ?_, fun n hn => ?_, hinj,
    ⟨outerMk X Y v₀ y₀, ?_⟩⟩
  · exact Module.Finite.of_injective
      ({ toFun := fun x => pr x, map_add' := fun _ _ => rfl, map_smul' := hprk } :
        Base X →ₗ[k] Base V) (Subtype.val_injective.comp Subtype.val_injective)
  · exact fun h => hy₀0 (hf (Subtype.ext ((AddSubgroup.mem_bot).1 (h ▸ hy₀V)) |>.trans
      (map_zero f.1).symm))
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (Subtype.ext ?_)
    exact (AddSubgroup.eq_bot_iff_forall _).1 hn _ (hmemX n x hx)
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => hf (Subtype.ext ?_)
    exact ((AddSubgroup.eq_bot_iff_forall _).1 hn _ (hom_mem_deg f hy)).trans
      (congrArg Subtype.val (map_zero f.1)).symm
  · show (ψ₀ (outerMk X Y v₀ y₀) : V) ≠ 0
    rw [hψ₀ v₀ y₀ 1 (one_smul _ _)]
    exact fun h => hy₀0 (hf ((Subtype.ext ((one_smul _ _).symm.trans h) : f.1 y₀ = 0).trans
      (map_zero f.1).symm))

end FloerLinks.Webster

end
