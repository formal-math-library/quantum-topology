import Canon.Lemmas.DerivedGeometry.EtaleLift.KernelHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Kernel cycles of a map with coefficients in an ordinary algebra

For an algebra `A` in degree zero, flat over the ground ring, a map `p : S ⟶ T` and an algebra
`P`, the cycles of the kernel of `(A ⊗ p) ⊗ P` are `A` tensor those of the kernel of `p ⊗ P`,
naturally in the algebra and in `P`.

## Main definitions

* `CommDGAlgCat.tensorShuffle`: the linear reshuffling `A ⊗ (S ⊗ P) ≅ (A ⊗ S) ⊗ P`.
* `CommDGAlgCat.kernelCyclesTensor`: the map on cycles of kernels.

## Main results

* `CommDGAlgCat.bijective_kernelCyclesTensor`
* `CommDGAlgCat.ordinaryTensorMap_mul_eq_zero`: a square-zero kernel stays square-zero.
-/

universe u

open CategoryTheory DirectSum
open scoped TensorProduct

noncomputable section

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k) (S P : CommDGAlgCat.{u} k)

/-- An ordinary algebra tensor a dg algebra. -/
abbrev ordinaryTensor : CommDGAlgCat.{u} k := tensor (ofAlgebra k A) S

/-- The reshuffling `A ⊗ (S ⊗ P) ≅ (A ⊗ S) ⊗ P`. -/
def tensorShuffle :
    A ⊗[k] (tensor S P).obj.carrier ≃ₗ[k] (tensor (ordinaryTensor A S) P).obj.carrier :=
  LinearEquiv.lTensor A (GradedTensorProduct.of k S.obj.deg P.obj.deg).symm ≪≫ₗ
    (TensorProduct.assoc k A S.obj.carrier P.obj.carrier).symm ≪≫ₗ
    LinearEquiv.rTensor P.obj.carrier
      (GradedTensorProduct.of k (ofAlgebra k A).obj.deg S.obj.deg) ≪≫ₗ
    GradedTensorProduct.of k (ordinaryTensor A S).obj.deg P.obj.deg

/-- The reshuffling on tensors. -/
theorem tensorShuffle_tm (a : A) (s : S.obj.carrier) (b : P.obj.carrier) :
    tensorShuffle A S P (a ⊗ₜ[k] (tm s b : (tensor S P).obj.carrier)) =
      tm (A := ordinaryTensor A S) (tm (A := ofAlgebra k A) a s) b :=
  rfl

variable {A S P}

/-- The reshuffling of the tensors with a fixed coefficient. -/
abbrev shuffleAt (a : A) :
    (tensor S P).obj.carrier →ₗ[k] (tensor (ordinaryTensor A S) P).obj.carrier :=
  (tensorShuffle A S P).toLinearMap ∘ₗ TensorProduct.mk k A (tensor S P).obj.carrier a

/-- The reshuffling respects degrees. -/
theorem tensorShuffle_mem {n : ℤ} {x : (tensor S P).obj.carrier} (hx : x ∈ tensorDeg S P n)
    (a : A) : tensorShuffle A S P (a ⊗ₜ x) ∈ (tensor (ordinaryTensor A S) P).obj.deg n := by
  refine (Submodule.span_le (p := ((tensor (ordinaryTensor A S) P).obj.deg n).comap
    (shuffleAt (S := S) (P := P) a))).2 ?_ hx
  rintro _ ⟨i, j, s, b, rfl, hs, hb, rfl⟩
  have h := tm_mem (A := ofAlgebra k A) (mem_degreeZeroDeg_zero a) hs
  rw [zero_add] at h
  exact tm_mem (A := ordinaryTensor A S) h hb

variable (A S P)

/-- The reshuffling commutes with the differentials. -/
theorem tensorShuffle_d :
    (tensor (ordinaryTensor A S) P).obj.d ∘ₗ (tensorShuffle A S P).toLinearMap =
      (tensorShuffle A S P).toLinearMap ∘ₗ LinearMap.lTensor A (tensor S P).obj.d := by
  refine TensorProduct.ext' fun a x => ?_
  refine LinearMap.congr_fun (f := (tensor (ordinaryTensor A S) P).obj.d ∘ₗ shuffleAt a)
    (g := shuffleAt a ∘ₗ (tensor S P).obj.d) (tensor_lhom_ext fun i j s b hs hb => ?_) x
  have h := tm_mem (A := ofAlgebra k A) (mem_degreeZeroDeg_zero a) hs
  rw [zero_add] at h
  refine (tensorD_tm (A := ordinaryTensor A S) b h).trans ?_
  refine Eq.trans ?_ (congrArg (shuffleAt (S := S) (P := P) a) (tensorD_tm b hs)).symm
  refine Eq.trans ?_ ((map_add (shuffleAt (S := S) (P := P) a) _ _).trans
    (congrArg₂ (· + ·) rfl (map_zsmul (shuffleAt (S := S) (P := P) a) _ _))).symm
  refine congrArg₂ (· + ·) (congrArg (fun c => tm (A := ordinaryTensor A S) c b) ?_) rfl
  refine (tensorD_tm (A := ofAlgebra k A) s (mem_degreeZeroDeg_zero a)).trans ?_
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  exact (congrArg (· + _) (zero_tm s)).trans (zero_add _)

/-- The part of degree `n`. -/
def homogeneousPart (X : CommDGAlgCat.{u} k) (n : ℤ) : X.obj.carrier →ₗ[k] X.obj.carrier :=
  (X.obj.deg n).subtype ∘ₗ DirectSum.component k ℤ (fun i => X.obj.deg i) n ∘ₗ
    (decomposeLinearEquiv X.obj.deg).toLinearMap

variable {A S P}

/-- The part of degree `n` of a homogeneous element. -/
theorem homogeneousPart_of_mem {X : CommDGAlgCat.{u} k} {m : ℤ} {x : X.obj.carrier}
    (hx : x ∈ X.obj.deg m) (n : ℤ) :
    homogeneousPart X n x = if m = n then x else 0 := by
  have h : decomposeLinearEquiv X.obj.deg x = lof k ℤ (fun i => X.obj.deg i) m ⟨x, hx⟩ :=
    decomposeLinearEquiv_apply_coe _ m ⟨x, hx⟩
  rw [homogeneousPart, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    DirectSum.component.of]
  split_ifs with hmn
  · subst hmn
    rfl
  · rfl

/-- An element is of degree `n` when it is its part of degree `n`. -/
theorem mem_iff_homogeneousPart {X : CommDGAlgCat.{u} k} {n : ℤ} {x : X.obj.carrier} :
    x ∈ X.obj.deg n ↔ homogeneousPart X n x = x :=
  ⟨fun h => (homogeneousPart_of_mem h n).trans (if_pos rfl), fun h => h ▸ Submodule.coe_mem _⟩

variable (A S P)

/-- The reshuffling commutes with taking parts of a degree. -/
theorem tensorShuffle_homogeneousPart (n : ℤ) :
    homogeneousPart (tensor (ordinaryTensor A S) P) n ∘ₗ (tensorShuffle A S P).toLinearMap =
      (tensorShuffle A S P).toLinearMap ∘ₗ
        LinearMap.lTensor A (homogeneousPart (tensor S P) n) := by
  refine TensorProduct.ext' fun a x => ?_
  refine LinearMap.congr_fun (f := homogeneousPart _ n ∘ₗ shuffleAt a)
    (g := shuffleAt a ∘ₗ homogeneousPart (tensor S P) n)
    (tensor_lhom_ext fun i j s b hs hb => ?_) x
  refine (homogeneousPart_of_mem (X := tensor (ordinaryTensor A S) P)
    (tensorShuffle_mem (tm_mem hs hb) a) n).trans ?_
  refine Eq.trans ?_ (congrArg (shuffleAt (S := S) (P := P) a)
    (homogeneousPart_of_mem (X := tensor S P) (tm_mem hs hb) n)).symm
  split_ifs with h
  · exact Eq.trans (b := shuffleAt (S := S) (P := P) a (tm s b)) rfl
      (congrArg (shuffleAt (S := S) (P := P) a) (if_pos h).symm)
  · exact (map_zero (shuffleAt (S := S) (P := P) a)).symm.trans
      (congrArg (shuffleAt (S := S) (P := P) a) (if_neg h).symm)

variable {S} {T : CommDGAlgCat.{u} k} (p : S ⟶ T)

/-- The map `A ⊗ p`. -/
abbrev ordinaryTensorMap : ordinaryTensor A S ⟶ ordinaryTensor A T :=
  tensorMap (𝟙 (ofAlgebra k A)) p

/-- The reshuffling commutes with the maps. -/
theorem tensorShuffle_map :
    (tensorMap (ordinaryTensorMap A p) (𝟙 P)).hom.toAlgHom.toLinearMap ∘ₗ
        (tensorShuffle A S P).toLinearMap =
      (tensorShuffle A T P).toLinearMap ∘ₗ
        LinearMap.lTensor A (tensorMap p (𝟙 P)).hom.toAlgHom.toLinearMap := by
  refine TensorProduct.ext' fun a x => ?_
  exact LinearMap.congr_fun
    (f := (tensorMap (ordinaryTensorMap A p) (𝟙 P)).hom.toAlgHom.toLinearMap ∘ₗ shuffleAt a)
    (g := shuffleAt a ∘ₗ (tensorMap p (𝟙 P)).hom.toAlgHom.toLinearMap)
    (tensor_lhom_ext fun i j s b _ _ => rfl) x

variable (n : ℤ)

/-- The kernel cycles, as the kernel of one map. -/
theorem exact_kernelCycles {X Y : CommDGAlgCat.{u} k} (q : X ⟶ Y) :
    Function.Exact (kernelCycles q n).subtype
      ((LinearMap.id - homogeneousPart X n).prod (X.obj.d.prod q.hom.toAlgHom.toLinearMap)) := by
  intro x
  rw [Set.mem_range]
  refine ⟨fun h => ⟨⟨x, mem_kernelCycles.2 ⟨mem_iff_homogeneousPart.2 (sub_eq_zero.1
    (congrArg Prod.fst h)).symm, congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.2) h⟩⟩, rfl⟩,
    ?_⟩
  rintro ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨h₁, h₂, h₃⟩ := mem_kernelCycles.1 hy
  exact Prod.ext (sub_eq_zero.2 (mem_iff_homogeneousPart.1 h₁).symm) (Prod.ext h₂ h₃)

/-- `A` tensor the kernel cycles, in the kernel cycles. -/
def kernelCyclesTensor :
    A ⊗[k] kernelCycles (tensorMap p (𝟙 P)) n →ₗ[k]
      kernelCycles (tensorMap (ordinaryTensorMap A p) (𝟙 P)) n :=
  LinearMap.codRestrict _
    ((tensorShuffle A S P).toLinearMap ∘ₗ
      LinearMap.lTensor A (kernelCycles (tensorMap p (𝟙 P)) n).subtype) fun y => by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' hy hy' => rw [map_add]; exact add_mem hy hy'
    | tmul a x =>
      obtain ⟨h₁, h₂, h₃⟩ := mem_kernelCycles.1 x.2
      refine mem_kernelCycles.2 ⟨tensorShuffle_mem h₁ a, ?_, ?_⟩
      · exact (LinearMap.congr_fun (tensorShuffle_d A S P) (a ⊗ₜ x.1)).trans
          ((congrArg (fun z => tensorShuffle A S P (a ⊗ₜ z)) h₂).trans
            ((congrArg (tensorShuffle A _ P) (TensorProduct.tmul_zero _ _)).trans (map_zero _)))
      · exact (LinearMap.congr_fun (tensorShuffle_map A P p) (a ⊗ₜ x.1)).trans
          ((congrArg (fun z => tensorShuffle A T P (a ⊗ₜ z)) h₃).trans
            ((congrArg (tensorShuffle A _ P) (TensorProduct.tmul_zero _ _)).trans (map_zero _)))

/-- The map on a pure tensor. -/
theorem coe_kernelCyclesTensor_tmul (a : A) (x : kernelCycles (tensorMap p (𝟙 P)) n) :
    (kernelCyclesTensor A P p n (a ⊗ₜ x)).1 = tensorShuffle A S P (a ⊗ₜ x.1) :=
  rfl

/-- **For a flat algebra the kernel cycles with coefficients are the tensor product.** -/
theorem bijective_kernelCyclesTensor [Module.Flat k A] :
    Function.Bijective (kernelCyclesTensor A P p n) := by
  let q := tensorMap p (𝟙 P)
  let q' := tensorMap (ordinaryTensorMap A p) (𝟙 P)
  refine ⟨fun y y' h => ?_, fun x => ?_⟩
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
      ((tensorShuffle A S P).injective (congrArg Subtype.val h))
  let L := (LinearMap.id - homogeneousPart (tensor S P) n).prod
    ((tensor S P).obj.d.prod q.hom.toAlgHom.toLinearMap)
  obtain ⟨h₁, h₂, h₃⟩ := mem_kernelCycles.1 x.2
  let z := (tensorShuffle A S P).symm x.1
  have hz : tensorShuffle A S P z = x.1 := (tensorShuffle A S P).apply_symm_apply _
  have e₁ : LinearMap.lTensor A (LinearMap.id - homogeneousPart (tensor S P) n) z = 0 := by
    refine (tensorShuffle A S P).injective ?_
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, map_zero, sub_eq_zero]
    refine hz.trans ((mem_iff_homogeneousPart.1 h₁).symm.trans ?_)
    rw [← hz]
    exact LinearMap.congr_fun (tensorShuffle_homogeneousPart A S P n) z
  have e₂ : LinearMap.lTensor A (tensor S P).obj.d z = 0 := by
    refine (tensorShuffle A S P).injective ?_
    rw [map_zero]
    refine (LinearMap.congr_fun (tensorShuffle_d A S P) z).symm.trans ?_
    exact (congrArg (tensorD (ordinaryTensor A S) P) hz).trans h₂
  have e₃ : LinearMap.lTensor A q.hom.toAlgHom.toLinearMap z = 0 := by
    refine (tensorShuffle A T P).injective ?_
    rw [map_zero]
    refine (LinearMap.congr_fun (tensorShuffle_map A P p) z).symm.trans ?_
    exact (congrArg q'.hom.toAlgHom hz).trans h₃
  have hL : LinearMap.lTensor A L z = 0 := by
    refine (TensorProduct.prodRight k k A _ _).injective ?_
    have hr : ∀ w, TensorProduct.prodRight k k A _ _ (LinearMap.lTensor A L w) =
        (LinearMap.lTensor A (LinearMap.id - homogeneousPart (tensor S P) n) w,
          LinearMap.lTensor A ((tensor S P).obj.d.prod q.hom.toAlgHom.toLinearMap) w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | add v v' hv hv' => rw [map_add, map_add, hv, hv', Prod.mk_add_mk, ← map_add, ← map_add]
      | tmul a v => rfl
    have hr' : ∀ w, TensorProduct.prodRight k k A _ _
        (LinearMap.lTensor A ((tensor S P).obj.d.prod q.hom.toAlgHom.toLinearMap) w) =
        (LinearMap.lTensor A (tensor S P).obj.d w,
          LinearMap.lTensor A q.hom.toAlgHom.toLinearMap w) := fun w => by
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero]; rfl
      | add v v' hv hv' => rw [map_add, map_add, hv, hv', Prod.mk_add_mk, ← map_add, ← map_add]
      | tmul a v => rfl
    rw [hr, map_zero, e₁]
    refine Prod.ext rfl ((TensorProduct.prodRight k k A _ _).injective ?_)
    rw [hr', e₂, e₃]
    exact (map_zero _).symm
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact A (exact_kernelCycles n q) z).1 hL
  exact ⟨y, Subtype.ext ((congrArg (tensorShuffle A S P) hy).trans hz)⟩

variable {A P p n}

/-- The map is natural in the algebra and in the second factor. -/
theorem kernelCyclesTensor_natural {A' : CommAlgCat.{u} k} {P' : CommDGAlgCat.{u} k}
    (f : A ⟶ A') (g : P ⟶ P') (a : A) (x : kernelCycles (tensorMap p (𝟙 P)) n)
    (x' : kernelCycles (tensorMap p (𝟙 P')) n)
    (hx : (tensorMap (𝟙 S) g).hom.toAlgHom x.1 = x'.1) :
    (tensorMap (tensorMap ((ofAlgebraFunctor k).map f) (𝟙 S)) g).hom.toAlgHom
        (kernelCyclesTensor A P p n (a ⊗ₜ x)).1 =
      (kernelCyclesTensor A' P' p n (f.hom a ⊗ₜ x')).1 := by
  rw [coe_kernelCyclesTensor_tmul, coe_kernelCyclesTensor_tmul, ← hx]
  exact LinearMap.congr_fun
    (f := (tensorMap (tensorMap ((ofAlgebraFunctor k).map f) (𝟙 S)) g).hom.toAlgHom.toLinearMap ∘ₗ
      shuffleAt a)
    (g := shuffleAt (f.hom a) ∘ₗ (tensorMap (𝟙 S) g).hom.toAlgHom.toLinearMap)
    (tensor_lhom_ext fun i j s b _ _ => rfl) x.1

/-- The kernel cycles of a commutative square of maps. -/
def kernelCyclesMap {X X' Y Y' : CommDGAlgCat.{u} k} {q : X ⟶ Y} {q' : X' ⟶ Y'} (g : X ⟶ X')
    (h : Y ⟶ Y') (w : g ≫ q' = q ≫ h) : kernelCycles q n →ₗ[k] kernelCycles q' n :=
  g.hom.toAlgHom.toLinearMap.restrict fun x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_kernelCycles.1 hx
    refine mem_kernelCycles.2 ⟨g.hom.map_mem h₁, ?_, ?_⟩
    · exact (g.hom.map_d x).symm.trans ((congrArg g.hom.toAlgHom h₂).trans (map_zero _))
    · exact (congrArg (fun e => e.hom.toAlgHom x) w).trans
        ((congrArg h.hom.toAlgHom h₃).trans (map_zero _))

/-- A coefficient is central in the product of tensors. -/
theorem tm_mul_tm_ordinary (a b : A) (s t : S.obj.carrier) :
    (tm (A := ofAlgebra k A) a s : (ordinaryTensor A S).obj.carrier) *
        tm (A := ofAlgebra k A) b t = tm (A := ofAlgebra k A) (a * b) (s * t) := by
  induction s using DirectSum.Decomposition.inductionOn S.obj.deg with
  | zero => rw [tm_zero, zero_mul, zero_mul, tm_zero]
  | add s s' hs hs' => rw [tm_add, add_mul, hs, hs', add_mul, tm_add]
  | @homogeneous i s =>
    refine (tm_mul (A := ofAlgebra k A) a t s.2 (mem_degreeZeroDeg_zero b)).trans ?_
    rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

variable (A) in
/-- For a flat algebra a square-zero kernel stays square-zero. -/
theorem ordinaryTensorMap_mul_eq_zero [Module.Flat k A]
    (hp : ∀ a b, p.hom.toAlgHom a = 0 → p.hom.toAlgHom b = 0 → a * b = 0)
    (x y : (ordinaryTensor A S).obj.carrier)
    (hx : (ordinaryTensorMap A p).hom.toAlgHom x = 0)
    (hy : (ordinaryTensorMap A p).hom.toAlgHom y = 0) : x * y = 0 := by
  let K := LinearMap.ker p.hom.toAlgHom.toLinearMap
  let e : A ⊗[k] S.obj.carrier ≃ₗ[k] (ordinaryTensor A S).obj.carrier :=
    GradedTensorProduct.of k (ofAlgebra k A).obj.deg S.obj.deg
  have hrange : ∀ z : (ordinaryTensor A S).obj.carrier,
      (ordinaryTensorMap A p).hom.toAlgHom z = 0 →
        ∃ w : A ⊗[k] K, e (LinearMap.lTensor A K.subtype w) = z := fun z hz => by
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact A
      (LinearMap.exact_subtype_ker_map p.hom.toAlgHom.toLinearMap) (e.symm z)).1 (by
        refine (GradedTensorProduct.of k (ofAlgebra k A).obj.deg T.obj.deg).injective ?_
        rw [map_zero]
        refine Eq.trans ?_ hz
        conv_rhs => rw [← e.apply_symm_apply z]
        generalize e.symm z = v
        induction v using TensorProduct.induction_on with
        | zero =>
          simp only [map_zero]
          exact (map_zero (ordinaryTensorMap A p).hom.toAlgHom).symm
        | add v v' hv hv' =>
          simp only [map_add, hv, hv']
          rfl
        | tmul a s => rfl)
    exact ⟨w, (congrArg e hw).trans (e.apply_symm_apply z)⟩
  obtain ⟨u, rfl⟩ := hrange x hx
  obtain ⟨v, rfl⟩ := hrange y hy
  clear hx hy
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_mul]
  | add u u' h h' => rw [map_add, map_add, add_mul, h, h', add_zero]
  | tmul a s =>
    induction v using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, mul_zero]
    | add v v' h h' => rw [map_add, map_add, mul_add, h, h', add_zero]
    | tmul b t =>
      refine (tm_mul_tm_ordinary a b s.1 t.1).trans ?_
      rw [hp _ _ (LinearMap.mem_ker.1 s.2) (LinearMap.mem_ker.1 t.2)]
      exact tm_zero _

end CommDGAlgCat

end
