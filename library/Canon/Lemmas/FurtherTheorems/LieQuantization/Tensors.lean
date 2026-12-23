import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.FormalHom.TensorInjective
import Canon.Lemmas.Quantization.SeriesCalculus
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensors over the power series ring as series of tensors

For a module `L` over `k⟦h⟧` that is isomorphic to `V⟦h⟧`, the tensors of `L ⊗ L` and of
`L ⊗ (L ⊗ L)` give series with coefficients in `V ⊗ V` and in `V ⊗ (V ⊗ V)`.  These maps carry the
formulas that define a Lie bialgebra `L` over the ring `k⟦h⟧` to formulas for coefficients, and they
are bijective when `V` has finite dimension.

## Main definitions

* `FurtherTheorems.LieQuantization.Tensors.two`, `FurtherTheorems.LieQuantization.Tensors.three`: these
  maps.
-/

noncomputable section

universe u v

open FormalLinearMap
open Finset (antidiagonal)
open scoped TensorProduct PowerSeries

namespace FurtherTheorems.LieQuantization.Tensors

section Formulas

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]

variable (R L) in
/-- The bracket of a Lie algebra as a bilinear map. -/
def br : L →ₗ[R] L →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

@[simp]
theorem br_apply (x y : L) : br R L x y = ⁅x, y⁆ :=
  rfl

/-- The adjoint action on `L ⊗ L`, one factor at a time. -/
theorem lie_eq (x : L) (t : L ⊗[R] L) :
    ⁅x, t⁆ = (br R L x).rTensor L t + (br R L x).lTensor L t := by
  induction t with
  | zero => simp
  | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right]
  | add s t hs ht => rw [lie_add, hs, ht, map_add, map_add]; abel

/-- The exchange of the first two factors of `V ⊗ (V ⊗ V)`, by way of `(V ⊗ V) ⊗ V`. -/
theorem leftComm_eq {V : Type*} [AddCommGroup V] [Module R V] (t : V ⊗[R] (V ⊗[R] V)) :
    TensorProduct.leftComm R V V V t = TensorProduct.assoc R V V V
      ((TensorProduct.comm R V V).toLinearMap.rTensor V ((TensorProduct.assoc R V V V).symm t)) :=
  rfl

/-- The cobracket of a Lie bialgebra is a cocycle. -/
theorem cobracket_lie (B : LieBialgebra R L) (x y : L) :
    B.cobracket ⁅x, y⁆ = ⁅x, B.cobracket y⁆ - ⁅y, B.cobracket x⁆ := by
  have h := LieModule.Cohomology.d₁₂_apply_apply R L (L ⊗[R] L) B.cobracket x y
  rw [B.cocycle] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- The antisymmetric tensors are the differences of a tensor and its flip. -/
theorem mem_span_iff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (s : V ⊗[R] V) :
    s ∈ Submodule.span R {t | ∃ a b : V, t = a ⊗ₜ b - b ⊗ₜ a} ↔
      ∃ t, s = t - TensorProduct.comm R V V t := by
  refine ⟨fun h => ?_, ?_⟩
  · induction h using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add s t _ _ hs ht =>
      obtain ⟨⟨s, rfl⟩, t, rfl⟩ := hs, ht
      exact ⟨s + t, by rw [map_add]; abel⟩
    | smul c s _ hs =>
      obtain ⟨s, rfl⟩ := hs
      exact ⟨c • s, by rw [map_smul, smul_sub]⟩
    | mem s hs =>
      obtain ⟨a, b, rfl⟩ := hs
      exact ⟨a ⊗ₜ b, by rw [TensorProduct.comm_tmul]⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | zero => simp
    | tmul a b => exact Submodule.subset_span ⟨a, b, by rw [TensorProduct.comm_tmul]⟩
    | add s t hs ht => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ hs ht

end Formulas

variable {k : Type u} [Field k]

open FormalHom (Series const applySeries_single applySeries_apply)
open FormalHom.Series (mk ofHom tmul tmulBilin coeff_ofHom coeff_mk)
open TensorProduct (assoc leftComm comm)

section Series

/-- The constant series of a vector. -/
abbrev cst {V : Type*} [AddCommGroup V] (x : V) : Series V :=
  mk (Pi.single 0 x)

/-- Two `k⟦h⟧`-linear maps out of `V⟦h⟧` that agree on `V` are equal. -/
theorem linearMap_ext {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {F G : Series V →ₗ[k⟦X⟧] Series W} (h : ∀ x : V, F (cst x) = G (cst x)) : F = G := by
  obtain ⟨a, rfl⟩ := FormalHom.Series.ofHom_surjective F
  obtain ⟨b, rfl⟩ := FormalHom.Series.ofHom_surjective G
  congr 1
  funext n
  ext x
  simpa [applySeries_single] using congrFun (congrArg FormalHom.Series.coeff (h x)) n

/-- A constant series of linear maps on a constant series. -/
theorem ofHom_const_cst {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (x : V) : ofHom (const f) (cst x) = cst (f x) := by
  refine FormalHom.Series.ext (funext fun n => ?_)
  rw [coeff_ofHom, coeff_mk, coeff_mk, applySeries_single]
  rcases n with _ | n <;> simp

/-- The constant series of a sum. -/
theorem cst_add {V : Type*} [AddCommGroup V] (x y : V) : cst (x + y) = cst x + cst y :=
  FormalHom.Series.ext (by rw [coeff_mk, Pi.single_add]; rfl)

/-- The constant series of zero. -/
theorem cst_zero {V : Type*} [AddCommGroup V] : cst (0 : V) = 0 :=
  FormalHom.Series.ext (by rw [coeff_mk, Pi.single_zero]; rfl)

/-- A series of linear maps on a constant series. -/
theorem ofHom_cst {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → V →ₗ[k] W) (x : V) : ofHom f (cst x) = mk fun n => f n x :=
  FormalHom.Series.ext (funext fun n => by rw [coeff_ofHom, coeff_mk, coeff_mk, applySeries_single])

/-- The coefficients of the image under a series of linear maps. -/
theorem coeff_ofHom_apply {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : ℕ → V →ₗ[k] W) (v : Series V) (n : ℕ) :
    (ofHom f v).coeff n = ∑ p ∈ antidiagonal n, f p.1 (v.coeff p.2) := by
  rw [coeff_ofHom, applySeries_apply]

/-- The coefficients of the image under a constant series of linear maps. -/
theorem coeff_ofHom_const {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (v : Series V) (n : ℕ) :
    (ofHom (const f) v).coeff n = f (v.coeff n) := by
  rw [coeff_ofHom, FormalHom.applySeries_const]

/-- The tensor square of a series of linear maps acts on both factors. -/
theorem ofHom_seriesTensor_tmul {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : ℕ → V →ₗ[k] W) (v w : Series V) :
    ofHom (seriesTensor f f) (tmul k v w) = tmul k (ofHom f v) (ofHom f w) := by
  rw [seriesTensor_eq_comp, FormalHom.Series.ofHom_comp, LinearMap.comp_apply,
    FormalHom.Series.ofHom_lTensor_tmul, FormalHom.Series.ofHom_rTensor_tmul]

end Series

section Tensors

variable {V : Type v} [AddCommGroup V] [Module k V] {L : Type v} [AddCommGroup L] [Module k⟦X⟧ L]
  (e : Series V ≃ₗ[k⟦X⟧] L)

/-- The tensors of `L ⊗ L` as series with coefficients in `V ⊗ V`, for `L ≃ V⟦h⟧`. -/
def two : L ⊗[k⟦X⟧] L →ₗ[k⟦X⟧] Series (V ⊗[k] V) :=
  TensorProduct.lift ((tmulBilin k V V).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap)

/-- The value on a pure tensor. -/
theorem two_tmul (a b : L) : two e (a ⊗ₜ b) = tmul k (e.symm a) (e.symm b) :=
  rfl

/-- The tensors of `L ⊗ (L ⊗ L)` as series with coefficients in `V ⊗ (V ⊗ V)`. -/
def three : L ⊗[k⟦X⟧] (L ⊗[k⟦X⟧] L) →ₗ[k⟦X⟧] Series (V ⊗[k] (V ⊗[k] V)) :=
  TensorProduct.lift ((tmulBilin k V (V ⊗[k] V)).compl₁₂ e.symm.toLinearMap (two e))

/-- The value on a pure tensor. -/
theorem three_tmul (a : L) (t : L ⊗[k⟦X⟧] L) : three e (a ⊗ₜ t) = tmul k (e.symm a) (two e t) :=
  rfl

variable {e} {F : L →ₗ[k⟦X⟧] L} {f : ℕ → V →ₗ[k] V} {D : L →ₗ[k⟦X⟧] L ⊗[k⟦X⟧] L}
  {d : ℕ → V →ₗ[k] V ⊗[k] V}

/-- A map of `L` with the coefficients `f`, on the first factor. -/
theorem two_rTensor (h : ∀ v, F (e v) = e (ofHom f v)) (t : L ⊗[k⟦X⟧] L) :
    two e (F.rTensor L t) = ofHom (FormalHom.rTensor V f) (two e t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    obtain ⟨v, rfl⟩ := e.surjective a
    rw [LinearMap.rTensor_tmul, two_tmul, two_tmul, FormalHom.Series.ofHom_rTensor_tmul, h,
      e.symm_apply_apply, e.symm_apply_apply]

/-- A map of `L` with the coefficients `f`, on the second factor. -/
theorem two_lTensor (h : ∀ v, F (e v) = e (ofHom f v)) (t : L ⊗[k⟦X⟧] L) :
    two e (F.lTensor L t) = ofHom (FormalHom.lTensor V f) (two e t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    obtain ⟨v, rfl⟩ := e.surjective b
    rw [LinearMap.lTensor_tmul, two_tmul, two_tmul, FormalHom.Series.ofHom_lTensor_tmul, h,
      e.symm_apply_apply, e.symm_apply_apply]

/-- A map from `L` to `L ⊗ L` with the coefficients `d`, on the second factor. -/
theorem three_lTensor (h : ∀ v, two e (D (e v)) = ofHom d v) (t : L ⊗[k⟦X⟧] L) :
    three e (D.lTensor L t) = ofHom (FormalHom.lTensor V d) (two e t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    obtain ⟨v, rfl⟩ := e.surjective b
    rw [LinearMap.lTensor_tmul, three_tmul, two_tmul, FormalHom.Series.ofHom_lTensor_tmul, h,
      e.symm_apply_apply]

/-- The tensor product of series is associative. -/
theorem assoc_tmul (a b c : Series V) :
    ofHom (const (assoc k V V V).toLinearMap) (tmul k (tmul k a b) c) =
      tmul k a (tmul k b c) := by
  have h₁ (x y z : V) : ofHom (const (assoc k V V V).toLinearMap)
      (tmul k (tmul k (cst x) (cst y)) (cst z)) = tmul k (cst x) (tmul k (cst y) (cst z)) := by
    simp only [cst, FormalHom.Series.tmul_mk_single]
    exact ofHom_const_cst _ _
  have h₂ (x y : V) (c : Series V) : ofHom (const (assoc k V V V).toLinearMap)
      (tmul k (tmul k (cst x) (cst y)) c) = tmul k (cst x) (tmul k (cst y) c) :=
    LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (assoc k V V V).toLinearMap) ∘ₗ tmulBilin k _ _ (tmul k (cst x) (cst y)))
      (G := tmulBilin k _ _ (cst x) ∘ₗ tmulBilin k _ _ (cst y)) (h₁ x y)) c
  have h₃ (x : V) (b c : Series V) : ofHom (const (assoc k V V V).toLinearMap)
      (tmul k (tmul k (cst x) b) c) = tmul k (cst x) (tmul k b c) :=
    LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (assoc k V V V).toLinearMap) ∘ₗ (tmulBilin k _ _).flip c ∘ₗ
        tmulBilin k _ _ (cst x))
      (G := tmulBilin k _ _ (cst x) ∘ₗ (tmulBilin k _ _).flip c) fun y => h₂ x y c) b
  exact LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (assoc k V V V).toLinearMap) ∘ₗ (tmulBilin k _ _).flip c ∘ₗ
        (tmulBilin k _ _).flip b)
      (G := (tmulBilin k _ _).flip (tmul k b c)) fun x => h₃ x b c) a

/-- The exchange of the first two factors of a tensor product of series. -/
theorem leftComm_tmul (a b c : Series V) :
    ofHom (const (leftComm k V V V).toLinearMap) (tmul k a (tmul k b c)) =
      tmul k b (tmul k a c) := by
  have h₁ (x y z : V) : ofHom (const (leftComm k V V V).toLinearMap)
      (tmul k (cst x) (tmul k (cst y) (cst z))) = tmul k (cst y) (tmul k (cst x) (cst z)) := by
    simp only [cst, FormalHom.Series.tmul_mk_single]
    exact ofHom_const_cst _ _
  have h₂ (x y : V) (c : Series V) :
      ofHom (const (leftComm k V V V).toLinearMap)
        (tmul k (cst x) (tmul k (cst y) c)) = tmul k (cst y) (tmul k (cst x) c) :=
    LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (leftComm k V V V).toLinearMap) ∘ₗ tmulBilin k _ _ (cst x) ∘ₗ
        tmulBilin k _ _ (cst y))
      (G := tmulBilin k _ _ (cst y) ∘ₗ tmulBilin k _ _ (cst x)) (h₁ x y)) c
  have h₃ (x : V) (b c : Series V) :
      ofHom (const (leftComm k V V V).toLinearMap)
        (tmul k (cst x) (tmul k b c)) = tmul k b (tmul k (cst x) c) :=
    LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (leftComm k V V V).toLinearMap) ∘ₗ tmulBilin k _ _ (cst x) ∘ₗ
        (tmulBilin k _ _).flip c)
      (G := (tmulBilin k _ _).flip (tmul k (cst x) c)) fun y => h₂ x y c) b
  exact LinearMap.congr_fun (linearMap_ext (F := ofHom (const
      (leftComm k V V V).toLinearMap) ∘ₗ (tmulBilin k _ _).flip (tmul k b c))
      (G := tmulBilin k _ _ b ∘ₗ (tmulBilin k _ _).flip c) fun x => h₃ x b c) a

/-- The value on a tensor of `(L ⊗ L) ⊗ L`. -/
theorem three_assoc (s : L ⊗[k⟦X⟧] L) (b : L) :
    three e (assoc k⟦X⟧ L L L (s ⊗ₜ b)) =
      ofHom (const (assoc k V V V).toLinearMap)
        (tmul k (two e s) (e.symm b)) := by
  induction s with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero,
      ← FormalHom.Series.tmulBilin_apply, map_zero, LinearMap.zero_apply, map_zero]
  | add s t hs ht => rw [TensorProduct.add_tmul, map_add, map_add, hs, ht, map_add,
      FormalHom.Series.add_tmul, map_add]
  | tmul a a' => rw [TensorProduct.assoc_tmul, three_tmul, two_tmul, two_tmul, assoc_tmul]

/-- A map from `L` to `L ⊗ L` with the coefficients `d`, on the first factor. -/
theorem three_rTensor (h : ∀ v, two e (D (e v)) = ofHom d v) (t : L ⊗[k⟦X⟧] L) :
    three e (assoc k⟦X⟧ L L L (D.rTensor L t)) =
      ofHom (const (assoc k V V V).toLinearMap)
        (ofHom (FormalHom.rTensor V d) (two e t)) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    obtain ⟨v, rfl⟩ := e.surjective a
    rw [LinearMap.rTensor_tmul, three_assoc, two_tmul, FormalHom.Series.ofHom_rTensor_tmul, h,
      e.symm_apply_apply]

/-- The exchange of the first two factors. -/
theorem three_leftComm (t : L ⊗[k⟦X⟧] (L ⊗[k⟦X⟧] L)) :
    three e (leftComm k⟦X⟧ L L L t) =
      ofHom (const (leftComm k V V V).toLinearMap) (three e t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a t =>
    induction t with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul b c =>
      rw [TensorProduct.leftComm_tmul, three_tmul, three_tmul, two_tmul, two_tmul, leftComm_tmul]

variable (e) in
/-- The coefficients of an antisymmetric tensor are antisymmetric. -/
theorem coeff_two_mem_span {t : L ⊗[k⟦X⟧] L}
    (ht : t ∈ Submodule.span k⟦X⟧ {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}) (n : ℕ) :
    (two e t).coeff n ∈ Submodule.span k {t | ∃ a b : V, t = a ⊗ₜ b - b ⊗ₜ a} := by
  induction ht using Submodule.span_induction generalizing n with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add s t _ _ hs ht => rw [map_add]; exact Submodule.add_mem _ (hs n) (ht n)
  | smul c t _ ht =>
    rw [map_smul, FormalHom.Series.coeff_smul_apply]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (ht p.2)
  | mem t ht =>
    obtain ⟨a, b, rfl⟩ := ht
    rw [map_sub, two_tmul, two_tmul, FormalHom.Series.coeff_sub, Pi.sub_apply,
      FormalHom.Series.coeff_tmul, FormalHom.Series.coeff_tmul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p => (e.symm b).coeff p.1 ⊗ₜ[k] _),
      ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, _, rfl⟩

/-- The flip. -/
theorem two_comm (t : L ⊗[k⟦X⟧] L) : two e (comm k⟦X⟧ L L t) =
    ofHom (const (comm k V V).toLinearMap) (two e t) := by
  induction t with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    refine FormalHom.Series.ext (funext fun n => ?_)
    rw [TensorProduct.comm_tmul, two_tmul, two_tmul, coeff_ofHom_const,
      FormalHom.Series.coeff_tmul, FormalHom.Series.coeff_tmul, map_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    rfl

end Tensors

section Finite

variable {V : Type v} [AddCommGroup V] [Module k V] {ι : Type*} [Finite ι]

/-- A finite basis of `V` is a basis of `V⟦h⟧` over `k⟦h⟧`. -/
def seriesBasis (b : Module.Basis ι k V) : Module.Basis ι k⟦X⟧ (Series V) :=
  .ofEquivFun (LinearEquiv.ofBijective (FormalHom.Series.coord b)
    ⟨FormalHom.Series.coord_injective b, fun _ =>
      FormalHom.Series.exists_coord_eq b fun _ => Set.toFinite _⟩)

/-- The basis of `V⟦h⟧` consists of the constant series of the basis of `V`. -/
theorem seriesBasis_apply (b : Module.Basis ι k V) (i : ι) : seriesBasis b i = cst (b i) := by
  classical
  rw [seriesBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq]
  exact (FormalHom.Series.coord_single b i).symm

variable [FiniteDimensional k V] {L : Type v} [AddCommGroup L] [Module k⟦X⟧ L]
  (e : Series V ≃ₗ[k⟦X⟧] L)

/-- For `V` of finite dimension every series of tensors is a tensor of series. -/
theorem two_bijective : Function.Bijective (two e) := by
  let b := Module.finBasis k V
  let c := ((seriesBasis b).map e).tensorProduct ((seriesBasis b).map e)
  have h : two e = (c.equiv (seriesBasis (b.tensorProduct b)) (Equiv.refl _)).toLinearMap := by
    refine c.ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, seriesBasis_apply,
      Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, two_tmul]
    simp [seriesBasis_apply, FormalHom.Series.tmul_mk_single]
  rw [h]
  exact LinearEquiv.bijective _

/-- For `V` of finite dimension a tensor of `L ⊗ (L ⊗ L)` is determined by its series. -/
theorem three_injective : Function.Injective (three e) := by
  let b := Module.finBasis k V
  let bS := (seriesBasis b).map e
  have h : three e = ((bS.tensorProduct (bS.tensorProduct bS)).equiv
      (seriesBasis (b.tensorProduct (b.tensorProduct b))) (Equiv.refl _)).toLinearMap := by
    refine (bS.tensorProduct (bS.tensorProduct bS)).ext fun i => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, seriesBasis_apply,
      Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
      Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, three_tmul, two_tmul]
    simp [bS, seriesBasis_apply, FormalHom.Series.tmul_mk_single]
  rw [h]
  exact LinearEquiv.injective _

end Finite

section Scaled

variable {g : Type v} [LieRing g] [LieAlgebra k g] (B : LieBialgebra k g) (p q : k⟦X⟧) (n : ℕ)

/-- The bracket of a Lie algebra times a power series `p` satisfies the Jacobi identity. -/
theorem scaled_jacobi (x y z : g) :
    ∑ a ∈ antidiagonal n, (PowerSeries.coeff a.1 p • br k g) x
        ((PowerSeries.coeff a.2 p • br k g) y z) =
      ∑ a ∈ antidiagonal n, ((PowerSeries.coeff a.1 p • br k g)
          ((PowerSeries.coeff a.2 p • br k g) x y) z +
        (PowerSeries.coeff a.1 p • br k g) y ((PowerSeries.coeff a.2 p • br k g) x z)) := by
  simp only [LinearMap.smul_apply, br_apply, lie_smul, smul_lie, leibniz_lie x y z, smul_add]

/-- The cobracket of a Lie bialgebra times a power series `q` has antisymmetric values. -/
theorem scaled_mem_span (x : g) : (PowerSeries.coeff n q • B.cobracket) x ∈
    Submodule.span k {t | ∃ a b : g, t = a ⊗ₜ b - b ⊗ₜ a} := by
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (B.cobracket_mem_span x)

/-- The cobracket of a Lie bialgebra times a power series `q` satisfies the co-Jacobi identity. -/
theorem scaled_coJacobi (x : g) :
    ∑ a ∈ antidiagonal n, (PowerSeries.coeff a.1 q • B.cobracket).lTensor g
        ((PowerSeries.coeff a.2 q • B.cobracket) x) =
      ∑ a ∈ antidiagonal n, (assoc k g g g ((PowerSeries.coeff a.1 q • B.cobracket).rTensor g
          ((PowerSeries.coeff a.2 q • B.cobracket) x)) +
        leftComm k g g g ((PowerSeries.coeff a.1 q • B.cobracket).lTensor g
          ((PowerSeries.coeff a.2 q • B.cobracket) x))) := by
  have h := LinearMap.congr_fun B.coJacobi x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe] at h
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul,
    leftComm_eq, ← smul_add]
  rw [← h]

/-- The cobracket times `q` is a cocycle for the bracket times `p`. -/
theorem scaled_cocycle (x y : g) :
    ∑ a ∈ antidiagonal n, (PowerSeries.coeff a.1 q • B.cobracket)
        ((PowerSeries.coeff a.2 p • br k g) x y) =
      ∑ a ∈ antidiagonal n,
        (((PowerSeries.coeff a.1 p • br k g) x).rTensor g
              ((PowerSeries.coeff a.2 q • B.cobracket) y) +
            ((PowerSeries.coeff a.1 p • br k g) x).lTensor g
              ((PowerSeries.coeff a.2 q • B.cobracket) y) -
          (((PowerSeries.coeff a.1 p • br k g) y).rTensor g
              ((PowerSeries.coeff a.2 q • B.cobracket) x) +
            ((PowerSeries.coeff a.1 p • br k g) y).lTensor g
              ((PowerSeries.coeff a.2 q • B.cobracket) x))) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, LinearMap.lTensor_smul, LinearMap.rTensor_smul,
    LinearMap.smul_apply, map_smul, br_apply, cobracket_lie, lie_eq, smul_add, smul_sub]
  simp only [smul_comm (PowerSeries.coeff a.1 p) (PowerSeries.coeff a.2 q)]

end Scaled

end FurtherTheorems.LieQuantization.Tensors

end
