/-
Tensor products of Weyl modules have Weyl filtrations over every field.
-/
import Canon.Lemmas.FurtherTheory.TiltingField.AdaptedBasis
import Canon.Lemmas.FurtherTheory.TiltingField.GeneratorFiltration
import Canon.Lemmas.FurtherTheory.TiltingField.TensorFunctionals
import Canon.Lemmas.FurtherTheory.TiltingField.WeylDimension
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.Tilting.Ribbon.WeylTensorFiltration
import Canon.Lemmas.Tilting.WeylIntegrable
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tensor products of Weyl modules over any field

Let `C` be a Cartan datum of finite type, `k` any field and `ζ` a unit of `k`.  For dominant weights
`x` and `y` the tensor product `W(x) ⊗ W(y)` of Weyl modules of the restricted quantum group at `ζ`
has a Weyl filtration (`FurtherTheory.TiltingField.hasWeylFiltration_tensorModule_weylModule`).

The lattice of `W(y)` has a basis of weight vectors whose members outside a set `S` span the images
of the `F_i^(r)`, `r > x i`.  With the highest weight vector `v` of `W(x)`, the vectors `v ⊗ b j`,
`j` in `S`, in the order of decreasing height, generate `W(x) ⊗ W(y)`, each killed by the `E_i^(r)`,
`r ≠ 0`, modulo the previous ones.  So the successive quotients are images of Weyl modules, and it
is left to compare dimensions.  These do not depend on the field; and over `ℚ` at `ζ = 1`, where the
tensor product is known to have a Weyl filtration, functionals on it show that it has a factor for
every `j` in `S`.
-/

namespace FurtherTheory.TiltingField

open QuantumGroup Tilting TensorProduct Module

universe u

variable {I : Type u} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)

/-- Over an algebra over the rational numbers `tensorAction` is the tensor product of
representations for the Hopf algebra structure there. -/
theorem tensorAction_eq_tensorRep {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ} {V W : Type*}
    [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)
    (σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W) :
    tensorAction ρ σ hC = Hopf.tensorRep ρ σ :=
  AlgHom.ext fun a => congrArg (Hopf.extTensorRep ρ σ)
    (RestrictedUq.comul_ofIsFiniteType_eq (RootDatum.rootLattice C) hC B ζ a)

include hC in
/-- **A count in characteristic zero.**  Let `b` be a basis of weight vectors of the Weyl module
`W(y)` over `ℚ` at the parameter `1`, and let the images of the `F_i^(r)`, `r > x i`, lie in the
span of the `b j` with `j` outside a set `S`.  For `j` in `S` the sum of `x` and the weight of `b j`
is dominant, and the dimensions of the Weyl modules of these highest weights add up to at most the
dimension of `W(x) ⊗ W(y)`. -/
theorem isDominant_and_sum_finrank_le {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ (WeylModule C ℚ 1 y)) {wt : ι → I → ℤ}
    (hb : ∀ j, b j ∈ RestrictedUq.weightSpace (WeylModule.action C ℚ 1 y) (wt j)) {S : Set ι}
    (hS : ∀ i (r : ℕ) w, x i < r → WeylModule.action C ℚ 1 y
      (RestrictedUq.F (RootDatum.rootLattice C) ℚ 1 i r) w ∈ Submodule.span ℚ (b '' Sᶜ))
    [Fintype S] :
    (∀ j ∈ S, C.IsDominant (x + wt j)) ∧
      ∑ j : S, finrank ℚ (WeylModule C ℚ 1 (x + wt j)) ≤
        finrank ℚ (WeylModule C ℚ 1 x) * finrank ℚ (WeylModule C ℚ 1 y) := by
  classical
  have hfx : Module.Finite ℚ (WeylModule C ℚ 1 x) := finite_weylModule C hC 1 hx
  have hfy : Module.Finite ℚ (WeylModule C ℚ 1 y) := finite_weylModule C hC 1 hy
  have hfil := hasWeylFiltration_tensorModule_weylModule_of_isFiniteType C (1 : ℚˣ) hC hx hy
  have h1 := card_le_finrank_coinvariantDual hC hx b hb hS
  let e := (TensorModule.mk ℚ (RestrictedUq (RootDatum.rootLattice C) ℚ 1) (WeylModule C ℚ 1 x)
    (WeylModule C ℚ 1 y)).symm
  have he : Hopf.IsRepHom (Algebra.lsmul ℚ ℚ (TensorModule ℚ
      (RestrictedUq (RootDatum.rootLattice C) ℚ 1) (WeylModule C ℚ 1 x) (WeylModule C ℚ 1 y)))
      (tensorAction (WeylModule.action C ℚ 1 x) (WeylModule.action C ℚ 1 y) hC) e.toLinearMap := by
    rw [tensorAction_eq_tensorRep]
    intro a
    refine LinearMap.ext fun t => ?_
    obtain ⟨t, rfl⟩ := (TensorModule.mk ℚ (RestrictedUq (RootDatum.rootLattice C) ℚ 1)
      (WeylModule C ℚ 1 x) (WeylModule C ℚ 1 y)).surjective t
    exact congrArg e (TensorModule.smul_mk ℚ _ a t)
  have hM : RestrictedUq.IsTypeOne (Algebra.lsmul ℚ ℚ (TensorModule ℚ
      (RestrictedUq (RootDatum.rootLattice C) ℚ 1) (WeylModule C ℚ 1 x) (WeylModule C ℚ 1 y)) :
        RestrictedUq (RootDatum.rootLattice C) ℚ 1 →ₐ[ℚ] _) :=
    RestrictedUq.IsTypeOne.of_injective he e.injective (TiltingRibbon.isTypeOne_tensorRep hC
      (WeylModule.isTypeOne C ℚ 1 x) (WeylModule.isTypeOne C ℚ 1 y))
  have hfM : Module.Finite ℚ (TensorModule ℚ (RestrictedUq (RootDatum.rootLattice C) ℚ 1)
      (WeylModule C ℚ 1 x) (WeylModule C ℚ 1 y)) := Module.Finite.equiv e.symm
  obtain ⟨h2, h3⟩ := sum_finrank_coinvariantDual_mul_le C 1 hM hfil
  have h4 (z : I → ℤ) : Nat.card {j // j ∈ S ∧ x + wt j = z} ≤ _ :=
    (h1 z).trans (LinearMap.finrank_le_finrank_of_injective (f := coinvariantDual.comap he z)
      fun φ ψ h => Subtype.ext (LinearMap.ext fun v => by
        have := LinearMap.congr_fun (congrArg Subtype.val h) (e.symm v)
        change φ.1 (e (e.symm v)) = ψ.1 (e (e.symm v)) at this
        rwa [e.apply_symm_apply] at this))
  refine ⟨fun j hj => ?_, ?_⟩
  · by_contra hz
    have h5 := h4 (x + wt j)
    rw [h2 _ hz, Nat.le_zero, Nat.card_eq_zero] at h5
    rcases h5 with h5 | h5
    · exact h5.false ⟨j, hj, rfl⟩
    · exact h5.not_finite inferInstance
  · rw [Finset.sum_comp (fun z => finrank ℚ (WeylModule C ℚ 1 z)) fun j : S => x + wt j]
    refine (Finset.sum_le_sum fun z _ => ?_).trans ((h3 _).trans_eq
      (e.finrank_eq.trans finrank_tensorProduct))
    rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_of_eq_of_le ?_ (h4 z))
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ S) fun j => x + wt j = z)

include hC in
/-- The pairing with the sum of the fundamental weights is a height function: it goes down when
positive multiples of simple roots are subtracted. -/
theorem scaledWeightForm_sub_lt [DecidableEq I] (μ : I → ℤ) (i : I) {r : ℕ} (hr : r ≠ 0) :
    C.scaledWeightForm (fun l => μ l - C.cartan l i * r) 1 < C.scaledWeightForm μ 1 := by
  have h : (fun l => μ l - C.cartan l i * r) = μ + -((r : ℤ) • C.simpleRoot i) := by
    funext l
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul]
    ring
  rw [h, CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_neg_left,
    CartanDatum.scaledWeightForm_smul_left, CartanDatum.scaledWeightForm_simpleRoot_left,
    Pi.one_apply, mul_one]
  have h1 := C.index_pos hC
  have h2 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have h3 : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have := mul_pos h3 (mul_pos h1 h2)
  omega

variable {k : Type*} [Field k]

/-- **Tensor products of Weyl modules.**  For a Cartan datum of finite type, over any field and at
every unit of it, the tensor product of two Weyl modules of dominant highest weights has a Weyl
filtration. -/
theorem hasWeylFiltration_tensorModule_weylModule (ζ : kˣ) {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
    HasWeylFiltration C k ζ (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ y)) := by
  classical
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k ζ hC
  obtain ⟨m, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, y = fun i => (n i : ℤ) :=
    ⟨fun i => (y i).toNat, funext fun i => (Int.toNat_of_nonneg (hy i)).symm⟩
  set x : I → ℤ := fun i => (m i : ℤ)
  set y : I → ℤ := fun i => (n i : ℤ)
  obtain ⟨ι, _, b, wt, S, hwt, hS⟩ := exists_adaptedBasis C hC n m
  have hfx : Module.Finite k (WeylModule C k ζ x) := finite_weylModule C hC ζ hx
  have hfy : Module.Finite k (WeylModule C k ζ y) := finite_weylModule C hC ζ hy
  let bk := WeylModule.latticeBasis C k ζ y b
  have hbk (j : ι) : bk j ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ y) (wt j) :=
    WeylModule.latticeBasis_mem_weightSpace C k ζ y b j (hwt j)
  have hSk := span_F_apply_eq_span_latticeBasis C k ζ y m b hS
  -- the count in characteristic zero
  obtain ⟨hdom, hcount⟩ := isDominant_and_sum_finrank_le hC hx hy
    (WeylModule.latticeBasis C ℚ 1 y b) (S := S)
    (fun j => WeylModule.latticeBasis_mem_weightSpace C ℚ 1 y b j (hwt j)) fun i r w hr =>
      (span_F_apply_eq_span_latticeBasis C ℚ 1 y m b hS).le
        (Submodule.subset_span ⟨i, r, w, Int.ofNat_lt.1 hr, rfl⟩)
  -- the vectors `v_x ⊗ w` of a submodule
  let ht (μ : I → ℤ) : ℤ := C.scaledWeightForm μ 1
  let mk := TensorModule.mk k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
    (WeylModule C k ζ y)
  let τ := tensorAction (WeylModule.action C k ζ x) (WeylModule.action C k ζ y) hC
  have hmk (a : RestrictedUq (RootDatum.rootLattice C) k ζ) (t) : a • mk t = mk (τ a t) :=
    TensorModule.smul_mk k _ a t
  have hmem (F : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (TensorModule k
      (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x) (WeylModule C k ζ y)))
      (c : ℤ) (h : ∀ j ∈ S, c ≤ ht (wt j) →
        mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] bk j) ∈ F) (μ : I → ℤ) (hμ : c ≤ ht μ)
      (w : WeylModule C k ζ y) (hw : w ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ y) μ) :
      mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] w) ∈ F := by
    refine tmul_mem_of_forall_tmul_mem (WeylModule.action C k ζ x) (WeylModule.action C k ζ y) hC
      (WeylModule.isTypeOne C k ζ y) (WeylModule.highestWeightVector_mem_weightSpace C k ζ x)
      (m := m) (fun i r hr => F_smul_highestWeightVector_eq_zero_of_lt C k ζ x i rfl hr) hbk
      bk.span_eq (S := S) (fun j hj => hSk.ge (Submodule.subset_span ⟨j, hj, rfl⟩))
      (N := (F.restrictScalars k).comap mk.toLinearMap) (fun i r t ht => ?_)
      (fun μ i r hr => scaledWeightForm_sub_lt hC μ i hr) h hμ hw
    change mk (τ _ t) ∈ F
    rw [← hmk]
    exact F.smul_mem _ ht
  have hrep : Hopf.IsRepHom τ (Algebra.lsmul k k (TensorModule k
      (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x) (WeylModule C k ζ y)))
      mk.toLinearMap := fun a => LinearMap.ext fun t => (hmk a t).symm
  have hM := RestrictedUq.IsTypeOne.of_injective (f := mk.symm.toLinearMap) (ρ := Algebra.lsmul k k
      (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ y))) (σ := τ) hrep.symm mk.symm.injective
    (TiltingRibbon.isTypeOne_tensorRep hC (WeylModule.isTypeOne C k ζ x)
      (WeylModule.isTypeOne C k ζ y))
  -- the members of `S` in the order of decreasing height
  let e := (Fintype.equivFin S).symm
  let f (j : Fin (Fintype.card S)) : ℤ := -ht (wt (e j))
  let s := (Tuple.sort f).trans e
  have hs (i j : Fin (Fintype.card S)) (h : ht (wt (s j)) < ht (wt (s i))) : i < j := by
    by_contra hij
    have h1 := Tuple.monotone_sort f (not_lt.1 hij)
    exact absurd (neg_le_neg_iff.1 h1) (not_le.2 h)
  have hfM : Module.Finite k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ y)) := Module.Finite.equiv mk
  let g (j : ℕ) : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ y) :=
    if h : j < Fintype.card S then
      mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] bk (s ⟨j, h⟩)) else 0
  let z (j : ℕ) : {z : I → ℤ // C.IsDominant z} :=
    if h : j < Fintype.card S then ⟨x + wt (s ⟨j, h⟩), hdom _ (s ⟨j, h⟩).2⟩ else ⟨x, hx⟩
  have hg (j : Fin (Fintype.card S)) :
      g j = mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] bk (s j)) := dif_pos j.2
  have hz (j : Fin (Fintype.card S)) : (z j).1 = x + wt (s j) := congrArg Subtype.val (dif_pos j.2)
  have hgS (l : ι) (hl : l ∈ S) : g (s.symm ⟨l, hl⟩) =
      mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] bk l) := by
    rw [hg, Equiv.apply_symm_apply]
  refine hasWeylFiltration_of_generators C ζ hC hM (n := Fintype.card S) g z
    (fun j hj => ?_) (fun j hj i r hr => ?_) ?_ ?_
  · rw [hg ⟨j, hj⟩, hz ⟨j, hj⟩]
    exact RestrictedUq.map_weightSpace_le hrep _ ⟨_, TiltingRibbon.tmul_mem_weightSpace hC
      (WeylModule.highestWeightVector_mem_weightSpace C k ζ x) (hbk _), rfl⟩
  · rw [hg ⟨j, hj⟩, hmk, tensorAction_E_tmul _ _ hC i
      fun r hr => WeylModule.E_smul_highestWeightVector C k ζ x i hr]
    refine hmem _ (ht (wt (s ⟨j, hj⟩)) + 1) (fun l hl hlc => ?_) _ ?_ _
      (RestrictedUq.E_apply_mem_weightSpace_add (hbk _) i r)
    · rw [← hgS l hl]
      refine Submodule.subset_span ⟨_, hs (s.symm ⟨l, hl⟩) ⟨j, hj⟩ ?_, rfl⟩
      rw [Equiv.apply_symm_apply]
      exact Int.add_one_le_iff.1 hlc
    · have h1 := scaledWeightForm_sub_lt hC
        (fun l => wt (s ⟨j, hj⟩) l + C.cartan l i * r) i hr
      simp only [add_sub_cancel_right] at h1
      exact h1
  · let F := Submodule.span (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (g '' Set.Iio (Fintype.card S))
    suffices h : (F.restrictScalars k).comap mk.toLinearMap = ⊤ by
      refine Submodule.eq_top_iff'.2 fun t => ?_
      obtain ⟨t, rfl⟩ := mk.surjective t
      exact h.ge (Submodule.mem_top : t ∈ _)
    refine eq_top_of_tmul_mem (WeylModule.action C k ζ x) (WeylModule.action C k ζ y) hC
      (v := WeylModule.highestWeightVector C k ζ x) (fun u => ?_) (fun a t ht => ?_) fun w => ?_
    · exact Submodule.mem_span_singleton.1
        ((WeylModule.span_highestWeightVector C k ζ x).ge (Submodule.mem_top : u ∈ _))
    · change mk (τ a t) ∈ F
      rw [← hmk]
      exact F.smul_mem _ ht
    · change mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] w) ∈ F
      refine (WeylModule.isTypeOne C k ζ y).induction
        (p := fun w => mk (WeylModule.highestWeightVector C k ζ x ⊗ₜ[k] w) ∈ F) ?_
        (fun a b ha hb => ?_) (fun μ w hw => ?_) w
      · rw [tmul_zero, map_zero]
        exact zero_mem F
      · rw [tmul_add, map_add]
        exact add_mem ha hb
      · refine hmem F (ht μ) (fun l hl _ => ?_) μ le_rfl w hw
        rw [← hgS l hl]
        exact Submodule.subset_span ⟨_, (s.symm ⟨l, hl⟩).2, rfl⟩
  · rw [← Fin.sum_univ_eq_sum_range fun j => finrank k (WeylModule C k ζ (z j).1)]
    have h1 : ∑ j : Fin (Fintype.card S), finrank k (WeylModule C k ζ (z j).1) =
        ∑ l : S, finrank ℚ (WeylModule C ℚ 1 (x + wt l)) :=
      Fintype.sum_equiv s _ _ fun j => by
        rw [hz, finrank_weylModule_eq hC ζ (1 : ℚˣ) (hdom _ (s j).2)]
    rw [h1, ← mk.finrank_eq, finrank_tensorProduct, finrank_weylModule_eq hC ζ (1 : ℚˣ) hx,
      finrank_weylModule_eq hC ζ (1 : ℚˣ) hy]
    exact hcount

end FurtherTheory.TiltingField
