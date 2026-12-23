/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.StarSemisimple
import Canon.Lemmas.KTheory.Banach.CollapseCompression
import Canon.Lemmas.KTheory.Banach.SymbolSum
import Canon.Lemmas.KTheory.FHT.SuspendedValues
import Canon.Lemmas.KTheory.UnitalRestriction
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.WittenVolume.Semisimple
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Factors of the group that act trivially

Let a compact group `Γ₁ × Γ₂` act on an algebra through its first factor.  The representation of the
second factor on an equivariant module splits into irreducible ones, and the module into their
products with modules for the first factor.  So the equivariant `K_0` is spanned by products of
classes for `Γ₁` with representations of `Γ₂`, and likewise the twisted classes.

## Main results

* `Matrix.exists_blocks`: a representation of a compact group by matrices spans a sum of matrix
  algebras.
* `FurtherProofs.PushForward.mem_closure_repAct_restrictMap`: equivariant `K_0` for a group with a
  factor that acts trivially.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

/-- **The blocks of a representation.**  The matrices of a representation `ρ` of a compact group
span a sum of matrix algebras, in which `ρ` is the sum of representations `V i`. -/
theorem Matrix.exists_blocks {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] {n : Type*} [Fintype n] [DecidableEq n] {ρ : Γ →* Matrix n n ℂ}
    (hρ : Continuous ρ) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (V : ∀ i, Γ →* Matrix (Fin (d i)) (Fin (d i)) ℂ)
      (E : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ →ₙₐ[ℂ] Matrix n n ℂ),
      (∀ i, NeZero (d i)) ∧ (∀ i, Continuous (V i)) ∧
      (∀ i j a b, i ≠ j → E i a * E j b = 0) ∧ (∀ g, ρ g = ∑ i, E i (V i g)) ∧
      ∀ i a, E i a ∈ Submodule.span ℂ (Set.range ρ) := by
  obtain ⟨P, Q, π, hPQ, hQP, hπ, hu, hconj⟩ := WittenVolume.exists_conj_unitary hρ
  have hstar : ∀ g, star (π g) = π g⁻¹ := fun g => by
    have h1 : π g * π g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc star (π g) = star (π g) * (π g * π g⁻¹) := by rw [h1, Matrix.mul_one]
      _ = π g⁻¹ := by
        rw [← Matrix.mul_assoc, (Matrix.mem_unitaryGroup_iff').1 (hu g), Matrix.one_mul]
  let A : StarSubalgebra ℂ (Matrix n n ℂ) :=
    { Algebra.adjoin ℂ (Set.range π) with
      star_mem' := fun {a} ha => by
        have h : star a ∈ star (Algebra.adjoin ℂ (Set.range π)) := by
          rwa [Subalgebra.mem_star_iff, star_star]
        rw [Subalgebra.star_adjoin_comm] at h
        refine Algebra.adjoin_mono ?_ h
        rintro x ⟨g, hg⟩
        exact ⟨g⁻¹, by rw [← hstar, hg, star_star]⟩ }
  have hA : ∀ a : A, (a : Matrix n n ℂ) ∈ Submodule.span ℂ (Set.range π) := fun a => by
    have h : (a : Matrix n n ℂ) ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range π)) := a.2
    rwa [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h
  have : FiniteDimensional ℂ A :=
    inferInstanceAs (FiniteDimensional ℂ (Subalgebra.toSubmodule A.toSubalgebra))
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have : IsSemisimpleRing A := Canon.isSemisimpleRing_of_star_mul_self_eq_zero fun a h =>
    Subtype.ext (Matrix.conjTranspose_mul_self_eq_zero.1 (congrArg Subtype.val h))
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  let π' : Γ →* A :=
    π.codRestrict A.toSubalgebra.toSubmonoid fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  let K : A →ₐ[ℂ] Matrix n n ℂ := AlgHom.ofLinearMap
    ((LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ P) ∘ₗ A.subtype.toAlgHom.toLinearMap)
    (by simp [hQP]) fun a b => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      show Q * (a.1 * b.1 * P) = Q * (a.1 * P) * (Q * (b.1 * P))
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P Q, hPQ, Matrix.one_mul]
  have hK : ∀ g, K (π' g) = ρ g := fun g => by
    show Q * (π g * P) = ρ g
    simp only [hconj, Matrix.mul_assoc, hQP, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hKs : ∀ a, K a ∈ Submodule.span ℂ (Set.range ρ) := fun a => by
    have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ P) (hA a)
    rw [Submodule.map_span, ← Set.range_comp] at h
    rwa [show ⇑ρ = (LinearMap.mulLeft ℂ Q ∘ₗ LinearMap.mulRight ℂ P) ∘ π from
      funext fun g => (hK g).symm]
  refine ⟨m, d, fun i => ((Pi.evalRingHom _ i).toMonoidHom.comp
    (e : A →* ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)).comp π', fun i =>
    { toFun := fun a => K (e.symm (Pi.single i a))
      map_smul' := fun c a => by rw [Pi.single_smul, map_smul, map_smul]; rfl
      map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
      map_add' := fun a b => by rw [Pi.single_add, map_add, map_add]
      map_mul' := fun a b => by rw [Pi.single_mul, map_mul, map_mul] }, hd, fun i => ?_,
    fun i j a b h => ?_, fun g => ?_, fun i a => hKs _⟩
  · have : IsTopologicalAddGroup A :=
      inferInstanceAs (IsTopologicalAddGroup (Subalgebra.toSubmodule A.toSubalgebra))
    have h : Continuous ((LinearMap.proj i ∘ₗ e.toLinearMap : A →ₗ[ℂ] _)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact h.comp (hπ.subtype_mk _)
  · show K _ * K _ = 0
    have h0 : Pi.single i a * Pi.single j b = (0 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      funext k
      rcases eq_or_ne k i with rfl | hk
      · simp [h]
      · simp [hk]
    rw [← map_mul, ← map_mul, h0, map_zero, map_zero]
  · show ρ g = ∑ i, K _
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, ← hK]
    exact congrArg K (e.symm_apply_apply _).symm

namespace KTheory

section block

variable {G R ι κ : Type*} [Group G] [TopologicalSpace G] [Ring R] [Algebra ℂ R]
  {σ : G →* (R →ₐ[ℂ] R)} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [TopologicalSpace G] [DecidableEq ι] in
/-- A sum of intertwiners is an intertwiner. -/
theorem Intertwines.sum {ρ : G → Matrix ι ι ℂ} {α : Type*} {c : α → Matrix ι ι R}
    (hc : ∀ i, Intertwines σ ρ ρ (c i)) (t : Finset α) : Intertwines σ ρ ρ (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact intertwines_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i).add ih

/-- The class of a sum of orthogonal idempotents is the sum of their classes. -/
theorem idemClass_sum {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) {α : Type*}
    {c : α → Matrix ι ι R} (hc : OrthogonalIdempotents c) (hcρ : ∀ i, Intertwines σ ρ ρ (c i))
    (t : Finset α) :
    idemClass σ ρ hρ (∑ i ∈ t, c i) hc.isIdempotentElem_sum (Intertwines.sum hcρ t) =
      ∑ i ∈ t, idemClass σ ρ hρ (c i) (hc.idem i) (hcρ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (idemClass_of_eq hρ _ _ _ _ Finset.sum_empty).trans (idemClass_zero hρ)
  | insert i t hi ih =>
    have h₁ : c i * ∑ j ∈ t, c j = 0 := hc.mul_sum_of_notMem hi
    have h₂ : (∑ j ∈ t, c j) * c i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => hc.ortho (ne_of_mem_of_not_mem hj hi)
    have h₃ := isIdempotentElem_add_of_mul_eq_zero (hc.idem i) hc.isIdempotentElem_sum h₁ h₂
    have h₄ := (hcρ i).add (Intertwines.sum hcρ t)
    refine Eq.trans ?_ (Finset.sum_insert hi).symm
    rw [← ih, ← idemClass_add_of_mul_eq_zero hρ _ _ _ _ h₁ h₂ h₃ h₄]
    exact idemClass_of_eq _ _ _ _ _ (Finset.sum_insert hi)

/-- **The class of a block.**  Let a representation `ρ` be on the image of `E` the product of `V`
with a representation `π`, and `e` an idempotent that commutes with this block.  The class of the
part of `e` in the block is the product of `V` with the class of its part in a line of the block. -/
theorem idemClass_block {ρ π : G →* Matrix ι ι ℂ} {V : G →* Matrix κ κ ℂ} (hρ : Continuous ρ)
    (hπ : Continuous π) (hV : Continuous V) {e : Matrix ι ι R} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) {E : Matrix κ κ ℂ →ₙₐ[ℂ] Matrix ι ι ℂ}
    (hE : ∀ a, (E a).map (algebraMap ℂ R) * e = e * (E a).map (algebraMap ℂ R))
    (hπE : ∀ g a, π g * E a = E a * π g) (hEρ : ∀ g a, E a * ρ g = E (a * V g) * π g)
    (hρE : ∀ g a, ρ g * E a = E (V g * a) * π g) (k : κ)
    (h₁ : IsIdempotentElem ((E 1).map (algebraMap ℂ R) * e))
    (h₁' : Intertwines σ ρ ρ ((E 1).map (algebraMap ℂ R) * e))
    (h₂ : IsIdempotentElem ((E (single k k 1)).map (algebraMap ℂ R) * e))
    (h₂' : Intertwines σ π π ((E (single k k 1)).map (algebraMap ℂ R) * e)) :
    idemClass σ ρ hρ _ h₁ h₁' = repAct (repClass V hV) (idemClass σ π hπ _ h₂ h₂') := by
  let U : Matrix (κ × ι) ι ℂ := Matrix.of fun s y => E (single k s.1 1) s.2 y
  let W : Matrix ι (κ × ι) ℂ := Matrix.of fun y s => E (single s.1 k 1) y s.2
  have hWU : W * U = E 1 := by
    have h1 : (1 : Matrix κ κ ℂ) = ∑ b, single b k 1 * single k b 1 := by
      simp [single_mul_single_same, sum_single_one]
    rw [h1, map_sum]
    ext y y'
    simp only [Matrix.sum_apply, map_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  have hU : ∀ g, tensorRep V π g * U = U * ρ g := fun g => by
    ext ⟨a, x⟩ y
    have h1 : single k a 1 * V g = ∑ b, V g a b • single k b (1 : ℂ) := by
      ext i j
      rcases eq_or_ne i k with rfl | h
      · simp [Matrix.sum_apply, single_apply]
      · simp [Matrix.sum_apply, h, h.symm]
    have h2 := congrFun (congrFun (hEρ g (single k a 1)) x) y
    rw [h1, map_sum, Matrix.sum_mul, Matrix.sum_apply] at h2
    simp only [map_smul, Matrix.smul_mul, Matrix.smul_apply, ← hπE] at h2
    refine Eq.trans ?_ h2.symm
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, tensorRep_apply, kroneckerMap_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rfl
  have hW : ∀ g, ρ g * W = W * tensorRep V π g := fun g => by
    ext y ⟨a, x⟩
    have h1 : V g * single a k 1 = ∑ b, V g b a • single b k (1 : ℂ) := by
      ext i j
      rcases eq_or_ne j k with rfl | h
      · simp [Matrix.sum_apply, single_apply]
      · simp [Matrix.sum_apply, h, h.symm]
    have h2 := congrFun (congrFun (hρE g (single a k 1)) y) x
    rw [h1, map_sum, Matrix.sum_mul, Matrix.sum_apply] at h2
    simp only [map_smul, Matrix.smul_mul, Matrix.smul_apply] at h2
    refine Eq.trans h2 ?_
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, tensorRep_apply, kroneckerMap_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm]
    rfl
  rw [repAct, repClass, k0Product_idemClass]
  refine idemClass_congr _ _ _ _ _ _ ⟨U.map (algebraMap ℂ R) * e, e * W.map (algebraMap ℂ R),
    ?_, ?_, (intertwines_map_algebraMap hU).mul heq, heq.mul (intertwines_map_algebraMap hW)⟩
  · calc e * W.map (algebraMap ℂ R) * (U.map (algebraMap ℂ R) * e)
        = e * (W * U).map (algebraMap ℂ R) * e := by
          rw [Matrix.map_mul]
          simp only [Matrix.mul_assoc]
      _ = (E 1).map (algebraMap ℂ R) * e := by rw [hWU, ← hE, Matrix.mul_assoc, he.eq]
  · have h1 : ∀ a b, (E (single k a 1)).map (algebraMap ℂ R) * e *
        (E (single b k 1)).map (algebraMap ℂ R) =
          (E (single k a 1 * single b k 1)).map (algebraMap ℂ R) * e := fun a b => by
      rw [Matrix.mul_assoc, ← hE, ← Matrix.mul_assoc, ← Matrix.map_mul, ← map_mul]
    ext ⟨a, x⟩ ⟨b, y⟩
    have h2 := congrFun (congrFun (h1 a b) x) y
    have h3 : (U.map (algebraMap ℂ R) * e * (e * W.map (algebraMap ℂ R))) (a, x) (b, y) =
        ((E (single k a 1)).map (algebraMap ℂ R) * e * (E (single b k 1)).map (algebraMap ℂ R))
          x y := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ e e, he.eq]
      rfl
    rw [h3, h2, tensorMatrix_apply]
    rcases eq_or_ne a b with rfl | h
    · simp
    · simp [h, single_mul_single_of_ne]

end block

section trivialFactor

variable {Γ Γ₁ Γ₂ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [Group Γ₁]
  [TopologicalSpace Γ₁] [T2Space Γ₁] [Group Γ₂] [TopologicalSpace Γ₂] [T2Space Γ₂]
  (p : Γ →ₜ* Γ₁) (q : Γ →ₜ* Γ₂) (hpq : Function.Bijective fun u => (p u, q u))

include hpq in
/-- The inclusions of the factors of a product of compact groups. -/
theorem exists_factors : ∃ (s₁ : Γ₁ →ₜ* Γ) (s₂ : Γ₂ →ₜ* Γ), (∀ h, p (s₁ h) = h) ∧
    (∀ h, p (s₂ h) = 1) ∧ (∀ u, s₁ (p u) * s₂ (q u) = u) ∧ ∀ h h', s₁ h * s₂ h' = s₂ h' * s₁ h := by
  let F : Γ ≃ₜ Γ₁ × Γ₂ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hpq)
    ((map_continuous p).prodMk (map_continuous q))
  let F' : Γ ≃* Γ₁ × Γ₂ :=
    { F.toEquiv with map_mul' := fun u v => Prod.ext (map_mul p u v) (map_mul q u v) }
  let s₁ : Γ₁ →ₜ* Γ :=
    { (F'.symm.toMonoidHom.comp (MonoidHom.inl Γ₁ Γ₂)) with
      continuous_toFun := F.symm.continuous.comp (continuous_id.prodMk continuous_const) }
  let s₂ : Γ₂ →ₜ* Γ :=
    { (F'.symm.toMonoidHom.comp (MonoidHom.inr Γ₁ Γ₂)) with
      continuous_toFun := F.symm.continuous.comp (continuous_const.prodMk continuous_id) }
  have h₁ : ∀ h, F' (s₁ h) = (h, 1) := fun h => F'.apply_symm_apply _
  have h₂ : ∀ h, F' (s₂ h) = (1, h) := fun h => F'.apply_symm_apply _
  refine ⟨s₁, s₂, fun h => congrArg Prod.fst (h₁ h), fun h => congrArg Prod.fst (h₂ h),
    fun u => F'.injective ?_, fun h h' => F'.injective ?_⟩
  · rw [map_mul, h₁, h₂]
    exact Prod.ext (mul_one _) (one_mul _)
  · rw [map_mul, map_mul, h₁, h₂]
    exact Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)

variable [IsTopologicalGroup Γ₂] [CompactSpace Γ₂] {R R₁ : Type*} [Ring R] [Algebra ℂ R] [Ring R₁]
  [Algebra ℂ R₁] {σ : Γ →* (R →ₐ[ℂ] R)} {σ₁ : Γ₁ →* (R₁ →ₐ[ℂ] R₁)} (f : R₁ ≃ₐ[ℂ] R)
  (hf : ∀ u r, (f : R₁ →ₐ[ℂ] R) (σ₁ (p.toMonoidHom u) r) = σ u ((f : R₁ →ₐ[ℂ] R) r))

include hpq in
/-- **Equivariant `K_0` for a factor that acts trivially** is spanned by products of classes for the
other factor with representations. -/
theorem mem_closure_repAct_restrictMap (x : equivariantK0 σ) :
    x ∈ AddSubgroup.closure {y | ∃ (m : ℕ) (V : Γ₂ →* Matrix (Fin m) (Fin m) ℂ) (hV : Continuous V)
      (w : equivariantK0 σ₁), y = repAct (repClass (V.comp q.toMonoidHom)
        (hV.comp (map_continuous q))) (restrictMap hf (map_continuous p) w)} := by
  set S := AddSubgroup.closure {y | ∃ (m : ℕ) (V : Γ₂ →* Matrix (Fin m) (Fin m) ℂ)
    (hV : Continuous V) (w : equivariantK0 σ₁), y = repAct (repClass (V.comp q.toMonoidHom)
      (hV.comp (map_continuous q))) (restrictMap hf (map_continuous p) w)}
  obtain ⟨s₁, s₂, hp₁, hp₂, hs, hcomm⟩ := exists_factors p q hpq
  suffices h : ∀ P : EquivariantIdempotent σ, equivariantK0.of P ∈ S by
    obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
    exact sub_mem (h P) (h Q)
  intro P
  obtain ⟨m, d, V, E, hd, hV, horth, hsum, hspan⟩ := Matrix.exists_blocks
    (ρ := P.rep.comp s₂.toMonoidHom) (P.continuous_rep.comp (map_continuous s₂))
  set e := P.matrix with he
  let c : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ → Matrix (Fin P.rank) (Fin P.rank) R := fun i a =>
    (E i a).map (algebraMap ℂ R) * e
  have hσ : ∀ u r, σ u r = σ (s₁ (p u)) r := fun u r => by
    obtain ⟨r, rfl⟩ := f.surjective r
    exact (hf u r).symm.trans ((congrArg (fun h => f (σ₁ h r)) (hp₁ (p u)).symm).trans
      (hf (s₁ (p u)) r))
  have hσ₂ : ∀ h, e.map (σ (s₂ h)) = e := fun h => by
    ext a b
    rw [Matrix.map_apply, hσ, hp₂, map_one, map_one, AlgHom.one_apply]
  have hE : ∀ i a, (E i a).map (algebraMap ℂ R) * e = e * (E i a).map (algebraMap ℂ R) := by
    suffices h : ∀ M ∈ Submodule.span ℂ (Set.range (P.rep.comp s₂.toMonoidHom)),
        M.map (algebraMap ℂ R) * e = e * M.map (algebraMap ℂ R) from fun i a => h _ (hspan i a)
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have := P.equivariant (s₂ h)
      rwa [← he, hσ₂] at this
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.map_add _ (map_add _), add_mul, mul_add, hx, hy]
    | smul r x _ hx =>
      have h1 : (r • x).map (algebraMap ℂ R) = r • x.map (algebraMap ℂ R) := by
        ext a b
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          map_mul, Algebra.smul_def]
      rw [h1, smul_mul_assoc, mul_smul_comm, hx]
  have hE₁ : ∀ i a h, P.rep (s₁ h) * E i a = E i a * P.rep (s₁ h) := by
    suffices h : ∀ M ∈ Submodule.span ℂ (Set.range (P.rep.comp s₂.toMonoidHom)),
        ∀ h, P.rep (s₁ h) * M = M * P.rep (s₁ h) from fun i a => h _ (hspan i a)
    intro M hM h
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h', rfl⟩ := hx
      show P.rep (s₁ h) * P.rep (s₂ h') = P.rep (s₂ h') * P.rep (s₁ h)
      rw [← map_mul, ← map_mul, hcomm]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | smul r x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  have hE₂ : ∀ i a h, P.rep (s₂ h) * E i a = E i (V i h * a) := fun i a h => by
    rw [show P.rep (s₂ h) = ∑ i, E i (V i h) from hsum h, Finset.sum_mul,
      Finset.sum_eq_single i (fun j _ hj => horth j i _ _ hj) (by simp), map_mul]
  have hE₂' : ∀ i a h, E i a * P.rep (s₂ h) = E i (a * V i h) := fun i a h => by
    rw [show P.rep (s₂ h) = ∑ i, E i (V i h) from hsum h, Finset.mul_sum,
      Finset.sum_eq_single i (fun j _ hj => horth i j _ _ hj.symm) (by simp), map_mul]
  let π : Γ →* Matrix (Fin P.rank) (Fin P.rank) ℂ := P.rep.comp (s₁.toMonoidHom.comp p.toMonoidHom)
  have hπ : Continuous π := P.continuous_rep.comp ((map_continuous s₁).comp (map_continuous p))
  have hρ : ∀ g, P.rep g = P.rep (s₂ (q g)) * π g := fun g => by
    show _ = _ * P.rep (s₁ (p g))
    rw [← map_mul, ← hcomm, hs]
  have hEρ : ∀ i g a, E i a * P.rep g = E i (a * V i (q g)) * π g := fun i g a => by
    rw [hρ, ← Matrix.mul_assoc, hE₂']
  have hρE : ∀ i g a, P.rep g * E i a = E i (V i (q g) * a) * π g := fun i g a => by
    rw [hρ, Matrix.mul_assoc, show π g * E i a = E i a * π g from hE₁ i a _, ← Matrix.mul_assoc,
      hE₂]
  have hid : ∀ i a, IsIdempotentElem a → IsIdempotentElem (c i a) := fun i a ha => by
    show (E i a).map (algebraMap ℂ R) * e * ((E i a).map (algebraMap ℂ R) * e) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ e, ← hE, ← Matrix.mul_assoc, ← Matrix.map_mul,
      ← map_mul, ha.eq, Matrix.mul_assoc, P.isIdempotentElem.eq]
  have hcρ : ∀ i, Intertwines σ P.rep P.rep (c i 1) := fun i =>
    (intertwines_map_algebraMap fun g => by rw [hρE, hEρ, Matrix.mul_one, Matrix.one_mul]).mul
      P.equivariant
  have hcπ : ∀ i a, Intertwines σ π π (c i a) := fun i a => by
    refine (intertwines_map_algebraMap fun g => hE₁ i a _).mul fun g => ?_
    rw [show e.map (σ g) = e.map (σ (s₁ (p g))) from Matrix.ext fun a b => hσ _ _]
    exact P.equivariant _
  have hc : ∀ i, idemClass σ P.rep P.continuous_rep (c i 1) (hid i 1 IsIdempotentElem.one)
      (hcρ i) ∈ S := fun i => by
    let k : Fin (d i) := ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
    have hk : IsIdempotentElem (single k k (1 : ℂ)) := by simp [IsIdempotentElem]
    rw [idemClass_block P.continuous_rep hπ ((hV i).comp (map_continuous q)) P.isIdempotentElem
      P.equivariant (hE i) (fun g a => hE₁ i a _) (V := (V i).comp q.toMonoidHom) (hEρ i) (hρE i) k
      _ _ (hid i _ hk) (hcπ i _)]
    have h₁ : IsIdempotentElem ((c i (single k k 1)).map f.symm) :=
      isIdempotentElem_map_algHom (hid i _ hk) (f.symm : R →ₐ[ℂ] R₁)
    have h₂ : Intertwines σ₁ (P.rep.comp s₁.toMonoidHom) (P.rep.comp s₁.toMonoidHom)
        ((c i (single k k 1)).map f.symm) := fun h => by
      have h' := Intertwines.map_restrict (φ := s₁.toMonoidHom) (f := (f.symm : R →ₐ[ℂ] R₁))
        (σ' := σ₁) (fun h r => ?_) (hcπ i (single k k 1)) h
      · have h'' : π (s₁ h) = P.rep (s₁ h) := congrArg (fun u => P.rep (s₁ u)) (hp₁ h)
        have h3 : (π (s₁.toMonoidHom h)) = (P.rep.comp s₁.toMonoidHom) h := h''
        rw [← h3]
        exact h'
      · obtain ⟨r, rfl⟩ := f.surjective r
        refine f.injective ((f.apply_symm_apply _).trans ?_)
        refine (hf (s₁ h) r).symm.trans ?_
        show f (σ₁ (p (s₁ h)) r) = f (σ₁ h (f.symm (f r)))
        rw [hp₁, f.symm_apply_apply]
    refine AddSubgroup.subset_closure ⟨d i, V i, hV i, idemClass σ₁ (P.rep.comp s₁.toMonoidHom)
      (P.continuous_rep.comp (map_continuous s₁)) _ h₁ h₂, ?_⟩
    rw [restrictMap_idemClass]
    refine congrArg _ (idemClass_of_eq _ _ _ _ _ ?_)
    ext a b
    exact (f.apply_symm_apply _).symm
  have hsum1 : e = ∑ i, c i 1 := by
    have h1 : ∑ i, E i 1 = 1 := by
      have h := hsum 1
      simp only [map_one] at h
      exact h.symm
    have h2 : (∑ i, E i 1).map (algebraMap ℂ R) = ∑ i, (E i 1).map (algebraMap ℂ R) := by
      ext a b
      simp [Matrix.sum_apply]
    rw [← Finset.sum_mul, ← h2, h1, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have horth' : ∀ i j, i ≠ j → c i 1 * c j 1 = 0 := fun i j hij => by
    show (E i 1).map (algebraMap ℂ R) * e * ((E j 1).map (algebraMap ℂ R) * e) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ e, ← hE, ← Matrix.mul_assoc, ← Matrix.map_mul,
      horth i j _ _ hij, Matrix.map_zero _ (map_zero _), Matrix.zero_mul, Matrix.zero_mul]
  have hc' : OrthogonalIdempotents fun i => c i 1 :=
    ⟨fun i => hid i 1 IsIdempotentElem.one, fun i j => horth' i j⟩
  rw [← idemClass_matrix, idemClass_of_eq P.continuous_rep P.isIdempotentElem
    hc'.isIdempotentElem_sum P.equivariant (Intertwines.sum hcρ _) hsum1, idemClass_sum _ hc' hcρ]
  exact sum_mem fun i _ => hc i

end trivialFactor

end KTheory

namespace FurtherProofs.PushForward

open KTheory KTheory.CompactOperatorBundle

variable {Γ Γ₁ Γ₂ X H P : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
  [IsTopologicalGroup Γ] [Group Γ₁] [TopologicalSpace Γ₁] [T2Space Γ₁] [IsTopologicalGroup Γ₁]
  [CompactSpace Γ₁] [Group Γ₂] [TopologicalSpace Γ₂] [T2Space Γ₂] [IsTopologicalGroup Γ₂]
  [CompactSpace Γ₂]
  [TopologicalSpace X] [MulAction Γ₁ X] [ContinuousSMul Γ₁ X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction Γ₁ P]

end FurtherProofs.PushForward
