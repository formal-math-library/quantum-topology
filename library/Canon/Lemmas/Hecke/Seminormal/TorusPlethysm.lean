/-
The cabled torus braid at the parameter `1` turns power sums into power sums of multiples.
-/
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Hecke.Seminormal.BundleTrace
import Canon.Lemmas.Hecke.Seminormal.CycleTraceFamily
import Canon.Lemmas.Hecke.Seminormal.TorusBundleTrace
import Mathlib.Tactic.NormNum

/-!
# The plethysm of the cabled torus braid

At `t = 1` the `n`-th power of the cable of the product of the generators on `k + 1` strands
permutes the bundles in one cycle, so the cycle weight of its product with a permutation of one
bundle is the cycle weight of this permutation for the sequence `r ↦ p ((k + 1) r)`.  On a
primitive idempotent this expands the Schur function of `λ` in the power sums of multiples of
`k + 1` in the Schur functions of the diagrams with `(k + 1)|λ|` cells, and the coefficients are
the integers in the block traces of the braid at generic parameters.

* `HeckeAlgebraB.ContentRep.cycleTraceFamily_blockProd_zpow_mul_slot`: the value at `t = 1`.
* `HeckeAlgebraB.ContentRep.sum_blockTrace_smul_jtDet_cycleTraceFamily`: the expansion.
* `HeckeAlgebraB.ContentRep.exists_torusPlethysm`: the same integers at all parameters.
* `HeckeAlgebraB.ContentRep.IsTraceFamily.apply_blockProd_zpow_mul_bundleProd`: the value of a
  trace family at the cabled torus braid on copies of a primitive idempotent.
-/

namespace HeckeAlgebraB

namespace ContentRep

open Equiv Braid YoungDiagram JacobiTrudi

/-- The embedding of the permutations of the points of the first of `k + 1` blocks. -/
def firstBlockPerm {N k l : ℕ} (e : Fin (k + 1) × Fin l ≃ Fin N) :
    Perm (Fin l) →* Perm (Fin N) :=
  e.permCongrHom.toMonoidHom.comp
    { toFun := fun g => Equiv.Perm.prodExtendRight 0 g
      map_one' := by
        ext ⟨j, x⟩ : 1
        by_cases h : j = 0
        · subst h; simp [Equiv.Perm.prodExtendRight_apply_eq]
        · simp [Equiv.Perm.prodExtendRight_apply_ne _ h]
      map_mul' := fun g h => by
        ext ⟨j, x⟩ : 1
        by_cases hj : j = 0
        · subst hj; simp [Equiv.Perm.prodExtendRight_apply_eq]
        · simp [Equiv.Perm.prodExtendRight_apply_ne _ hj] }

/-- A permutation on the first bundle acts only there. -/
theorem firstBlockPerm_apply {N k l : ℕ} (e : Fin (k + 1) × Fin l ≃ Fin N) (g : Perm (Fin l))
    (j : Fin (k + 1)) (x : Fin l) :
    firstBlockPerm e g (e (j, x)) = e (j, if j = 0 then g x else x) := by
  show e.permCongr (Equiv.Perm.prodExtendRight 0 g) _ = _
  rw [Equiv.permCongr_apply, e.symm_apply_apply]
  by_cases hj : j = 0
  · subst hj; simp [Equiv.Perm.prodExtendRight_apply_eq]
  · simp [Equiv.Perm.prodExtendRight_apply_ne _ hj, hj]

section One

variable {K : Type*} [Field K]

/-- At the parameter `1` the element on the first bundle is the element of the permutations of
the first block. -/
theorem permAlgHom_slot_zero {N k l : ℕ} (hN : N = (k + 1) * l)
    (x : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) l) :
    permAlgHom K N (slot _ _ N 0 x) =
      MonoidAlgebra.mapDomainAlgHom K K
        (firstBlockPerm (finProdFinEquiv.trans (finCongr hN.symm))) (permAlgHom K l x) := by
  have h : 0 + l ≤ N := by rw [hN, Nat.zero_add]; exact Nat.le_mul_of_pos_left l (Nat.succ_pos k)
  rw [slot_of_le _ _ h]
  refine DFunLike.congr_fun (HeckeAlgebraB.algHom_ext _ _
    (f := ((permAlgHom K N).comp (incl _ _ h)).comp (shift _ _ 0))
    (g := (MonoidAlgebra.mapDomainAlgHom K K _).comp (permAlgHom K l)) fun i => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← slot_of_le _ _ h, slot_T _ _ h,
    permAlgHom_T, permAlgHom_T, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
  congr 1
  set e := (finProdFinEquiv.trans (finCongr hN.symm) : Fin (k + 1) × Fin l ≃ Fin N) with he
  have hswap : ∀ a b : Fin l,
      firstBlockPerm e (Equiv.swap a b) = Equiv.swap (e (0, a)) (e (0, b)) := by
    intro a b
    ext y : 1
    obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective y
    rw [firstBlockPerm_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
    by_cases hj : j = 0
    · subst hj
      simp only [if_pos, e.apply_eq_iff_eq, Prod.mk.injEq, true_and]
      split_ifs <;> rfl
    · simp [hj]
  have hval : ∀ c : Fin l, (e (0, c)).val = c.val := fun c => by
    simp [he, finProdFinEquiv]
  simp only [finSwap, hswap]
  congr 1 <;> exact Fin.ext (by simp [hval])

omit [Field K] in
/-- The permutation of a power of the cable of the product of the generators shifts the blocks. -/
theorem toPerm_blockProd_zpow_apply {N k l : ℕ} (hN : N = (k + 1) * l) (z : ℤ)
    (e : ZMod (k + 1) × Fin l ≃ Fin N)
    (he : ∀ i y, (e (i, y)).val = y.val + l * i.val) (j : ZMod (k + 1)) (x : Fin l) :
    BraidGroup.toPerm N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ z) (e (j, x)) =
      e (j + z, x) := by
  set X := ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l
  have hkl : k * l + l ≤ N := by rw [hN, Nat.succ_mul]
  have hstep : ∀ (j : ZMod (k + 1)) x, BraidGroup.toPerm N X (e (j, x)) = e (j + 1, x) := by
    intro j x
    refine Fin.ext ?_
    rw [toPerm_blockProd_apply_val hkl, he, he]
    have hj := j.val_lt
    have hx := x.isLt
    rw [show j + 1 = ((j.val + 1 : ℕ) : ZMod (k + 1)) by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val], ZMod.val_natCast]
    rcases Nat.lt_or_ge j.val k with hjk | hjk
    · have h1 : l * (j.val + 1) ≤ l * k := Nat.mul_le_mul_left l hjk
      rw [Nat.mul_add_one] at h1
      rw [if_pos (by rw [Nat.mul_comm k]; omega), Nat.mod_eq_of_lt (by omega), Nat.mul_add_one]
      omega
    · have hjk' : j.val = k := by omega
      rw [hjk', Nat.mul_comm k l, if_neg (by omega), if_pos (by omega), Nat.mod_self]
      omega
  induction z using Int.induction_on generalizing j with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, map_mul, Equiv.Perm.mul_apply, hstep, ih]
    congr 2
    push_cast
    ring
  | pred i ih =>
    rw [zpow_sub_one, map_mul, map_inv, Equiv.Perm.mul_apply]
    have h : (BraidGroup.toPerm N X)⁻¹ (e (j, x)) = e (j - 1, x) := by
      rw [Equiv.Perm.inv_eq_iff_eq, hstep, sub_add_cancel]
    rw [h, ih]
    congr 2
    push_cast
    ring

variable {S : Type*} [CommRing S] [Algebra K S]

/-- **The value at `t = 1`.**  For `n` prime to `k + 1` the cycle weights of the `n`-th power of
the cable of the product of the generators times an element on one bundle are the cycle weights
of this element for the sequence `r ↦ p ((k + 1) r)`. -/
theorem cycleTraceFamily_blockProd_zpow_mul_slot (p : ℕ → S) {N k l : ℕ} (hN : N = (k + 1) * l)
    (n : ℤ) (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n)
    (x : HeckeAlgebraB K (((1 : Kˣ) : K) - 1) ((1 : Kˣ) : K) l) :
    cycleTraceFamily p N
        (braidHom _ _ N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ n) *
          slot _ _ N 0 x) =
      cycleTraceFamily (fun r => p ((k + 1) * r)) l x := by
  set σ := BraidGroup.toPerm N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ n) with hσ
  set e₀ := (finProdFinEquiv.trans (finCongr hN.symm) : Fin (k + 1) × Fin l ≃ Fin N)
  have he₀ : ∀ (i : ZMod (k + 1)) y, (e₀ (i, y)).val = y.val + l * i.val := fun i y => by
    exact rfl
  obtain ⟨a, b, hab⟩ := hn
  have hbn : (b : ZMod (k + 1)) * (n : ZMod (k + 1)) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod (k + 1))) hab
  let ρ : ZMod (k + 1) ≃ ZMod (k + 1) :=
    { toFun := fun j => j * n
      invFun := fun j => j * b
      left_inv := fun j => by
        show j * _ * _ = j
        rw [mul_assoc, mul_comm (n : ZMod (k + 1)), hbn, mul_one]
      right_inv := fun j => by show j * _ * _ = j; rw [mul_assoc, hbn, mul_one] }
  let e : Fin (k + 1) × Fin l ≃ Fin N := (Equiv.prodCongr ρ (Equiv.refl (Fin l))).trans e₀
  have hσg : ∀ g : Perm (Fin l), (σ * firstBlockPerm e₀ g).cycleWeight p =
      g.cycleWeight fun r => p ((k + 1) * r) := by
    intro g
    refine Equiv.Perm.cycleWeight_eq_of_cyclic_blocks p _ g e fun (j : ZMod (k + 1)) y => ?_
    have h0 : ρ j = 0 ↔ j = 0 := by
      refine ⟨fun h => ρ.injective (h.trans ?_), fun h => ?_⟩
      · show (0 : ZMod (k + 1)) = 0 * n
        rw [zero_mul]
      · rw [h]
        exact zero_mul (n : ZMod (k + 1))
    show σ (firstBlockPerm e₀ g (e₀ (ρ j, y))) = e₀ (ρ (j + 1), if j = 0 then g y else y)
    refine ((congrArg σ (firstBlockPerm_apply e₀ g (ρ j) y)).trans
      (toPerm_blockProd_zpow_apply hN n e₀ he₀ (ρ j) _)).trans ?_
    congr 2
    · show j * n + n = (j + 1) * n
      rw [add_mul, one_mul]
    · exact if_congr h0 rfl rfl
  rw [cycleTraceFamily_apply, cycleTraceFamily_apply, map_mul, permAlgHom_braidHom,
    permAlgHom_slot_zero hN, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.of_apply, ← hσ]
  simp only [← Finsupp.linearCombination_apply]
  generalize permAlgHom K l x = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [MonoidAlgebra.mapDomain_add, mul_add, MonoidAlgebra.coeff_add, map_add, hf, hg]
  | single g a =>
    simp only [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
    exact congrArg (a • ·) (hσg g)

variable [CharZero K] [DecidableEq YoungDiagram]

/-- **The expansion at `t = 1`.**  With the block traces of the cabled torus braid on the copies
of a primitive idempotent of shape `λ` as coefficients, the Schur functions in the power sums `p`
sum to the Schur function of `λ` in the power sums `r ↦ p ((k + 1) r)`. -/
theorem sum_blockTrace_smul_jtDet_cycleTraceFamily (p : ℕ → S) {N k l : ℕ}
    (hN : N = (k + 1) * l) (U : Std l) (n : ℤ) (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
      Matrix.blockTrace (seminormalRep (admissible_one (k := K)) N
          (braidHom _ _ N (ArtinFamily.blockProd (BraidGroup.σNat N) (k * l) l ^ n) *
            bundleProd _ _ N (matUnit admissible_one U U) 0 (k + 1))) Std.shape ν •
        jtDet (rowValue (cycleTraceFamily (K := K) p) admissible_one) (ν.rowSeq (ν.colLen 0)) =
      jtDet (rowValue (cycleTraceFamily (K := K) fun r => p ((k + 1) * r)) admissible_one)
        (U.shape.rowSeq (U.shape.colLen 0)) := by
  rw [← (isTraceFamily_cycleTraceFamily p).apply_eq_sum_blockTrace,
    apply_braidHom_zpow_mul_bundleProd_eq hN _
      ((isTraceFamily_cycleTraceFamily p).map_mul_comm N)
      (isIdempotentElem_matUnit_self admissible_one U) n hn,
    cycleTraceFamily_blockProd_zpow_mul_slot p hN n hn,
    (isTraceFamily_cycleTraceFamily _).apply_matUnit_eq_jtDet admissible_one _ U le_rfl]

end One

/-- **The integers of the cabled torus braid.**  One family of integers gives, at every
admissible parameter with a `(k + 1)`-st root `u`, the block traces as powers of `u` times these
integers, and, at `t = 1`, expands the Schur function of `λ` in the power sums of multiples of
`k + 1`. -/
theorem exists_torusPlethysm [DecidableEq YoungDiagram] {N k b : ℕ}
    (hN : N = (k + 1) * (b + 1)) (U : Std (b + 1)) (n : ℤ)
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ r : YoungDiagram → ℤ,
      (∀ (ν : YoungDiagram) {R : Type} [CommRing R] {t : Rˣ} (ht : Admissible t) {u : Rˣ},
        u ^ (k + 1) = t → Matrix.blockTrace (seminormalRep ht N
            (braidHom ((t : R) - 1) (t : R) N
                (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
              bundleProd ((t : R) - 1) (t : R) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
          zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
            ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν) ∧
      ∀ {S : Type} [CommRing S] [Algebra ℚ S] (p : ℕ → S),
        ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
          (r ν : S) * jtDet (rowValue (cycleTraceFamily (K := ℚ) p) admissible_one)
            (ν.rowSeq (ν.colLen 0)) =
        jtDet (rowValue (cycleTraceFamily (K := ℚ) fun j => p ((k + 1) * j)) admissible_one)
          (U.shape.rowSeq (U.shape.colLen 0)) := by
  choose r hr using fun ν => exists_blockTrace_blockProd_zpow_mul_bundleProd hN U ν n
  refine ⟨r, fun ν {R} _ {t} ht {u} hu => hr ν ht hu, fun {S} _ _ p => ?_⟩
  rw [← sum_blockTrace_smul_jtDet_cycleTraceFamily p hN U n hn]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hr ν admissible_one (u := 1) (one_pow _), zp, one_zpow, Units.val_one, one_mul,
    Int.cast_smul_eq_zsmul, zsmul_eq_mul]

/-- **The torus satellite under a trace family.**  At a parameter with a `(k + 1)`-st root `u`, a
trace family sends the cabled torus braid on copies of a primitive idempotent to the combination
of its Schur functions with the coefficients of `exists_torusPlethysm` times powers of `u`. -/
theorem IsTraceFamily.apply_blockProd_zpow_mul_bundleProd [DecidableEq YoungDiagram] {K : Type}
    [Field K] [CharZero K] {S : Type*} [CommRing S] [Algebra K S] {t : Kˣ}
    {τ : ∀ m, HeckeAlgebraB K ((t : K) - 1) t m →ₗ[K] S} (hτ : IsTraceFamily t τ)
    (ht : Admissible t) {u : Kˣ} {N k b : ℕ} (U : Std (b + 1)) (n : ℤ) {r : YoungDiagram → ℤ}
    (hr : ∀ ν, Matrix.blockTrace (seminormalRep ht N
        (braidHom ((t : K) - 1) (t : K) N
            (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
          bundleProd ((t : K) - 1) (t : K) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
      zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
        ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν) :
    τ N (braidHom ((t : K) - 1) (t : K) N
          (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
        bundleProd ((t : K) - 1) (t : K) N (matUnit ht U U) 0 (k + 1)) =
      ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
        (zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
          ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν) •
            jtDet (rowValue τ ht) (ν.rowSeq (ν.colLen 0)) := by
  rw [hτ.apply_eq_sum_blockTrace ht]
  exact Finset.sum_congr rfl fun ν _ => by rw [hr]

end ContentRep

end HeckeAlgebraB
