/-
A universal frame is the frame of cords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Triple
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Action
import Canon.Lemmas.FurtherProofs.KnotContact.Point.StrandCycle

/-!
# Universal frames

The group `G` of the closure of a braid gives a closed frame: the covectors are elements `g i` of
`G` along the strands, the vectors their inverses, with the products in the cord ring.  A universal
frame maps to it.  For the inverse, `G` acts on the modules of every closed frame by the loops round
the strands, and the torus multiplies the covector and the vector of one strand by its classes, so
that the cords map to the frame.

## Main result

* `KnotContact.Cord.IsUniversalFrame.areIsomorphic`: a universal frame of a braid that closes to a
  knot is the triple of cords of its group.
-/

open Multiplicative MulOpposite Braid

namespace KnotContact.Cord

section Additive

variable {R M N H : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [Group H]

private theorem exists_biadditive (p : M → N → R) (h : ∀ x x' y, p (x + x') y = p x y + p x' y)
    (h' : ∀ x y y', p x (y + y') = p x y + p x y') : ∃ μ : M →+ N →+ R, ∀ x y, μ x y = p x y :=
  ⟨.mk' (fun x => .mk' (p x) (h' x)) fun x x' => AddMonoidHom.ext (h x x'), fun _ _ => rfl⟩

/-- Additive functions on a group ring agree when they agree on the group. -/
private theorem eq_of_additive {f g : MonoidAlgebra ℤ H → M} (hf : ∀ a b, f (a + b) = f a + f b)
    (hg : ∀ a b, g (a + b) = g a + g b) (h : ∀ c, f (.of ℤ H c) = g (.of ℤ H c))
    (a : MonoidAlgebra ℤ H) : f a = g a := by
  let f' : MonoidAlgebra ℤ H →+ M := .mk' f hf
  let g' : MonoidAlgebra ℤ H →+ M := .mk' g hg
  show f' a = g' a
  induction a using MonoidAlgebra.induction_on with
  | of c => exact h c
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_zsmul, map_zsmul, ha]

end Additive

variable {R M N : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
  {τ : Multiplicative (ℤ × ℤ) →* R} {μ : M →+ N →+ R} {n : ℕ}

section Group

variable {w : List (Fin (n - 1) × Bool)} {γ : Fin n → Multiplicative (ℤ × ℤ)}
  {G : Type} [Group G] {t : Multiplicative (ℤ × ℤ) →* G}

/-! ### The triple of cords -/

section Cords

variable (t)

private theorem torusMap_gap : torusMap t gap = 1 - .of ℤ G (t (ofAdd (0, 1))) := by
  rw [gap, map_sub, map_one]
  exact congrArg _ (MonoidAlgebra.mapDomain_single ..)

private theorem leftMap_cord (y : MonoidAlgebra ℤ G) :
    leftMap t (cord t y) = y * (1 - .of ℤ G (t (ofAdd (0, 1)))) := by
  show torusMap t 0 + y * torusMap t gap = _
  rw [map_zero, zero_add, torusMap_gap]

private theorem rightMap_cord (y : MonoidAlgebra ℤ G) :
    rightMap t (cord t y) = (1 - .of ℤ G (t (ofAdd (0, 1)))) * y := by
  show torusMap t 0 + torusMap t gap * y = _
  rw [map_zero, zero_add, torusMap_gap]

private theorem rightMap_torus (γ : Multiplicative (ℤ × ℤ)) :
    rightMap t (torus t γ) = .of ℤ G (t γ) := by
  show torusMap t (.of ℤ _ γ) + torusMap t gap * 0 = _
  rw [mul_zero, add_zero]
  exact MonoidAlgebra.mapDomain_single ..

private theorem equiv_smul (r : CordRing t) (a : ToKnot t) :
    ToKnot.equiv t (r • a) = leftMap t r * ToKnot.equiv t a := rfl

private theorem equiv_op_smul (r : CordRing t) (b : FromKnot t) :
    FromKnot.equiv t (op r • b) = FromKnot.equiv t b * rightMap t r := rfl

private theorem cord_add (x y : MonoidAlgebra ℤ G) : cord t (x + y) = cord t x + cord t y :=
  (congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (add_zero _).symm rfl)).trans
    (map_add _ ((0, x) : PairRing t) (0, y))

private theorem mul_cord (r : CordRing t) (y : MonoidAlgebra ℤ G) :
    r * cord t y = cord t (leftMap t r * y) := by
  obtain ⟨p, rfl⟩ := RingCon.mk'_surjective _ r
  refine (map_mul (M := PairRing t) (PairRing.relations t).ringCon.mk' p (0, y)).symm.trans
    (congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (mul_zero _) ?_))
  show torusMap t p.1 * y + p.2 * torusMap t 0 + p.2 * torusMap t gap * y =
    (torusMap t p.1 + p.2 * torusMap t gap) * y
  rw [map_zero, mul_zero, add_zero, add_mul]

private theorem cord_mul (r : CordRing t) (y : MonoidAlgebra ℤ G) :
    cord t y * r = cord t (y * rightMap t r) := by
  obtain ⟨p, rfl⟩ := RingCon.mk'_surjective _ r
  refine (map_mul (M := PairRing t) (PairRing.relations t).ringCon.mk' (0, y) p).symm.trans
    (congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (zero_mul _) ?_))
  show torusMap t 0 * p.2 + y * torusMap t p.1 + y * torusMap t gap * p.2 =
    y * (torusMap t p.1 + torusMap t gap * p.2)
  rw [map_zero, zero_mul, zero_add, mul_add, mul_assoc]

private theorem cord_one : cord t 1 = 1 - torus t (ofAdd (0, 1)) := by
  let m : PairRing t := (.of ℤ _ (ofAdd (0, 1)), 0)
  let x : PairRing t := (0, 1)
  have h1 : x - (1 - m) ∈ PairRing.relations t := by
    refine (PairRing.mem_relations t).2 ⟨-1, ?_, ?_⟩
    · show 0 - gap = gap * -1
      rw [zero_sub, mul_neg_one]
    · show (1 : MonoidAlgebra ℤ G) - (0 - 0) = -torusMap t (-1)
      rw [map_neg, map_one, neg_neg, sub_zero, sub_zero]
  have h2 := (PairRing.relations t).ringCon.eq.2 ((TwoSidedIdeal.rel_iff _ x (1 - m)).2 h1)
  exact h2

private theorem torus_mul (a b : Multiplicative (ℤ × ℤ)) :
    torus t (a * b) = torus t a * torus t b := by
  let x (a : Multiplicative (ℤ × ℤ)) : PairRing t := (.of ℤ _ a, 0)
  have h1 : x (a * b) = x a * x b := by
    refine PairRing.ext (map_mul (MonoidAlgebra.of ℤ _) a b) ?_
    show 0 = torusMap t (x a).1 * 0 + 0 * torusMap t (x b).1 + 0 * torusMap t gap * 0
    simp
  exact (congrArg (PairRing.relations t).ringCon.mk' h1).trans (map_mul _ _ _)

private theorem cordRing_hom_ext {φ ψ : CordRing t →+* R}
    (h : ∀ c, φ (torus t c) = ψ (torus t c)) (h' : ∀ y, φ (cord t y) = ψ (cord t y)) : φ = ψ := by
  refine RingHom.ext fun r => ?_
  obtain ⟨p, rfl⟩ := RingCon.mk'_surjective _ r
  let ι (x : TorusRing) : CordRing t :=
    (PairRing.relations t).ringCon.mk' (show PairRing t from (x, 0))
  have hι (x y : TorusRing) : ι (x + y) = ι x + ι y :=
    (congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext rfl (add_zero _).symm)).trans
      (map_add (M := PairRing t) (PairRing.relations t).ringCon.mk' (x, 0) (y, 0))
  have hp : (PairRing.relations t).ringCon.mk' p = ι p.1 + cord t p.2 :=
    (congrArg (PairRing.relations t).ringCon.mk' (PairRing.ext (add_zero _).symm
      (zero_add _).symm)).trans
      (map_add (M := PairRing t) (PairRing.relations t).ringCon.mk' (p.1, 0) (0, p.2))
  rw [hp, map_add, map_add, h', eq_of_additive (f := fun x => φ (ι x)) (g := fun x => ψ (ι x))
    (fun x y => by rw [hι, map_add]) (fun x y => by rw [hι, map_add]) h]

/-- The product of cords that meet at the point, as a pairing. -/
private theorem exists_isPairing :
    ∃ μ, IsPairing (R := CordRing t) (M := ToKnot t) (N := FromKnot t) μ ∧
      ∀ a b, μ a b = product t a b := by
  obtain ⟨μ, hμ⟩ := exists_biadditive (R := CordRing t) (product t) (fun x x' y => by
    rw [product, map_add, add_mul, cord_add, product, product]) (fun x y y' => by
    rw [product, map_add, mul_add, cord_add, product, product])
  refine ⟨μ, ⟨fun r x y => ?_, fun r x y => ?_⟩, hμ⟩
  · rw [hμ, hμ, product, product, mul_cord, ← mul_assoc]
    rfl
  · rw [hμ, hμ, product, product, cord_mul, mul_assoc]
    rfl

/-- The loop round a strand on the cords to the knot. -/
private theorem sub_product_smul {g x : G} (h : t (ofAdd (0, 1)) * g = g * x) (a : ToKnot t) :
    ToKnot.equiv t (a - product t a ((FromKnot.equiv t).symm (.of ℤ G g⁻¹)) •
      (ToKnot.equiv t).symm (.of ℤ G g)) = ToKnot.equiv t a * .of ℤ G x := by
  rw [map_sub, equiv_smul, product, leftMap_cord, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, mul_assoc, sub_mul, ← map_mul, h, one_mul, mul_sub, mul_assoc,
    mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, inv_mul_cancel_left, map_one, mul_one,
    sub_sub_cancel]

/-- The loop round a strand on the cords from the knot. -/
private theorem sub_op_product_smul {g x : G} (h : t (ofAdd (0, 1)) * g = g * x) (b : FromKnot t) :
    FromKnot.equiv t (b - op (product t ((ToKnot.equiv t).symm (.of ℤ G g)) b) •
      (FromKnot.equiv t).symm (.of ℤ G g⁻¹)) = .of ℤ G x * FromKnot.equiv t b := by
  rw [map_sub, equiv_op_smul, product, rightMap_cord, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, ← mul_assoc (1 - _), sub_mul, ← map_mul, h, one_mul, ← mul_assoc,
    mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, inv_mul_cancel_left, map_one, sub_mul, one_mul,
    sub_sub_cancel]

private theorem apply_symm_eq_mul {A : FreeGroup (Fin n) →* (M ≃ₗ[R] M)}
    {q : FreeGroup (Fin n) →* G} {f : M → MonoidAlgebra ℤ G}
    (h : ∀ k x, f ((A (.of k)).symm x) = f x * .of ℤ G (q (.of k))) (a : FreeGroup (Fin n))
    (x : M) : f ((A a).symm x) = f x * .of ℤ G (q a) := by
  induction a using FreeGroup.induction_on generalizing x with
  | C1 =>
    rw [map_one, map_one, map_one, mul_one]
    rfl
  | of k => exact h k x
  | inv_of k =>
    have h1 := h k (A (.of k) x)
    rw [LinearEquiv.symm_apply_apply] at h1
    rw [h1, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one, map_inv]
    rfl
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, ← mul_assoc, ← ha, ← hb]
    rfl

private theorem apply_eq_mul {A : FreeGroup (Fin n) →* (M ≃ₗ[R] M)}
    {q : FreeGroup (Fin n) →* G} {f : M → MonoidAlgebra ℤ G}
    (h : ∀ k x, f (A (.of k) x) = .of ℤ G (q (.of k)) * f x) (a : FreeGroup (Fin n))
    (x : M) : f (A a x) = .of ℤ G (q a) * f x := by
  induction a using FreeGroup.induction_on generalizing x with
  | C1 =>
    rw [map_one, map_one, map_one, one_mul]
    rfl
  | of k => exact h k x
  | inv_of k =>
    have h1 := h k ((A (.of k)).symm x)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [h1, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul, map_inv]
    rfl
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, mul_assoc, ← hb, ← ha, LinearEquiv.mul_apply]

/-- The classes of the torus as a homomorphism to the cord ring. -/
private theorem exists_torusHom {R : Type} [Ring R] {τ : Multiplicative (ℤ × ℤ) → R} (h : τ 1 = 1)
    (h' : ∀ a b, τ (a * b) = τ a * τ b) : ∃ τ' : Multiplicative (ℤ × ℤ) →* R, ∀ c, τ' c = τ c :=
  ⟨⟨⟨τ, h⟩, h'⟩, fun _ => rfl⟩

/-- Elements of the group that the word moves to themselves up to classes of the torus give a
closed frame of cords. -/
private theorem exists_isClosedFrame {q : FreeGroup (Fin n) →* G} {g : Fin n → G}
    (hg : ∀ i, g (strandPerm w i) = t (γ i) * g i * q (strandConjugator w i))
    (hm : ∀ i, t (ofAdd (0, 1)) * g i = g i * q (.of i)) :
    ∃ τ μ, (∀ c, τ c = torus t c) ∧ (∀ a b, μ a b = product t a b) ∧
      IsClosedFrame (R := CordRing t) (M := ToKnot t) (N := FromKnot t) τ μ w γ
        (fun i => (ToKnot.equiv t).symm (.of ℤ G (g i)),
          fun i => (FromKnot.equiv t).symm (.of ℤ G (g i)⁻¹)) := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_isPairing t
  obtain ⟨τ, hτ⟩ := exists_torusHom (τ := torus t)
    (congrArg (PairRing.relations t).ringCon.mk'
      (PairRing.ext (map_one (MonoidAlgebra.of ℤ _)) rfl)) (torus_mul t)
  have hself (i) : μ ((ToKnot.equiv t).symm (.of ℤ G (g i)))
      ((FromKnot.equiv t).symm (.of ℤ G (g i)⁻¹)) = 1 - τ (ofAdd (0, 1)) := by
    rw [hμ', product, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← map_mul,
      mul_inv_cancel, map_one, cord_one, hτ]
  obtain ⟨T, T', hT, hT', -, hmove⟩ := hμ.exists_action (τ := τ)
    (F := (fun i => (ToKnot.equiv t).symm (.of ℤ G (g i)),
      fun i => (FromKnot.equiv t).symm (.of ℤ G (g i)⁻¹))) hself
  refine ⟨τ, μ, hτ, hμ', ⟨hμ, hself, fun i => ?_, fun i => ?_⟩⟩
  · rw [(hmove w i).1, ← LinearEquiv.eq_symm_apply]
    refine (ToKnot.equiv t).injective ?_
    rw [apply_symm_eq_mul (q := q) (f := ToKnot.equiv t) fun k x => by
      rw [hT, hμ', sub_product_smul t (hm k)]]
    rw [hτ, torus_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hg, map_mul, map_mul]
  · rw [(hmove w i).2]
    refine (FromKnot.equiv t).injective ?_
    rw [apply_eq_mul (q := q) (f := FromKnot.equiv t) fun k x => by
      rw [hT', hμ', sub_op_product_smul t (hm k)]]
    rw [hτ, equiv_op_smul, rightMap_torus, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hg,
      ← map_mul, ← map_mul, map_inv, mul_inv_rev, mul_inv_rev, mul_inv_cancel_left]

end Cords

/-! ### Along the strands -/

section Cycle

variable {σ : Equiv.Perm (Fin n)} (hσ : ∀ i j, σ.SameCycle i j) {c : Fin n → G} {k : Fin n} {e : ℤ}

include hσ

/-- The elements of the group along the strands, a class of the torus added at each. -/
private theorem exists_base
    (hl : ((List.range n).map fun i => c (σ^[i] k)).prod = t (ofAdd (1, e)))
    (hγ : ∏ i, γ i = (ofAdd (1, e))⁻¹) :
    ∃ g : Fin n → G, (∀ j, g (σ^[j] k) =
      t (∏ i ∈ Finset.range j, γ (σ^[i] k)) * ((List.range j).map fun i => c (σ^[i] k)).prod) ∧
      ∀ i, g (σ i) = t (γ i) * g i * c i := by
  set P : ℕ → G := fun j =>
    t (∏ i ∈ Finset.range j, γ (σ^[i] k)) * ((List.range j).map fun i => c (σ^[i] k)).prod with hP
  have hs j : P (j + 1) = t (γ (σ^[j] k)) * P j * c (σ^[j] k) := by
    simp [hP, Finset.prod_range_succ_comm, List.range_succ, mul_assoc]
  exact exists_apply_eq hσ (f := fun i x => t (γ i) * x * c i) hs
    (by simp [prod_iterate hσ, hl, hγ])

/-- Vectors that move along the strands up to classes of the torus. -/
private theorem apply_base {S : G →* (M ≃ₗ[R] M)} {v : Fin n → M} {g : Fin n → G}
    (hl : ((List.range n).map fun i => c (σ^[i] k)).prod = t (ofAdd (1, e)))
    (hγ : ∏ i, γ i = (ofAdd (1, e))⁻¹)
    (hg : ∀ j, g (σ^[j] k) =
      t (∏ i ∈ Finset.range j, γ (σ^[i] k)) * ((List.range j).map fun i => c (σ^[i] k)).prod)
    (hv : ∀ i, S (c i) (v (σ i)) = τ (γ i) • v i)
    (hm : S (t (ofAdd (0, 1))) (v k) = τ (ofAdd (0, 1))⁻¹ • v k) :
    (∀ b, S (t b) (v k) = τ b⁻¹ • v k) ∧ ∀ i, S (g i) (v i) = v k := by
  have h1 (j : ℕ) : S ((List.range j).map fun i => c (σ^[i] k)).prod (v (σ^[j] k)) =
      τ (∏ i ∈ Finset.range j, γ (σ^[i] k)) • v k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ_comm, map_mul,
        map_mul, LinearEquiv.mul_apply, List.map_singleton, List.prod_singleton,
        Function.iterate_succ_apply', hv, map_smul, ih, mul_smul]
  let H : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := {b | S (t b) (v k) = τ b⁻¹ • v k}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, map_mul, LinearEquiv.mul_apply, hb, map_smul, ha, smul_smul, ← map_mul,
          mul_inv_rev]
      inv_mem' := fun {a} ha => by
        rw [Set.mem_ofPred_eq] at ha ⊢
        refine (S (t a)).injective ?_
        rw [map_smul, ha, smul_smul, ← map_mul, inv_inv, mul_inv_cancel, map_one, one_smul,
          ← LinearEquiv.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
        rfl }
  have hH (b) : S (t b) (v k) = τ b⁻¹ • v k := by
    have h2 : ofAdd (1, e) ∈ H := by
      have h3 := h1 n
      rw [hl, prod_iterate hσ, hγ, (iterate_eq_iff hσ (j := 0)).2 (by simp [Nat.ModEq])] at h3
      exact h3
    have h3 : b = ofAdd (1, e) ^ b.toAdd.1 * ofAdd (0, 1) ^ (b.toAdd.2 - b.toAdd.1 * e) := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      exact Prod.ext (by simp) (by simp)
    exact h3 ▸ H.mul_mem (H.zpow_mem h2 _) (H.zpow_mem hm _)
  refine ⟨hH, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (bijective_iterate hσ (k := k)).surjective i
  beta_reduce
  rw [hg, map_mul, LinearEquiv.mul_apply, h1, map_smul, hH, smul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul]

end Cycle

/-! ### The group of the closed braid -/

private theorem exists_monoidHom_comp {A : Type} [Group A] {X : Set (FreeGroup (Fin n))}
    (E : PresentedGroup X ≃* G) (T : FreeGroup (Fin n) →* A) (h : ∀ r ∈ X, T r = 1) :
    ∃ S : G →* A, ∀ a, S (E (.mk _ a)) = T a := by
  let S₀ : PresentedGroup X →* A :=
    QuotientGroup.lift _ T (Subgroup.normalClosure_le_normal (N := T.ker) h)
  exact ⟨S₀.comp E.symm.toMonoidHom, fun a => congrArg S₀ (E.symm_apply_apply _)⟩

/-- The group of a closed braid acts on the modules of a closed frame. -/
private theorem IsClosedFrame.exists_monoidHom {F : (Fin n → M) × (Fin n → N)}
    (h : IsClosedFrame τ μ w γ F)
    (E : PresentedGroup (Set.range (artinRelator w)) ≃* G) :
    ∃ (S : G →* (M ≃ₗ[R] M)) (S' : G →* (N ≃ₗ[Rᵐᵒᵖ] N)),
      (∀ a x y, μ (S a x) (S' a y) = μ x y) ∧
      (∀ k x, (S (E (.of k))).symm x = x - μ x (F.2 k) • F.1 k) ∧
      (∀ k y, S' (E (.of k)) y = y - op (μ (F.1 k) y) • F.2 k) ∧
      (∀ i, S (E (.mk _ (strandConjugator w i))) (F.1 (strandPerm w i)) = τ (γ i) • F.1 i) ∧
      ∀ i, S' (E (.mk _ (strandConjugator w i))) (F.2 (strandPerm w i)) =
        op (τ (γ i)⁻¹) • F.2 i := by
  obtain ⟨T, T', hT, hT', hadj, hmove⟩ := h.toIsPairing.exists_action h.self
  have hv i : T (strandConjugator w i) (F.1 (strandPerm w i)) = τ (γ i) • F.1 i :=
    (hmove w i).1.symm.trans (h.left i)
  have hu i : T' (strandConjugator w i) (F.2 (strandPerm w i)) = op (τ (γ i)⁻¹) • F.2 i :=
    (hmove w i).2.symm.trans (h.right i)
  have hγ i : τ (γ i)⁻¹ * τ (γ i) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : ∀ r ∈ Set.range (artinRelator w), T r = 1 := by
    rintro _ ⟨k, rfl⟩
    rw [artinRelator, map_mul, map_inv, inv_mul_eq_one, ← inv_inj]
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (T (strandConjugator w k)).surjective x
    have h3 : μ (T (strandConjugator w k) x) (F.2 k) =
        μ x (F.2 (strandPerm w k)) * τ (γ k) := by
      rw [← hadj (strandConjugator w k) x, hu, h.smul_right, mul_assoc, hγ, mul_one]
    calc (T (.of k)).symm (T (strandConjugator w k) x)
        = T (strandConjugator w k) ((T (.of (strandPerm w k))).symm x) := by
          rw [hT, hT, map_sub, map_smul, hv, h3, mul_smul]
      _ = _ := by
          rw [← map_inv, artinWordEquiv_of_eq_strandConjugator, mul_inv_rev, mul_inv_rev, inv_inv,
            map_mul, map_mul, map_inv, map_inv]
          exact (congrArg (fun y => T (strandConjugator w k) ((T (.of (strandPerm w k))).symm y))
            ((T (strandConjugator w k)).symm_apply_apply x)).symm
  have h2 : ∀ r ∈ Set.range (artinRelator w), T' r = 1 := by
    rintro _ ⟨k, rfl⟩
    rw [artinRelator, map_mul, map_inv, inv_mul_eq_one]
    refine LinearEquiv.ext fun y => ?_
    obtain ⟨y, rfl⟩ := (T' (strandConjugator w k)).surjective y
    have h3 : μ (F.1 (strandPerm w k)) y =
        τ (γ k) * μ (F.1 k) (T' (strandConjugator w k) y) := by
      rw [← hadj (strandConjugator w k) _ y, hv, h.smul_left]
    calc T' (.of k) (T' (strandConjugator w k) y)
        = T' (strandConjugator w k) (T' (.of (strandPerm w k)) y) := by
          rw [hT', hT', map_sub, map_smul, hu, h3, smul_smul, ← op_mul, ← mul_assoc, hγ, one_mul]
      _ = _ := by
          rw [artinWordEquiv_of_eq_strandConjugator, map_mul, map_mul, map_inv]
          exact (congrArg (fun x => T' (strandConjugator w k) (T' (.of (strandPerm w k)) x))
            ((T' (strandConjugator w k)).symm_apply_apply y)).symm
  obtain ⟨S, hS⟩ := exists_monoidHom_comp E T h1
  obtain ⟨S', hS'⟩ := exists_monoidHom_comp E T' h2
  refine ⟨S, S', fun a x y => ?_, fun k x => ?_, fun k y => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨a, rfl⟩ := (E.surjective.comp (PresentedGroup.mk_surjective _)) a
    exact (congrArg₂ (fun f g => μ (f x) (g y)) (hS a) (hS' a)).trans (hadj a x y)
  · exact (congrArg (fun f => f.symm x) (hS (.of k))).trans (hT k x)
  · exact (congrArg (fun f => f y) (hS' (.of k))).trans (hT' k y)
  · rw [hS, hv]
  · rw [hS', hu]

/-! ### The maps -/

/-- A covector and a vector that the torus multiplies by its classes give a map of the cords. -/
private theorem IsPairing.exists_cordHom (hμ : IsPairing μ) {S : G →* (M ≃ₗ[R] M)}
    {S' : G →* (N ≃ₗ[Rᵐᵒᵖ] N)} (hadj : ∀ a x y, μ (S a x) (S' a y) = μ x y) {v : M} {u : N}
    (hvu : μ v u = 1 - τ (ofAdd (0, 1)))
    (hv : ∀ c, (S (t c)).symm v = τ c • v) (hu : ∀ c, S' (t c) u = op (τ c) • u)
    (hm : ∀ x, (S (t (ofAdd (0, 1)))).symm x = x - μ x u • v)
    (hm' : ∀ y, S' (t (ofAdd (0, 1))) y = y - op (μ v y) • u) :
    ∃ (Ψ : CordRing t →+* R) (ρ : ToKnot t →+ M) (ρ' : FromKnot t →+ N),
      (∀ c, Ψ (torus t c) = τ c) ∧ (∀ a b, μ (ρ a) (ρ' b) = Ψ (product t a b)) ∧
      (∀ r a, ρ (r • a) = Ψ r • ρ a) ∧ (∀ r b, ρ' (op r • b) = op (Ψ r) • ρ' b) ∧
      (∀ g, ρ ((ToKnot.equiv t).symm (.of ℤ G g)) = (S g).symm v) ∧
      ∀ g, ρ' ((FromKnot.equiv t).symm (.of ℤ G g)) = S' g u := by
  let τ₀ : TorusRing →+* R := (MonoidAlgebra.lift ℤ R _ τ).toRingHom
  let θ : MonoidAlgebra ℤ G →+* (Module.End R M)ᵐᵒᵖ := (MonoidAlgebra.lift ℤ _ G
    { toFun := fun g => op (S g).symm.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }).toRingHom
  let θ' : MonoidAlgebra ℤ G →+* Module.End Rᵐᵒᵖ N := (MonoidAlgebra.lift ℤ _ G
    { toFun := fun g => (S' g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }).toRingHom
  have hτ₀ (c) : τ₀ (.of ℤ _ c) = τ c := MonoidAlgebra.lift_of _ _
  have hθ (g x) : (θ (.of ℤ G g)).unop x = (S g).symm x :=
    congrArg (fun f : (Module.End R M)ᵐᵒᵖ => f.unop x) (MonoidAlgebra.lift_of _ _)
  have hθ' (g x) : θ' (.of ℤ G g) x = S' g x :=
    congrArg (fun f : Module.End Rᵐᵒᵖ N => f x) (MonoidAlgebra.lift_of _ _)
  have hT (c) : torusMap t (.of ℤ _ c) = .of ℤ G (t c) := MonoidAlgebra.mapDomain_single ..
  have hadd (a b x) : (θ (a + b)).unop x = (θ a).unop x + (θ b).unop x := by
    rw [map_add]
    rfl
  have hadd' (a b y) : θ' (a + b) y = θ' a y + θ' b y := by
    rw [map_add]
    rfl
  have hadj' (a x y) : μ ((θ a).unop x) y = μ x (θ' a y) :=
    eq_of_additive (f := fun a => μ ((θ a).unop x) y) (g := fun a => μ x (θ' a y))
      (fun a b => by rw [hadd, map_add, AddMonoidHom.add_apply])
      (fun a b => by rw [hadd', map_add]) (fun g => by
        obtain ⟨x, rfl⟩ := (S g).surjective x
        rw [hθ, hθ', hadj, LinearEquiv.symm_apply_apply]) a
  have hvT (z) : (θ (torusMap t z)).unop v = τ₀ z • v :=
    eq_of_additive (f := fun z => (θ (torusMap t z)).unop v) (g := fun z => τ₀ z • v)
      (fun a b => by rw [map_add, hadd]) (fun a b => by rw [map_add, add_smul])
      (fun c => by rw [hT, hθ, hv, hτ₀]) z
  have huT (z) : θ' (torusMap t z) u = op (τ₀ z) • u :=
    eq_of_additive (f := fun z => θ' (torusMap t z) u) (g := fun z => op (τ₀ z) • u)
      (fun a b => by rw [map_add, hadd']) (fun a b => by rw [map_add, op_add, add_smul])
      (fun c => by rw [hT, hθ', hu, hτ₀]) z
  have hgap (x) : (θ (torusMap t gap)).unop x = μ x u • v := by
    rw [gap, map_sub, map_one, hT, map_sub, map_one, unop_sub, LinearMap.sub_apply, hθ, hm]
    exact sub_sub_cancel _ _
  have hgap' (y) : θ' (torusMap t gap) y = op (μ v y) • u := by
    rw [gap, map_sub, map_one, hT, map_sub, map_one, LinearMap.sub_apply, hθ', hm']
    exact sub_sub_cancel _ _
  have hmul (a b x) : (θ (a * b)).unop x = (θ b).unop ((θ a).unop x) := by
    rw [map_mul]
    rfl
  let ρ : ToKnot t →+ M := .mk' (fun a => (θ (ToKnot.equiv t a)).unop v) fun a b => by
    rw [map_add, hadd]
  let ρ' : FromKnot t →+ N := .mk' (fun b => θ' (FromKnot.equiv t b) u) fun a b => by
    rw [map_add, hadd']
  let κ : MonoidAlgebra ℤ G →+ R := (AddMonoidHom.flip μ u).comp ρ
  have hκ (a b) : μ ((θ a).unop v) (θ' b u) = κ (a * b) := by
    rw [← hadj', ← hmul]
    rfl
  let Ψ₀ : PairRing t →+* R :=
    { toFun := fun a => τ₀ a.1 + κ a.2
      map_one' := by
        rw [PairRing.one_fst, PairRing.one_snd, map_one, map_zero, add_zero]
      map_mul' := fun a b => by
        have h1 : κ (torusMap t a.1 * b.2) = τ₀ a.1 * κ b.2 := by
          rw [← hκ, hvT, hμ.smul_left, ← hadj']
          rfl
        have h2 : κ (a.2 * torusMap t b.1) = κ a.2 * τ₀ b.1 := by
          rw [← hκ, huT, hμ.smul_right]
          rfl
        have h3 : κ (a.2 * torusMap t gap * b.2) = κ a.2 * κ b.2 := by
          rw [← hκ, hmul, hgap, hμ.smul_left, ← hadj']
          rfl
        rw [PairRing.mul_fst, PairRing.mul_snd, map_add, map_add, h1, h2, h3, map_mul]
        noncomm_ring
      map_zero' := by
        rw [PairRing.zero_fst, PairRing.zero_snd, map_zero, map_zero, add_zero]
      map_add' := fun a b => by
        rw [PairRing.add_fst, PairRing.add_snd, map_add, map_add]
        exact add_add_add_comm _ _ _ _ }
  have hΨ₀ {a : PairRing t} (ha : a ∈ PairRing.relations t) : Ψ₀ a = 0 := by
    obtain ⟨x, hx, hx'⟩ := (PairRing.mem_relations t).1 ha
    have h1 : κ (torusMap t x) = τ₀ x * (1 - τ (ofAdd (0, 1))) := by
      rw [← hvu, ← hμ.smul_left, ← hvT]
      rfl
    show τ₀ a.1 + κ a.2 = 0
    rw [hx, hx', map_neg, h1, mul_comm, map_mul, gap, map_sub, map_one, hτ₀, add_neg_cancel]
  let Ψ : CordRing t →+* R := RingCon.lift _ Ψ₀ fun {a b} h => (RingCon.ker_apply _).2 <|
    sub_eq_zero.1 <| by
      rw [← map_sub]
      exact hΨ₀ ((TwoSidedIdeal.rel_iff _ a b).1 h)
  refine ⟨Ψ, ρ, ρ', fun c => ?_, fun a b => ?_, fun r a => ?_, fun r b => ?_, fun g => hθ g v,
    fun g => hθ' g u⟩
  · show τ₀ (.of ℤ _ c) + κ 0 = τ c
    rw [map_zero, add_zero, hτ₀]
  · show μ ((θ _).unop v) (θ' _ u) = τ₀ 0 + κ _
    rw [map_zero, zero_add, hκ]
  · obtain ⟨p, rfl⟩ := RingCon.mk'_surjective _ r
    show (θ ((torusMap t p.1 + p.2 * torusMap t gap) * ToKnot.equiv t a)).unop v =
      (τ₀ p.1 + κ p.2) • (θ (ToKnot.equiv t a)).unop v
    rw [hmul, ← map_smul, add_smul, hadd, hvT, hmul, hgap]
    rfl
  · obtain ⟨p, rfl⟩ := RingCon.mk'_surjective _ r
    show θ' (FromKnot.equiv t b * (torusMap t p.1 + torusMap t gap * p.2)) u =
      op (τ₀ p.1 + κ p.2) • θ' (FromKnot.equiv t b) u
    rw [map_mul, Module.End.mul_apply, ← map_smul, op_add, add_smul, hadd', huT, map_mul,
      Module.End.mul_apply, hgap', ← hadj']
    rfl

end Group

/-- **A universal frame is the frame of cords.** -/
theorem IsUniversalFrame.areIsomorphic {w : List (Fin (n - 1) × Bool)}
    {γ : Fin n → Multiplicative (ℤ × ℤ)} {F : (Fin n → M) × (Fin n → N)}
    (h : IsUniversalFrame τ μ w γ F) (hw : ∀ i j, (strandPerm w).SameCycle i j)
    {G : Type} [Group G] {t : Multiplicative (ℤ × ℤ) →* G}
    (E : PresentedGroup (Set.range (artinRelator w)) ≃* G) {k : Fin n} {e : ℤ}
    (hm : E (.of k) = t (ofAdd (0, 1)))
    (hl : E (.mk _ ((List.range n).map fun i => strandConjugator w ((strandPerm w)^[i] k)).prod) =
      t (ofAdd (1, e)))
    (hγ : ∏ i, γ i = ofAdd (-1, -e)) :
    AreIsomorphicFixingTorus τ (id : M → M) (id : N → N) (fun x y => μ x y) (torus t)
      (id : ToKnot t → _) (id : FromKnot t → _) (product t) := by
  let q : FreeGroup (Fin n) →* G := E.toMonoidHom.comp (PresentedGroup.mk _)
  have hq : Function.Surjective q := E.surjective.comp (PresentedGroup.mk_surjective _)
  have hl' : ((List.range n).map fun i => q (strandConjugator w ((strandPerm w)^[i] k))).prod =
      t (ofAdd (1, e)) := by
    rw [← hl]
    exact (congrArg List.prod (List.map_map ..).symm).trans (map_list_prod q _).symm
  obtain ⟨S, S', hadj, hS, hS', hv, hu⟩ := h.exists_monoidHom E
  obtain ⟨g, hg, hgs⟩ := exists_base (c := fun i => q (strandConjugator w i)) hw hl' hγ
  have hgk : g k = 1 := by simpa using hg 0
  have hqc (i) : q (strandConjugator w i) * q (.of (strandPerm w i)) =
      q (.of i) * q (strandConjugator w i) := by
    rw [← mul_inv_eq_iff_eq_mul, ← map_inv, ← map_mul, ← map_mul,
      ← artinWordEquiv_of_eq_strandConjugator]
    exact congrArg E (mk_artinWordEquiv_of w i)
  have hgm (i) : t (ofAdd (0, 1)) * g i = g i * q (.of i) := by
    obtain ⟨j, rfl⟩ := (bijective_iterate hw (k := k)).surjective i
    beta_reduce
    generalize (j : ℕ) = j
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply, hgk, mul_one, one_mul, ← hm]
      rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', hgs, ← mul_assoc, ← mul_assoc, ← map_mul, mul_comm, map_mul,
        mul_assoc (t _), ih, mul_assoc _ (q _), hqc]
      simp only [mul_assoc]
  obtain ⟨τ', μ', hτ', hμ', hF'⟩ := exists_isClosedFrame t hgs hgm
  obtain ⟨f, g₁, h₁, hg₁, hh₁, hfμ, hfτ, hgv, hhu⟩ := h.exists_hom hF'
  obtain ⟨hSv, hSg⟩ := apply_base hw hl' hγ hg hv (by
    have h1 : (S (t (ofAdd (0, 1)))).symm (F.1 k) = τ (ofAdd (0, 1)) • F.1 k := by
      rw [← hm, hS, h.self, sub_smul, one_smul, sub_sub_cancel]
    rw [← LinearEquiv.eq_symm_apply, map_smul, h1, smul_smul, ← map_mul, inv_mul_cancel, map_one,
      one_smul])
  let τop : Multiplicative (ℤ × ℤ) →* Rᵐᵒᵖ :=
    { toFun := fun c => op (τ c⁻¹)
      map_one' := by simp
      map_mul' := fun a b => by rw [← op_mul, ← map_mul, mul_inv_rev] }
  obtain ⟨hSu, hSg'⟩ := apply_base (τ := τop) hw hl' hγ hg hu (by
    rw [← hm, hS', h.self, op_sub, op_one, sub_smul, one_smul, sub_sub_cancel]
    rfl)
  obtain ⟨Ψ, ρ, ρ', hΨ, hΨμ, hρ, hρ', hρv, hρu⟩ := h.toIsPairing.exists_cordHom (t := t) hadj
    (h.self k) (fun c => by
      rw [← inv_inv c, ← hSv, map_inv, map_inv]
      rfl) (fun c => by
      rw [hSu]
      exact congrArg (fun c => op (τ c) • F.2 k) (inv_inv c)) (fun x => by rw [← hm, hS])
    fun y => by rw [← hm, hS']
  have hρg (i) : ρ (g₁ (F.1 i)) = F.1 i := by
    rw [hgv, hρv, ← hSg i, LinearEquiv.symm_apply_apply]
  have hρh (i) : ρ' (h₁ (F.2 i)) = F.2 i := by
    rw [hhu, hρu, ← hSg' i, map_inv]
    exact (S' (g i)).symm_apply_apply _
  have h1 : Ψ.comp f = .id R := RingHom.eq_of_eqOn_set_dense h.closure_eq_top (by
    rintro _ (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · show Ψ (f (τ c)) = τ c
      rw [hfτ, hτ', hΨ]
    · show Ψ (f (μ (F.1 i) (F.2 j))) = μ (F.1 i) (F.2 j)
      rw [hfμ, hμ', ← hΨμ, hρg, hρh])
  have h2 (x) : ρ (g₁ x) = x := by
    have hx : x ∈ Submodule.span R (Set.range F.1) := h.span_left ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hρg i
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx =>
      rw [hg₁, hρ, hx]
      exact congrArg (· • x) (DFunLike.congr_fun h1 r)
  have h3 (y) : ρ' (h₁ y) = y := by
    have hy : y ∈ Submodule.span Rᵐᵒᵖ (Set.range F.2) := h.span_right ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hρh i
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r y _ hy =>
      obtain ⟨r, rfl⟩ := op_surjective r
      rw [hh₁, hρ', hy]
      exact congrArg (op · • y) (DFunLike.congr_fun h1 r)
  have h4 (a) : g₁ (ρ a) = a := by
    refine eq_of_additive (f := fun a => g₁ (ρ ((ToKnot.equiv t).symm a)))
      (g := (ToKnot.equiv t).symm) (fun x y => by rw [map_add, map_add, map_add]) (map_add _)
      (fun c => ?_) (ToKnot.equiv t a)
    obtain ⟨c, rfl⟩ := hq c
    refine (ToKnot.equiv t).injective ?_
    rw [hρv]
    refine (apply_symm_eq_mul (A := S.comp q) (q := q) (f := fun x => ToKnot.equiv t (g₁ x))
      (fun i x => ?_) c (F.1 k)).trans ?_
    · refine (congrArg (fun x => ToKnot.equiv t (g₁ x)) (hS i x)).trans ?_
      rw [map_sub, hg₁, hfμ, hgv, hhu, hμ']
      exact sub_product_smul t (hgm i) _
    · rw [hgv, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hgk, map_one, one_mul]
  have h5 (b) : h₁ (ρ' b) = b := by
    refine eq_of_additive (f := fun b => h₁ (ρ' ((FromKnot.equiv t).symm b)))
      (g := (FromKnot.equiv t).symm) (fun x y => by rw [map_add, map_add, map_add]) (map_add _)
      (fun c => ?_) (FromKnot.equiv t b)
    obtain ⟨c, rfl⟩ := hq c
    refine (FromKnot.equiv t).injective ?_
    rw [hρu]
    refine (apply_eq_mul (A := S'.comp q) (q := q) (f := fun x => FromKnot.equiv t (h₁ x))
      (fun i x => ?_) c (F.2 k)).trans ?_
    · refine (congrArg (fun x => FromKnot.equiv t (h₁ x)) (hS' i x)).trans ?_
      rw [map_sub, hh₁, hfμ, hgv, hhu, hμ']
      exact sub_op_product_smul t (hgm i) _
    · rw [hhu, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hgk, inv_one, map_one, mul_one]
  have h6 : f.comp Ψ = .id (CordRing t) := cordRing_hom_ext t (fun c => by
      show f (Ψ (torus t c)) = torus t c
      rw [hΨ, hfτ, hτ']) fun y => by
      have h7 : product t ((ToKnot.equiv t).symm y) ((FromKnot.equiv t).symm 1) = cord t y := by
        rw [product, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, mul_one]
      show f (Ψ (cord t y)) = cord t y
      rw [← h7, ← hΨμ, hfμ, h4, h5, hμ']
  exact ⟨.ofRingHom f Ψ h6 h1, g₁.toAddEquiv ρ (AddMonoidHom.ext h2) (AddMonoidHom.ext h4),
    h₁.toAddEquiv ρ' (AddMonoidHom.ext h3) (AddMonoidHom.ext h5), hg₁, hh₁,
    fun c => (hfτ c).trans (hτ' c),
    fun x y _ _ hx hy => (hfμ x y).trans ((hμ' _ _).trans (congrArg₂ (product t) hx hy))⟩

end KnotContact.Cord
