/-
Classes of products of divided powers modulo `T - 1`.
-/
import Canon.Lemmas.Algebra.LaurentAtOne
import Canon.Lemmas.Algebra.SlTwoCommutation
import Canon.QuantumGroup.SignedSequence
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Abel

/-!
# The commutation of divided powers at `T = 1`

Let classes of signed sequences with divided powers be morphisms of a category linear over
`ℤ[T;T⁻¹]`, multiply as the sequences concatenate, and satisfy modulo `T - 1` the relations
`[E_i]^n = n! [E_i^(n)]`, the same for `F_i`, `[E_i F_j] = [F_j E_i]` for `i ≠ j` and
`[E_i F_i 1_λ] = [F_i E_i 1_λ] + ⟨h_i, λ⟩`. If the morphism groups have no torsion modulo `T - 1`,
then modulo `T - 1` the classes satisfy
`E^(m) F^(n) 1_λ = ∑ j, choose (m - n + ⟨h_i, λ⟩) j F^(n - j) E^(m - j) 1_λ`, the same with
`E` and `F` exchanged and `λ` negated, and the divided powers of `E_i` and `F_j` commute.

* `KacMoody.AtOne.post`, `KacMoody.AtOne.op`: composition with a class, and the operator of a
  sequence on the classes out of a fixed weight.
* `KacMoody.AtOne.IsDividedPowerClasses`: the hypotheses.
* `KacMoody.AtOne.IsDividedPowerClasses.commutation`,
  `KacMoody.AtOne.IsDividedPowerClasses.commute`: the conclusions.
-/

universe u v w w'

open CategoryTheory LaurentPolynomial QuantumGroup

namespace KacMoody.AtOne

variable {I : Type u} {X : Type v} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : Type w} [Category.{w'} D] [Preadditive D] [Linear ℤ[T;T⁻¹] D] {P : X → D}

/-- The weight of a concatenation is the sum of the weights. -/
theorem wtDiv_append' (u v : List (ℤˣ × I × ℕ)) :
    Udot.wtDiv α (u ++ v) = Udot.wtDiv α u + Udot.wtDiv α v := by
  simp [Udot.wtDiv]

/-- Composition with a morphism, modulo `T - 1`. -/
noncomputable def post {a b c : D} (f : b ⟶ c) :
    (a ⟶ b) ⧸ kerAtOne (a ⟶ b) →ₗ[ℤ[T;T⁻¹]] (a ⟶ c) ⧸ kerAtOne (a ⟶ c) :=
  (kerAtOne (a ⟶ b)).mapQ _ (Linear.rightComp ℤ[T;T⁻¹] a f) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨z ≫ f, (map_smul (Linear.rightComp ℤ[T;T⁻¹] a f) (T 1 - 1) z).symm⟩)

/-- Composition with a morphism sends the class of `g` to the class of the composite. -/
theorem post_mk {a b c : D} (f : b ⟶ c) (g : a ⟶ b) :
    post f (Submodule.Quotient.mk g) = Submodule.Quotient.mk (g ≫ f) :=
  rfl

/-- Morphisms that agree modulo `T - 1` compose in the same way modulo `T - 1`. -/
theorem post_congr {a b c : D} {f g : b ⟶ c}
    (hfg : (Submodule.Quotient.mk f : (b ⟶ c) ⧸ kerAtOne (b ⟶ c)) = Submodule.Quotient.mk g)
    (q : (a ⟶ b) ⧸ kerAtOne (a ⟶ b)) : post f q = post g q := by
  induction q using Submodule.Quotient.induction_on with
  | _ y =>
    rw [post_mk, post_mk, Submodule.Quotient.eq, ← Preadditive.comp_sub]
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 hfg
    refine ⟨y ≫ z, ?_⟩
    rw [← hz]
    exact (Linear.comp_smul _ _ _ y (T 1 - 1) z).symm

variable (cls : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X),
  lam + Udot.wtDiv α w = mu → (P lam ⟶ P mu))

/-- The operator of a signed sequence on the classes out of `lam0`, modulo `T - 1`. -/
noncomputable def op (lam0 : X) (w : List (ℤˣ × I × ℕ)) :
    Module.End ℤ (∀ x : X, (P lam0 ⟶ P x) ⧸ kerAtOne (P lam0 ⟶ P x)) :=
  AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun v x => post (cls w (x - Udot.wtDiv α w) x (sub_add_cancel _ _))
      (v (x - Udot.wtDiv α w))) fun _ _ => funext fun _ => map_add _ _ _)

/-- The value of the operator of a sequence at the target of the sequence. -/
theorem op_apply (lam0 : X) (w : List (ℤˣ × I × ℕ))
    (v : ∀ x : X, (P lam0 ⟶ P x) ⧸ kerAtOne (P lam0 ⟶ P x)) {mu x : X}
    (hw : mu + Udot.wtDiv α w = x) : op cls lam0 w v x = post (cls w mu x hw) (v mu) := by
  obtain rfl : mu = x - Udot.wtDiv α w := eq_sub_of_add_eq hw
  rfl

variable (α h) in
/-- Classes of products of divided powers with, modulo `T - 1`, the relations of the enveloping
algebra, and morphism groups without torsion modulo `T - 1`. -/
structure IsDividedPowerClasses : Prop where
  /-- The empty sequence gives the identity. -/
  nil : ∀ lam (hw : lam + Udot.wtDiv α [] = lam), cls [] lam lam hw = 𝟙 _
  /-- Concatenation gives composition, the sequence on the right first. -/
  append : ∀ w w' lam mu nu (hw' : lam + Udot.wtDiv α w' = mu)
    (hw : mu + Udot.wtDiv α w = nu) (h' : lam + Udot.wtDiv α (w ++ w') = nu),
    cls (w ++ w') lam nu h' = cls w' lam mu hw' ≫ cls w mu nu hw
  /-- The `n`-th power of a letter is `n!` times its divided power. -/
  power : ∀ (e : ℤˣ) (i : I) (n : ℕ) lam mu
    (hw' : lam + Udot.wtDiv α (List.replicate n (e, i, 1)) = mu)
    (hw : lam + Udot.wtDiv α [(e, i, n)] = mu),
    (Submodule.Quotient.mk (cls (List.replicate n (e, i, 1)) lam mu hw') :
        _ ⧸ kerAtOne (P lam ⟶ P mu)) =
      (n.factorial : ℤ) • Submodule.Quotient.mk (cls [(e, i, n)] lam mu hw)
  /-- `E_i` and `F_j` commute for `i ≠ j`. -/
  commute_one : ∀ (i j : I), i ≠ j → ∀ lam mu
    (h1 : lam + Udot.wtDiv α [(1, i, 1), (-1, j, 1)] = mu)
    (h2 : lam + Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = mu),
    (Submodule.Quotient.mk (cls [(1, i, 1), (-1, j, 1)] lam mu h1) :
        _ ⧸ kerAtOne (P lam ⟶ P mu)) =
      Submodule.Quotient.mk (cls [(-1, j, 1), (1, i, 1)] lam mu h2)
  /-- The commutator of `E_i` and `F_i`. -/
  commutator : ∀ (i : I) lam
    (h1 : lam + Udot.wtDiv α [(1, i, 1), (-1, i, 1)] = lam)
    (h2 : lam + Udot.wtDiv α [(-1, i, 1), (1, i, 1)] = lam),
    (Submodule.Quotient.mk (cls [(1, i, 1), (-1, i, 1)] lam lam h1) :
        _ ⧸ kerAtOne (P lam ⟶ P lam)) =
      Submodule.Quotient.mk (cls [(-1, i, 1), (1, i, 1)] lam lam h2 + h i lam • 𝟙 _)
  /-- There is no torsion modulo `T - 1`. -/
  torsionFree : ∀ lam mu, IsAddTorsionFree ((P lam ⟶ P mu) ⧸ kerAtOne (P lam ⟶ P mu))

variable {cls}

namespace IsDividedPowerClasses

variable (H : IsDividedPowerClasses α h cls)

include H

/-- The operator of the empty sequence is the identity. -/
theorem op_nil (lam0 : X) : op cls lam0 [] = 1 :=
  LinearMap.ext fun v => funext fun x => by
    rw [op_apply cls lam0 [] v (mu := x) (by simp [Udot.wtDiv]), H.nil]
    show post (𝟙 (P x)) (v x) = v x
    induction v x using Submodule.Quotient.induction_on with
    | _ y => rw [post_mk, Category.comp_id]

/-- The operators multiply as the sequences concatenate. -/
theorem op_append (lam0 : X) (w w' : List (ℤˣ × I × ℕ)) :
    op cls lam0 (w ++ w') = op cls lam0 w * op cls lam0 w' :=
  LinearMap.ext fun v => funext fun x => by
    rw [Module.End.mul_apply, op_apply cls lam0 w _ (sub_add_cancel x _),
      op_apply cls lam0 w' _ (mu := x - Udot.wtDiv α w - Udot.wtDiv α w') (sub_add_cancel _ _),
      op_apply cls lam0 (w ++ w') v (mu := x - Udot.wtDiv α w - Udot.wtDiv α w')
        (by rw [wtDiv_append']; abel),
      H.append w w' _ (x - Udot.wtDiv α w) x (sub_add_cancel _ _) (sub_add_cancel _ _)]
    induction v (x - Udot.wtDiv α w - Udot.wtDiv α w') using Submodule.Quotient.induction_on with
    | _ y => rw [post_mk, post_mk, post_mk, Category.assoc]

/-- The powers of the operator of a letter are factorials times those of its divided powers. -/
theorem op_pow (lam0 : X) (e : ℤˣ) (i : I) (n : ℕ)
    (v : ∀ x : X, (P lam0 ⟶ P x) ⧸ kerAtOne (P lam0 ⟶ P x)) :
    (op cls lam0 [(e, i, 1)] ^ n) v = (n.factorial : ℤ) • op cls lam0 [(e, i, n)] v := by
  have hrep : ∀ j, op cls lam0 (List.replicate j (e, i, 1)) = op cls lam0 [(e, i, 1)] ^ j := by
    intro j
    induction j with
    | zero => exact H.op_nil lam0
    | succ j ih =>
      rw [pow_succ', ← ih, ← H.op_append, List.replicate_succ, List.singleton_append]
  have hwt : Udot.wtDiv α (List.replicate n (e, i, 1)) = Udot.wtDiv α [(e, i, n)] := by
    simp [Udot.wtDiv, mul_smul, natCast_zsmul]
  funext x
  rw [← hrep, Pi.smul_apply, op_apply cls lam0 _ v (sub_add_cancel x _),
    op_apply cls lam0 [(e, i, n)] v (mu := x - Udot.wtDiv α (List.replicate n (e, i, 1)))
      (by rw [hwt, sub_add_cancel]),
    post_congr (g := (n.factorial : ℤ) • cls [(e, i, n)] _ x (by rw [hwt, sub_add_cancel]))
      (by rw [H.power e i n _ x _ (by rw [hwt, sub_add_cancel]), Submodule.Quotient.mk_smul])]
  induction v (x - Udot.wtDiv α (List.replicate n (e, i, 1))) using
    Submodule.Quotient.induction_on with
  | _ y => rw [post_mk, post_mk, Preadditive.comp_zsmul, Submodule.Quotient.mk_smul]

omit H in
/-- The value of the operator of a sequence at the class of the identity. -/
theorem op_delta [DecidableEq X] (lam0 : X) (w : List (ℤˣ × I × ℕ)) {mu : X}
    (hw : lam0 + Udot.wtDiv α w = mu) :
    op cls lam0 w (Pi.single lam0 (Submodule.Quotient.mk (𝟙 _))) mu =
      Submodule.Quotient.mk (cls w lam0 mu hw) := by
  rw [op_apply cls lam0 w _ hw, Pi.single_eq_same, post_mk, Category.id_comp]

/-- The divided powers of `E_i` and `F_j` commute modulo `T - 1` for `i ≠ j`. -/
theorem commute (i j : I) (hij : i ≠ j) (m n : ℕ) (lam mu : X)
    (h1 : lam + Udot.wtDiv α [(1, i, m), (-1, j, n)] = mu)
    (h2 : lam + Udot.wtDiv α [(-1, j, n), (1, i, m)] = mu) :
    (Submodule.Quotient.mk (cls [(1, i, m), (-1, j, n)] lam mu h1) :
        _ ⧸ kerAtOne (P lam ⟶ P mu)) =
      Submodule.Quotient.mk (cls [(-1, j, n), (1, i, m)] lam mu h2) := by
  classical
  have := fun x => H.torsionFree lam x
  have hc : ∀ v, op cls lam [(1, i, 1)] (op cls lam [(-1, j, 1)] v) =
      op cls lam [(-1, j, 1)] (op cls lam [(1, i, 1)] v) := fun v => funext fun x => by
    have hs : Udot.wtDiv α [(-1, j, 1), (1, i, 1)] = Udot.wtDiv α [(1, i, 1), (-1, j, 1)] := by
      simp [Udot.wtDiv]
      abel
    rw [← Module.End.mul_apply, ← H.op_append, ← Module.End.mul_apply, ← H.op_append,
      List.singleton_append, List.singleton_append,
      op_apply cls lam _ v (sub_add_cancel x (Udot.wtDiv α [(1, i, 1), (-1, j, 1)])),
      op_apply cls lam [(-1, j, 1), (1, i, 1)] v
        (mu := x - Udot.wtDiv α [(1, i, 1), (-1, j, 1)]) (by rw [hs, sub_add_cancel])]
    exact post_congr (H.commute_one i j hij _ x _ _) _
  have key := SlTwoCommutation.divided_commute
    (em := fun a => op cls lam [(1, i, a)]) (fn := fun a => op cls lam [(-1, j, a)])
    (H.op_pow lam 1 i) (H.op_pow lam (-1) j) hc m n
    (Pi.single lam (Submodule.Quotient.mk (𝟙 _)))
  rw [← Module.End.mul_apply, ← H.op_append, ← Module.End.mul_apply, ← H.op_append] at key
  have hx := congrFun key mu
  rwa [List.singleton_append, List.singleton_append, op_delta lam _ h1,
    op_delta lam _ h2] at hx

/-- Rouquier's Lemma 4.14 modulo `T - 1`: with `r = m - n + ε ⟨h_i, λ⟩`, the class of
`E_{εi}^(m) E_{-εi}^(n) 1_λ` is the sum of `choose r a` times those of
`E_{-εi}^(n - a) E_{εi}^(m - a) 1_λ` for `a ≤ min m n`. -/
theorem commutation (i : I) (hh : h i (α i) = 2) (e : ℤˣ) (m n : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [(e, i, m), (-e, i, n)] = mu)
    (hw' : ∀ a : Fin (min m n + 1),
      lam + Udot.wtDiv α [(-e, i, n - (a : ℕ)), (e, i, m - (a : ℕ))] = mu) :
    (Submodule.Quotient.mk (cls [(e, i, m), (-e, i, n)] lam mu hw) :
        _ ⧸ kerAtOne (P lam ⟶ P mu)) =
      Submodule.Quotient.mk (∑ a : Fin (min m n + 1),
        Ring.choose ((m : ℤ) - n + (e : ℤ) * h i lam) (a : ℕ) •
          cls [(-e, i, n - (a : ℕ)), (e, i, m - (a : ℕ))] lam mu (hw' a)) := by
  classical
  have := fun x => H.torsionFree lam x
  let V := ∀ x : X, (P lam ⟶ P x) ⧸ kerAtOne (P lam ⟶ P x)
  let hop : Module.End ℤ V := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun v x => ((e : ℤ) * h i x) • v x)
      fun v v' => funext fun x => smul_add _ _ _)
  have hsq : (e : ℤ) * (e : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hshift : ∀ (s : ℤˣ) (v : V), hop (op cls lam [(s, i, 1)] v) =
      op cls lam [(s, i, 1)] (hop v + (2 * ((e : ℤ) * s)) • v) := fun s v => funext fun x => by
    show ((e : ℤ) * h i x) • op cls lam [(s, i, 1)] v x = _
    have hs : x - (s : ℤ) • α i + Udot.wtDiv α [(s, i, 1)] = x := by simp [Udot.wtDiv]
    rw [op_apply cls lam _ v hs, op_apply cls lam _ _ hs]
    show _ = post _ (((e : ℤ) * h i (x - (s : ℤ) • α i)) • v _ + (2 * ((e : ℤ) * s)) • v _)
    rw [← add_smul, map_zsmul]
    congr 1
    rw [map_sub, map_zsmul, hh, smul_eq_mul]
    ring
  have hef : ∀ v, op cls lam [(e, i, 1)] (op cls lam [(-e, i, 1)] v) =
      op cls lam [(-e, i, 1)] (op cls lam [(e, i, 1)] v) + hop v := fun v => funext fun x => by
    have h1 : x + Udot.wtDiv α [((1 : ℤˣ), i, 1), (-1, i, 1)] = x := by simp [Udot.wtDiv]
    have h2 : x + Udot.wtDiv α [((-1 : ℤˣ), i, 1), (1, i, 1)] = x := by simp [Udot.wtDiv]
    have hb : post (cls _ x x h1) (v x) = post (cls _ x x h2) (v x) + h i x • v x := by
      rw [post_congr (H.commutator i x h1 h2)]
      induction v x using Submodule.Quotient.induction_on with
      | _ y =>
        rw [post_mk, post_mk, Preadditive.comp_add, Preadditive.comp_zsmul, Category.comp_id,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
    show _ = _ + ((e : ℤ) * h i x) • v x
    rw [← Module.End.mul_apply, ← H.op_append, ← Module.End.mul_apply, ← H.op_append]
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp only [List.singleton_append]
      rw [op_apply cls lam _ v h1, op_apply cls lam _ v h2, hb, Units.val_one, one_mul]
    · simp only [neg_neg, List.singleton_append]
      rw [op_apply cls lam _ v h1, op_apply cls lam _ v h2, hb, Units.val_neg, Units.val_one,
        neg_one_mul, neg_smul, add_neg_cancel_right]
  let v₀ : V := Pi.single lam (Submodule.Quotient.mk (𝟙 (P lam)))
  have hv : hop v₀ = ((e : ℤ) * h i lam) • v₀ := funext fun x => by
    show ((e : ℤ) * h i x) • v₀ x = ((e : ℤ) * h i lam) • v₀ x
    rcases eq_or_ne x lam with rfl | hx
    · rfl
    · rw [show v₀ x = 0 from Pi.single_eq_of_ne hx _, smul_zero, smul_zero]
  have key := SlTwoCommutation.divided_apply_divided_apply
    (em := fun a => op cls lam [(e, i, a)]) (fn := fun a => op cls lam [(-e, i, a)])
    (H.op_pow lam e i) (H.op_pow lam (-e) i) hef
    (fun v => by simpa [hsq] using hshift e v)
    (fun v => by simpa [hsq, sub_eq_add_neg] using hshift (-e) v) hv n m
  simp only [← Module.End.mul_apply, ← H.op_append, List.singleton_append] at key
  have hx := congrFun key mu
  rw [op_delta lam _ hw, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range
    (fun a => (Ring.choose ((m : ℤ) - n + (e : ℤ) * h i lam) a •
      op cls lam [(-e, i, n - a), (e, i, m - a)]
        (Pi.single lam (Submodule.Quotient.mk (𝟙 _)))) mu)] at hx
  refine hx.trans ?_
  show _ = (kerAtOne (P lam ⟶ P mu)).mkQ _
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, op_delta lam _ (hw' a), map_zsmul, Submodule.mkQ_apply]

end IsDividedPowerClasses

end KacMoody.AtOne
