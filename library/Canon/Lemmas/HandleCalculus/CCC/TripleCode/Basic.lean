/-
Codes of three systems of any numbers of curves, and their values.
-/
import Canon.Lemmas.HandleCalculus.TripletBracket.Cotraces
import Canon.Lemmas.Trisection.StateSum
import Mathlib.Data.List.Rotate
import Mathlib.Logic.Equiv.Fintype

/-!
# Codes of three systems of curves

A `HandleCalculus.TripleCode` records three systems of any numbers of oriented based curves by
their crossings, as `Trisection.Code` does for systems of one number `g` of curves.  Its value is
the contraction of `Trisection.Code.stateSum`.  This file proves that the value does not see
numbering, base points or a cyclic shift of the three colours, and that a curve without
crossings and a handle with a dual pair multiply it by scalars.

## Main definitions and results

* `HandleCalculus.TripleCode`, `HandleCalculus.TripleCode.value`,
  `HandleCalculus.TripleCode.IsSimple`.
* `HandleCalculus.TripleCode.value_ofCode`: for the code of a trisection datum it is the
  contraction.
* `HandleCalculus.TripleCode.value_rotate`, `value_equiv`, `value_isRotated`,
  `value_addEmpty`, `value_addHandle`.
-/

open Coalgebra WithConv

noncomputable section

namespace HandleCalculus

/-- The product over a family of curves of the values at `Λ` of the convolution products of the
forms `h` along the curves. -/
def curvesValue {k A : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A] {g : ℕ}
    {X : Type*} (L : Fin g → List X) (Λ : A) (h : X → WithConv (A →ₗ[k] k)) : k :=
  ∏ i, ((L i).map h).prod Λ

/-- In a family of lists without a repetition a member of one list is in no other. -/
theorem notMem_of_nodup_flatten {g : ℕ} {X : Type*} {L : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup) {i i' : Fin g} (hi : i' ≠ i) {x : X} (hx : x ∈ L i) :
    x ∉ L i' := fun hx' => by
  have hd := (List.nodup_flatten.1 hL).2
  rw [List.pairwise_iff_getElem] at hd
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
  · exact hd i'.1 i.1 (by simp) (by simp) h (by simpa using hx') (by simpa using hx)
  · exact hd i.1 i'.1 (by simp) (by simp) h (by simpa using hx) (by simpa using hx')

/-- In a family of lists without a repetition each list has none. -/
theorem nodup_of_nodup_flatten {g : ℕ} {X : Type*} {L : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup) (i : Fin g) : (L i).Nodup :=
  (List.nodup_flatten.1 hL).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- The crossings of three systems of `gA`, `gB` and `gC` oriented based curves, with the three
sets of crossings of two colours indexed by `XAB`, `XBC` and `XCA`. -/
structure TripleCode (gA gB gC : ℕ) (XAB XBC XCA : Type*) where
  /-- The crossings on each curve of the first colour. -/
  curveA : Fin gA → List (XAB ⊕ XCA)
  /-- The crossings on each curve of the second colour. -/
  curveB : Fin gB → List (XAB ⊕ XBC)
  /-- The crossings on each curve of the third colour. -/
  curveC : Fin gC → List (XBC ⊕ XCA)
  /-- The signs of the crossings of the first two colours. -/
  signAB : XAB → ℤˣ
  /-- The signs of the crossings of the last two colours. -/
  signBC : XBC → ℤˣ
  /-- The signs of the crossings of the third and the first colour. -/
  signCA : XCA → ℤˣ

namespace TripleCode

variable {gA gB gC : ℕ} {XAB XBC XCA : Type*}

/-- Every crossing lies exactly once on the curves of each of its two colours. -/
structure IsSimple (L : TripleCode gA gB gC XAB XBC XCA) : Prop where
  /-- This holds for the first colour. -/
  curveA_once : (List.ofFn L.curveA).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L.curveA).flatten
  /-- This holds for the second colour. -/
  curveB_once : (List.ofFn L.curveB).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L.curveB).flatten
  /-- This holds for the third colour. -/
  curveC_once : (List.ofFn L.curveC).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L.curveC).flatten

/-- The code of a trisection datum. -/
def ofCode {g : ℕ} (D : Trisection.Code g) :
    TripleCode g g g (Fin D.numAB) (Fin D.numBC) (Fin D.numCA) :=
  ⟨D.curveA, D.curveB, D.curveC, D.signAB, D.signBC, D.signCA⟩

theorem isSimple_ofCode {g : ℕ} (D : Trisection.Code g) : (ofCode D).IsSimple :=
  ⟨D.curveA_once, D.curveB_once, D.curveC_once⟩

/-- The code with the colours shifted cyclically: the second colour comes first. -/
def rotate (L : TripleCode gA gB gC XAB XBC XCA) : TripleCode gB gC gA XBC XCA XAB :=
  ⟨fun i => (L.curveB i).map Sum.swap, L.curveC, fun i => (L.curveA i).map Sum.swap,
    L.signBC, L.signCA, L.signAB⟩

private theorem once_map_swap {g : ℕ} {X Y : Type*} (f : Fin g → List (X ⊕ Y))
    (hf : (List.ofFn f).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn f).flatten) :
    (List.ofFn fun i => (f i).map Sum.swap).flatten.Nodup ∧
      ∀ x, x ∈ (List.ofFn fun i => (f i).map Sum.swap).flatten := by
  have e : (List.ofFn fun i => (f i).map Sum.swap).flatten =
      (List.ofFn f).flatten.map Sum.swap := by
    rw [List.map_flatten, List.map_ofFn]; rfl
  rw [e]
  exact ⟨hf.1.map Sum.swap_leftInverse.injective,
    fun x => List.mem_map.2 ⟨x.swap, hf.2 _, Sum.swap_swap x⟩⟩

theorem IsSimple.rotate {L : TripleCode gA gB gC XAB XBC XCA} (h : L.IsSimple) :
    L.rotate.IsSimple :=
  ⟨once_map_swap _ h.curveB_once, h.curveC_once, once_map_swap _ h.curveA_once⟩

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  [Fintype XAB] [DecidableEq XAB] [Fintype XBC] [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA]

open Trisection.Code (signMap)
open Module (finBasis finrank)

/-- The value of a code with pairings `P`, `Q`, `R` and the elements `ΛA`, `ΛB`, `ΛC` on the
curves: the contraction of `Trisection.Code.stateSum`. -/
def value (L : TripleCode gA gB gC XAB XBC XCA) (P : A →ₗ[k] B →ₗ[k] k)
    (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k) (ΛA : A) (ΛB : B) (ΛC : C) : k :=
  ∑ a : XAB → Fin (finrank k A), ∑ b : XBC → Fin (finrank k B),
    ∑ c : XCA → Fin (finrank k C),
      curvesValue L.curveA ΛA (Sum.elim (fun x => toConv ((finBasis k A).coord (a x)))
          (fun z => toConv (R (signMap k (L.signCA z) (finBasis k C (c z)))))) *
        curvesValue L.curveB ΛB (Sum.elim
          (fun x => toConv (P (signMap k (L.signAB x) (finBasis k A (a x)))))
          (fun y => toConv ((finBasis k B).coord (b y)))) *
        curvesValue L.curveC ΛC (Sum.elim
          (fun y => toConv (Q (signMap k (L.signBC y) (finBasis k B (b y)))))
          (fun z => toConv ((finBasis k C).coord (c z))))

variable (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The value of the code of a trisection datum is its contraction. -/
theorem value_ofCode {g : ℕ} (D : Trisection.Code g) :
    (ofCode D).value P Q R ΛA ΛB ΛC = D.stateSum P Q R ΛA ΛB ΛC :=
  rfl

/-- The value does not change when the colours are shifted cyclically. -/
theorem value_rotate (L : TripleCode gA gB gC XAB XBC XCA) :
    L.rotate.value Q R P ΛB ΛC ΛA = L.value P Q R ΛA ΛB ΛC := by
  unfold value
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [curvesValue, rotate, List.map_map]
  rw [mul_rotate, mul_rotate]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl <;>
    refine Finset.prod_congr rfl fun i _ => ?_ <;>
    refine congrArg (fun l : List (WithConv (_ →ₗ[k] k)) => l.prod.ofConv _)
      (List.map_congr_left fun x _ => ?_) <;>
    cases x <;> rfl

/-- The value does not see the numbering of curves and crossings. -/
theorem value_equiv {gA' gB' gC' : ℕ} {XAB' XBC' XCA' : Type*} [Fintype XAB'] [DecidableEq XAB']
    [Fintype XBC'] [DecidableEq XBC'] [Fintype XCA'] [DecidableEq XCA']
    (L : TripleCode gA gB gC XAB XBC XCA) (L' : TripleCode gA' gB' gC' XAB' XBC' XCA')
    (eA : Fin gA ≃ Fin gA') (eB : Fin gB ≃ Fin gB') (eC : Fin gC ≃ Fin gC')
    (eAB : XAB ≃ XAB') (eBC : XBC ≃ XBC') (eCA : XCA ≃ XCA')
    (hA : ∀ i, L'.curveA (eA i) = (L.curveA i).map (Sum.map eAB eCA))
    (hB : ∀ i, L'.curveB (eB i) = (L.curveB i).map (Sum.map eAB eBC))
    (hC : ∀ i, L'.curveC (eC i) = (L.curveC i).map (Sum.map eBC eCA))
    (hAB : ∀ x, L'.signAB (eAB x) = L.signAB x) (hBC : ∀ x, L'.signBC (eBC x) = L.signBC x)
    (hCA : ∀ x, L'.signCA (eCA x) = L.signCA x) :
    L'.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  unfold value
  rw [← (eAB.arrowCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (eBC.arrowCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (eCA.arrowCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [curvesValue]
  rw [← eA.prod_comp, ← eB.prod_comp, ← eC.prod_comp]
  simp only [hA, hB, hC, List.map_map]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
    refine Finset.prod_congr rfl fun i _ => ?_ <;>
    refine congrArg (fun l : List (WithConv (_ →ₗ[k] k)) => l.prod.ofConv _)
      (List.map_congr_left fun x _ => ?_) <;>
    cases x <;> simp [hAB, hBC, hCA]

omit [FiniteDimensional k A] in
/-- A product of forms at a cotrace depends only on the cyclic order of its factors. -/
theorem prod_apply_eq_of_isRotated {Λ : A} (h : IsCotrace k Λ)
    {l l' : List (WithConv (A →ₗ[k] k))} (hl : l ~r l') : l.prod Λ = l'.prod Λ := by
  obtain ⟨n, rfl⟩ := hl
  rcases List.eq_nil_or_concat' l with rfl | ⟨_, _, hne⟩
  · simp
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take (n := n % l.length)
    (Nat.mod_lt _ (by simp [hne])).le, List.prod_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.prod_append]
  exact h.comm _ _

/-- The value does not see the base points of the curves. -/
theorem value_isRotated (hA : IsCotrace k ΛA) (hB : IsCotrace k ΛB) (hC : IsCotrace k ΛC)
    {L L' : TripleCode gA gB gC XAB XBC XCA}
    (hcA : ∀ i, L.curveA i ~r L'.curveA i) (hcB : ∀ i, L.curveB i ~r L'.curveB i)
    (hcC : ∀ i, L.curveC i ~r L'.curveC i) (hAB : L'.signAB = L.signAB)
    (hBC : L'.signBC = L.signBC) (hCA : L'.signCA = L.signCA) :
    L'.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [hAB, hBC, hCA]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ => (prod_apply_eq_of_isRotated hA ((hcA i).map _)).symm)
    (Finset.prod_congr rfl fun i _ => (prod_apply_eq_of_isRotated hB ((hcB i).map _)).symm))
    (Finset.prod_congr rfl fun i _ => (prod_apply_eq_of_isRotated hC ((hcC i).map _)).symm)

/-- A curve of the first colour without crossings multiplies the value by the counit of its
element. -/
theorem value_addEmpty (L : TripleCode gA gB gC XAB XBC XCA) :
    (TripleCode.mk (Fin.cons [] L.curveA) L.curveB L.curveC L.signAB L.signBC L.signCA).value
        P Q R ΛA ΛB ΛC = counit (R := k) ΛA * L.value P Q R ΛA ΛB ΛC := by
  simp only [value, Finset.mul_sum, curvesValue]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.map_nil, List.prod_nil]
  rw [show (1 : WithConv (A →ₗ[k] k)) ΛA = counit (R := k) ΛA by simp [LinearMap.convOne_def]]
  ring

/-- A curve of the first and one of the second colour that cross once and meet nothing else
multiply the value by their pairing. -/
theorem value_addHandle (L : TripleCode gA gB gC XAB XBC XCA) (σ : ℤˣ) :
    (TripleCode.mk
        (Fin.cons [Sum.inl none] fun i => (L.curveA i).map (Sum.map some id) :
          Fin (gA + 1) → List (Option XAB ⊕ XCA))
        (Fin.cons [Sum.inl none] fun i => (L.curveB i).map (Sum.map some id) :
          Fin (gB + 1) → List (Option XAB ⊕ XBC))
        L.curveC (fun x => x.elim σ L.signAB) L.signBC L.signCA).value P Q R ΛA ΛB ΛC =
      P (signMap k σ ΛA) ΛB * L.value P Q R ΛA ΛB ΛC := by
  classical
  have hP : P (signMap k σ ΛA) ΛB = ∑ a₀, (finBasis k A).coord a₀ ΛA *
      P (signMap k σ (finBasis k A a₀)) ΛB := by
    conv_lhs => rw [← (finBasis k A).sum_repr ΛA]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply]
  rw [hP]
  simp only [value, Finset.sum_mul]
  rw [← (Equiv.piOptionEquivProd (β := fun _ : Option XAB => Fin (finrank k A))).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp only [curvesValue, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.map_map,
    List.map_cons, List.map_nil, List.prod_singleton, Sum.elim_comp_map]
  simp only [Function.comp_def, id, Sum.elim_inl, Option.elim, Equiv.piOptionEquivProd_symm_apply]
  ring

end TripleCode

end HandleCalculus

end
