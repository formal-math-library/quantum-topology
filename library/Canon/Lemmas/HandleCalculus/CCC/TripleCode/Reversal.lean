/-
Reversing a curve does not change the value of a code of three systems of curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Colour
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet

/-!
# Reversal

A curve with the opposite direction meets its crossings in the opposite order and with the
opposite signs.  The antipode turns the iterated coproduct round and fixes a cotrace, so the
value is the same.  This is stated for the first colour; for the others it follows by
`HandleCalculus.TripleCode.value_rotate`.

## Main results

* `HandleCalculus.TripleCode.value_reverse`.
-/

open Coalgebra HopfAlgebra WithConv Module

noncomputable section

namespace HandleCalculus

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The antipode turns a convolution product round. -/
theorem prod_apply_antipode (l : List (WithConv (A →ₗ[k] k))) (x : A) :
    l.prod (antipode k x) =
      (l.reverse.map fun f => toConv (f.ofConv ∘ₗ antipode k)).prod x := by
  induction l generalizing x with
  | nil => simp [LinearMap.convOne_def, HopfAlgebra.counit_antipode]
  | cons f l ih =>
    simp only [List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_nil, mul_one, LinearMap.convMul_apply,
      Hopf.comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm, map_sum, TensorProduct.map_tmul,
      LinearMap.mul'_apply, ← (ℛ k x).eq, ih, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- On one colour, reversing a list absorbs the antipode at its crossings. -/
theorem sum_curvesValue_reverse [FiniteDimensional k A] {g : ℕ} {X : Type*} [Fintype X]
    [DecidableEq X] {L L₁ : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten)
    (hL₁ : (List.ofFn L₁).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L₁).flatten)
    {i : Fin g} (hi : L₁ i = (L i).reverse) (hne : ∀ i', i' ≠ i → L₁ i' = L i')
    {Λ : A} (hΛ : antipode k Λ = Λ) (T : X → A →ₗ[k] A) (hT : ∀ x ∈ L i, T x = antipode k)
    (hT' : ∀ x, x ∉ L i → T x = LinearMap.id)
    (G : MultilinearMap k (fun _ : X => A) k) :
    ∑ a : X → Fin (finrank k A), curvesValue L₁ Λ (fun x => toConv ((finBasis k A).coord (a x))) *
        G (fun x => T x (finBasis k A (a x))) =
      ∑ a : X → Fin (finrank k A), curvesValue L Λ (fun x => toConv ((finBasis k A).coord (a x))) *
        G fun x => finBasis k A (a x) := by
  classical
  have hval : ∀ b : X → Fin (finrank k A),
      curvesValue L₁ Λ (fun x => toConv ((finBasis k A).coord (b x) ∘ₗ T x)) =
        curvesValue L Λ (fun x => toConv ((finBasis k A).coord (b x))) := fun b => by
    refine Finset.prod_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [hi]
      conv_rhs => rw [← hΛ, prod_apply_antipode, ← List.map_reverse, List.map_map]
      refine congrArg (fun l : List (WithConv (A →ₗ[k] k)) => l.prod.ofConv Λ)
        (List.map_congr_left fun x hx => ?_)
      rw [hT x (List.mem_reverse.1 hx)]
      rfl
    · rw [hne i' h]
      refine congrArg (fun l : List (WithConv (A →ₗ[k] k)) => l.prod.ofConv Λ)
        (List.map_congr_left fun x hx => ?_)
      rw [hT' x fun hxi => notMem_of_nodup_flatten hL.1 h hxi hx, LinearMap.comp_id]
  simp only [Kuperberg.multilinear_eq_sum_coord (finBasis k A) G fun x => T x _, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hval b]
  have e := Kuperberg.multilinear_dual_eq_sum_apply (finBasis k A) (curvesForm L₁ hL₁ Λ)
    fun x => (finBasis k A).coord (b x) ∘ₗ T x
  simp only [curvesForm_apply, LinearMap.comp_apply] at e
  simp only [curvesValue]
  rw [e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

namespace TripleCode

open Trisection.Code (signMap)

variable [FiniteDimensional k A] {B C : Type*} [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {gA gB gC : ℕ} {XAB XBC XCA : Type*} [Fintype XAB] [DecidableEq XAB]
  [Fintype XBC] [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA]

/-- Reversing a curve of the first colour, with the signs of its crossings, keeps the value. -/
theorem value_reverse (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) (hR : Hopf.IsDoubletPairing R) (hSA : Hopf.IsInvolutory k A)
    (hSC : Hopf.IsInvolutory k C) (hΛ : antipode k ΛA = ΛA)
    (L L₁ : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (hL₁ : L₁.IsSimple) (i : Fin gA)
    (hi : L₁.curveA i = (L.curveA i).reverse) (hne : ∀ i', i' ≠ i → L₁.curveA i' = L.curveA i')
    (hB : L₁.curveB = L.curveB) (hC : L₁.curveC = L.curveC) (hBC : L₁.signBC = L.signBC)
    (hAB : ∀ x, Sum.inl x ∈ L.curveA i → L₁.signAB x = -L.signAB x)
    (hAB' : ∀ x, Sum.inl x ∉ L.curveA i → L₁.signAB x = L.signAB x)
    (hCA : ∀ x, Sum.inr x ∈ L.curveA i → L₁.signCA x = -L.signCA x)
    (hCA' : ∀ x, Sum.inr x ∉ L.curveA i → L₁.signCA x = L.signCA x) :
    L₁.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  classical
  rw [value_eq_sum_otherForm P Q R L₁ hL₁, value_eq_sum_otherForm P Q R L hL]
  let T : XAB ⊕ XCA → A →ₗ[k] A := fun x =>
    if x ∈ L.curveA i then antipode k else LinearMap.id
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_)
    (sum_curvesValue_reverse hL.curveA_once hL₁.curveA_once hi hne hΛ T
      (fun x hx => if_pos hx) (fun x hx => if_neg hx) (otherForm P Q R L hL ΛB ΛC))
  rw [otherForm_apply, otherForm_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hB, hC, hBC]
  refine congrArg₂ (· * ·) (congrArg (curvesValue L.curveB ΛB) (funext fun x => ?_))
    (congrArg (curvesValue L.curveC ΛC) (funext fun x => ?_))
  · rcases x with x | x
    · simp only [Sum.elim_inl, T]
      split_ifs with h <;> simp [hAB x, hAB' x, h, signMap_neg hSA]
    · rfl
  · rcases x with x | x
    · rfl
    · simp only [Sum.elim_inr, T]
      split_ifs with h
      · rw [hCA x h]
        refine congrArg toConv (LinearMap.ext fun c => ?_)
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, ← antipode_signMap hSC,
          apply_antipode_eq hR hSA]
      · rw [hCA' x h]
        rfl

end TripleCode

end HandleCalculus

end
