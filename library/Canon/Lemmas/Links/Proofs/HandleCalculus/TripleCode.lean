import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic

/-!
# Codes of three systems of curves and trisection data

A code `HandleCalculus.TripleCode` records three systems of any numbers of curves, a trisection
datum `Trisection.Code g` three systems of `g` curves with numbered crossings. A simple code becomes
a trisection datum when its crossings are numbered and curves without crossings are added. The
scalar `HandleCalculus.TripleCode.value` and the state sum `Trisection.Code.stateSum` then
differ by the counits of the elements on the added curves, and agree if there are none.

## Main definitions

* `Published.Links.TripleCode.toCode`: the trisection datum of a simple code.

## Main results

* `Published.Links.TripleCode.stateSum_toCode`: its state sum, for any numbers of curves.
* `Published.Links.TripleCode.value_eq_stateSum`: for three systems of `g` curves the value of
  a simple code is the state sum of its trisection datum.
-/

open Coalgebra HandleCalculus

noncomputable section

namespace Published.Links.TripleCode

/-- A system of `n` curves, filled up to `g` curves by curves without crossings. -/
def pad {n : ℕ} {X : Type*} (g : ℕ) (f : Fin n → List X) (i : Fin g) : List X :=
  if h : i.1 < n then f ⟨i, h⟩ else []

/-- The first curves are the given ones. -/
theorem pad_castAdd {n k : ℕ} {X : Type*} (f : Fin n → List X) (i : Fin n) :
    pad (n + k) f (Fin.castAdd k i) = f i :=
  dif_pos i.2

/-- The added curves have no crossings. -/
theorem pad_natAdd {n k : ℕ} {X : Type*} (f : Fin n → List X) (i : Fin k) :
    pad (n + k) f (Fin.natAdd n i) = [] :=
  dif_neg (by simp)

/-- Added curves and a numbering of the crossings keep the property that every crossing lies
exactly once on the curves. -/
theorem once_map_pad {n g : ℕ} {X Y : Type*} (hn : n ≤ g) {f : Fin n → List X} (e : X ≃ Y)
    (hf : (List.ofFn f).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn f).flatten) :
    (List.ofFn fun i => (pad g f i).map e).flatten.Nodup ∧
      ∀ y, y ∈ (List.ofFn fun i => (pad g f i).map e).flatten := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₁ : ∀ i, pad (n + k) f (Fin.castLE hn i) = f i := pad_castAdd f
  have h : (List.ofFn fun i => (pad (n + k) f i).map e).flatten = (List.ofFn f).flatten.map e := by
    rw [List.map_flatten, List.map_ofFn, List.ofFn_add]
    simp only [h₁, pad_natAdd, List.map_nil, List.ofFn_const, List.flatten_append,
      List.flatten_replicate_nil, List.append_nil]
    rfl
  rw [h]
  exact ⟨hf.1.map e.injective, fun y => List.mem_map.2 ⟨e.symm y, hf.2 _, e.apply_symm_apply y⟩⟩

variable {gA gB gC g : ℕ} {XAB XBC XCA : Type*} [Fintype XAB] [Fintype XBC] [Fintype XCA]

/-- The trisection datum of a simple code of three systems of at most `g` curves: the crossings are
numbered and curves without crossings are added. -/
def toCode (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (hA : gA ≤ g) (hB : gB ≤ g)
    (hC : gC ≤ g) : Trisection.Code g where
  numAB := Fintype.card XAB
  numBC := Fintype.card XBC
  numCA := Fintype.card XCA
  curveA i := (pad g L.curveA i).map ((Fintype.equivFin XAB).sumCongr (Fintype.equivFin XCA))
  curveB i := (pad g L.curveB i).map ((Fintype.equivFin XAB).sumCongr (Fintype.equivFin XBC))
  curveC i := (pad g L.curveC i).map ((Fintype.equivFin XBC).sumCongr (Fintype.equivFin XCA))
  signAB := L.signAB ∘ (Fintype.equivFin XAB).symm
  signBC := L.signBC ∘ (Fintype.equivFin XBC).symm
  signCA := L.signCA ∘ (Fintype.equivFin XCA).symm
  curveA_once := once_map_pad hA _ hL.curveA_once
  curveB_once := once_map_pad hB _ hL.curveB_once
  curveC_once := once_map_pad hC _ hL.curveC_once

/-- Every added curve contributes the counit of its element. -/
theorem curvesValue_pad {k A X : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    {n : ℕ} (hn : n ≤ g) (f : Fin n → List X) (Λ : A) (h : X → WithConv (A →ₗ[k] k)) :
    curvesValue (pad g f) Λ h = counit (R := k) Λ ^ (g - n) * curvesValue f Λ h := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [curvesValue, Fin.prod_univ_add, pad_castAdd, pad_natAdd, List.map_nil, List.prod_nil,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel_left]
  exact mul_comm _ _

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  [DecidableEq XAB] [DecidableEq XBC] [DecidableEq XCA]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
  (ΛA : A) (ΛB : B) (ΛC : C)

/-- The state sum of the trisection datum of a simple code is the value of the code times the
counits of the elements on the added curves. -/
theorem stateSum_toCode (L : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (hA : gA ≤ g)
    (hB : gB ≤ g) (hC : gC ≤ g) :
    (toCode L hL hA hB hC).stateSum P Q R ΛA ΛB ΛC =
      counit (R := k) ΛA ^ (g - gA) * counit (R := k) ΛB ^ (g - gB) *
        counit (R := k) ΛC ^ (g - gC) * L.value P Q R ΛA ΛB ΛC := by
  let L' : TripleCode g g g XAB XBC XCA :=
    ⟨pad g L.curveA, pad g L.curveB, pad g L.curveC, L.signAB, L.signBC, L.signCA⟩
  have h : (toCode L hL hA hB hC).stateSum P Q R ΛA ΛB ΛC = L'.value P Q R ΛA ΛB ΛC := by
    rw [← TripleCode.value_ofCode]
    exact TripleCode.value_equiv P Q R ΛA ΛB ΛC L' _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
      (Fintype.equivFin XAB) (Fintype.equivFin XBC) (Fintype.equivFin XCA) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun x => congrArg L.signAB (Equiv.symm_apply_apply _ x))
      (fun x => congrArg L.signBC (Equiv.symm_apply_apply _ x))
      (fun x => congrArg L.signCA (Equiv.symm_apply_apply _ x))
  rw [h]
  simp only [TripleCode.value, L', curvesValue_pad hA, curvesValue_pad hB, curvesValue_pad hC,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **The value of a code.** For three systems of `g` curves the value
`HandleCalculus.TripleCode.value` of a simple code is the state sum
`Trisection.Code.stateSum` of its trisection datum. -/
theorem value_eq_stateSum (L : TripleCode g g g XAB XBC XCA) (hL : L.IsSimple) :
    L.value P Q R ΛA ΛB ΛC =
      (toCode L hL le_rfl le_rfl le_rfl).stateSum P Q R ΛA ΛB ΛC := by
  simp [stateSum_toCode]

end Published.Links.TripleCode

end
