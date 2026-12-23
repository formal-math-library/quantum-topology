/-
A bigon does not change the value of a code of three systems of curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet

/-!
# Bigons

Two crossings of the same two colours with opposite signs that follow one another on both of
their curves can be deleted, whichever order they have on the second curve.  For the other two
pairs of colours the same follows by `HandleCalculus.TripleCode.value_rotate`.

## Main results

* `HandleCalculus.TripleCode.value_bigon`.
-/

open Coalgebra WithConv Function

noncomputable section

namespace HandleCalculus

namespace TripleCode

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

open Trisection.Code (signMap)
open Module (finBasis finrank)

/-- Two crossings of opposite signs of the first two colours that follow one another on both
curves can be deleted. -/
theorem value_bigon {gA gB gC : ℕ} {XAB XAB' XBC XCA : Type*} [Fintype XAB] [DecidableEq XAB]
    [Fintype XAB'] [DecidableEq XAB'] [Fintype XBC] [DecidableEq XBC] [Fintype XCA]
    [DecidableEq XCA] (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) (hP : Hopf.IsDoubletPairing P) (hSA : Hopf.IsInvolutory k A)
    (L : TripleCode gA gB gC XAB XBC XCA) (L₁ : TripleCode gA gB gC XAB' XBC XCA)
    (old : XAB → XAB') (p q : XAB') (hbij : Bijective (Sum.elim old ![p, q]))
    (i : Fin gA) (j : Fin gB) {u v : List (XAB ⊕ XCA)} {u' v' : List (XAB ⊕ XBC)}
    (hi : L.curveA i = u ++ v) (hj : L.curveB j = u' ++ v')
    (hi₁ : L₁.curveA i =
      u.map (Sum.map old id) ++ ([Sum.inl p, Sum.inl q] ++ v.map (Sum.map old id)))
    (hj₁ : L₁.curveB j =
        u'.map (Sum.map old id) ++ ([Sum.inl p, Sum.inl q] ++ v'.map (Sum.map old id)) ∨
      L₁.curveB j =
        u'.map (Sum.map old id) ++ ([Sum.inl q, Sum.inl p] ++ v'.map (Sum.map old id)))
    (hA : ∀ i', i' ≠ i → L₁.curveA i' = (L.curveA i').map (Sum.map old id))
    (hB : ∀ j', j' ≠ j → L₁.curveB j' = (L.curveB j').map (Sum.map old id))
    (hC : L₁.curveC = L.curveC) (hAB : ∀ x, L₁.signAB (old x) = L.signAB x)
    (hpq : L₁.signAB q = -L₁.signAB p) (hBC : L₁.signBC = L.signBC)
    (hCA : L₁.signCA = L.signCA) :
    L₁.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  classical
  obtain ⟨swap, hswap⟩ : ∃ swap : Bool, L₁.curveB j = u'.map (Sum.map old id) ++
      ((bif swap then [Sum.inl q, Sum.inl p] else [Sum.inl p, Sum.inl q]) ++
        v'.map (Sum.map old id)) :=
    hj₁.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  let E := Equiv.ofBijective _ hbij
  unfold value
  rw [← (E.arrowCongr (Equiv.refl (Fin (finrank k A)))).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let fA : XAB ⊕ XCA → WithConv (A →ₗ[k] k) := Sum.elim
    (fun x => toConv ((finBasis k A).coord (a x)))
    (fun z => toConv (R (signMap k (L.signCA z) (finBasis k C (c z)))))
  let fB : XAB ⊕ XBC → WithConv (B →ₗ[k] k) := Sum.elim
    (fun x => toConv (P (signMap k (L.signAB x) (finBasis k A (a x)))))
    (fun y => toConv ((finBasis k B).coord (b y)))
  let fC : XBC ⊕ XCA → WithConv (C →ₗ[k] k) := Sum.elim
    (fun y => toConv (Q (signMap k (L.signBC y) (finBasis k B (b y)))))
    (fun z => toConv ((finBasis k C).coord (c z)))
  let Φ : WithConv (A →ₗ[k] k) →ₗ[k] k := LinearMap.applyₗ ΛA ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap ∘ₗ LinearMap.mulLeft k (u.map fA).prod ∘ₗ
      LinearMap.mulRight k (v.map fA).prod
  let Ψ : WithConv (B →ₗ[k] k) →ₗ[k] k := LinearMap.applyₗ ΛB ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap ∘ₗ LinearMap.mulLeft k (u'.map fB).prod ∘ₗ
      LinearMap.mulRight k (v'.map fB).prod
  let rest : k := (∏ i' ∈ ({i}ᶜ : Finset (Fin gA)), ((L.curveA i').map fA).prod ΛA) *
    (∏ j' ∈ ({j}ᶜ : Finset (Fin gB)), ((L.curveB j').map fB).prod ΛB) *
      curvesValue L.curveC ΛC fC
  have hrhs : curvesValue L.curveA ΛA fA * curvesValue L.curveB ΛB fB *
      curvesValue L.curveC ΛC fC = rest * (Φ 1 * Ψ 1) := by
    simp only [rest, Φ, Ψ, curvesValue]
    rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl j, hi, hj]
    simp only [List.map_append, List.prod_append, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, one_mul, LinearEquiv.coe_coe]
    simp only [LinearMap.applyₗ_apply_apply, WithConv.linearEquiv_apply]
    ring
  refine Eq.trans ?_ hrhs.symm
  rw [← sum_bigon hP hSA Φ Ψ (L₁.signAB p) swap, Finset.mul_sum,
    ← (piFinTwoEquiv fun _ => Fin (finrank k A)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  set h := (piFinTwoEquiv fun _ => Fin (finrank k A)).symm (a₀, a₁)
  set f := E.arrowCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).symm (a, h))
  have hf : ∀ x, f (old x) = a x := fun x => by
    simp [f, show old x = E (Sum.inl x) from rfl, Equiv.arrowCongr]
  have hp : f p = a₀ := by
    simp [f, h, show p = E (Sum.inr 0) from rfl, Equiv.arrowCongr]
  have hq : f q = a₁ := by
    simp [f, h, show q = E (Sum.inr 1) from rfl, Equiv.arrowCongr]
  have eA : (Sum.elim (fun x => toConv ((finBasis k A).coord (f x)))
      (fun z => toConv (R (signMap k (L₁.signCA z) (finBasis k C (c z)))))) ∘ Sum.map old id =
      fA := funext fun x => by cases x <;> simp [fA, hf, hCA]
  have eB : (Sum.elim (fun x => toConv (P (signMap k (L₁.signAB x) (finBasis k A (f x)))))
      (fun y => toConv ((finBasis k B).coord (b y)))) ∘ Sum.map old id = fB :=
    funext fun x => by cases x <;> simp [fB, hf, hAB]
  simp only [curvesValue, rest]
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl j, hi₁, hswap, hC, hBC]
  have hA' : ∀ i' ∈ ({i}ᶜ : Finset (Fin gA)), ((L₁.curveA i').map (Sum.elim
      (fun x => toConv ((finBasis k A).coord (f x)))
      (fun z => toConv (R (signMap k (L₁.signCA z) (finBasis k C (c z))))))).prod ΛA =
      ((L.curveA i').map fA).prod ΛA := fun i' hi' => by
    rw [hA i' (by simpa using hi'), List.map_map, eA]
  have hB' : ∀ j' ∈ ({j}ᶜ : Finset (Fin gB)), ((L₁.curveB j').map (Sum.elim
      (fun x => toConv (P (signMap k (L₁.signAB x) (finBasis k A (f x)))))
      (fun y => toConv ((finBasis k B).coord (b y))))).prod ΛB =
      ((L.curveB j').map fB).prod ΛB := fun j' hj' => by
    rw [hB j' (by simpa using hj'), List.map_map, eB]
  rw [Finset.prod_congr rfl hA', Finset.prod_congr rfl hB']
  simp only [List.map_append, List.map_map, eA, eB, List.prod_append, Φ, Ψ, fC,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe,
    LinearMap.applyₗ_apply_apply, WithConv.linearEquiv_apply]
  cases swap <;>
    simp only [cond_true, cond_false, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Sum.elim_inl, hp, hq, hpq] <;>
    ring

end TripleCode

end HandleCalculus

end
