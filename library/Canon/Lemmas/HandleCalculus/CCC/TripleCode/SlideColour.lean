/-
A cotrace absorbs a parallel copy of another curve of its colour.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Lemmas.HandleCalculus.TripletBracket.Contraction
import Canon.Lemmas.HandleCalculus.TripletBracket.LegSum
import Canon.Lemmas.Kuperberg.BasisContraction
import Mathlib.Data.List.Nodup
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The colour of a slide

When the curve `r` of a colour runs along a copy of the curve `j`, the other colours see at
each crossing of `j` the product of the two elements there.  The iterated coproduct of a
two-sided integral absorbs the copy, as the coproduct is multiplicative.

## Main results

* `HandleCalculus.legSum_compLinearMap`: legs under a product of forms.
* `HandleCalculus.sum_curvesValue_slide`.
-/

open Coalgebra WithConv Module

noncomputable section

namespace HandleCalculus

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]

/-- The legs under a product of forms give the convolution product of the forms. -/
theorem legSum_compLinearMap {m : ℕ} (ψ : Fin m → A →ₗ[k] k) (x : A) :
    legSum m ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap ψ) x =
      (List.ofFn fun t => toConv (ψ t)).prod x := by
  classical
  have hL : (List.ofFn fun _ : Fin 1 => List.finRange m).flatten.Nodup ∧
      ∀ t, t ∈ (List.ofFn fun _ : Fin 1 => List.finRange m).flatten := by
    simp [List.nodup_finRange]
  have h := Kuperberg.multilinear_dual_eq_sum_apply (finBasis k A) (curvesForm _ hL x) ψ
  simp only [curvesForm_apply, Fin.prod_univ_one, ← List.ofFn_eq_map] at h
  rw [legSum_apply, h]
  exact Finset.sum_congr rfl fun a _ => by
    simp [coordProd, mul_comm]

/-- A curve that runs along a copy of another curve of its colour, whose crossings carry the
products of the elements, gives the same contraction. -/
theorem sum_curvesValue_slide {g : ℕ} {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X']
    [DecidableEq X'] {L : Fin g → List X} {L₁ : Fin g → List X'}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) {Λ : A}
    (hΛ : IsCotrace k Λ) {r j : Fin g} (hrj : r ≠ j) (left : Bool) (old mate : X → X')
    (hbij : Function.Bijective (Sum.elim old fun x : {x // x ∈ L j} => mate x))
    {u v : List X} (hr : L r = u ++ v)
    (hr₁ : L₁ r = u.map old ++ ((L j).map mate ++ v.map old))
    (hne : ∀ i, i ≠ r → L₁ i = (L i).map old) (G : MultilinearMap k (fun _ : X => A) k) :
    ∑ a : X' → Fin (finrank k A), curvesValue L₁ Λ (fun x => toConv ((finBasis k A).coord (a x))) *
        G (fun x => if x ∈ L j then
          (bif left then finBasis k A (a (old x)) * finBasis k A (a (mate x))
            else finBasis k A (a (mate x)) * finBasis k A (a (old x)))
          else finBasis k A (a (old x))) =
      ∑ a : X → Fin (finrank k A), curvesValue L Λ (fun x => toConv ((finBasis k A).coord (a x))) *
        G fun x => finBasis k A (a x) := by
  classical
  simp only [Kuperberg.multilinear_eq_sum_coord (finBasis k A) G fun x => if x ∈ L j then _ else _,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  refine congrArg (· * _) ?_
  let E := Equiv.ofBijective _ hbij
  have hnd := nodup_of_nodup_flatten hL.1 j
  let e : Fin (L j).length ≃ {x // x ∈ L j} := List.Nodup.getEquiv (L j) hnd
  let c : X → WithConv (A →ₗ[k] k) := fun x => toConv ((finBasis k A).coord (β x))
  rw [← (E.arrowCongr (Equiv.refl (Fin (finrank k A)))).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type,
    ← (Equiv.piEquivPiSubtypeProd (· ∈ L j) fun _ => Fin (finrank k A)).symm.sum_comp,
    Fintype.sum_prod_type, ← (e.arrowCongr (Equiv.refl _)).sum_comp]
  let full : (Fin (L j).length → Fin (finrank k A)) → ({x // ¬x ∈ L j} → Fin (finrank k A)) →
      ({x // x ∈ L j} → Fin (finrank k A)) → X' → Fin (finrank k A) := fun a o h =>
    E.arrowCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).symm
      ((Equiv.piEquivPiSubtypeProd (· ∈ L j) fun _ => Fin (finrank k A)).symm
        (e.arrowCongr (Equiv.refl _) a, o), h))
  have hin : ∀ a o h x (hx : x ∈ L j), full a o h (old x) = a (e.symm ⟨x, hx⟩) := fun a o h x hx => by
    simp [full, show old x = E (Sum.inl x) from rfl, Equiv.arrowCongr, hx]
  have hout : ∀ a o h x (hx : x ∉ L j), full a o h (old x) = o ⟨x, hx⟩ := fun a o h x hx => by
    simp [full, show old x = E (Sum.inl x) from rfl, Equiv.arrowCongr, hx]
  have hmate : ∀ a o h x (hx : x ∈ L j), full a o h (mate x) = h ⟨x, hx⟩ := fun a o h x hx => by
    simp [full, show mate x = E (Sum.inr ⟨x, hx⟩) from rfl, Equiv.arrowCongr]
  refine Eq.trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_eq_single (fun x : {x // ¬x ∈ L j} => β x.1) (fun o _ ho => ?_) (fun h => absurd (Finset.mem_univ _) h)) ?_
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 ho
    refine Finset.sum_eq_zero fun h _ => mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ x.1) ?_)
    change (finBasis k A).coord (β x.1) (if x.1 ∈ L j then _ else
      finBasis k A (full a o h (old x.1))) = 0
    rw [if_neg x.2, hout a o h x.1 x.2]
    simp [Finsupp.single_eq_of_ne, Ne.symm hx]
  rw [Finset.sum_congr rfl fun a _ =>
    ((e.arrowCongr (Equiv.refl (Fin (finrank k A)))).sum_comp _).symm]
  -- the forms off the copied curve
  let W : WithConv (A →ₗ[k] k) := (v.map c).prod * (u.map c).prod
  let y : A := ∑ i ∈ (ℛ k Λ).index, W ((ℛ k Λ).right i) • (ℛ k Λ).left i
  have hy : ∀ M : WithConv (A →ₗ[k] k), (M * W) Λ = M y := fun M => by
    rw [(ℛ k Λ).convMul_apply]
    simp [y, mul_comm]
  have hyε : counit (R := k) y = W Λ := by
    have h := hy 1
    rw [one_mul] at h
    simpa [LinearMap.convOne_def] using h.symm
  let ψ : Fin (L j).length → A →ₗ[k] k := fun t => (finBasis k A).coord (β (e t))
  let rest : k := ∏ i ∈ ({r, j}ᶜ : Finset (Fin g)), ((L i).map c).prod Λ
  have hj : (List.ofFn fun t => toConv (ψ t)) = (L j).map c := by
    conv_rhs => rw [← List.ofFn_get (L j), List.map_ofFn]
    rfl
  have hterm : ∀ a h : Fin (L j).length → Fin (finrank k A),
      curvesValue L₁ Λ (fun x => toConv ((finBasis k A).coord
          (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h) x))) *
        ∏ x, (finBasis k A).coord (β x) (if x ∈ L j then
          (bif left then finBasis k A (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h)
              (old x)) * finBasis k A (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h)
              (mate x))
            else finBasis k A (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h)
              (mate x)) * finBasis k A (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h)
              (old x)))
          else finBasis k A (full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h) (old x))) =
      rest * (coordProd a Λ * coordProd h y * ∏ t, ψ t (bif left
        then finBasis k A (a t) * finBasis k A (h t)
        else finBasis k A (h t) * finBasis k A (a t))) := by
    intro a h
    set f := full a (fun x => β x.1) (e.arrowCongr (Equiv.refl _) h)
    have hf : ∀ i, i ≠ j → (L i).map ((fun x => toConv ((finBasis k A).coord (f x))) ∘ old) =
        (L i).map c := fun i hi => List.map_congr_left fun x hx => by
      simp [f, c, hout _ _ _ x (fun hxj => notMem_of_nodup_flatten hL.1 hi hxj hx)]
    have hu : u.map ((fun x => toConv ((finBasis k A).coord (f x))) ∘ old) = u.map c :=
      List.map_congr_left fun x hx => by
        simp [f, c, hout _ _ _ x (fun hxj => notMem_of_nodup_flatten hL.1 hrj hxj
          (hr ▸ List.mem_append_left _ hx))]
    have hv : v.map ((fun x => toConv ((finBasis k A).coord (f x))) ∘ old) = v.map c :=
      List.map_congr_left fun x hx => by
        simp [f, c, hout _ _ _ x (fun hxj => notMem_of_nodup_flatten hL.1 hrj hxj
          (hr ▸ List.mem_append_right _ hx))]
    have hold : (L j).map ((fun x => toConv ((finBasis k A).coord (f x))) ∘ old) =
        List.ofFn fun t => toConv ((finBasis k A).coord (a t)) := by
      conv_lhs => rw [← List.ofFn_get (L j), List.map_ofFn]
      refine congrArg List.ofFn (funext fun t => ?_)
      simp only [Function.comp_apply, f]
      rw [hin _ _ _ _ (List.get_mem (L j) t), show e.symm ⟨_, List.get_mem (L j) t⟩ = t from
        e.symm_apply_eq.2 rfl]
    have hcopy : (L j).map ((fun x => toConv ((finBasis k A).coord (f x))) ∘ mate) =
        List.ofFn fun t => toConv ((finBasis k A).coord (h t)) := by
      conv_lhs => rw [← List.ofFn_get (L j), List.map_ofFn]
      refine congrArg List.ofFn (funext fun t => ?_)
      simp only [Function.comp_apply, f]
      rw [hmate _ _ _ _ (List.get_mem (L j) t)]
      simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
      rw [show e.symm ⟨_, List.get_mem (L j) t⟩ = t from e.symm_apply_eq.2 rfl]
    have hp : ∏ x, (finBasis k A).coord (β x) (if x ∈ L j then
        (bif left then finBasis k A (f (old x)) * finBasis k A (f (mate x))
          else finBasis k A (f (mate x)) * finBasis k A (f (old x)))
        else finBasis k A (f (old x))) =
        ∏ t, ψ t (bif left then finBasis k A (a t) * finBasis k A (h t)
          else finBasis k A (h t) * finBasis k A (a t)) := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (M := k) (fun x : X => x ∈ L j)]
      refine (congrArg₂ (· * ·) ?_ (Finset.prod_eq_one fun x _ => ?_)).trans (mul_one _)
      · refine Eq.symm (Finset.prod_equiv e (by simp) fun t _ => ?_)
        rw [if_pos (e t).2]
        simp [ψ, f, hin _ _ _ _ (e t).2, hmate _ _ _ _ (e t).2]
      · rw [if_neg x.2]
        simp [f, hout _ _ _ x.1 x.2]
    have hrest : ∏ i ∈ ({r, j}ᶜ : Finset (Fin g)), ((L₁ i).map fun x =>
        toConv ((finBasis k A).coord (f x))).prod Λ = rest :=
      Finset.prod_congr rfl fun i hi => by
        obtain ⟨h₁, h₂⟩ : i ≠ r ∧ i ≠ j := by simpa using hi
        rw [hne i h₁, List.map_map, hf i h₂]
    rw [hp]
    rw [curvesValue, ← Finset.prod_mul_prod_compl {r, j}, Finset.prod_pair hrj, hr₁,
      hne j hrj.symm]
    simp only [List.map_append, List.map_map, hu, hv, hold, hcopy, List.prod_append]
    rw [hrest]
    rw [hΛ.comm, mul_assoc (List.ofFn _).prod, hy]
    simp only [rest, coordProd]
    ring
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => hterm a h) ?_
  simp only [← Finset.mul_sum]
  have hrhs : curvesValue L Λ c = rest * (W Λ * (List.ofFn fun t => toConv (ψ t)).prod Λ) := by
    rw [curvesValue, ← Finset.prod_mul_prod_compl {r, j}, Finset.prod_pair hrj, hr,
      List.map_append, List.prod_append, hΛ.comm, hj]
    simp only [rest, W]
    ring
  refine Eq.trans (congrArg (rest * ·) ?_) hrhs.symm
  rw [← hyε, ← smul_eq_mul, ← legSum_compLinearMap ψ Λ, ← map_smul]
  cases left
  · rw [← hΛ.left y, legSum_mul, legSum_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [legSumMulRight_apply, legSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by simp; ring
  · rw [← hΛ.right y, legSum_mul, legSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [legSumMulRight_apply, legSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by simp; ring

end HandleCalculus

end
