/-
A triangle move does not change the value of a code of three systems of curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Basic
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.TriangleIdentity

/-!
# Triangle moves

When a curve passes the crossing of two curves of the other two colours, the order of the two
crossings on each of the three curves of the triangle is reversed.  The orders that occur are
fixed by the signs and one further sign `δ`, the side of the triangle.

## Main results

* `HandleCalculus.TripleCode.value_triangle`.
-/

open Coalgebra WithConv

noncomputable section

namespace HandleCalculus

namespace TripleCode

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]

open Trisection.Code (signMap)
open Module (finBasis finrank)

variable {X : Type*} [DecidableEq X]

/-- A sum over functions splits off the value at one point. -/
theorem sum_fun_eq_sum_splitAt {β M : Type*} [Fintype X] [Fintype β] [AddCommMonoid M] (p : X)
    (F : (X → β) → M) :
    ∑ f, F f = ∑ f' : {x // x ≠ p} → β, ∑ b, F ((Equiv.funSplitAt p β).symm (b, f')) := by
  rw [← (Equiv.funSplitAt p β).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

/-- A form on a dual space is the value at an element, here for a form inserted between the
products of the forms before and after it on a curve. -/
theorem exists_prod_eq_apply {M : Type*} [AddCommGroup M] [Module k M] [Coalgebra k M]
    [FiniteDimensional k M] (U V : WithConv (M →ₗ[k] k)) (Λ : M) :
    ∃ z : M, ∀ u, (U * (u * V)) Λ = u z := by
  let Φ : Module.Dual k M →ₗ[k] k := LinearMap.applyₗ Λ ∘ₗ
    (WithConv.linearEquiv k _).toLinearMap ∘ₗ LinearMap.mulLeft k U ∘ₗ LinearMap.mulRight k V ∘ₗ
      (WithConv.linearEquiv k (M →ₗ[k] k)).symm.toLinearMap
  exact ⟨(Module.evalEquiv k M).symm Φ, fun u =>
    (Module.apply_evalEquiv_symm_apply k M u.ofConv Φ).symm⟩

/-- The curves through a triangle: the product of the forms along a family of curves, with the
two crossings of the triangle on one of them singled out. -/
theorem exists_curvesValue_eq {M Y : Type*} [AddCommGroup M] [Module k M] [Coalgebra k M]
    [FiniteDimensional k M] {g : ℕ} {L : Fin g → List Y} (hL : (List.ofFn L).flatten.Nodup)
    {i : Fin g} {u v : List Y} {x y : Y} {o : Bool}
    (hi : L i = u ++ ((bif o then [x, y] else [y, x]) ++ v)) (Λ : M)
    (h₀ : Y → WithConv (M →ₗ[k] k)) :
    ∃ (z : M) (c : k), ∀ (L₁ : Fin g → List Y) (o₁ : Bool),
      L₁ i = u ++ ((bif o₁ then [x, y] else [y, x]) ++ v) → (∀ i', i' ≠ i → L₁ i' = L i') →
      ∀ h : Y → WithConv (M →ₗ[k] k), (∀ t, t ≠ x → t ≠ y → h t = h₀ t) →
        curvesValue L₁ Λ h = c * pairAt o₁ (h x) (h y) z := by
  classical
  obtain ⟨z, hz⟩ := exists_prod_eq_apply (u.map h₀).prod (v.map h₀).prod Λ
  refine ⟨z, ∏ i' ∈ ({i}ᶜ : Finset (Fin g)), ((L i').map h₀).prod Λ,
    fun L₁ o₁ hi₁ hne h hh => ?_⟩
  have hnd := nodup_of_nodup_flatten hL i
  rw [hi, List.nodup_append] at hnd
  obtain ⟨-, hnd₂, hu⟩ := hnd
  rw [List.nodup_append] at hnd₂
  obtain ⟨-, -, hv⟩ := hnd₂
  have hxy : ∀ w : Bool, x ∈ (bif w then [x, y] else [y, x]) ∧
      y ∈ (bif w then [x, y] else [y, x]) := by
    intro w; cases w <;> simp
  have eu : u.map h = u.map h₀ := List.map_congr_left fun t ht => hh t
    (hu t ht x (List.mem_append_left _ (hxy o).1))
    (hu t ht y (List.mem_append_left _ (hxy o).2))
  have ev : v.map h = v.map h₀ := List.map_congr_left fun t ht => hh t
    (fun e => hv x (hxy o).1 t ht e.symm) (fun e => hv y (hxy o).2 t ht e.symm)
  rw [curvesValue, Fintype.prod_eq_mul_prod_compl i, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i' hi' => ?_) ?_
  · have hne' : i' ≠ i := by simpa using hi'
    rw [hne i' hne']
    refine congrArg (fun l : List (WithConv (M →ₗ[k] k)) => l.prod.ofConv Λ)
      (List.map_congr_left fun t ht => hh t ?_ ?_)
    · exact fun e => notMem_of_nodup_flatten hL hne'
        (hi ▸ List.mem_append_right _ (List.mem_append_left _ (hxy o).1)) (e ▸ ht)
    · exact fun e => notMem_of_nodup_flatten hL hne'
        (hi ▸ List.mem_append_right _ (List.mem_append_left _ (hxy o).2)) (e ▸ ht)
  · rw [hi₁]
    simp only [List.map_append, List.prod_append, eu, ev, hz]
    cases o₁ <;> simp [pairAt]

/-- Reversing the three orders on a triangle keeps the value. -/
theorem value_triangle {gA gB gC : ℕ} {XAB XBC XCA : Type*} [Fintype XAB] [DecidableEq XAB]
    [Fintype XBC] [DecidableEq XBC] [Fintype XCA] [DecidableEq XCA]
    {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}
    (ΛA : A) (ΛB : B) (ΛC : C) (h : Hopf.IsTriplet P Q R) (hSA : Hopf.IsInvolutory k A)
    (hSB : Hopf.IsInvolutory k B) (hSC : Hopf.IsInvolutory k C)
    (L L₁ : TripleCode gA gB gC XAB XBC XCA) (hL : L.IsSimple) (p : XAB) (q : XBC) (r : XCA)
    (iA : Fin gA) (iB : Fin gB) (iC : Fin gC) (δ : ℤˣ)
    {uA vA : List (XAB ⊕ XCA)} {uB vB : List (XAB ⊕ XBC)} {uC vC : List (XBC ⊕ XCA)}
    (hA : L.curveA iA =
      uA ++ ((if L.signBC q = δ then [Sum.inl p, Sum.inr r] else [Sum.inr r, Sum.inl p]) ++ vA))
    (hB : L.curveB iB =
      uB ++ ((if L.signCA r = δ then [Sum.inr q, Sum.inl p] else [Sum.inl p, Sum.inr q]) ++ vB))
    (hC : L.curveC iC =
      uC ++ ((if L.signAB p = δ then [Sum.inr r, Sum.inl q] else [Sum.inl q, Sum.inr r]) ++ vC))
    (hA₁ : L₁.curveA iA =
      uA ++ ((if L.signBC q = -δ then [Sum.inl p, Sum.inr r] else [Sum.inr r, Sum.inl p]) ++ vA))
    (hB₁ : L₁.curveB iB =
      uB ++ ((if L.signCA r = -δ then [Sum.inr q, Sum.inl p] else [Sum.inl p, Sum.inr q]) ++ vB))
    (hC₁ : L₁.curveC iC =
      uC ++ ((if L.signAB p = -δ then [Sum.inr r, Sum.inl q] else [Sum.inl q, Sum.inr r]) ++ vC))
    (hneA : ∀ i, i ≠ iA → L₁.curveA i = L.curveA i)
    (hneB : ∀ i, i ≠ iB → L₁.curveB i = L.curveB i)
    (hneC : ∀ i, i ≠ iC → L₁.curveC i = L.curveC i)
    (hAB : L₁.signAB = L.signAB) (hBC : L₁.signBC = L.signBC) (hCA : L₁.signCA = L.signCA) :
    L₁.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  classical
  rw [← Bool.cond_decide] at hA hB hC hA₁ hB₁ hC₁
  have split : ∀ F : (XAB → Fin (finrank k A)) → (XBC → Fin (finrank k B)) →
      (XCA → Fin (finrank k C)) → k,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ a' : {x // x ≠ p} → _, ∑ b' : {x // x ≠ q} → _,
        ∑ c' : {x // x ≠ r} → _, ∑ n, ∑ m, ∑ l, F ((Equiv.funSplitAt p _).symm (n, a'))
          ((Equiv.funSplitAt q _).symm (m, b')) ((Equiv.funSplitAt r _).symm (l, c')) := fun F => by
    rw [sum_fun_eq_sum_splitAt p]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_congr rfl fun n _ => sum_fun_eq_sum_splitAt q _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
      sum_fun_eq_sum_splitAt r _, Finset.sum_congr rfl fun n _ => Finset.sum_comm, Finset.sum_comm]
  refine (split _).trans (Eq.trans ?_ (split _).symm)
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
    Finset.sum_congr rfl fun c' _ => ?_
  rw [hAB, hBC, hCA]
  let a := fun n => (Equiv.funSplitAt p (Fin (finrank k A))).symm (n, a')
  let b := fun n => (Equiv.funSplitAt q (Fin (finrank k B))).symm (n, b')
  let c := fun n => (Equiv.funSplitAt r (Fin (finrank k C))).symm (n, c')
  have hp : ∀ n, a n p = n := fun n => by simp [a, Equiv.funSplitAt, Equiv.piSplitAt]
  have hq : ∀ n, b n q = n := fun n => by simp [b, Equiv.funSplitAt, Equiv.piSplitAt]
  have hr : ∀ n, c n r = n := fun n => by simp [c, Equiv.funSplitAt, Equiv.piSplitAt]
  have ha : ∀ n m x, x ≠ p → a n x = a m x := fun n m x hx => by
    simp [a, Equiv.funSplitAt, Equiv.piSplitAt, hx]
  have hb : ∀ n m x, x ≠ q → b n x = b m x := fun n m x hx => by
    simp [b, Equiv.funSplitAt, Equiv.piSplitAt, hx]
  have hc : ∀ n m x, x ≠ r → c n x = c m x := fun n m x hx => by
    simp [c, Equiv.funSplitAt, Equiv.piSplitAt, hx]
  let fA : Fin (finrank k A) → Fin (finrank k C) → XAB ⊕ XCA → WithConv (A →ₗ[k] k) := fun n m =>
    Sum.elim (fun x => toConv ((finBasis k A).coord (a n x)))
      (fun x => toConv (R (signMap k (L.signCA x) (finBasis k C (c m x)))))
  let fB : Fin (finrank k A) → Fin (finrank k B) → XAB ⊕ XBC → WithConv (B →ₗ[k] k) := fun n m =>
    Sum.elim (fun x => toConv (P (signMap k (L.signAB x) (finBasis k A (a n x)))))
      (fun x => toConv ((finBasis k B).coord (b m x)))
  let fC : Fin (finrank k B) → Fin (finrank k C) → XBC ⊕ XCA → WithConv (C →ₗ[k] k) := fun n m =>
    Sum.elim (fun x => toConv (Q (signMap k (L.signBC x) (finBasis k B (b n x)))))
      (fun x => toConv ((finBasis k C).coord (c m x)))
  rcases isEmpty_or_nonempty (Fin (finrank k A)) with h₀ | ⟨⟨a₀⟩⟩
  · simp
  rcases isEmpty_or_nonempty (Fin (finrank k B)) with h₀ | ⟨⟨b₀⟩⟩
  · simp
  rcases isEmpty_or_nonempty (Fin (finrank k C)) with h₀ | ⟨⟨c₀⟩⟩
  · simp
  obtain ⟨z, cA, eA⟩ := exists_curvesValue_eq hL.curveA_once.1 hA ΛA (fA a₀ c₀)
  obtain ⟨w, cB, eB⟩ := exists_curvesValue_eq hL.curveB_once.1 hB ΛB (fB a₀ b₀)
  obtain ⟨t, cC, eC⟩ := exists_curvesValue_eq hL.curveC_once.1 hC ΛC (fC b₀ c₀)
  have gA' : ∀ n m s, s ≠ Sum.inl p → s ≠ Sum.inr r → fA n m s = fA a₀ c₀ s := by
    rintro n m (x | x) h₁ h₂
    · simp [fA, ha n a₀ x fun e => h₁ (e ▸ rfl)]
    · simp [fA, hc m c₀ x fun e => h₂ (e ▸ rfl)]
  have gB' : ∀ n m s, s ≠ Sum.inr q → s ≠ Sum.inl p → fB n m s = fB a₀ b₀ s := by
    rintro n m (x | x) h₁ h₂
    · simp [fB, ha n a₀ x fun e => h₂ (e ▸ rfl)]
    · simp [fB, hb m b₀ x fun e => h₁ (e ▸ rfl)]
  have gC' : ∀ n m s, s ≠ Sum.inr r → s ≠ Sum.inl q → fC n m s = fC b₀ c₀ s := by
    rintro n m (x | x) h₁ h₂
    · simp [fC, hb n b₀ x fun e => h₂ (e ▸ rfl)]
    · simp [fC, hc m c₀ x fun e => h₁ (e ▸ rfl)]
  have key := triangleSum_eq_triangleSum_neg h hSA hSB hSC (L.signAB p) (L.signBC q) (L.signCA r)
    δ z w t
  simp only [triangleSum] at key
  refine Eq.trans ?_ ((congrArg (cA * cB * cC * ·) key.symm).trans ?_) <;>
    simp only [Finset.mul_sum] <;>
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun l _ => ?_
  · change curvesValue L₁.curveA ΛA (fA n l) * curvesValue L₁.curveB ΛB (fB n m) *
      curvesValue L₁.curveC ΛC (fC m l) = _
    rw [eA _ _ hA₁ hneA _ (gA' n l), eB _ _ hB₁ hneB _ (gB' n m), eC _ _ hC₁ hneC _ (gC' m l)]
    simp only [fA, fB, fC, Sum.elim_inl, Sum.elim_inr, hp, hq, hr]
    ring
  · change _ = curvesValue L.curveA ΛA (fA n l) * curvesValue L.curveB ΛB (fB n m) *
      curvesValue L.curveC ΛC (fC m l)
    rw [eA _ _ hA (fun _ _ => rfl) _ (gA' n l), eB _ _ hB (fun _ _ => rfl) _ (gB' n m),
      eC _ _ hC (fun _ _ => rfl) _ (gC' m l)]
    simp only [fA, fB, fC, Sum.elim_inl, Sum.elim_inr, hp, hq, hr]
    ring

end TripleCode

end HandleCalculus

end
