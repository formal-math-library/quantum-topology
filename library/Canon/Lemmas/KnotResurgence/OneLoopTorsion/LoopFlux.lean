/-
The flux and the gluing row of a normal loop on the cusps.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# The flux of a loop and the translation of its scaled row

A normal loop crosses the sides of the truncation triangles and so gives an integral cycle on
one cusp.  The scaled row of the corners that it cuts off is zero on the other cusps and on its
own is twice the pairing of the flux with the side vectors: the translation of the loop.

## Main results

* `TuraevViro.GluedTetrahedra.loopFlux_mem_cuspCycles`: the flux is a cycle on the cusp of the
  loop.
* `TuraevViro.GluedTetrahedra.Decoration.sum_loopRow`: the scaled row of a loop on the cusps.
-/

noncomputable section

open Finset Equiv Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The flux of a loop: the crossings out of a triangle less those into it, at every side. -/
def loopFlux (L : T.CuspLoop) (t : T.Tet) (a b : Fin 4) : ℤ :=
  ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a then
    (if (L.step i).2 3 = b then 1 else 0) - (if (L.step i).2 2 = b then 1 else 0) else 0

/-- All steps of a loop are at one cusp. -/
theorem cuspAt_step (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    T.cuspAt (L.step i).1 ((L.step i).2 0) = T.cuspAt (L.step 0).1 ((L.step 0).2 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← Fin.coeSucc_eq_succ, L.vertex_step_succ]
    have h1 := congrArg Prod.fst (L.tet_step_succ i.castSucc)
    simp only at h1
    rw [h1]
    exact T.cuspAt_neighbourSide ((L.step i.castSucc).2.injective.ne (by decide))

open Classical in
/-- The flux of a loop is a cycle on the cusp of the loop. -/
theorem loopFlux_mem_cuspCycles (L : T.CuspLoop) :
    loopFlux L ∈ T.cuspCycles (T.cuspAt (L.step 0).1 ((L.step 0).2 0)) := by
  refine mem_cuspCycles_of_face (fun t a => sum_eq_zero fun i _ => ?_) (fun t a => ?_)
    (fun f a ha => ?_) (fun t a hta b => sum_eq_zero fun i _ => ?_)
  · by_cases h : (L.step i).1 = t ∧ (L.step i).2 0 = a
    · rw [if_pos h, if_neg fun c => (L.step i).2.injective.ne (by decide : (3 : Fin 4) ≠ 0)
          (c.trans h.2.symm),
        if_neg fun c => (L.step i).2.injective.ne (by decide : (2 : Fin 4) ≠ 0)
          (c.trans h.2.symm), sub_zero]
    · rw [if_neg h]
  · rw [show ∑ b, loopFlux L t a b = ∑ b, ∑ i, _ from rfl, sum_comm]
    refine sum_eq_zero fun i _ => ?_
    split_ifs <;> simp
  · -- a crossing out through one side is a crossing into the other
    have key : ∀ (t : T.Tet) (a b : Fin 4), a ≠ b → ∀ i,
        ((L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b) ↔
          ((L.step (i + 1)).1 = (T.neighbourSide t b).1 ∧
            (L.step (i + 1)).2 0 = T.gluingPerm t b a ∧
              (L.step (i + 1)).2 2 = (T.neighbourSide t b).2) := by
      intro t a b hab i
      have e := L.tet_step_succ i
      have v := L.vertex_step_succ i
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨congrArg Prod.fst e, v, congrArg Prod.snd e⟩
      · rintro ⟨h1, h2, h3⟩
        have e' : T.neighbourSide (L.step i).1 ((L.step i).2 3) = T.neighbourSide t b := by
          rw [← e, ← Prod.eta (T.neighbourSide t b), h1, h3]
        have hs := congrArg (fun x => T.neighbourSide x.1 x.2) e'
        simp only [neighbourSide_neighbourSide] at hs
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
        exact ⟨rfl, (T.gluingPerm _ _).injective (v.symm.trans h2), rfl⟩
    have split : ∀ t a b, loopFlux L t a b =
        (∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then (1 : ℤ) else 0) -
          ∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 2 = b then (1 : ℤ)
            else 0 := by
      intro t a b
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i => ?_
      intro _
      by_cases h : (L.step i).1 = t ∧ (L.step i).2 0 = a
      · simp [h.1, h.2]
      · rw [if_neg h, if_neg fun c => h ⟨c.1, c.2.1⟩, if_neg fun c => h ⟨c.1, c.2.1⟩, sub_zero]
    have cross : ∀ (t : T.Tet) (a b : Fin 4), a ≠ b →
        (∑ i, if (L.step i).1 = t ∧ (L.step i).2 0 = a ∧ (L.step i).2 3 = b then (1 : ℤ) else 0) =
          ∑ i, if (L.step i).1 = (T.neighbourSide t b).1 ∧
            (L.step i).2 0 = T.gluingPerm t b a ∧
              (L.step i).2 2 = (T.neighbourSide t b).2 then (1 : ℤ) else 0 := by
      intro t a b hab
      conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
      exact sum_congr rfl fun i _ => if_congr (key t a b hab i) rfl rfl
    have hb : T.perm f a ≠ (T.side (f, true)).2 := T.perm_apex f ▸ (T.perm f).injective.ne ha
    have c1 := cross (T.side (f, false)).1 a (T.side (f, false)).2 ha
    have c2 := cross (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 hb
    rw [neighbourSide_side_false, gluingPerm_side_false] at c1
    rw [neighbourSide_side_true, gluingPerm_side_true, Equiv.symm_apply_apply] at c2
    rw [split, split, c2, c1]
    ring
  · rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hta (cuspAt_step L i)

namespace Decoration

variable (D : T.Decoration)

theorem even_forms : ∀ π : Perm (Fin 4), ∃ s₁ s₂ s₃ : Bool,
    π = ![1, swap 1 2 * swap 2 3, swap 2 3 * swap 1 2] (leadingEdge π).parameterIndex *
      ((cond s₁ (swap 0 1) 1) * (cond s₂ (swap 2 3) 1) *
        (cond s₃ (swap 0 2 * swap 1 3) 1)) := by
  decide +kernel

theorem sign_forms : ∀ (j : Fin 3) (s₁ s₂ s₃ : Bool),
    (Perm.sign ((![1, swap 1 2 * swap 2 3, swap 2 3 * swap 1 2] : Fin 3 → Perm (Fin 4)) j *
      ((cond s₁ (swap 0 1) 1) * (cond s₂ (swap 2 3) 1) *
        (cond s₃ (swap 0 2 * swap 1 3) 1))) : ℤ) =
      cond s₁ (-1) 1 * cond s₂ (-1) 1 := by
  decide +kernel

/-- The product of areas at the pair of an ordering, signed by the ordering. -/
theorem sign_mul_pairProd (t : T.Tet) (π : Perm (Fin 4)) :
    ((Perm.sign π : ℤ) : ℂ) * D.pairProd t (leadingEdge π).parameterIndex =
      D.w t (π 0) (π 1) * D.w t (π 2) (π 3) := by
  obtain ⟨s₁, s₂, s₃, e⟩ := even_forms π
  generalize (leadingEdge π).parameterIndex = j at e ⊢
  subst e
  rw [sign_forms]
  fin_cases j <;> cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp [pairProd, Perm.mul_apply, swap_apply_def] <;>
    simp only [w, omega] <;> ring

/-- The coefficient of the relation in the order of a permutation. -/
theorem relCoeff_apply (t : T.Tet) (π : Perm (Fin 4)) (i : Fin 4) :
    D.relCoeff t (π i) = (∏ j ∈ univ.erase i, D.w t (π i) (π j))⁻¹ := by
  rw [relCoeff]
  refine congrArg Inv.inv (prod_bij (fun b _ => π.symm b) (fun b hb => ?_)
    (fun _ _ _ _ h => π.symm.injective h) (fun j hj => ⟨π j, ?_, by simp⟩) fun b _ => by simp)
  · simp only [mem_erase, mem_univ, and_true] at hb ⊢
    exact fun h => hb (π.symm.injective (by simpa using h))
  · simpa [π.injective.eq_iff] using hj

/-- The side vectors form a cycle on the cusps. -/
theorem isCuspCycle_sideVec (h : T.IsOrientedIdeal) : T.IsCuspCycle D.sideVec :=
  ⟨D.sideVec_self, fun t _ _ hab => D.sideVec_glue h t hab, D.sum_sideVec⟩

/-- The translation of a loop: its pairing with the side vectors. -/
theorem cuspPairing_sideVec_loopFlux (L : T.CuspLoop) :
    T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) =
      (∑ i, D.sideLen (L.step i).1 ((L.step i).2 0) ((L.step i).2 2) ((L.step i).2 3)) / 2 := by
  classical
  have hne : ∀ a : Fin 4, a ≠ a + 1 := by decide
  rw [cuspPairing_eq_sum (g := fun t a x => D.sideLen t a x (a + 1))
    (fun t π hπ => ?_) (isCuspCycle_of_mem
      (loopFlux_mem_cuspCycles L)).map]
  · have e : ∀ t a b, T.complexFlux (loopFlux L) t a b *
        D.sideLen t a b (a + 1) = ∑ i,
        if (L.step i).1 = t ∧ (L.step i).2 0 = a then
          ((if (L.step i).2 3 = b then 1 else 0) - if (L.step i).2 2 = b then 1 else 0) *
            D.sideLen t a b (a + 1) else 0 := by
      intro t a b
      rw [complexFlux, loopFlux, Int.cast_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hc : (L.step i).1 = t ∧ (L.step i).2 0 = a
      · rw [if_pos hc, if_pos hc]; push_cast; rfl
      · rw [if_neg hc, if_neg hc]; simp
    rw [sum_congr rfl fun t _ => sum_congr rfl fun a _ =>
      (sum_congr rfl fun b _ => e t a b).trans sum_comm]
    rw [sum_congr rfl fun t _ => sum_comm, sum_comm, ← sum_neg_distrib]
    refine congrArg (· / (2 : ℂ)) (sum_congr rfl fun i _ => ?_)
    have h2 : (L.step i).2 0 ≠ (L.step i).2 2 := (L.step i).2.injective.ne (by decide)
    have h3 : (L.step i).2 0 ≠ (L.step i).2 3 := (L.step i).2.injective.ne (by decide)
    have := D.sideLen_add (L.step i).1 h2 h3 (hne _)
    simp [ite_and, sub_mul]
    linear_combination -this
  · have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
    simp only [D.sideVec_of_even t hπ]
    linear_combination D.sideLen_add t h3 h2 (hne _)

open Classical in
/-- **The scaled row of a loop on the cusps**: minus twice the translation on the cusp of the
loop, zero on the others. -/
theorem sum_loopRow (L : T.CuspLoop) (h : T.Cusp) :
    ∑ t, ∑ a, (if T.cuspAt t a = h then
        D.relCoeff t a * D.scaledRow (fun t j => (L.cornerCount t j : ℂ)) t else 0) =
      if T.cuspAt (L.step 0).1 ((L.step 0).2 0) = h
        then -2 * T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) else 0 := by
  let e (i : Fin (L.n + 1)) (x : Fin 4) : ℂ :=
    if T.cuspAt (L.step i).1 ((L.step i).2 x) = h then 1 else 0
  let δ (i : Fin (L.n + 1)) (a b c : Fin 4) : ℂ :=
    D.sideLen (L.step i).1 ((L.step i).2 a) ((L.step i).2 b) ((L.step i).2 c)
  let into (i : Fin (L.n + 1)) : ℂ := e i 1 * δ i 1 3 0 + e i 3 * δ i 3 1 0
  let out (i : Fin (L.n + 1)) : ℂ := e i 1 * δ i 1 2 0 + e i 2 * δ i 2 1 0
  have hrow : ∀ t, D.scaledRow (fun t j => (L.cornerCount t j : ℂ)) t =
      ∑ i, if (L.step i).1 = t then
        -(D.w t ((L.step i).2 0) ((L.step i).2 1) * D.w t ((L.step i).2 2) ((L.step i).2 3))
        else 0 := by
    intro t
    simp only [scaledRow, CuspLoop.cornerCount, Int.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : (L.step i).1 = t
    · simp [ht, apply_ite (Int.cast : ℤ → ℂ), ite_mul, ← sign_mul_pairProd]
    · simp [ht]
  have hstep : ∀ i, ∑ a, (if T.cuspAt (L.step i).1 a = h then D.relCoeff (L.step i).1 a *
      -(D.w (L.step i).1 ((L.step i).2 0) ((L.step i).2 1) *
        D.w (L.step i).1 ((L.step i).2 2) ((L.step i).2 3)) else 0) =
      -(e i 0 * δ i 0 2 3) + (out i - into i) := by
    intro i
    simp only [e, δ, out, into]
    generalize L.step i = step
    obtain ⟨t, π⟩ := step
    have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
    have n01 := D.w_ne t (hne (i := 0) (j := 1) (by decide))
    have n02 := D.w_ne t (hne (i := 0) (j := 2) (by decide))
    have n03 := D.w_ne t (hne (i := 0) (j := 3) (by decide))
    have n12 := D.w_ne t (hne (i := 1) (j := 2) (by decide))
    have n13 := D.w_ne t (hne (i := 1) (j := 3) (by decide))
    have n23 := D.w_ne t (hne (i := 2) (j := 3) (by decide))
    have hp := omega_plucker (D.v t (π 0)) (D.v t (π 1)) (D.v t (π 2)) (D.v t (π 3))
    rw [omega_swap (D.v t (π 1)) (D.v t (π 3))] at hp
    have erase_eq : ∀ i : Fin 4, univ.erase i = {i + 1, i + 2, i + 3} ∧
        i + 1 ≠ i + 2 ∧ i + 1 ≠ i + 3 ∧ i + 2 ≠ i + 3 := by decide
    have hr : ∀ i, D.relCoeff t (π i) =
        (D.w t (π i) (π (i + 1)) * (D.w t (π i) (π (i + 2)) * D.w t (π i) (π (i + 3))))⁻¹ := by
      intro i
      obtain ⟨e1, e2, e3, e4⟩ := erase_eq i
      rw [relCoeff_apply, e1, prod_insert (by simp [e2, e3]), prod_insert (by simp [e4]),
        prod_singleton]
    -- the contribution of each of the four vertices
    have x0 : D.relCoeff t (π 0) * -(D.w t (π 0) (π 1) * D.w t (π 2) (π 3)) =
        -D.sideLen t (π 0) (π 2) (π 3) := by
      rw [hr 0]
      simp only [sideLen, w, show (0 : Fin 4) + 1 = 1 from rfl, show (0 : Fin 4) + 2 = 2 from rfl,
        show (0 : Fin 4) + 3 = 3 from rfl] at *
      field_simp
    have x1 : D.relCoeff t (π 1) * -(D.w t (π 0) (π 1) * D.w t (π 2) (π 3)) =
        D.sideLen t (π 1) (π 2) (π 0) - D.sideLen t (π 1) (π 3) (π 0) := by
      rw [hr 1]
      simp only [sideLen, w, show (1 : Fin 4) + 1 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
        show (1 : Fin 4) + 3 = 0 from rfl, omega_swap (D.v t (π 0)) (D.v t (π 1)),
        omega_swap (D.v t (π 0)) (D.v t (π 2)), omega_swap (D.v t (π 0)) (D.v t (π 3))] at *
      field_simp
      linear_combination hp
    have x2 : D.relCoeff t (π 2) * -(D.w t (π 0) (π 1) * D.w t (π 2) (π 3)) =
        D.sideLen t (π 2) (π 1) (π 0) := by
      rw [hr 2]
      simp only [sideLen, w, show (2 : Fin 4) + 1 = 3 from rfl, show (2 : Fin 4) + 2 = 0 from rfl,
        show (2 : Fin 4) + 3 = 1 from rfl, omega_swap (D.v t (π 0)) (D.v t (π 2)),
        omega_swap (D.v t (π 1)) (D.v t (π 2)), omega_swap (D.v t (π 0)) (D.v t (π 1))] at *
      field_simp
    have x3 : D.relCoeff t (π 3) * -(D.w t (π 0) (π 1) * D.w t (π 2) (π 3)) =
        -D.sideLen t (π 3) (π 1) (π 0) := by
      rw [hr 3]
      simp only [sideLen, w, show (3 : Fin 4) + 1 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl,
        show (3 : Fin 4) + 3 = 2 from rfl, omega_swap (D.v t (π 0)) (D.v t (π 3)),
        omega_swap (D.v t (π 1)) (D.v t (π 3)), omega_swap (D.v t (π 2)) (D.v t (π 3)),
        omega_swap (D.v t (π 0)) (D.v t (π 1))] at *
      field_simp
    rw [← Equiv.sum_comp π, Fin.sum_univ_four, x0, x1, x2, x3]
    split_ifs <;> ring
  have hcross : ∀ i, out i = into (i + 1) := by
    intro i
    have e1 : (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 :=
      congrArg Prod.fst (L.tet_step_succ i)
    have e2 : (L.step (i + 1)).2 2 = T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3) :=
      (congrArg Prod.snd (L.tet_step_succ i)).trans (gluingPerm_apply_self T _ _).symm
    have e0 := L.vertex_step_succ i
    have key : ∀ π' μ : Perm (Fin 4), π' 0 = μ 0 → π' 2 = μ 3 →
        (π' 1 = μ 1 ∧ π' 3 = μ 2) ∨ (π' 1 = μ 2 ∧ π' 3 = μ 1) := by
      intro π' μ h0 h2
      have := (by decide +kernel : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 2 = 3 →
        (τ 1 = 1 ∧ τ 3 = 2) ∨ (τ 1 = 2 ∧ τ 3 = 1)) (μ⁻¹ * π')
        (by simp [Perm.mul_apply, h0]) (by simp [Perm.mul_apply, h2])
      simpa [Perm.mul_apply, Equiv.symm_apply_eq, Perm.inv_def] using this
    set π := (L.step i).2
    set g := T.gluingPerm (L.step i).1 (π 3)
    have hcusp : ∀ x, π x ≠ π 3 →
        T.cuspAt (T.neighbourSide (L.step i).1 (π 3)).1 (g (π x)) = T.cuspAt (L.step i).1 (π x) :=
      fun x hx => T.cuspAt_neighbourSide hx
    have n1 : π 1 ≠ π 3 := π.injective.ne (by decide)
    have n2 : π 2 ≠ π 3 := π.injective.ne (by decide)
    have n0 : π 0 ≠ π 3 := π.injective.ne (by decide)
    rcases key (L.step (i + 1)).2 (g * π) e0 e2 with ⟨a, b⟩ | ⟨a, b⟩ <;>
      simp only [out, into, e, δ, a, b, e0, e1, Perm.mul_apply] <;>
      rw [hcusp 1 n1, hcusp 2 n2, D.sideLen_glue _ n1 n2 n0, D.sideLen_glue _ n2 n1 n0] <;>
      ring
  simp only [hrow, mul_sum]
  calc ∑ t, ∑ a, (if T.cuspAt t a = h then ∑ i, D.relCoeff t a * (if (L.step i).1 = t then
        -(D.w t ((L.step i).2 0) ((L.step i).2 1) * D.w t ((L.step i).2 2) ((L.step i).2 3))
        else 0) else 0)
      = ∑ i, (-(e i 0 * δ i 0 2 3) + (out i - into i)) := by
        rw [sum_congr rfl fun i _ => (hstep i).symm]
        symm
        calc ∑ i, ∑ a, _
            = ∑ i, ∑ t, ∑ a, if T.cuspAt t a = h then D.relCoeff t a *
                (if (L.step i).1 = t then -(D.w t ((L.step i).2 0) ((L.step i).2 1) *
                  D.w t ((L.step i).2 2) ((L.step i).2 3)) else 0) else 0 := by
              refine sum_congr rfl fun i _ => ?_
              rw [sum_eq_single (L.step i).1 (fun t _ ht => sum_eq_zero fun a _ => by
                simp [ht.symm]) (by simp)]
              simp
          _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun t _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun a _ => ?_
              split_ifs <;> simp
    _ = _ := by
        have hti : ∑ i, into (i + 1) = ∑ i, into i :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) into
        rw [sum_add_distrib, sum_sub_distrib, sum_congr rfl fun i _ => hcross i, hti, sub_self,
          add_zero, cuspPairing_sideVec_loopFlux]
        simp only [e, δ, cuspAt_step L]
        split_ifs with hh
        · simp only [one_mul, sum_neg_distrib]; ring
        · simp

end Decoration

end TuraevViro.GluedTetrahedra

end
