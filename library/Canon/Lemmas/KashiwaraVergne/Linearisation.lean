import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration

/-!
# Linearisation of the Kashiwara–Vergne equations

Let `w`, `u` be tangential derivations of the free Lie algebra on `x`, `y` whose difference starts
in degree `n + 1`, and let `v` be the part of degree `n + 1` of `w - u`. Then `exp w` and
`exp u + v` agree up to an operator that raises degrees by `n + 2`, so that an equation satisfied
by `exp w` becomes, in degree `n + 2`, a linear equation for `v` whose right-hand side is the
defect of `exp u`:

* `KV.tupleDer_homTuple_sub_apply_add`: if `exp w (x + y) = ch(x, y)`, then `v (x + y)` is the
  part of degree `n + 2` of `ch(x, y) - exp u (x + y)`;
* `KV.tupleDer_homTuple_sub_swap_gen`: if `exp w` is fixed by the involution `τ`, then
  `v - v^{2,1}` is, on the generators, the part of degree `n + 2` of `τ(exp u) - exp u`.

Both conditions are closed for the filtration of tuples by the starting degree:

* `KV.tanExp_apply_add_eq_ch_of_forall`, `KV.tau_tanExp_eq_of_forall`: a tangential derivation
  that is approximated in every degree by tangential derivations satisfying the first
  Kashiwara–Vergne equation, or fixed by `τ`, satisfies the equation, or is fixed by `τ`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Homogeneous parts, the exchange of the two variables and the operator `τ` -/

section Helpers

variable {K : Type*} [Field K]

/-- The value on a generator of the tangential derivation of a homogeneous tuple of degree `d`
is homogeneous of degree `d + 1`. -/
private theorem lin_tupleDer_gen_mem_homPart {n d : ℕ} {a : Fin n → Ass K (Fin n)}
    (ha : a ∈ tupleHom K n d) (k : Fin n) :
    tupleDer a (gen k) ∈ homPart K (Fin n) (d + 1) := by
  rw [tupleDer_gen]
  have hk := mem_tupleHom_iff.mp ha k
  refine Submodule.sub_mem _ ?_ (Ass.mul_mem_homPart hk (Ass.gen_mem_homPart k))
  have h := Ass.mul_mem_homPart (Ass.gen_mem_homPart k) hk
  rwa [add_comm] at h

/-- The part of degree `d` of the sum of a homogeneous series of degree `d` and a series that
starts in degree `d + 1` is the homogeneous series. -/
private theorem lin_homComp_add {X : Type*} {d : ℕ} {f g : Ass K X} (hf : f ∈ homPart K X d)
    (hg : g ∈ degreeGE (gradedPart K X) (d + 1)) : homComp d (f + g) = f := by
  rw [map_add, Ass.homComp_of_mem_homPart hf,
    (Ass.homComp_mem_degreeGE_iff (degreeGE_antitone (Nat.le_succ d) hg)).mpr hg, add_zero]

/-- The exchange of the two variables is an involution. -/
private theorem lin_swap_mul_swap :
    (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * subst ![gen 1, gen 0] = 1 := by
  have hg : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have hb : ∀ x, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x) = 0 := fun x => by
    fin_cases x
    · exact hg 1
    · exact hg 0
  have hS0 : (subst ![gen 1, gen 0] (gen 0 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 1 :=
    subst_gen_of_coeff_nil (hg 1)
  have hS1 : (subst ![gen 1, gen 0] (gen 1 : Ass K (Fin 2)) : Ass K (Fin 2)) = gen 0 :=
    subst_gen_of_coeff_nil (hg 0)
  have e : (fun x => subst ![gen 1, gen 0] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) x)) =
      (gen : Fin 2 → Ass K (Fin 2)) := by
    funext x
    fin_cases x
    · exact hS1
    · exact hS0
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.one_apply, Ass.subst_subst _ _ hb, e, Ass.subst_gen_self]

/-- Conjugating a tangential derivation by the exchange of the two variables gives the
tangential derivation of the tuple with the two strands exchanged. -/
private theorem lin_swap_tupleDer_swap (a : Fin 2 → Ass K (Fin 2)) :
    (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * tupleDer a * subst ![gen 1, gen 0] =
      tupleDer (ins ![some 1, some 0] a) := by
  have h : (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * tupleDer a =
      tupleDer (ins ![some 1, some 0] a) * subst ![gen 1, gen 0] := by
    refine LinearMap.ext fun f => ?_
    have h1 := tupleDer_ins_subst ![some 1, some 0] a f
    rw [strandSum_one_zero] at h1
    exact h1.symm
  rw [h, mul_assoc, lin_swap_mul_swap, mul_one]

/-- A substitution does not lower starting degrees. -/
private theorem lin_raisesDegreeBy_subst {X : Type*} (b : X → Ass K X) :
    RaisesDegreeBy 0 (subst b : Module.End K (Ass K X)) := fun _ _ hf => subst_mem_degreeGE b hf

/-- The tuple `r = (y, 0)` starts in degree one. -/
private theorem lin_r_mem : (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) ∈ tupleDegGE K 2 1 := by
  rw [mem_tupleDegGE_iff]
  intro k
  fin_cases k
  · exact gen_mem_degreeGE_one 1
  · exact Submodule.zero_mem _

/-- The multiples of the tuple `t = (y, x)` start in degree one. -/
private theorem lin_smul_t_mem (c : K) :
    c • (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tupleDegGE K 2 1 := by
  refine Submodule.smul_mem _ c ?_
  rw [mem_tupleDegGE_iff]
  intro k
  fin_cases k
  · exact gen_mem_degreeGE_one 1
  · exact gen_mem_degreeGE_one 0

end Helpers

variable {K : Type*} [Field K] [CharZero K] {w u : Fin 2 → Ass K (Fin 2)} {n : ℕ}

/-- The operator `τ` commutes with differences. -/
private theorem lin_tau_sub (F G : Module.End K (Ass K (Fin 2))) :
    tau (F - G) = tau F - tau G :=
  LinearMap.ext fun f => by
    simp only [tau, Module.End.mul_apply, LinearMap.sub_apply, map_sub]

/-- The operator `τ` keeps the operators that raise degrees by `d`. -/
private theorem lin_raisesDegreeBy_tau {d : ℕ} {S : Module.End K (Ass K (Fin 2))}
    (hS : RaisesDegreeBy d S) : RaisesDegreeBy d (tau S) := by
  have h := ((raisesDegreeBy_zero_tanExp (K := K) ![gen 1, 0]).mul
    (((lin_raisesDegreeBy_subst (K := K) ![gen 1, gen 0]).mul hS).mul
      (lin_raisesDegreeBy_subst (K := K) ![gen 1, gen 0]))).mul
    (raisesDegreeBy_zero_tanExp (-(1 / 2 : K) • ![gen 1, gen 0]))
  exact h.mono (by omega)

/-- The operator `τ` of a tangential derivation whose tuple starts in degree `d` is the
tangential derivation of the tuple with the two strands exchanged, up to an operator that raises
degrees by `d + 1`. -/
private theorem lin_raisesDegreeBy_tau_tupleDer_sub {d : ℕ} {a : Fin 2 → Ass K (Fin 2)}
    (ha : a ∈ tupleDegGE K 2 d) :
    RaisesDegreeBy (d + 1) (tau (tupleDer a) - tupleDer (ins ![some 1, some 0] a)) := by
  have hD := raisesDegreeBy_tupleDer (ins_mem_tupleDegGE ![some 1, some 0] ha)
  have hR := raisesDegreeBy_tanExp_sub_one (le_refl 1) (lin_r_mem (K := K))
  have hE := raisesDegreeBy_tanExp_sub_one (le_refl 1) (lin_smul_t_mem (-(1 / 2 : K)))
  have e : tau (tupleDer a) - tupleDer (ins ![some 1, some 0] a) =
      (tanExp ![gen 1, 0] - 1) * tupleDer (ins ![some 1, some 0] a) *
          tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) +
        tupleDer (ins ![some 1, some 0] a) * (tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) - 1) := by
    rw [tau, lin_swap_tupleDer_swap]
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.one_apply, map_sub]
    abel
  rw [e]
  exact (((hR.mul hD).mul (raisesDegreeBy_zero_tanExp _)).mono (by omega)).add
    ((hD.mul hE).mono (by omega))

/-- If `w - u` starts in degree `n + 1` and `v` is its part of degree `n + 1`, then
`exp w - exp u - v` raises degrees by `n + 2`. -/
private theorem lin_raisesDegreeBy_tanExp_sub_homTuple (hw : w ∈ tder K 2) (hu : u ∈ tder K 2)
    (h : w - u ∈ tupleDegGE K 2 (n + 1)) :
    RaisesDegreeBy (n + 2)
      (tanExp w - tanExp u - tupleDer (homTuple (n + 1) (w - u))) := by
  have h1 := raisesDegreeBy_tanExp_sub (tder_le_tupleDegGE_one 2 hw)
    (tder_le_tupleDegGE_one 2 hu) (Nat.succ_le_succ (Nat.zero_le n)) h
  have h2 := raisesDegreeBy_tupleDer (sub_homTuple_mem_tupleDegGE h)
  have e : tanExp w - tanExp u - tupleDer (homTuple (n + 1) (w - u)) =
      (tanExp w - tanExp u - tupleDer (w - u)) +
        tupleDer (w - u - homTuple (n + 1) (w - u)) := by
    rw [tupleDer_sub (w - u) (homTuple (n + 1) (w - u))]
    abel
  rw [e]
  exact h1.add h2

/-! ### The linearised equations -/

/-- The linearised first Kashiwara–Vergne equation. -/
theorem tupleDer_homTuple_sub_apply_add (hw : w ∈ tder K 2) (hu : u ∈ tder K 2)
    (h : w - u ∈ tupleDegGE K 2 (n + 1))
    (hkv : tanExp w (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tupleDer (homTuple (n + 1) (w - u)) (gen 0 + gen 1) =
      homComp (n + 2) (ch (gen 0) (gen 1) - tanExp u (gen 0 + gen 1)) := by
  have hA := lin_raisesDegreeBy_tanExp_sub_homTuple hw hu h 1 (gen 0 + gen 1)
    (Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1))
  have hB : tupleDer (homTuple (n + 1) (w - u)) (gen 0 + gen 1) ∈ homPart K (Fin 2) (n + 2) := by
    rw [map_add]
    exact Submodule.add_mem _
      (lin_tupleDer_gen_mem_homPart (homTuple_mem_tupleHom (n + 1) (w - u)) 0)
      (lin_tupleDer_gen_mem_homPart (homTuple_mem_tupleHom (n + 1) (w - u)) 1)
  rw [show 1 + (n + 2) = n + 2 + 1 by omega] at hA
  rw [← hkv, ← lin_homComp_add hB hA]
  congr 1
  simp only [LinearMap.sub_apply]
  abel

/-- The linearised symmetry equation, for a homogeneous tuple `v` of degree `d + 1` that agrees
with `exp w - exp u` up to an operator raising degrees by `d + 2`. -/
private theorem lin_swap_aux {v : Fin 2 → Ass K (Fin 2)} {d : ℕ} (hv : v ∈ tupleHom K 2 (d + 1))
    (hA : RaisesDegreeBy (d + 2) (tanExp w - tanExp u - tupleDer v))
    (hτ : tau (tanExp w) = tanExp w) (k : Fin 2) :
    tupleDer (v - ins ![some 1, some 0] v) (gen k) =
      homComp (d + 2) (tau (tanExp u) (gen k) - tanExp u (gen k)) := by
  have hC : RaisesDegreeBy (d + 2) (tau (tupleDer v) - tupleDer (ins ![some 1, some 0] v)) :=
    lin_raisesDegreeBy_tau_tupleDer_sub (tupleHom_le_tupleDegGE 2 (d + 1) hv)
  have hA' := lin_raisesDegreeBy_tau hA
  rw [lin_tau_sub, lin_tau_sub, hτ] at hA'
  have hQ := ((hA.sub hA').sub hC) 1 (gen k) (gen_mem_degreeGE_one k)
  have hv' : ins ![some 1, some 0] v ∈ tupleHom K 2 (d + 1) := ins_mem_tupleHom _ hv
  have hB := lin_tupleDer_gen_mem_homPart ((tupleHom K 2 (d + 1)).sub_mem hv hv') k
  rw [show 1 + (d + 2) = d + 2 + 1 by omega] at hQ
  rw [← lin_homComp_add hB hQ]
  congr 1
  simp only [LinearMap.sub_apply, tupleDer_sub]
  abel

/-- The linearised symmetry equation. -/
theorem tupleDer_homTuple_sub_swap_gen (hw : w ∈ tder K 2) (hu : u ∈ tder K 2)
    (h : w - u ∈ tupleDegGE K 2 (n + 1)) (hτ : tau (tanExp w) = tanExp w) (k : Fin 2) :
    tupleDer (homTuple (n + 1) (w - u) - ins ![some 1, some 0] (homTuple (n + 1) (w - u)))
        (gen k) =
      homComp (n + 2) (tau (tanExp u) (gen k) - tanExp u (gen k)) :=
  lin_swap_aux (homTuple_mem_tupleHom (n + 1) (w - u))
    (lin_raisesDegreeBy_tanExp_sub_homTuple hw hu h) hτ k

/-! ### The equations are closed conditions -/

/-- The difference of the tangential automorphisms of two tangential derivations whose
difference starts in degree `N + 1` raises degrees by `N + 1`. -/
private theorem lin_raisesDegreeBy_tanExp_sub_tanExp {N : ℕ} (hu : u ∈ tder K 2)
    (hw : w ∈ tder K 2) (h : u - w ∈ tupleDegGE K 2 (N + 1)) :
    RaisesDegreeBy (N + 1) (tanExp u - tanExp w) := by
  have h1 := raisesDegreeBy_tanExp_sub (tder_le_tupleDegGE_one 2 hu)
    (tder_le_tupleDegGE_one 2 hw) (Nat.succ_le_succ (Nat.zero_le N)) h
  have h2 := raisesDegreeBy_tupleDer h
  have e : tanExp u - tanExp w = (tanExp u - tanExp w - tupleDer (u - w)) + tupleDer (u - w) := by
    abel
  rw [e]
  exact (h1.mono (Nat.le_succ _)).add h2

/-- The first Kashiwara–Vergne equation is a closed condition. -/
theorem tanExp_apply_add_eq_ch_of_forall (hu : u ∈ tder K 2)
    (h : ∀ N : ℕ, ∃ w ∈ tder K 2, u - w ∈ tupleDegGE K 2 (N + 1) ∧
      tanExp w (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  apply eq_of_forall_sub_mem_degreeGE
  intro N
  obtain ⟨w, hw, hN, hkv⟩ := h N
  have h1 := lin_raisesDegreeBy_tanExp_sub_tanExp hu hw hN 1 (gen 0 + gen 1)
    (Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1))
  rw [LinearMap.sub_apply, hkv] at h1
  exact degreeGE_antitone (by omega) h1

/-- The symmetry is a closed condition. -/
theorem tau_tanExp_eq_of_forall (hu : u ∈ tder K 2)
    (h : ∀ N : ℕ, ∃ w ∈ tder K 2, u - w ∈ tupleDegGE K 2 (N + 1) ∧
      tau (tanExp w) = tanExp w) :
    tau (tanExp u) = tanExp u := by
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_raisesDegreeBy
  intro N
  obtain ⟨w, hw, hN, hτ⟩ := h N
  have h1 := lin_raisesDegreeBy_tanExp_sub_tanExp hu hw hN
  have h2 := (lin_raisesDegreeBy_tau h1).sub h1
  rw [lin_tau_sub, hτ] at h2
  have e : tau (tanExp u) - tanExp w - (tanExp u - tanExp w) = tau (tanExp u) - tanExp u :=
    LinearMap.ext fun f => by
      simp only [LinearMap.sub_apply]
      abel
  rw [e] at h2
  exact h2.mono (Nat.le_succ N)

end KV
