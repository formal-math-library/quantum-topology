import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Union
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Vacuum

/-!
# Gluing of vacua

## Main results

* `FurtherNotions.Reduction.map_vacuum`: the image of a vacuum.
* `FurtherNotions.Reduction.map_wedge_vacuum`: products of vacua.
* `FurtherNotions.Reduction.map_wedge_foldr`: spinors that are inserted where two bordisms are glued.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open ExteriorAlgebra (ιMulti)
open Module (Dual finrank Basis)

variable {K : Type*} [Field K] {V P V' P' V'' P'' N N' N'' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup V'] [Module K V'] [AddCommGroup P'] [Module K P']
  [AddCommGroup V''] [Module K V''] [AddCommGroup P''] [Module K P'']
  [AddCommGroup N] [Module K N] [FiniteDimensional K N] [AddCommGroup N'] [Module K N']
  [FiniteDimensional K N'] [AddCommGroup N''] [Module K N''] [FiniteDimensional K N'']
  {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {Q'' : QuadraticForm K V''} {D : Filling Q P}
  {D' : Filling Q' P'} {D'' : Filling Q'' P''} {κ : N →ₗ[K] Dual K P} {κ' : N' →ₗ[K] Dual K P'}
  {κ'' : N'' →ₗ[K] Dual K P''} (hκ : D.IsKernel κ) (hκ' : D'.IsKernel κ') (hκ'' : D''.IsKernel κ'')
  {k l : ℕ}

namespace Fock

/-- Boundary values that act on the vacuum without spinors give their product, up to elements of
lower degree. -/
theorem foldr_preAct_sub_mem (v : Fin k → V) : (List.ofFn v).foldr (fun v x => preAct D v x) 1 -
    ιMulti K k (D.pair ∘ v) ∈ lowDegree K P k := by
  induction k with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, List.ofFn_zero, List.foldr_nil, sub_self]
    exact zero_mem _
  | succ k ih =>
    have h := ih (Matrix.vecTail v)
    have h' := add_mem (lowDegree_mono k.le_succ h)
      (mem_lowDegree k.lt_succ_self (ιMulti_mem_pow (K := K) (D.pair ∘ Matrix.vecTail v)))
    rw [sub_add_cancel] at h'
    rw [ExteriorAlgebra.ιMulti_succ_apply, List.ofFn_succ, List.foldr_cons, preAct_apply,
      add_sub_right_comm]
    refine add_mem ?_ (contractLeft_mem_lowDegree_of_mem _ h')
    exact mul_sub (ExteriorAlgebra.ι K (D.pair (v 0))) _ _ ▸ ι_mul_mem_lowDegree _ h

theorem foldr_act_mk (v : List V) (x : ExteriorAlgebra K P) : v.foldr (fun v x => act D v x)
    (mk D x) = mk D (v.foldr (fun v x => preAct D v x) x) := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.foldr_cons, ih, act_mk, List.foldr_cons]

end Fock

namespace Reduction

variable [FiniteDimensional K P] (f : Reduction D D')

include hκ' in
/-- The image of a product of functionals in the Fock space of a glued bordism. -/
theorem map_mk_eq (hk : finrank K N' = k) {x : ExteriorAlgebra K P} {c : Fin k → P}
    (hx : x - ιMulti K k c ∈ lowDegree K P k) :
    f.map (Fock.mk D x) = Fock.mk D' (ιMulti K k (f.restrict ∘ c)) := by
  subst hk
  obtain ⟨B, hB, hB'⟩ := f.exists_isPropagator
  have h := add_mem (wick_mem_lowDegree hB hx) (wick_sub_mem_lowDegree hB (ιMulti_mem_pow c))
  rw [map_sub, sub_add_sub_cancel] at h
  have h' := Fock.mk_eq_zero_of_lowDegree hκ' (map_mem_lowDegree f.restrict h)
  rw [map_sub, map_sub, sub_eq_zero, ExteriorAlgebra.map_apply_ιMulti] at h'
  rw [map_mk hB hB', h']

/-- Spinors that are inserted where two bordisms without closed components are glued are paired with
the spinors on the closed components that arise. -/
theorem map_wedge_foldr [FiniteDimensional K P''] (f : Reduction (D''.prod D) D')
    (hk : finrank K N' = k) (v : Fin k → V) {d : N' [⋀^Fin k]→ₗ[K] K}
    (h : ∀ a, d a = (Matrix.of fun i j => κ' (a i) (f.restrict (0, D.pair (v j)))).det) :
    f.map (Fock.wedge _ _ (Fock.mk D'' 1) ((List.ofFn v).foldr (fun v x => Fock.act D v x)
      (Fock.mk D 1))) = Fock.vacuum hκ' hk d := by
  have h' := map_mem_lowDegree (.inr K P'' P) (Fock.foldr_preAct_sub_mem (D := D) v)
  rw [map_sub, ExteriorAlgebra.map_apply_ιMulti] at h'
  rw [Fock.foldr_act_mk, Fock.wedge_mk, map_one, one_mul, map_mk_eq hκ' f hk h']
  exact (Fock.vacuum_eq hκ' hk h).symm

end Reduction

include hκ in
/-- There are dual families of spinors without boundary values and of functionals. -/
theorem Filling.IsKernel.exists_dual (hk : finrank K N = k) : ∃ (b : Fin k → N) (c : Fin k → P),
    ∀ i j, κ (b i) (c j) = (1 : Matrix (Fin k) (Fin k) K) i j := by
  obtain ⟨s, hs, -⟩ := hκ.exists_section
  refine ⟨Module.finBasisOfFinrankEq K N hk,
    fun j => s ((Module.finBasisOfFinrankEq K N hk).coord j), fun i j => ?_⟩
  rw [hs, Basis.coord_apply, Basis.repr_self, Matrix.one_apply]
  exact Finsupp.single_apply

namespace Reduction

variable [FiniteDimensional K P]

/-- The image of a vacuum. -/
theorem map_vacuum (f : Reduction D D') (hk : finrank K N = k) (hk' : finrank K N' = k)
    {p : N →ₗ[K] N'} (hp : ∀ n g, κ' (p n) (f.restrict g) = κ n g) (d : N' [⋀^Fin k]→ₗ[K] K) :
    f.map (Fock.vacuum hκ hk (d.compLinearMap p)) = Fock.vacuum hκ' hk' d := by
  obtain ⟨b, c, h⟩ := hκ.exists_dual hk
  rw [Fock.vacuum_eq_smul hκ hk h, map_smul,
    map_mk_eq hκ' f hk' (by rw [sub_self]; exact zero_mem _),
    Fock.vacuum_eq_smul hκ' hk' (b := p ∘ b) (c := f.restrict ∘ c)
      fun i j => (hp _ _).trans (h i j)]
  rfl

variable [FiniteDimensional K P'']

/-- The product of two vacua. -/
theorem map_wedge_vacuum (f : Reduction (D.prod D'') D') (hk : finrank K N = k)
    (hl : finrank K N'' = l) (hkl : finrank K N' = k + l) {p : N' →ₗ[K] N} {q : N' →ₗ[K] N''}
    (hp : ∀ n g, κ' n (f.restrict (g, 0)) = κ (p n) g)
    (hq : ∀ n g, κ' n (f.restrict (0, g)) = κ'' (q n) g)
    (hpq : ∀ a b, ∃ n, p n = a ∧ q n = b) {d₁ d₂ d}
    (hd : ∀ a b, (∀ i, q (a i) = 0) → (∀ i, p (b i) = 0) →
      d (Fin.append a b) = d₁ (p ∘ a) * d₂ (q ∘ b)) :
    f.map (Fock.wedge _ _ (Fock.vacuum hκ hk d₁) (Fock.vacuum hκ'' hl d₂)) =
      Fock.vacuum hκ' hkl d := by
  obtain ⟨b₁, c₁, h₁⟩ := hκ.exists_dual hk
  obtain ⟨b₂, c₂, h₂⟩ := hκ''.exists_dual hl
  choose r hr hr' using fun i => hpq (b₁ i) 0
  choose t ht ht' using fun i => hpq 0 (b₂ i)
  have h : ∀ i j, κ' (Fin.append r t i) (f.restrict
      (Fin.append (LinearMap.inl K P P'' ∘ c₁) (LinearMap.inr K P P'' ∘ c₂) j)) =
        (1 : Matrix (Fin (k + l)) (Fin (k + l)) K) i j := fun i j => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simp [hp, hr, h₁, Matrix.one_apply]
      | right j => simp [hq, hr', Matrix.one_apply, Fin.ext_iff]; omega
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [hp, ht, Matrix.one_apply, Fin.ext_iff]; omega
      | right j => simp [hq, ht', h₂, Matrix.one_apply]
  rw [Fock.vacuum_eq_smul hκ hk h₁, Fock.vacuum_eq_smul hκ'' hl h₂, map_smul, map_smul, map_smul,
    LinearMap.smul_apply, map_smul, smul_smul, Fock.wedge_mk, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti,
    map_mk_eq hκ' f hkl (by rw [sub_self]; exact zero_mem _),
    Fock.vacuum_eq_smul hκ' hkl h, hd r t hr' ht, mul_comm]
  exact congrArg₂ (fun a b => (d₁ a * d₂ b) • _) (funext fun i => (hr i).symm)
    (funext fun i => (ht' i).symm)

end Reduction

end FurtherNotions

end
