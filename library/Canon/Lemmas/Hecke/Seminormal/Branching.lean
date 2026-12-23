import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Hecke.Tower

/-!
# The branching rule for the Specht modules

Let `q` be a generic parameter and `ν` a Young diagram with `m + 1` cells. Removing the last
entry of a standard tableau of `ν` gives a standard tableau of a diagram with `m` cells contained
in `ν`, and this is a bijection (`HeckeAlgebraB.Seminormal.initEquiv`). On the Specht modules it
gives a linear isomorphism `HeckeAlgebraB.Seminormal.Specht.branch` from the Specht module of `ν`
onto the product of the Specht modules of these diagrams, and this isomorphism is a map of
modules over the Hecke algebra on `m` strands, which acts on the Specht module of `ν` through the
standard inclusion into the Hecke algebra on `m + 1` strands
(`HeckeAlgebraB.Seminormal.Specht.branch_incl_smul`,
`HeckeAlgebraB.Seminormal.Specht.exists_branching`).
-/

universe u

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

section Trunc

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- Removing the last entry of a standard filling gives a standard filling of the set without
the cell of that entry. -/
theorem IsStd.init {t : Fin (m + 1) → ℕ × ℕ} (ht : IsStd D t) :
    IsStd (D.erase (t (Fin.last m))) (fun i : Fin m => t i.castSucc) := by
  refine ⟨⟨fun i j h => Fin.castSucc_injective _ (ht.injective h), fun c => ?_⟩, fun i j h => ?_⟩
  · rw [Finset.mem_erase, ht.mem_iff]
    constructor
    · rintro ⟨hne, i, rfl⟩
      have hi : i ≠ Fin.last m := fun h => hne (by rw [h])
      exact ⟨i.castPred hi, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨fun h => (Fin.castSucc_lt_last i).ne (ht.injective h), i.castSucc, rfl⟩
  · exact Fin.castSucc_le_castSucc_iff.1 (ht.mono _ _ h)

/-- Exchanging two of the first `m` entries of a sequence with `m + 1` entries exchanges these
entries of its first part and keeps its last entry. -/
theorem snoc_comp_swap {α : Type*} (s : Fin m → α) (c : α) (a b : Fin m) :
    (Fin.snoc s c : Fin (m + 1) → α) ∘ Equiv.swap a.castSucc b.castSucc =
      Fin.snoc (s ∘ Equiv.swap a b) c := by
  funext x
  induction x using Fin.lastCases with
  | last =>
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
      (Fin.castSucc_lt_last b).ne', Fin.snoc_last, Fin.snoc_last]
  | cast y =>
    have h : Equiv.swap a.castSucc b.castSucc y.castSucc = (Equiv.swap a b y).castSucc := by
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      simp only [Fin.castSucc_inj]
      split_ifs <;> rfl
    rw [Function.comp_apply, h, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply]

end Trunc

section Branching

variable {k : Type u} [Field k] {q : k} {m : ℕ}

/-- The Young diagrams with `m` cells contained in a Young diagram with `m + 1` cells. -/
abbrev Sub (ν : YD (m + 1)) : Type := {μ : YD m // μ.1 ≤ ν.1}

/-- Two descriptions of the Young diagrams with `m` cells inside a diagram with `m + 1`
cells. -/
def subEquiv (ν : YD (m + 1)) : {μ : YoungDiagram // μ ≤ ν.1 ∧ μ.card = m} ≃ Sub ν where
  toFun p := ⟨⟨p.1, p.2.2⟩, p.2.1⟩
  invFun μ := ⟨μ.1.1, μ.2, μ.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The standard tableau of `ν` obtained from a standard tableau of a diagram with one cell less
by adding the missing cell as the last entry. -/
noncomputable def extend {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) :
    Std ν.1.cells (m + 1) :=
  (initEquiv ν.2).symm ⟨(subEquiv ν).symm μ, s⟩

/-- The first `m` entries of the extended tableau are those of the given tableau. -/
theorem extend_castSucc {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) (i : Fin m) :
    (extend μ s).1 i.castSucc = s.1 i :=
  initEquiv_symm_apply_castSucc ν.2 ⟨(subEquiv ν).symm μ, s⟩ i

/-- The last entry of the extended tableau is not in the smaller diagram. -/
theorem extend_last_notMem {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) :
    (extend μ s).1 (Fin.last m) ∉ μ.1.1.cells := fun h =>
  initEquiv_symm_apply_last_notMem ν.2 ⟨(subEquiv ν).symm μ, s⟩ ((YoungDiagram.mem_cells _).1 h)

/-- The extended tableau is the given one followed by its last cell. -/
theorem extend_eq_snoc {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) :
    (extend μ s).1 = Fin.snoc s.1 ((extend μ s).1 (Fin.last m)) := by
  funext x
  induction x using Fin.lastCases with
  | last => rw [Fin.snoc_last]
  | cast y => rw [Fin.snoc_castSucc, extend_castSucc]

/-- The cells of the larger diagram are those of the smaller one and the last cell of an
extended tableau. -/
theorem cells_eq_insert_extend_last {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) :
    ν.1.cells = insert ((extend μ s).1 (Fin.last m)) μ.1.1.cells := by
  ext x
  rw [(extend μ s).2.mem_iff, Finset.mem_insert, s.2.mem_iff]
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨i, (extend_castSucc μ s i).symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨Fin.last m, rfl⟩
    · exact ⟨i.castSucc, extend_castSucc μ s i⟩

/-- The last cell of an extended tableau depends only on the smaller diagram. -/
theorem extend_last_eq {ν : YD (m + 1)} (μ : Sub ν) (s s' : Std μ.1.1.cells m) :
    (extend μ s).1 (Fin.last m) = (extend μ s').1 (Fin.last m) := by
  have h1 : (extend μ s).1 (Fin.last m) ∈ ν.1.cells := (extend μ s).2.mem _
  have h2 := (Finset.ext_iff.1 (cells_eq_insert_extend_last μ s') _).1 h1
  rw [Finset.mem_insert] at h2
  exact h2.resolve_right (extend_last_notMem μ s)

/-- If exchanging two consecutive entries of a standard tableau of the smaller diagram gives a
standard tableau, the extension of the latter is the extension of the former with the same two
entries exchanged. -/
theorem extend_comp_swap {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m) (a b : Fin m)
    (h : IsStd μ.1.1.cells (s.1 ∘ Equiv.swap a b)) :
    (extend μ ⟨_, h⟩).1 = (extend μ s).1 ∘ Equiv.swap a.castSucc b.castSucc := by
  rw [extend_eq_snoc μ ⟨_, h⟩, extend_last_eq μ ⟨_, h⟩ s]
  conv_rhs => rw [extend_eq_snoc μ s]
  rw [snoc_comp_swap]

/-- Exchanging two of the first `m` entries of an extended tableau gives a standard tableau
exactly when exchanging the same entries of the given tableau does. -/
theorem isStd_extend_comp_swap_iff {ν : YD (m + 1)} (μ : Sub ν) (s : Std μ.1.1.cells m)
    (a b : Fin m) :
    IsStd ν.1.cells ((extend μ s).1 ∘ Equiv.swap a.castSucc b.castSucc) ↔
      IsStd μ.1.1.cells (s.1 ∘ Equiv.swap a b) := by
  constructor
  · intro h
    have h1 := h.init
    have h2 : ν.1.cells.erase
        (((extend μ s).1 ∘ Equiv.swap a.castSucc b.castSucc) (Fin.last m)) = μ.1.1.cells := by
      rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne'
        (Fin.castSucc_lt_last b).ne']
      exact (congrArg (fun D : Finset (ℕ × ℕ) => D.erase ((extend μ s).1 (Fin.last m)))
        (cells_eq_insert_extend_last μ s)).trans
        (Finset.erase_insert (extend_last_notMem μ s))
    rw [h2] at h1
    have h3 : (fun i : Fin m => ((extend μ s).1 ∘ Equiv.swap a.castSucc b.castSucc) i.castSucc) =
        s.1 ∘ Equiv.swap a b := by
      conv_lhs => rw [extend_eq_snoc μ s, snoc_comp_swap]
      funext i
      rw [Fin.snoc_castSucc]
    rwa [h3] at h1
  · intro h
    rw [← extend_comp_swap μ s a b h]
    exact (extend μ ⟨_, h⟩).2

instance finite_sub (ν : YD (m + 1)) : Finite {μ : YoungDiagram // μ ≤ ν.1 ∧ μ.card = m} :=
  Finite.of_equiv (Sub ν) (subEquiv ν).symm

/-- **Branching.** The Specht module of a Young diagram `ν` with `m + 1` cells is, as a vector
space, the product of the Specht modules of the diagrams with `m` cells contained in `ν`: a
standard tableau of `ν` goes to the tableau of its first `m` entries. -/
noncomputable def Specht.branch (hq : IsGeneric q) (ν : YD (m + 1)) :
    Specht hq ν ≃ₗ[k] (Π μ : Sub ν, Specht hq μ.1) :=
  haveI : Fintype {μ : YoungDiagram // μ ≤ ν.1 ∧ μ.card = m} := Fintype.ofFinite _
  ((Finsupp.domLCongr (initEquiv ν.2)).trans (Finsupp.sigmaFinsuppLEquivPiFinsupp k)).trans
    (LinearEquiv.piCongrLeft' k
      (fun p : {μ : YoungDiagram // μ ≤ ν.1 ∧ μ.card = m} => Std p.1.cells m →₀ k) (subEquiv ν))

/-- The coefficient of a standard tableau in a component of the branching map is the coefficient
of its extension. -/
theorem Specht.branch_apply (hq : IsGeneric q) (ν : YD (m + 1)) (v : Specht hq ν) (μ : Sub ν)
    (s : Std μ.1.1.cells m) :
    Specht.branch hq ν v μ s = v (extend μ s) :=
  rfl

/-- The branching map commutes with the generators of the smaller Hecke algebra. -/
theorem Specht.branch_T_smul (hq : IsGeneric q) (ν : YD (m + 1)) (i : Fin (m - 1))
    (v : Specht hq ν) :
    Specht.branch hq ν
        (T (q - 1) q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i) • v) =
      T (q - 1) q i • Specht.branch hq ν v := by
  classical
  funext μ
  refine Specht.ext fun s => ?_
  rw [Specht.branch_apply, Pi.smul_apply, Specht.T_smul_apply, Specht.T_smul_apply,
    Specht.branch_apply]
  have hL : (posL (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i) : Fin (m + 1)) =
      (posL i : Fin m).castSucc := rfl
  have hR : (posR (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i) : Fin (m + 1)) =
      (posR i : Fin m).castSucc := rfl
  rw [hL, hR, extend_castSucc, extend_castSucc]
  by_cases h : IsStd μ.1.1.cells (s.1 ∘ Equiv.swap (posL i) (posR i))
  · have h' := (isStd_extend_comp_swap_iff μ s _ _).2 h
    rw [dif_pos h, dif_pos h', Specht.branch_apply]
    congr 3
    exact Subtype.ext (extend_comp_swap μ s _ _ h).symm
  · have h' := fun hh => h ((isStd_extend_comp_swap_iff μ s _ _).1 hh)
    rw [dif_neg h, dif_neg h']

/-- **Branching rule.** The branching map is a map of modules over the Hecke algebra on `m`
strands, which acts on the Specht module of a diagram with `m + 1` cells through the standard
inclusion. -/
theorem Specht.branch_incl_smul (hq : IsGeneric q) (ν : YD (m + 1))
    (x : HeckeAlgebraB k (q - 1) q m) (v : Specht hq ν) :
    Specht.branch hq ν (incl (q - 1) q (Nat.le_succ m) x • v) = x • Specht.branch hq ν v := by
  let F : HeckeAlgebraB k (q - 1) q m →ₐ[k] Module.End k (Π μ : Sub ν, Specht hq μ.1) :=
    ((Specht.branch hq ν).conjAlgEquiv k).toAlgHom.comp
      ((Algebra.lsmul k k (Specht hq ν)).comp (incl (q - 1) q (Nat.le_succ m)))
  let G : HeckeAlgebraB k (q - 1) q m →ₐ[k] Module.End k (Π μ : Sub ν, Specht hq μ.1) :=
    Algebra.lsmul k k (Π μ : Sub ν, Specht hq μ.1)
  have hFG : F = G := by
    refine algHom_ext (q - 1) q fun i => LinearMap.ext fun w => ?_
    have h1 : incl (q - 1) q (Nat.le_succ m) (T (q - 1) q i) =
        T (q - 1) q (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i) := by
      simp [incl, lift_T]
    change Specht.branch hq ν (incl (q - 1) q (Nat.le_succ m) (T (q - 1) q i) •
      (Specht.branch hq ν).symm w) = T (q - 1) q i • w
    rw [h1, Specht.branch_T_smul, LinearEquiv.apply_symm_apply]
  have h2 := LinearMap.congr_fun (congrArg (fun H => H x) hFG) (Specht.branch hq ν v)
  change Specht.branch hq ν (incl (q - 1) q (Nat.le_succ m) x •
    (Specht.branch hq ν).symm (Specht.branch hq ν v)) = x • Specht.branch hq ν v at h2
  rwa [LinearEquiv.symm_apply_apply] at h2

/-- **Branching rule**, as an existence statement: restricted to the Hecke algebra on `m`
strands, the Specht module of a Young diagram `ν` with `m + 1` cells is the product of the
Specht modules of the diagrams with `m` cells contained in `ν`. -/
theorem Specht.exists_branching (hq : IsGeneric q) (ν : YD (m + 1)) :
    ∃ g : Specht hq ν ≃ₗ[k] (Π μ : {μ : YD m // μ.1 ≤ ν.1}, Specht hq μ.1),
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (v : Specht hq ν),
        g (incl (q - 1) q (Nat.le_succ m) x • v) = x • g v :=
  ⟨Specht.branch hq ν, Specht.branch_incl_smul hq ν⟩

end Branching

end Seminormal

end HeckeAlgebraB
