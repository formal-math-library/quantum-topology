/-
The generators of the vector representations of types B, C and D in index formulas.
-/
import Canon.Lemmas.Hopf.FRT.VectorHalfTurn
import Canon.Lemmas.Hopf.FRT.VectorSymmetry
import Canon.Lemmas.YangBaxter.VectorRep

/-!
# Symmetries of the vector braiding in index formulas

The symmetries of `Canon.Lemmas.Hopf.FRT.VectorRepBCD` are read on `Fin N` for every datum given
by the closed formulas. The braiding, the cup and the cap of such a datum are invariant under the
half turn `(c, e, a, b) ↦ (e', c', b', a')`, which turns a basis that begins with the highest
weight into one that ends with it.

## Main results

* `BMW.IsVector.halfTurn`, `BMW.IsVector.isDiagSymmetry`.
* `BMW.step_raise_base`, `BMW.short_raise_base`, `BMW.long_raise_base`, `BMW.fork_raise_base` and
  the lowering ones: the generators on the fewest indices.
* `BMW.symmetry_halfTurn_shift`: they stay symmetries with pairs of indices added outside, half
  turned.
-/

open Finset

namespace BMW

open Ext3 YangBaxter

variable {k : Type*} [Field k] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A symmetry depends only on the braiding, the cup and the cap. -/
theorem Datum.IsSymmetry.congr {d d' : Datum k k ι} {E : ι → ι → k} {P Q : ι → k}
    (h : d.IsSymmetry E P Q) (hX : ∀ c e a b, d'.X c e a b = d.X c e a b)
    (hC : ∀ i j, d'.C i j = d.C i j) (hD : ∀ i j, d'.D i j = d.D i j) :
    d'.IsSymmetry E P Q :=
  ⟨fun c e a b => by simpa only [hX] using h.comm c e a b,
    fun c e => by simpa only [hC] using h.cup c e, fun a b => by simpa only [hD] using h.cap a b⟩

/-- Symmetries can be scaled. -/
theorem Datum.IsSymmetry.smul {d : Datum k k ι} {E : ι → ι → k} {P Q : ι → k}
    (h : d.IsSymmetry E P Q) (s : k) : d.IsSymmetry (fun x y => s * E x y) P Q := by
  refine ⟨fun c e a b => ?_, fun c e => ?_, fun a b => ?_⟩
  · have := congrArg (s * ·) (h.comm c e a b)
    simp only [mul_add, Finset.sum_mul, Finset.mul_sum] at this ⊢
    refine Eq.trans ?_ (this.trans ?_) <;>
      refine congrArg₂ _ ?_ ?_ <;> exact sum_congr rfl fun _ _ => by ring
  · have := congrArg (s * ·) (h.cup c e)
    simp only [mul_add, mul_zero, Finset.sum_mul, Finset.mul_sum] at this ⊢
    refine Eq.trans ?_ this
    refine congrArg₂ _ ?_ ?_ <;> exact sum_congr rfl fun _ _ => by ring
  · have := congrArg (s * ·) (h.cap a b)
    simp only [mul_add, mul_zero, Finset.sum_mul, Finset.mul_sum] at this ⊢
    refine Eq.trans ?_ this
    refine congrArg₂ _ ?_ ?_ <;> exact sum_congr rfl fun _ _ => by ring

/-- Symmetries do not depend on the names of the letters. -/
theorem Datum.IsSymmetry.reindex {d : Datum k k ι} {E : ι → ι → k} {P Q : ι → k}
    (h : d.IsSymmetry E P Q) (e : ι ≃ κ) :
    (d.reindex e).IsSymmetry (fun x y => E (e.symm x) (e.symm y)) (fun x => P (e.symm x))
      (fun x => Q (e.symm x)) := by
  refine ⟨fun c f a b => ?_, fun c f => ?_, fun a b => ?_⟩
  · simpa [Datum.reindex, ← e.sum_comp] using h.comm (e.symm c) (e.symm f) (e.symm a) (e.symm b)
  · simpa [Datum.reindex, ← e.sum_comp] using h.cup (e.symm c) (e.symm f)
  · simpa [Datum.reindex, ← e.sum_comp] using h.cap (e.symm a) (e.symm b)

section Vector

variable {ε : ℤˣ} {N : ℕ} {q : k} {d : Datum k k (Fin N)}

/-- Two data given by the closed formulas have the same symmetries. -/
theorem IsVector.symmetry_congr {d' : Datum k k (Fin N)} (hd : IsVector ε N q d)
    (hd' : IsVector ε N q d') {E : Fin N → Fin N → k} {P Q : Fin N → k}
    (h : d'.IsSymmetry E P Q) : d.IsSymmetry E P Q :=
  h.congr (fun c e a b => by rw [hd.X_eq, hd'.X_eq]) (fun i j => by rw [hd.C_eq, hd'.C_eq])
    fun i j => by rw [hd.D_eq, hd'.D_eq]

/-- **The half turn.** It sends symmetries to symmetries, exchanging the two companions. -/
theorem IsVector.halfTurn (hd : IsVector ε N q d) {E : Fin N → Fin N → k} {P Q : Fin N → k}
    (h : d.IsSymmetry E P Q) :
    d.IsSymmetry (fun x y => E x.rev y.rev) (fun x => Q x.rev) (fun x => P x.rev) := by
  have hs : ∀ F G : Fin N → k, (∀ p, F p.rev = G p) → ∑ p, F p = ∑ p, G p := fun F G hFG =>
    (Equiv.sum_comp Fin.revPerm F).symm.trans (sum_congr rfl fun p _ => hFG p)
  refine ⟨fun c e a b => ?_, fun c e => ?_, fun a b => ?_⟩
  · have := h.comm e.rev c.rev b.rev a.rev
    rw [hs (fun p => E e.rev p * d.X p c.rev b.rev a.rev) (fun p => E e.rev p.rev * d.X c p a b)
        (fun p => by rw [hd.X_rev]),
      hs (fun p => E c.rev p * d.X e.rev p b.rev a.rev) (fun p => E c.rev p.rev * d.X p e a b)
        (fun p => by rw [hd.X_rev]),
      hs (fun p => d.X e.rev c.rev p a.rev * E p b.rev) (fun p => d.X c e a p * E p.rev b.rev)
        (fun p => by rw [hd.X_rev]),
      hs (fun p => d.X e.rev c.rev b.rev p * E p a.rev) (fun p => d.X c e p b * E p.rev a.rev)
        (fun p => by rw [hd.X_rev])] at this
    linear_combination this
  · have := h.cup e.rev c.rev
    rw [hs (fun p => E e.rev p * d.C p c.rev) (fun p => E e.rev p.rev * d.C c p)
        (fun p => by rw [hd.C_rev]),
      hs (fun p => E c.rev p * d.C e.rev p) (fun p => E c.rev p.rev * d.C p e)
        (fun p => by rw [hd.C_rev])] at this
    linear_combination this
  · have := h.cap b.rev a.rev
    rw [hs (fun p => d.D p a.rev * E p b.rev) (fun p => d.D a p * E p.rev b.rev)
        (fun p => by rw [hd.D_rev]),
      hs (fun p => d.D b.rev p * E p a.rev) (fun p => d.D p b * E p.rev a.rev)
        (fun p => by rw [hd.D_rev])] at this
    linear_combination this

/-- A diagonal operator with opposite values at opposite indices is a diagonal symmetry. -/
theorem IsVector.isDiagSymmetry (hd : IsVector ε N q d) {P : Fin N → k}
    (h : ∀ a, P a * P a.rev = 1) : d.IsDiagSymmetry P := by
  refine ⟨fun c e a b => ?_, fun c e => ?_, fun a b => ?_⟩
  · rw [hd.X_mul_diag h, mul_comm]
  · rw [hd.C_eq]
    split_ifs with he
    · rw [he, mul_comm (P e.rev), h e, one_mul]
    · simp
  · rw [hd.D_eq]
    split_ifs with he
    · rw [he, h a, mul_one]
    · simp

end Vector

/-- The extension of a bijection of the old indices. -/
def Ext3.congrEquiv (e : ι ≃ κ) : Ext3 ι ≃ Ext3 κ where
  toFun
    | lo => lo
    | mid i => mid (e i)
    | hi => hi
  invFun
    | lo => lo
    | mid i => mid (e.symm i)
    | hi => hi
  left_inv x := by rcases x with _ | i | _ <;> simp
  right_inv x := by rcases x with _ | i | _ <;> simp

/-- The extension of a datum that becomes a vector datum under renaming becomes one as well. -/
theorem IsVector.extend_reindex {ε : ℤˣ} {m : ℕ} {q : k} {d : Datum k k ι} {e : ι ≃ Fin m}
    (h : IsVector ε m q (d.reindex e)) :
    IsVector ε (m + 2) q (d.extend.reindex ((Ext3.congrEquiv e).trans (Ext3.equivFin m))) := by
  have h' := h.extend
  refine ⟨h'.q_eq, h'.a_eq, fun c f a b => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · refine Eq.trans ?_ (h'.X_eq c f a b)
    change extX d _ _ _ _ = extX (d.reindex e) _ _ _ _
    simp only [Equiv.symm_trans_apply]
    rcases (Ext3.equivFin m).symm c with _ | c | _ <;>
      rcases (Ext3.equivFin m).symm f with _ | f | _ <;>
      rcases (Ext3.equivFin m).symm a with _ | a | _ <;>
      rcases (Ext3.equivFin m).symm b with _ | b | _ <;>
      simp [Ext3.congrEquiv, extX, Datum.reindex]
  · refine Eq.trans ?_ (h'.C_eq i j)
    change extC d _ _ = extC (d.reindex e) _ _
    simp only [Equiv.symm_trans_apply]
    rcases (Ext3.equivFin m).symm i with _ | i | _ <;>
      rcases (Ext3.equivFin m).symm j with _ | j | _ <;>
      simp [Ext3.congrEquiv, extC, Datum.reindex]
  · refine Eq.trans ?_ (h'.D_eq i j)
    change extD d _ _ = extD (d.reindex e) _ _
    simp only [Equiv.symm_trans_apply]
    rcases (Ext3.equivFin m).symm i with _ | i | _ <;>
      rcases (Ext3.equivFin m).symm j with _ | j | _ <;>
      simp [Ext3.congrEquiv, extD, Datum.reindex]
  · refine Eq.trans ?_ (h'.μ_eq i)
    change extμ d _ = extμ (d.reindex e) _
    simp only [Equiv.symm_trans_apply]
    rcases (Ext3.equivFin m).symm i with _ | i | _ <;>
      simp [Ext3.congrEquiv, extμ, Datum.reindex]

/-- A matrix on `Fin N` with the entry `1` at `(r, s)` and `w` at `(r', s')`. -/
def pairEntry {N : ℕ} (r s r' s' : ℕ) (w : k) (x y : Fin N) : k :=
  (if (x : ℕ) = r ∧ (y : ℕ) = s then 1 else 0) + if (x : ℕ) = r' ∧ (y : ℕ) = s' then w else 0

/-- The exponents `f` read `j` places further on, with `0` outside. -/
def shiftExp (j m : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  if j ≤ x ∧ x < j + m then f (x - j) else 0

/-- The weights of the Cartan element of a step on `m + 4` indices. -/
def stepExp (m x : ℕ) : ℤ :=
  (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) + (if x = m + 2 then 1 else 0) -
    if x = m + 3 then 1 else 0

/-- The weights of the Cartan element of the short root of type B on three indices. -/
def shortExp (x : ℕ) : ℤ :=
  (if x = 0 then 1 else 0) - if x = 2 then 1 else 0

/-- The weights of the Cartan element of the long root of type C on two indices. -/
def longExp (x : ℕ) : ℤ :=
  (if x = 0 then 2 else 0) - if x = 1 then 2 else 0

/-- The weights of the Cartan element of the fork of type D on four indices. -/
def forkExp (x : ℕ) : ℤ :=
  (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) - (if x = 2 then 1 else 0) -
    if x = 3 then 1 else 0

variable {ε : ℤˣ} {q : k}

section Shift

variable (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) {m r s r' s' : ℕ} {w : k} {f g : ℕ → ℤ}
  (hε : ε = 1 ∨ 2 ∣ m) (hr : r < m) (hs : s < m) (hr' : r' < m) (hs' : s' < m)
  (base : ∀ d : Datum k k (Fin m), IsVector ε m q d →
    d.IsSymmetry (pairEntry r s r' s' w) (fun x => q ^ f x) (fun x => q ^ g x))
include hq hz hε hr hs hr' hs' base

/-- Symmetries stay symmetries when pairs of indices are added outside. -/
theorem symmetry_shift (j : ℕ) : ∀ d : Datum k k (Fin (m + 2 * j)), IsVector ε (m + 2 * j) q d →
    d.IsSymmetry (pairEntry (r + j) (s + j) (r' + j) (s' + j) w)
      (fun x => q ^ shiftExp j m f x) (fun x => q ^ shiftExp j m g x) := by
  induction j with
  | zero =>
    show ∀ d : Datum k k (Fin m), IsVector ε m q d → d.IsSymmetry (pairEntry r s r' s' w)
      (fun x => q ^ shiftExp 0 m f x) (fun x => q ^ shiftExp 0 m g x)
    intro d hd
    have e : ∀ (f : ℕ → ℤ) (x : Fin m), q ^ shiftExp 0 m f x = q ^ f x := fun f x => by
      simp [shiftExp]
    rw [funext (e f), funext (e g)]
    exact base d hd
  | succ j ih =>
    intro d hd
    obtain ⟨d₀, hd₀⟩ := exists_isVector ε (m + 2 * j) q hq hz
      (hε.imp id fun h => Nat.dvd_add h (dvd_mul_right 2 j))
    have h : d.IsSymmetry _ _ _ :=
      hd.symmetry_congr hd₀.extend ((ih d₀ hd₀).extend.reindex (Ext3.equivFin (m + 2 * j)))
    have hP : ∀ f : ℕ → ℤ, ∀ x : Fin (m + 2 * j + 2),
        extDiag (fun y : Fin (m + 2 * j) => q ^ shiftExp j m f y)
          ((Ext3.equivFin (m + 2 * j)).symm x) = q ^ shiftExp (j + 1) m f x := by
      intro f x
      obtain ⟨x, rfl⟩ := (Ext3.equivFin (m + 2 * j)).surjective x
      rw [Equiv.symm_apply_apply]
      rcases x with _ | i | _
      · simp [extDiag, shiftExp, Ext3.equivFin_lo]
      · simp only [extDiag, shiftExp, Ext3.equivFin_mid, Nat.add_sub_add_right]
        split_ifs <;> first | rfl | omega
      · simp only [extDiag, shiftExp]
        rw [if_neg (by simp [Ext3.equivFin_hi]; omega), zpow_zero]
    convert h using 1
    · funext x y
      obtain ⟨x, rfl⟩ := (Ext3.equivFin (m + 2 * j)).surjective x
      obtain ⟨y, rfl⟩ := (Ext3.equivFin (m + 2 * j)).surjective y
      simp only [Equiv.symm_apply_apply]
      rcases x with _ | x | _ <;> rcases y with _ | y | _ <;>
        simp [extMat, pairEntry, Ext3.equivFin_lo, Ext3.equivFin_mid, Ext3.equivFin_hi,
          ← add_assoc] <;>
        first | omega | rw [if_neg (by omega), if_neg (by omega), add_zero]
    · exact (funext (hP f)).symm
    · exact (funext (hP g)).symm

/-- Half turned, they are symmetries on every number of indices of the right parity. -/
theorem symmetry_halfTurn_shift (j : ℕ) {N : ℕ} (hN : m + 2 * j = N) {d : Datum k k (Fin N)}
    (hd : IsVector ε N q d) :
    d.IsSymmetry (fun x y => pairEntry (r + j) (s + j) (r' + j) (s' + j) w x.rev y.rev)
      (fun x => q ^ shiftExp j m g x.rev) (fun x => q ^ shiftExp j m f x.rev) := by
  subst hN
  exact hd.halfTurn (symmetry_shift hq hz hε hr hs hr' hs' base j d hd)

end Shift

/-- A symmetry of an extension, read on `Fin (m + 2)`. -/
theorem symmetry_of_extend {m : ℕ} {d₀ : Datum k k ι} {e : ι ≃ Fin m}
    (h₀ : IsVector ε m q (d₀.reindex e)) {E : Ext3 ι → Ext3 ι → k} {P Q : Ext3 ι → k}
    (h : d₀.extend.IsSymmetry E P Q) {d : Datum k k (Fin (m + 2))}
    (hd : IsVector ε (m + 2) q d) {E' : Fin (m + 2) → Fin (m + 2) → k} {P' Q' : Fin (m + 2) → k}
    (hE : ∀ x y, E' ((Ext3.congrEquiv e).trans (Ext3.equivFin m) x)
      ((Ext3.congrEquiv e).trans (Ext3.equivFin m) y) = E x y)
    (hP : ∀ x, P' ((Ext3.congrEquiv e).trans (Ext3.equivFin m) x) = P x)
    (hQ : ∀ x, Q' ((Ext3.congrEquiv e).trans (Ext3.equivFin m) x) = Q x) :
    d.IsSymmetry E' P' Q' := by
  convert hd.symmetry_congr h₀.extend_reindex (h.reindex _) using 1
  · funext x y
    rw [← hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · funext x
    rw [← hP, Equiv.apply_symm_apply]
  · funext x
    rw [← hQ, Equiv.apply_symm_apply]

section Base

variable (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)

/-- The old indices keep their names. -/
theorem reindex_refl_isVector {m : ℕ} {d : Datum k k (Fin m)} (h : IsVector ε m q d) :
    IsVector ε m q (d.reindex (Equiv.refl _)) :=
  ⟨h.q_eq, h.a_eq, h.X_eq, h.C_eq, h.D_eq, h.μ_eq⟩

include hq hz

/-- The raising generator of a step on `m + 4` indices. -/
theorem step_raise_base {m : ℕ} (hε : ε = 1 ∨ 2 ∣ m) (d : Datum k k (Fin (m + 4)))
    (hd : IsVector ε (m + 4) q d) :
    d.IsSymmetry (pairEntry 0 1 (m + 2) (m + 3) (-q)) (fun x => q ^ stepExp m x)
      (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ)) := by
  obtain ⟨d₀, hd₀⟩ := exists_isVector ε m q hq hz hε
  refine symmetry_of_extend (reindex_refl_isVector hd₀).extend_reindex d₀.step_raise hd
    (fun x y => ?_) (fun x => ?_) fun x => by simp
  · rcases x with _ | (_ | x | _) | _ <;> rcases y with _ | (_ | y | _) | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi, hd₀.q_eq] <;> omega
  · rcases x with _ | (_ | x | _) | _ <;>
      simp [stepExp, stepK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi, hd₀.q_eq]
    all_goals (split_ifs <;> first | omega | simp_all)

/-- The lowering generator of a step on `m + 4` indices. -/
theorem step_lower_base {m : ℕ} (hε : ε = 1 ∨ 2 ∣ m) (d : Datum k k (Fin (m + 4)))
    (hd : IsVector ε (m + 4) q d) :
    d.IsSymmetry (pairEntry 1 0 (m + 3) (m + 2) (-q⁻¹)) (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ))
      (fun x => q ^ (-stepExp m x)) := by
  obtain ⟨d₀, hd₀⟩ := exists_isVector ε m q hq hz hε
  refine symmetry_of_extend (reindex_refl_isVector hd₀).extend_reindex d₀.step_lower hd
    (fun x y => ?_) (fun x => by simp) fun x => ?_
  · rcases x with _ | (_ | x | _) | _ <;> rcases y with _ | (_ | y | _) | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi, hd₀.q_eq] <;> omega
  · rw [zpow_neg]
    congr 1
    rcases x with _ | (_ | x | _) | _ <;>
      simp [stepExp, stepK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi, hd₀.q_eq]
    all_goals (split_ifs <;> first | omega | simp_all)

/-- The raising generator of the short root on three indices. -/
theorem short_raise_base (d : Datum k k (Fin 3)) (hd : IsVector 1 3 q d) :
    d.IsSymmetry (pairEntry 0 1 1 2 (-1)) (fun x => q ^ shortExp x)
      (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ)) := by
  refine symmetry_of_extend (orthDatum_isVector k q hq hz 1) (Datum.short_raise q hq hz) hd
    (fun x y => ?_) (fun x => ?_) fun x => by simp
  · rcases x with _ | ⟨⟩ | _ <;> rcases y with _ | ⟨⟩ | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]
  · rcases x with _ | ⟨⟩ | _ <;>
      simp [shortExp, shortK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]

/-- The lowering generator of the short root on three indices. -/
theorem short_lower_base (d : Datum k k (Fin 3)) (hd : IsVector 1 3 q d) :
    d.IsSymmetry (pairEntry 1 0 2 1 (-1)) (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ))
      (fun x => q ^ (-shortExp x)) := by
  refine symmetry_of_extend (orthDatum_isVector k q hq hz 1) (Datum.short_lower q hq hz) hd
    (fun x y => ?_) (fun x => by simp) fun x => ?_
  · rcases x with _ | ⟨⟩ | _ <;> rcases y with _ | ⟨⟩ | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]
  · rcases x with _ | ⟨⟩ | _ <;>
      simp [shortExp, shortK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]

/-- The raising generator of the long root on two indices. -/
theorem long_raise_base (d : Datum k k (Fin 2)) (hd : IsVector (-1) 2 q d) :
    d.IsSymmetry (pairEntry 0 1 0 1 0) (fun x => q ^ longExp x)
      (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ)) := by
  refine symmetry_of_extend (sympDatum_isVector k q hq hz 0) (Datum.long_raise q hq hz) hd
    (fun x y => ?_) (fun x => ?_) fun x => by simp
  · rcases x with _ | ⟨⟨⟩⟩ | _ <;> rcases y with _ | ⟨⟨⟩⟩ | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_hi]
  · rcases x with _ | ⟨⟨⟩⟩ | _ <;>
      simp [longExp, longK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_hi, pow_two]

/-- The lowering generator of the long root on two indices. -/
theorem long_lower_base (d : Datum k k (Fin 2)) (hd : IsVector (-1) 2 q d) :
    d.IsSymmetry (pairEntry 1 0 1 0 0) (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ))
      (fun x => q ^ (-longExp x)) := by
  refine symmetry_of_extend (sympDatum_isVector k q hq hz 0) (Datum.long_lower q hq hz) hd
    (fun x y => ?_) (fun x => by simp) fun x => ?_
  · rcases x with _ | ⟨⟨⟩⟩ | _ <;> rcases y with _ | ⟨⟨⟩⟩ | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_hi]
  · rw [zpow_neg]
    congr 1
    rcases x with _ | ⟨⟨⟩⟩ | _ <;>
      simp [longExp, longK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_hi, pow_two]

/-- The raising generator of the fork on four indices. -/
theorem fork_raise_base (d : Datum k k (Fin 4)) (hd : IsVector 1 4 q d) :
    d.IsSymmetry (pairEntry 0 2 1 3 (-q)) (fun x => q ^ forkExp x)
      (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ)) := by
  refine symmetry_of_extend (orthDatum_isVector k q hq hz 0).extend_reindex
    (Datum.fork_raise q hq hz) hd (fun x y => ?_) (fun x => ?_) fun x => by simp
  · rcases x with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases y with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]
  · rcases x with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [forkExp, forkK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]

/-- The lowering generator of the fork on four indices. -/
theorem fork_lower_base (d : Datum k k (Fin 4)) (hd : IsVector 1 4 q d) :
    d.IsSymmetry (pairEntry 2 0 3 1 (-q⁻¹)) (fun x => q ^ ((fun _ => 0) (x : ℕ) : ℤ))
      (fun x => q ^ (-forkExp x)) := by
  refine symmetry_of_extend (orthDatum_isVector k q hq hz 0).extend_reindex
    (Datum.fork_lower q hq hz) hd (fun x y => ?_) (fun x => by simp) fun x => ?_
  · rcases x with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;> rcases y with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [pairEntry, twoEntry, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]
  · rcases x with _ | (_ | ⟨⟨⟩⟩ | _) | _ <;>
      simp [forkExp, forkK, Ext3.congrEquiv, Ext3.equivFin_lo, Ext3.equivFin_mid,
        Ext3.equivFin_hi]

end Base

end BMW
