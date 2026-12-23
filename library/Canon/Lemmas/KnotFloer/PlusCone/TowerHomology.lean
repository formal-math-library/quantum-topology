/-
The homology of a tower over the class of the sphere.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# The homology of a tower over the sphere

A tower whose kernel of `U` has the homology of the sphere has one non-zero class in every even
degree `2 k ≥ 0` and none in the other degrees.  A family `b k` of cycles of degree `2 k`, carried
one to the next by `U` and zero for negative `k`, represents them.

## Main results

* `Tower.IsSphereClass.exists_sphereSeq`: such a family exists.
* `Tower.exists_preimage_deg`: a boundary of degree `e` bounds in degree `e + 1`.
-/

noncomputable section

open Finsupp

namespace KnotFloer.SurgeryFormula.Tower

variable {B : Type*} (T : Tower B)

/-- The powers of `U` send boundaries to boundaries. -/
theorem pow_U_mem_range (n : ℕ) {v : B →₀ ZMod 2} (hv : v ∈ LinearMap.range T.d) :
    (T.U ^ n) v ∈ LinearMap.range T.d := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨(T.U ^ n) w, (T.pow_U_d n w).symm⟩

/-- A boundary of degree `e` is the boundary of an element of degree `e + 1`. -/
theorem exists_preimage_deg {e : ℤ} {v : B →₀ ZMod 2} (hv : v ∈ T.deg e)
    (h : v ∈ LinearMap.range T.d) : ∃ w ∈ T.deg (e + 1), T.d w = v := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨w.filter (T.gr · = e + 1), fun q hq => ?_, ?_⟩
  · rw [Finset.mem_coe, support_filter] at hq
    exact (Finset.mem_filter.1 hq).2
  · rw [← filter_apply T.d_hom, add_neg_cancel_right]
    exact (filter_eq_self_iff (fun q => T.gr q = e) _).2 fun q hq => hv (mem_support_iff.2 hq)

/-- An element of a degree below all those of the basis is zero. -/
theorem eq_zero_of_deg_lt {L e : ℤ} (hL : ∀ p, L ≤ T.gr p) (he : e < L) {v : B →₀ ZMod 2}
    (hv : v ∈ T.deg e) : v = 0 :=
  support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun q hq => by
    have h1 : T.gr q = e := hv hq
    have := hL q
    omega)

/-- The cycles `b k` of degree `2 k` are carried one to the next by `U`, vanish for negative `k`
and represent every non-zero class of the homology. -/
structure IsSphereSeq (b : ℤ → B →₀ ZMod 2) : Prop where
  /-- The cycle `b k` has degree `2 k`. -/
  mem_deg : ∀ k, b k ∈ T.deg (2 * k)
  /-- They are cycles. -/
  d_eq : ∀ k, T.d (b k) = 0
  /-- They are carried one to the next by `U`. -/
  U_eq : ∀ k, T.U (b (k + 1)) = b k
  /-- They vanish for negative `k`. -/
  eq_zero : ∀ k < 0, b k = 0
  /-- They are no boundaries for the other `k`. -/
  notMem_range : ∀ k, 0 ≤ k → b k ∉ LinearMap.range T.d
  /-- A homogeneous cycle is a boundary or homologous to one of them. -/
  span : ∀ e, ∀ z ∈ T.deg e, T.d z = 0 →
    z ∈ LinearMap.range T.d ∨ ∃ k, e = 2 * k ∧ z - b k ∈ LinearMap.range T.d

variable {T}

/-- A power of `U` lowers the label of a family that `U` carries one to the next. -/
theorem pow_U_seq {t : ℤ → B →₀ ZMod 2} (ht : ∀ k, T.U (t (k + 1)) = t k) (n : ℕ) (k : ℤ) :
    (T.U ^ n) (t (k + n)) = t k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ,
      show k + ((n : ℤ) + 1) = k + 1 + n by ring, ih, ht]

/-- A tower over the class of the sphere has a representing family. -/
theorem IsSphereClass.exists_sphereSeq {c : B →₀ ZMod 2} (hc : T.IsSphereClass c) :
    ∃ b, T.IsSphereSeq b ∧ b 0 = c := by
  classical
  obtain ⟨s, hs0, hsU, hsd, hsdeg⟩ := hc.exists_seq
  let b : ℤ → B →₀ ZMod 2 := fun k => if k < 0 then 0 else s k.toNat
  have hbnat : ∀ n : ℕ, b n = s n := fun n => by simp [b]
  have hbU : ∀ k, T.U (b (k + 1)) = b k := by
    intro k
    rcases lt_trichotomy k (-1) with h | h | h
    · simp [b, show k + 1 < 0 by omega, show k < 0 by omega]
    · subst h
      simp [b, hs0, hc.U_eq]
    · simp only [b, if_neg (show ¬ k + 1 < 0 by omega), if_neg (show ¬ k < 0 by omega)]
      rw [show (k + 1).toNat = k.toNat + 1 by omega, hsU]
  have hUn : ∀ n : ℕ, (T.U ^ n) (s n) = c := fun n => by
    have := pow_U_seq hbU n 0
    rwa [zero_add, hbnat, show b 0 = s 0 from hbnat 0, hs0] at this
  refine ⟨b, ⟨fun k => ?_, fun k => ?_, hbU, fun k hk => if_pos hk, fun k hk hmem => ?_,
    fun e z hz hd => ?_⟩, by rw [← hs0]; exact hbnat 0⟩
  · by_cases h : k < 0
    · simp [b, h]
    · have := hsdeg k.toNat
      simp only [b, if_neg h]
      rwa [Int.toNat_of_nonneg (not_lt.1 h)] at this
  · by_cases h : k < 0
    · simp [b, h]
    · simp only [b, if_neg h]
      exact hsd _
  · lift k to ℕ using hk
    rw [hbnat] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact hc.ne_boundary ((T.U ^ k) w) (by rw [← T.pow_U_d, hw, hUn])
  obtain ⟨n, hn⟩ := T.exists_pow_eq_zero z
  induction n generalizing z e with
  | zero => exact Or.inl ((show z = 0 from hn) ▸ zero_mem _)
  | succ n ih =>
    have hy := apply_mem_supported (T.pow_U_hom n) hz
    have hyU : T.U ((T.U ^ n) z) = 0 := by rw [← Module.End.mul_apply, ← pow_succ', hn]
    have hyd : T.d ((T.U ^ n) z) = 0 := by rw [← T.pow_U_d, hd, map_zero]
    by_cases he : e + -2 * (n : ℤ) = 0
    · obtain ⟨a, w, hwU, hw⟩ := hc.span _ hyU hyd
      set w' := w.filter (T.gr · = 1) with hw'
      have hw'U : T.U w' = 0 := by
        rw [hw', ← filter_apply T.U_hom, hwU, Finsupp.filter_zero]
      have hw'deg : w' ∈ T.deg 1 := fun q hq => by
        rw [hw', Finset.mem_coe, support_filter] at hq
        exact (Finset.mem_filter.1 hq).2
      have hdw' : T.d w' = (T.U ^ n) z - a • c := by
        rw [hw', ← filter_apply T.d_hom, show T.d w = (T.U ^ n) z - a • c by
          rw [hw, add_sub_cancel_left]]
        refine (filter_eq_self_iff _ _).2 fun q hq => ?_
        have : (T.U ^ n) z - a • c ∈ T.deg 0 := by
          refine sub_mem ?_ (Submodule.smul_mem _ a hc.mem_deg)
          rw [he] at hy
          exact hy
        exact this (mem_support_iff.2 hq)
      have hz' : z - a • s n - T.d ((T.S ^ n) w') ∈ T.deg e := by
        refine sub_mem (sub_mem hz (Submodule.smul_mem _ a ?_)) ?_
        · convert hsdeg n using 3
          omega
        · convert apply_mem_supported T.d_hom
            (apply_mem_supported (T.pow_S_hom n) hw'deg) using 4
          omega
      rcases ih e _ hz' (by rw [map_sub, map_sub, map_smul, hsd, T.d_sq, hd, smul_zero,
          sub_zero, sub_zero])
        (by rw [map_sub, map_sub, map_smul, hUn, T.pow_U_d, pow_U_pow_S, hdw', sub_self])
        with h | ⟨k, hk, h⟩
      · have h' := add_mem h (LinearMap.mem_range_self T.d ((T.S ^ n) w'))
        rw [sub_add_cancel] at h'
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
        · exact Or.inl (by simpa using h')
        · exact Or.inr ⟨n, by omega, by rw [hbnat]; simpa using h'⟩
      · obtain rfl : k = n := by omega
        have h' := add_mem h (LinearMap.mem_range_self T.d ((T.S ^ n) w'))
        rw [hbnat, show z - a • s n - T.d ((T.S ^ n) w') - s n + T.d ((T.S ^ n) w')
          = z - (a + 1) • s n by rw [add_smul, one_smul]; abel] at h'
        rcases (by decide : ∀ a : ZMod 2, a + 1 = 0 ∨ a + 1 = 1) a with ha | ha
        · exact Or.inl (by simpa [ha] using h')
        · exact Or.inr ⟨n, hk, by rw [hbnat]; simpa [ha] using h'⟩
    · obtain ⟨w, hwd, hwU, hw⟩ := exists_boundary_of_ne_zero hc he hy hyU hyd
      have hz' : z - T.d ((T.S ^ n) w) ∈ T.deg e := by
        refine sub_mem hz ?_
        convert apply_mem_supported T.d_hom (apply_mem_supported (T.pow_S_hom n) hwd) using 4
        ring
      rcases ih e _ hz' (by rw [map_sub, T.d_sq, hd, sub_zero])
        (by rw [map_sub, T.pow_U_d, pow_U_pow_S, hw, sub_self]) with h | ⟨k, hk, h⟩
      · have h' := add_mem h (LinearMap.mem_range_self T.d ((T.S ^ n) w))
        rw [sub_add_cancel] at h'
        exact Or.inl h'
      · have h' := add_mem h (LinearMap.mem_range_self T.d ((T.S ^ n) w))
        rw [show z - T.d ((T.S ^ n) w) - b k + T.d ((T.S ^ n) w) = z - b k by abel] at h'
        exact Or.inr ⟨k, hk, h'⟩

end KnotFloer.SurgeryFormula.Tower
