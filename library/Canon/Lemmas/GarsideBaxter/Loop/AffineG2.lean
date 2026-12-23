/-
Data with a root a third as long as the highest root.
-/
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.RootNorm
import Canon.Lemmas.RootSystem.TripleBond

/-!
# Two simple roots joined by a triple bond

An indecomposable datum of finite type with a root of a third of the square length of the highest
root has two nodes, and its highest root is twice the long simple root plus three times the
short one.

## Main statements

* `GarsideBaxter.exists_triple_bond_node`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
include hC hind

/-- A root a third as long as `θ` gives a short and a long node joined by a triple bond, which
are all the nodes. -/
theorem exists_triple_bond_pair {x : I → ℤ} (hx : x ∈ C.roots)
    (h3 : 3 * C.rootNorm x = C.rootNorm C.highestRoot) :
    ∃ (s : ℕ) (a b : I), a ≠ b ∧ C.d a = 3 * s ∧ C.d b = s ∧ 0 < s ∧ C.cartan a b = -1 ∧
      C.cartan b a = -3 ∧ (∀ k, k = a ∨ k = b) ∧ C.rootNorm C.highestRoot = 6 * s := by
  obtain ⟨b₀, hb₀⟩ := exists_rootNorm_eq_of_mem_roots C hx
  set s := C.d b₀
  have hθ : C.rootNorm C.highestRoot = 6 * (s : ℤ) := by rw [← h3, hb₀]; ring
  have hmax : ∀ k, C.d k ≤ 3 * s := fun k => by
    have h := IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind (C.single_mem_roots k)
    rw [hθ, rootNorm_single] at h
    omega
  obtain ⟨a₀, ha₀⟩ := exists_rootNorm_eq_of_mem_roots C (hC.isGreatest_highestRoot hind).1
  have ha₀' : C.d a₀ = 3 * s := by rw [hθ] at ha₀; omega
  have hs : 0 < s := C.d_pos b₀
  have hd : ∀ k, C.d k = s ∨ C.d k = 3 * s := fun k => by
    have hk := hmax k
    obtain ⟨r, hr, h | h⟩ := hC.exists_d_eq_mul hind k a₀ <;>
      obtain ⟨r', hr', h' | h'⟩ := hC.exists_d_eq_mul hind k b₀ <;>
      rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl <;> omega
  obtain ⟨b, hb, a, ha, hba0⟩ : ∃ b, C.d b = s ∧ ∃ a, C.d a = 3 * s ∧ C.cartan b a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hS := hind.2 (Finset.univ.filter fun k => C.d k = s)
      ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, rfl⟩⟩ (by
        intro k hk l hl
        rw [Finset.mem_filter] at hk hl
        exact hcon k hk.2 l ((hd l).resolve_left fun h => hl ⟨Finset.mem_univ l, h⟩))
    have h := Finset.mem_univ a₀
    rw [← hS, Finset.mem_filter] at h
    omega
  have hne : b ≠ a := by rintro rfl; omega
  have hsymm := C.symm b a
  rw [hb, ha] at hsymm
  push_cast at hsymm
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hrel : C.cartan b a = 3 * C.cartan a b :=
    mul_left_cancel₀ hs'.ne' (by linear_combination hsymm)
  have hnp := C.cartan_nonpos b a hne
  have hbnd : -3 ≤ C.cartan b a := by
    by_contra hlt
    have h := hC ((2 : ℤ) • Pi.single b 1 + (1 : ℤ) • Pi.single a 1 + (0 : ℤ) • Pi.single a 1)
      (fun h0 => by have := congrFun h0 a; simp [hne.symm] at this)
    rw [rootNorm_smul_single_add, hb, ha] at h
    push_cast at h
    nlinarith
  have hab : C.cartan a b = -1 := by omega
  have hba : C.cartan b a = -3 := by omega
  refine ⟨s, a, b, hne.symm, ha, hb, hs, hab, hba, fun k => ?_, hθ⟩
  have hS := hind.2 ({a, b} : Finset I) ⟨a, by simp⟩ (fun i hi l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi hl
    by_contra hil
    have hal := C.cartan_nonpos a l (Ne.symm hl.1)
    have hbl := C.cartan_nonpos b l (Ne.symm hl.2)
    have hdl : (C.d l : ℤ) ≤ 3 * s := by exact_mod_cast hmax l
    have hdl' : (0 : ℤ) < C.d l := by exact_mod_cast C.d_pos l
    have hla : ∀ c, C.cartan c l < 0 → c ≠ l → C.cartan l c ≤ -1 := fun c h h' => by
      have h0 := C.cartan_nonpos l c (Ne.symm h')
      have h1 : C.cartan l c ≠ 0 := fun h' => h.ne ((C.cartan_eq_zero_iff c l).mpr h')
      omega
    rcases hi with rfl | rfl
    · have hal' : C.cartan i l < 0 := lt_of_le_of_ne hal hil
      have h := hC ((3 : ℤ) • Pi.single b 1 + (2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single l 1)
        (fun h0 => by have := congrFun h0 l; simp [hl.1, hl.2] at this)
      rw [rootNorm_smul_single_add, hb, ha, hba] at h
      push_cast at h
      nlinarith
    · have hbl' : C.cartan i l < 0 := lt_of_le_of_ne hbl hil
      have hl1 := hla i hbl' (Ne.symm hl.2)
      have hsym := C.symm i l
      rw [hb] at hsym
      have h := hC ((2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single a 1 + (1 : ℤ) • Pi.single l 1)
        (fun h0 => by have := congrFun h0 l; simp [hl.1, hl.2] at this)
      rw [rootNorm_smul_single_add, hb, ha, hba] at h
      push_cast at h
      nlinarith)
  have h := Finset.mem_univ k
  rw [← hS] at h
  simpa using h

/-- **A node not orthogonal to `θ` when a root is a third as long as `θ`.** -/
theorem exists_triple_bond_node {x : I → ℤ} (hx : x ∈ C.roots)
    (h3 : 3 * C.rootNorm x = C.rootNorm C.highestRoot) {i : I}
    (hi : C.toWeight C.highestRoot i ≠ 0) :
    ∃ b, b ≠ i ∧ C.cartan i b = -1 ∧ C.cartan b i = -3 ∧
      C.highestRoot = (2 : ℤ) • Pi.single i 1 + (3 : ℤ) • Pi.single b 1 := by
  obtain ⟨s, a, b, hne, ha, hb, hs, hab, hba, hall, hθ⟩ := exists_triple_bond_pair hC hind hx h3
  have hsum : ∀ v : I → ℤ, v = v a • Pi.single a 1 + v b • Pi.single b 1 := fun v => by
    funext k
    rcases hall k with rfl | rfl <;> simp [hne, hne.symm]
  have hroot : (2 : ℤ) • Pi.single a 1 + (3 : ℤ) • Pi.single b 1 ∈ C.roots := by
    have h1 := C.rootReflection_mem_roots a
      (C.rootReflection_mem_roots b (C.single_mem_roots a))
    convert h1 using 1
    funext k
    rcases hall k with rfl | rfl <;>
      simp [CartanDatum.rootReflection, CartanDatum.toWeight_apply, Fintype.sum_eq_add _ _ hne
        fun l hl => absurd (hall l) (by tauto), hab, hba, C.cartan_diag, hne, hne.symm]
  set θ := C.highestRoot
  have hge := (hC.isGreatest_highestRoot hind).2 hroot
  have hθa : 2 ≤ θ a := by simpa [hne, hne.symm] using hge a
  have hθb : 3 ≤ θ b := by simpa [hne, hne.symm] using hge b
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have heq : 3 * θ a ^ 2 - 3 * θ a * θ b + θ b ^ 2 = 3 := by
    have h := C.rootNorm_smul_single_add a b b (θ a) (θ b) 0
    rw [zero_smul, add_zero, ← hsum, hθ, ha, hb, hab] at h
    push_cast at h
    exact mul_left_cancel₀ (show (2 * s : ℤ) ≠ 0 by omega) (by linear_combination -h)
  have hb3 : θ b = 3 := by nlinarith [sq_nonneg (2 * θ a - θ b)]
  have ha2 : θ a = 2 := by rw [hb3] at heq; nlinarith
  have hval : θ = (2 : ℤ) • Pi.single a 1 + (3 : ℤ) • Pi.single b 1 := by
    conv_lhs => rw [hsum θ, ha2, hb3]
  rcases hall i with rfl | rfl
  · exact ⟨b, hne.symm, hab, hba, hval⟩
  · refine absurd ?_ hi
    rw [hval]
    simp [CartanDatum.toWeight_apply, Fintype.sum_eq_add _ _ hne
      fun l hl => absurd (hall l) (by tauto), hba, C.cartan_diag, hne, hne.symm]

end GarsideBaxter
