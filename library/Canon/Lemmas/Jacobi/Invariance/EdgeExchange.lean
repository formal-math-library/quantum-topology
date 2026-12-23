/-
The exchange of two edges at a vertex.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceReflect

/-!
# The exchange of two edges

An exchange of two edges, each reversed and with the sign of its functions changed, does not change
the product of the direction forms.

## Main results

* `Jacobi.Convergence.pairForm_fderiv_exchange`
-/

open Manifold

noncomputable section

namespace Jacobi.Convergence

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the functions of two edges are exchanged with a change of sign and the others stay, the
product of their direction forms stays. -/
theorem pairForm_fderiv_exchange (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {hb hk : H} (hbk : hb ≠ hk) (hbpk : hb ≠ p hk) {g g' : H → E → Space}
    (hg : ∀ h z, g (p h) z = -g h z) (hg' : ∀ h z, g' (p h) z = -g' h z)
    (h1 : ∀ z, g' hb z = -g hk z) (h2 : ∀ z, g' hk z = -g hb z)
    (h3 : ∀ h, h ≠ hb → h ≠ hk → h ≠ p hb → h ≠ p hk → ∀ z, g' h z = g h z)
    (x : E) (w : H → E) :
    pairForm hp hT (fun h => g' h x) (fun h => (fderiv ℝ (g' h) x : E →ₗ[ℝ] Space)) w =
      pairForm hp hT (fun h => g h x) (fun h => (fderiv ℝ (g h) x : E →ₗ[ℝ] Space)) w := by
  classical
  have hne : ∀ h, p h ≠ h := fun h e =>
    iff_not_self ((hT h).trans (by rw [e]))
  have hbk' : p hb ≠ p hk := hp.injective.ne hbk
  have hkpb : hk ≠ p hb := fun e => hbpk (by rw [e, hp])
  set π : Equiv.Perm H := Equiv.swap hb hk * Equiv.swap (p hb) (p hk) with hπ
  set S : Finset H := {hb, hk, p hb, p hk} with hS
  set e : H → ℝ := fun h => if h ∈ S then -1 else 1 with he
  have hfix : ∀ h, h ∉ S → π h = h := fun h hh => by
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    simp [hπ, Equiv.swap_apply_of_ne_of_ne, hh]
  have hπb : π hb = hk := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne (hne hb).symm hbpk]
  have hπk : π hk = hb := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne hkpb (hne hk).symm]
  have hπpb : π (p hb) = p hk := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne hbpk.symm (hne hk)]
  have hπpk : π (p hk) = p hb := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne (hne hb) hkpb.symm]
  have hSpair : ∀ h, p h ∈ S ↔ h ∈ S := fun h => by
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, hp.injective.eq_iff, hp.eq_iff]
    tauto
  have hπpair : ∀ h, p (π h) = π (p h) := fun h => by
    by_cases hh : h ∈ S
    · simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> simp [hπb, hπk, hπpb, hπpk, hp _]
    · rw [hfix h hh, hfix _ (mt (hSpair h).1 hh)]
  have hrel : ∀ h, g' h = fun z => e h • g (π h) z := fun h => funext fun z => by
    by_cases hh : h ∈ S
    · simp only [he, if_pos hh, neg_one_smul]
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> simp [hπb, hπk, hπpb, hπpk, hg, hg', h1, h2]
    · simp only [he, if_neg hh, one_smul, hfix h hh]
      simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
      exact h3 h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 z
  set y := fun h => g h x with hy
  set L := fun h => (fderiv ℝ (g h) x : E →ₗ[ℝ] Space) with hL
  have hLp : ∀ h, L (p h) = -L h := fun h => by
    simp only [hL, show g (p h) = fun z => -g h z from funext (hg h), fderiv_fun_neg]
    rfl
  have hval : ∀ h, g' h x = e h • y (π h) := fun h => congrFun (hrel h) x
  have hder : ∀ h, (fderiv ℝ (g' h) x : E →ₗ[ℝ] Space) = e h • L (π h) := fun h => by
    rw [hrel h]
    by_cases hh : h ∈ S
    · simp only [he, if_pos hh, neg_one_smul, fderiv_fun_neg]
      rfl
    · simp only [he, if_neg hh, one_smul]
      rfl
  have hTπ : ∀ h, h ∈ T.map π.toEmbedding ↔ p h ∉ T.map π.toEmbedding := fun h => by
    obtain ⟨h, rfl⟩ := π.surjective h
    simp [hπpair, ← hT h]
  have hsign : Equiv.Perm.sign π = 1 := by
    simp [hπ, Equiv.Perm.sign_swap hbk, Equiv.Perm.sign_swap hbk']
  have hperm : pairForm hp hT (y ∘ π) (L ∘ π) w = pairForm hp hT y L w := by
    have h := pairForm_rename hp hT hp hTπ π hπpair rfl y L (w ∘ π.symm)
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
    rw [← h, AlternatingMap.map_perm, Equiv.Perm.sign_symm, hsign, one_smul,
      pairForm_tails hp hT hTπ (fun h => hg h x) hLp]
  have hprod : ∏ h ∈ T, e h = 1 := by
    simp only [he, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    have : T.filter (· ∈ S) = S.filter (· ∈ T) := by ext; simp [and_comm]
    rw [this]
    have eb : p hb ∈ T ↔ hb ∉ T := by rw [hT (p hb), hp]
    have ek : p hk ∈ T ↔ hk ∉ T := by rw [hT (p hk), hp]
    by_cases b1 : hb ∈ T <;> by_cases k1 : hk ∈ T <;>
      simp [hS, Finset.filter_insert, Finset.filter_singleton, b1, k1, eb, ek, hbk, hbk', hbpk,
        Finset.card_pair hkpb]
  rw [pairForm_congr hp hT w (y' := fun h => e h • y (π h)) (L' := fun h => e h • L (π h))
    (fun h _ => hval h) fun h _ a => by rw [hder h]]
  exact (pairForm_signs hp hT (fun h => by simp only [he]; split_ifs <;> simp) _ _ w).trans
    (by rw [hprod, one_mul]; exact hperm)

end Jacobi.Convergence
