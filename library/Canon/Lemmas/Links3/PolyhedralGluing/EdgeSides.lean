import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.Tactic.Linarith

/-!
# The sides on an edge in the boundary

* `Published3.PolyhedralGluing.existsUnique_ne_side`: an edge in the boundary of a gluing of
  polyhedra has two sides that are not glued.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- An edge in the boundary has two sides that are not glued.  When `d` is one of them, then the
other one is met half way round the edge. -/
theorem existsUnique_ne_side {d : D} (hd : G.glue d = d) :
    ∃! e, e ≠ d ∧ G.glue e = e ∧ ∃ s ∈ Subgroup.closure {G.flip, G.glue}, s d = e := by
  set r : Equiv.Perm D := G.glue * G.flip with hr
  have hgg : G.glue * G.glue = 1 := Equiv.ext G.glue_glue
  have hglue : G.glue⁻¹ = G.glue := inv_eq_of_mul_eq_one_left hgg
  have hflip : G.flip⁻¹ = G.flip := inv_eq_of_mul_eq_one_left (Equiv.ext G.flip_flip)
  have h₁ : ∀ n : ℤ, G.glue ((r ^ n) d) = (r ^ (-n)) d := fun n => by
    have h : MulAut.conj G.glue r = r⁻¹ := by
      rw [MulAut.conj_apply, hr, mul_inv_rev, hflip, hglue, ← mul_assoc, hgg, one_mul]
    have := congrArg (fun s : Equiv.Perm D => s d) (map_zpow (MulAut.conj G.glue) r n)
    rwa [h, inv_zpow', MulAut.conj_apply, hglue, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hd] at this
  have h₂ : ∀ n : ℤ, G.flip ((r ^ n) d) = (r ^ (-n - 1)) d := fun n => by
    rw [← neg_add', ← h₁, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hr,
      Equiv.Perm.mul_apply, G.glue_glue]
  have h₃ : ∀ s ∈ Subgroup.closure {G.flip, G.glue}, ∃ n : ℤ, s d = (r ^ n) d := by
    intro s hs
    have step : ∀ g ∈ ({G.flip, G.glue} : Set (Equiv.Perm D)), ∀ n : ℤ,
        ∃ m : ℤ, g ((r ^ n) d) = (r ^ m) d := by
      rintro g (rfl | rfl) n
      exacts [⟨_, h₂ n⟩, ⟨_, h₁ n⟩]
    induction hs using Subgroup.closure_induction_left with
    | one => exact ⟨0, rfl⟩
    | mul_left g hg s _ ih =>
      obtain ⟨n, hn⟩ := ih
      rw [Equiv.Perm.mul_apply, hn]
      exact step g hg n
    | inv_mul_cancel g hg s _ ih =>
      obtain ⟨n, hn⟩ := ih
      have : g⁻¹ = g := by
        obtain rfl | rfl := hg
        exacts [hflip, hglue]
      rw [this, Equiv.Perm.mul_apply, hn]
      exact step g hg n
  have hper₀ : ∀ n : ℤ, (r ^ n) d = d ↔ (MulAction.period r d : ℤ) ∣ n := fun n =>
    MulAction.zpow_smul_eq_iff_period_dvd (g := r) (a := d)
  have hper : ∀ m n : ℤ, (r ^ m) d = (r ^ n) d ↔ (MulAction.period r d : ℤ) ∣ m - n := by
    intro m n
    rw [← hper₀, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
  obtain ⟨k, hk⟩ : Even (MulAction.period r d) := by
    by_contra h
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 h
    refine G.flip_ne ((r ^ (k : ℤ)) d) ?_
    rw [h₂, hper, hk]
    exact ⟨-1, by push_cast; ring⟩
  have hpos : 0 < MulAction.period r d :=
    MulAction.period_pos_of_orderOf_pos (orderOf_pos r) d
  have hrk : r ^ k ∈ Subgroup.closure {G.flip, G.glue} := by
    refine Subgroup.pow_mem _ (Subgroup.mul_mem _ ?_ ?_) k
    exacts [Subgroup.subset_closure (Or.inr rfl), Subgroup.subset_closure (Or.inl rfl)]
  refine ⟨(r ^ (k : ℤ)) d, ⟨fun h => ?_, ?_, r ^ k, hrk, by rw [zpow_natCast]⟩, ?_⟩
  · have := Int.le_of_dvd (by omega) ((hper₀ k).1 h)
    omega
  · rw [h₁, hper, hk]
    exact ⟨-1, by push_cast; ring⟩
  · rintro e ⟨hne, he, s, hs, rfl⟩
    obtain ⟨n, hn⟩ := h₃ s hs
    rw [hn] at hne he ⊢
    rw [h₁, hper, hk] at he
    rw [Ne, hper₀, hk] at hne
    rw [hper, hk]
    obtain ⟨m, hm⟩ := he
    push_cast at hm hne ⊢
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · exact absurd ⟨-j, by linarith⟩ hne
    · exact ⟨-j - 1, by linarith⟩

end Published3.PolyhedralGluing
