import Canon.Khovanov.ArcAlgebra.SpringerFibre

/-!
# The Springer fibre as the flags stabilised by a nilpotent endomorphism

A complete flag is stabilised by a nilpotent endomorphism exactly when the endomorphism takes each
member of the flag into the one before.

## Main results

* `Khovanov.SpringerFibre.exists_space_eq_iff`
-/

open Module

namespace Khovanov.SpringerFibre

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **The Springer fibre of a nilpotent endomorphism `z` consists of the complete flags that `z`
stabilises.** -/
theorem exists_space_eq_iff {z : E →ₗ[ℂ] E} (hz : IsNilpotent z) (V : ℕ → Submodule ℂ E) :
    (∃ F : SpringerFibre z, SpringerFlag.space F = V) ↔
      (∀ i, finrank ℂ (V i) = min i (finrank ℂ E)) ∧ Monotone V ∧ ∀ i, (V i).map z ≤ V i := by
  refine ⟨?_, fun ⟨hd, hm, hV⟩ => ⟨⟨V, hd, hm, fun i => ?_⟩, rfl⟩⟩
  · rintro ⟨F, rfl⟩
    exact ⟨SpringerFlag.finrank_space F, SpringerFlag.monotone_space F, fun i =>
      (Submodule.map_mono (SpringerFlag.monotone_space F i.le_succ)).trans
        (SpringerFlag.map_space_succ_le F i)⟩
  rintro _ ⟨v, hv, rfl⟩
  by_contra hzv
  have hsup : V i ⊔ ℂ ∙ z v = V (i + 1) := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (hm i.le_succ)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (hV _ ⟨v, hv, rfl⟩))) ?_
    have hlt : finrank ℂ (V i) < finrank ℂ ↥(V i ⊔ ℂ ∙ z v) := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le_sup_left fun h => hzv (h (le_sup_right (a := V i)
        (Submodule.mem_span_singleton_self _))))
    rw [hd] at hlt ⊢
    omega
  obtain ⟨a, ha, y, hy, hv'⟩ := Submodule.mem_sup.1 (hsup ▸ hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  obtain ⟨n, hn⟩ := hz
  have key (m : ℕ) : v - c ^ m • (z ^ m) v ∈ V i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h : v - c ^ (m + 1) • (z ^ (m + 1)) v = a + c • z (v - c ^ m • (z ^ m) v) := by
        rw [map_sub, map_smul, smul_sub, smul_smul, ← pow_succ', ← Module.End.mul_apply, ← pow_succ',
          ← add_sub_assoc, hv']
      exact h ▸ add_mem ha ((V i).smul_mem c (hV i ⟨_, ih, rfl⟩))
  refine hzv (hV i ⟨v, ?_, rfl⟩)
  simpa [hn] using key n

end Khovanov.SpringerFibre
