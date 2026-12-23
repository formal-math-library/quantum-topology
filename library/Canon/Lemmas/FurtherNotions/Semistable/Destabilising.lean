/-
The subalgebra of largest degree of a bundle of Lie algebras.
-/
import Canon.Lemmas.FurtherNotions.Semistable.Nilpotent
import Canon.Lemmas.FurtherNotions.Semistable.Orthogonal

/-!
# Destabilising subalgebras

Let a bundle of Lie algebras of degree zero on a curve have a non-degenerate form and a subbundle of
positive degree. The largest subbundle of largest degree is closed under brackets and contains its
orthogonal complement, which acts nilpotently on every bundle on which the Lie algebras act.

## Main results

* `FurtherNotions.Semistable.exists_destabilising`
-/

open AlgebraicSet CurveField Module
open LinearMap (BilinForm)

universe u

namespace FurtherNotions.Semistable

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  [CharZero k] {A V : Type u} [AddCommGroup A] [Module k A] [Module K A] [IsScalarTower k K A]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K A]
  [FiniteDimensional K V] {M : Place k K → Submodule k A} {L : Place k K → Submodule k V}

/-- **The destabilising subalgebra** of a bundle with brackets `γ` and a non-degenerate form `B`,
which acts by `β` on another bundle. -/
theorem exists_destabilising (hM : IsLatticeFamily M) (hdeg : bundleDegree M = 0)
    {B : BilinForm K A} (hB : B.Nondegenerate) (hB' : B.IsRefl)
    (hBM : ∀ x, ∀ a ∈ M x, ∀ b ∈ M x, B a b ∈ x.ring) {γ : A →ₗ[K] A →ₗ[K] A}
    (hγ : ∀ x, ∀ a ∈ M x, ∀ b ∈ M x, γ a b ∈ M x) (hL : IsLatticeFamily L)
    {β : A →ₗ[K] V →ₗ[K] V} (hβ : ∀ x, ∀ a ∈ M x, ∀ v ∈ L x, β a v ∈ L x) {W₀ : Submodule K A}
    (h₀ : 0 < bundleDegree (restrict M W₀)) :
    ∃ q : Submodule K A, 0 < bundleDegree (restrict M q) ∧ (∀ a ∈ q, ∀ b ∈ q, γ a b ∈ q) ∧
      B.orthogonal q ≤ q ∧ ∃ m, (Submodule.map₂ β (B.orthogonal q))^[m] ⊤ = ⊥ := by
  obtain ⟨q, hq⟩ := exists_largest hM 0
  simp only [zero_mul, sub_zero, Int.cast_le, Int.cast_inj] at hq
  let α : ℚ := 1 / (finrank K A + 1)
  have hα : 0 < α := by positivity
  have hα' {r : ℕ} {d : ℤ} (hr : r ≤ finrank K A) (hd : 1 ≤ d) : α * r ≤ d := by
    have h1 : α * r ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      exact (Nat.cast_le.2 hr).trans (by linarith)
    exact h1.trans (mod_cast hd)
  have horth := bundleDegree_le_orthogonal hM hdeg hB hBM
  have hn : bundleDegree (restrict M (B.orthogonal q)) = bundleDegree (restrict M q) :=
    le_antisymm (hq _).1 (horth q)
  refine ⟨q, h₀.trans_le (hq W₀).1, ?_, (hq _).2 hn, ?_⟩
  · let δ : q →ₗ[K] q →ₗ[K] A ⧸ q := (γ.compr₂ q.mkQ).compl₁₂ q.subtype q.subtype
    have hquot (W : Submodule K q) :
        (0 : ℚ) * finrank K (q ⧸ W) ≤ bundleDegree (CurveField.quotient (restrict M q) W) := by
      have h1 := bundleDegree_restrict_add_quotient (hM.restrict q) W
      rw [bundleDegree_restrict_restrict hM] at h1
      have h2 := (hq (W.map q.subtype)).1
      rw [zero_mul]
      exact_mod_cast (by linarith :
        0 ≤ bundleDegree (CurveField.quotient (restrict M q) W))
    have hδ : δ = 0 := eq_zero_of_slopes (hM.restrict q) (hM.restrict q) (hM.quotient q)
      (μ₂ := -α) (fun x a ha b hb ↦ ⟨γ a b, hγ x a ha b hb, rfl⟩) hquot hquot (fun X ↦ by
        rcases eq_or_ne X ⊥ with rfl | hX
        · simp [bundleDegree_restrict_bot]
        have h1 := bundleDegree_restrict_quotient hM q X
        have h2 := hq (X.comap q.mkQ)
        have h3 : bundleDegree (restrict M (X.comap q.mkQ)) ≠ bundleDegree (restrict M q) :=
          fun h ↦ hX <| (Submodule.eq_bot_iff _).2 fun v hv ↦ by
            obtain ⟨v, rfl⟩ := q.mkQ_surjective v
            exact (Submodule.Quotient.mk_eq_zero q).2 (h2.2 h hv)
        have h4 := lt_of_le_of_ne h2.1 h3
        have h5 := hα' (r := finrank K X) (X.finrank_le.trans q.finrank_quotient_le)
          (d := -bundleDegree (restrict (CurveField.quotient M q) X)) (by omega)
        push_cast at h5
        linarith) (by linarith)
    exact fun a ha b hb ↦ (Submodule.Quotient.mk_eq_zero q).1
      (LinearMap.congr_fun (LinearMap.congr_fun hδ ⟨a, ha⟩) ⟨b, hb⟩)
  · let n := B.orthogonal q
    have hN (W : Submodule K n) :
        α * finrank K (n ⧸ W) ≤ bundleDegree (CurveField.quotient (restrict M n) W) := by
      have h1 := bundleDegree_restrict_add_quotient (hM.restrict n) W
      rw [bundleDegree_restrict_restrict hM, hn] at h1
      have h2 := hq (W.map n.subtype)
      rcases h2.1.lt_or_eq with h3 | h3
      · exact hα' (W.finrank_quotient_le.trans n.finrank_le) (by linarith)
      · have h4 := (hq (B.orthogonal (W.map n.subtype))).2
          (le_antisymm (hq _).1 (h3.symm.trans_le (horth _)))
        have h5 : n ≤ W.map n.subtype :=
          (BilinForm.orthogonal_le h4).trans_eq (BilinForm.orthogonal_orthogonal hB hB' _)
        obtain rfl : W = ⊤ := eq_top_iff.2 fun v _ ↦ by
          obtain ⟨w, hw, hwv⟩ := h5 v.2
          exact Subtype.ext hwv ▸ hw
        have : Subsingleton (n ⧸ (⊤ : Submodule K n)) := Submodule.Quotient.subsingleton_iff.2 rfl
        rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
        exact_mod_cast (by linarith : 0 ≤ bundleDegree (CurveField.quotient (restrict M n) ⊤))
    obtain ⟨m, hm⟩ := exists_iterate_eq_bot (hM.restrict n) hL (β := β ∘ₗ n.subtype)
      (fun x a ha v hv ↦ hβ x a ha v hv) hα hN
    have h (S : Submodule K V) :
        Submodule.map₂ (β ∘ₗ n.subtype) ⊤ S = Submodule.map₂ β n S := by
      rw [← Submodule.map₂_map_left, n.map_subtype_top]
    exact ⟨m, by rwa [funext h] at hm⟩

end FurtherNotions.Semistable
