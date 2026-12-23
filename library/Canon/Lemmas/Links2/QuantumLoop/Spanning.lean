import Canon.Lemmas.Links2.QuantumLoop.CartanPart
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# The triangular products in a quantum loop algebra

## Main statements

* `Published2.QuantumLoop.adjoin_union_le`: if the products of two generators can be reordered, then
  so can all products.
* `Published2.QuantumLoop.adjoin_mul_eq_top`: the triangular products span the quantum loop algebra.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.QuantumLoop

/-- **Reordering.**  If the products of a generator in `Y` with a generator in `X` can be reordered,
then so can all products of such generators. -/
theorem adjoin_union_le {A : Type*} [Ring A] [Algebra ℂ A] {X Y : Set A}
    (h : ∀ y ∈ Y, ∀ x ∈ X, y * x ∈
      Submodule.span ℂ (insert 1 X) * Subalgebra.toSubmodule (Algebra.adjoin ℂ Y)) :
    Subalgebra.toSubmodule (Algebra.adjoin ℂ (X ∪ Y)) ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℂ X) *
        Subalgebra.toSubmodule (Algebra.adjoin ℂ Y) := by
  set S := Subalgebra.toSubmodule (Algebra.adjoin ℂ X) with hS
  set T := Subalgebra.toSubmodule (Algebra.adjoin ℂ Y) with hT
  set V := Submodule.span ℂ (insert 1 X)
  have hTT : T * T = T := (Algebra.adjoin ℂ Y).isIdempotentElem_toSubmodule
  have hSS : S * S = S := (Algebra.adjoin ℂ X).isIdempotentElem_toSubmodule
  have h1T : (1 : A) ∈ T := one_mem (Algebra.adjoin ℂ Y)
  have h1S : (1 : A) ∈ S := one_mem (Algebra.adjoin ℂ X)
  have hV : V ≤ S := Submodule.span_le.2 (Set.insert_subset h1S Algebra.subset_adjoin)
  -- if `a W ≤ W T` and `b W ≤ W T`, then `a b W ≤ W T`
  have key : ∀ {W : Submodule ℂ A} {a b : A}, (∀ v ∈ W, a * v ∈ W * T) → (∀ v ∈ W, b * v ∈ W * T) →
      ∀ v ∈ W, a * b * v ∈ W * T := fun {W a b} ha hb v hv => by
    rw [mul_assoc]
    refine Submodule.mul_induction_on (hb v hv) (fun w hw t ht => ?_) fun _ _ hu hv => ?_
    · rw [← mul_assoc, ← hTT, ← mul_assoc]
      exact Submodule.mul_mem_mul (ha w hw) ht
    · rw [mul_add]
      exact add_mem hu hv
  have hTV : ∀ a ∈ T, ∀ v ∈ V, a * v ∈ V * T := by
    intro a ha
    rw [hT, Subalgebra.mem_toSubmodule] at ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · rw [mul_one, ← one_mul y]
          exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_insert _ _))
            (Algebra.subset_adjoin hy)
        · exact h y hy x hx
      | zero => rw [mul_zero]; exact zero_mem _
      | add _ _ _ _ hu hv => rw [mul_add]; exact add_mem hu hv
      | smul c _ _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv
    | algebraMap c =>
      intro v hv
      rw [← Algebra.smul_def, ← mul_one v]
      exact Submodule.smul_mem _ c (Submodule.mul_mem_mul hv h1T)
    | add a b _ _ ha hb => intro v hv; rw [add_mul]; exact add_mem (ha v hv) (hb v hv)
    | mul a b _ _ ha hb => exact key ha hb
  have hTS : T * S ≤ S * T := by
    have hb : ∀ b ∈ S, ∀ a ∈ T, a * b ∈ S * T := by
      intro b hb
      rw [hS, Subalgebra.mem_toSubmodule] at hb
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        exact fun a ha => mul_le_mul' hV le_rfl
          (hTV a ha x (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
      | algebraMap c =>
        intro a ha
        rw [← Algebra.commutes]
        exact Submodule.mul_mem_mul (Subalgebra.algebraMap_mem (Algebra.adjoin ℂ X) c) ha
      | add b c _ _ hb hc => intro a ha; rw [mul_add]; exact add_mem (hb a ha) (hc a ha)
      | mul b c _ _ hb hc =>
        intro a ha
        rw [← mul_assoc]
        refine Submodule.mul_induction_on (hb a ha) (fun w hw t ht => ?_) fun _ _ hu hv => ?_
        · rw [mul_assoc, ← hSS, mul_assoc]
          exact Submodule.mul_mem_mul hw (hc t ht)
        · rw [add_mul]
          exact add_mem hu hv
    exact Submodule.mul_le.2 fun a ha b hb' => hb b hb' a ha
  intro u hu
  rw [Subalgebra.mem_toSubmodule] at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with hu | hu
    · rw [← mul_one u]
      exact Submodule.mul_mem_mul (Algebra.subset_adjoin hu) h1T
    · rw [← one_mul u]
      exact Submodule.mul_mem_mul h1S (Algebra.subset_adjoin hu)
  | algebraMap c =>
    rw [← mul_one (algebraMap _ _ c)]
    exact Submodule.mul_mem_mul (Subalgebra.algebraMap_mem _ c) h1T
  | add _ _ _ _ hu hv => exact add_mem hu hv
  | mul u v _ _ hu hv =>
    have h4 : S * T * (S * T) ≤ S * T := calc
      S * T * (S * T) = S * (T * S) * T := by simp only [mul_assoc]
      _ ≤ S * (S * T) * T := mul_le_mul' (mul_le_mul' le_rfl hTS) le_rfl
      _ = S * T := by rw [← mul_assoc, hSS, mul_assoc, hTT]
    exact h4 (Submodule.mul_mem_mul hu hv)


variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The products of a current with a `k_i^{±1}`, in either order, are proportional. -/
theorem exists_smul_mul_k (s t : ℤˣ) (i j : I) (r : ℤ) : ∃ c : ℂˣ,
    toLoop C q (x C q s j r) * toLoop C q (k C q t i) =
      (c : ℂ) • (toLoop C q (k C q t i) * toLoop C q (x C q s j r)) := by
  have h := Loop.kgen_mul_xgen (C := C) (q := q) s i j r
  set c := qPow C q i ^ ((s : ℤ) * C.cartan i j)
  rcases Int.units_eq_one_or t with rfl | rfl
  · refine ⟨c⁻¹, ?_⟩
    rw [Loop.toLoop_k, Units.val_one, zpow_one, ← Loop.xgen, h, smul_smul, Units.inv_mul, one_smul]
  · refine ⟨c, ?_⟩
    rw [Loop.toLoop_k, Units.val_neg, Units.val_one, zpow_neg_one, ← Loop.xgen,
      Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, mul_assoc, ← mul_smul_comm, ← h,
      Units.inv_mul_cancel_left]


/-- **The triangular products**, of a polynomial in the `x^-_{i,r}`, one in the `k_i^{±1}` and the
`h_{i,r}`, and one in the `x^+_{i,r}`, span the quantum loop algebra. -/
theorem adjoin_mul_eq_top :
    Subalgebra.toSubmodule
        (Algebra.adjoin ℂ (Set.range fun p : I × ℤ => toLoop C q (x C q (-1) p.1 p.2))) *
      (Subalgebra.toSubmodule (cartanAll C q) * Subalgebra.toSubmodule
        (Algebra.adjoin ℂ (Set.range fun p : I × ℤ => toLoop C q (x C q 1 p.1 p.2)))) = ⊤ := by
  have hX : ∀ {A B : Set (QuantumLoop C q)} {a b : QuantumLoop C q}, a ∈ insert 1 A →
      b ∈ Algebra.adjoin ℂ B → a * b ∈
        Submodule.span ℂ (insert 1 A) * Subalgebra.toSubmodule (Algebra.adjoin ℂ B) :=
    fun ha hb => Submodule.mul_mem_mul (Submodule.subset_span ha) hb
  have hc : ∀ (s : ℤˣ) (i j : I) (r : {r : ℤ // r ≠ 0}) (l : ℤ), ∃ c : ℂ,
      toLoop C q (h C q i r) * toLoop C q (x C q s j l) =
        toLoop C q (x C q s j l) * toLoop C q (h C q i r) + c • toLoop C q (x C q s j (r + l)) :=
    fun s i j r l => by
      have h := Loop.hgen_commutator_xgen (C := C) (q := q) s i j r l
      rw [Loop.hgen_of_ne i r.2, sub_eq_iff_eq_add'] at h
      exact ⟨_, h⟩
  refine eq_top_iff.2 (le_trans (le_trans ?_ (adjoin_union_le ?_))
    (mul_le_mul' le_rfl (adjoin_union_le ?_)))
  · rw [← Algebra.top_toSubmodule, ← Loop.adjoin_generators]
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨s, i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨i, h⟩)
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact Algebra.subset_adjoin (.inr (.inr ⟨(i, r), rfl⟩))
      · exact Algebra.subset_adjoin (.inl ⟨(i, r), rfl⟩)
    · by_cases hr : r = 0
      · rw [hr, Loop.hgen_zero]
        exact zero_mem _
      · rw [Loop.hgen_of_ne i hr]
        exact Algebra.subset_adjoin (.inr (.inl (.inr ⟨(i, ⟨r, hr⟩), rfl⟩)))
    · rcases h with rfl | rfl
      · exact Algebra.subset_adjoin (.inr (.inl (.inl ⟨(1, i), by simp [Loop.toLoop_k]⟩)))
      · exact Algebra.subset_adjoin (.inr (.inl (.inl ⟨(-1, i), by simp [Loop.toLoop_k]⟩)))
  · rintro _ ((⟨⟨t, j⟩, rfl⟩ | ⟨⟨j, l⟩, rfl⟩) | ⟨⟨j, l⟩, rfl⟩) _ ⟨⟨i, r⟩, rfl⟩
    · obtain ⟨c, hc⟩ := exists_smul_mul_k (C := C) (q := q) (-1) t j i r
      refine (Submodule.smul_mem_iff _ c.ne_zero).1 ?_
      dsimp only
      rw [← hc]
      exact hX (.inr ⟨(i, r), rfl⟩) (Algebra.subset_adjoin (.inl (.inl ⟨(t, j), rfl⟩)))
    · obtain ⟨c, hc⟩ := hc (-1) j i l r
      dsimp only
      rw [hc]
      refine add_mem (hX (.inr ⟨(i, r), rfl⟩)
        (Algebra.subset_adjoin (.inl (.inr ⟨(j, l), rfl⟩)))) ?_
      rw [← mul_one (toLoop C q (x C q (-1) i _))]
      exact Submodule.smul_mem _ _ (hX (.inr ⟨(i, _), rfl⟩) (one_mem _))
    · have h : toLoop C q (x C q 1 j l) * toLoop C q (x C q (-1) i r) -
          toLoop C q (x C q (-1) i r) * toLoop C q (x C q 1 j l) ∈ cartanAll C q := by
        by_cases hij : j = i
        · subst hij
          have h := Loop.xgen_commutator (C := C) (q := q) j l r
          rw [Loop.xgen, Loop.xgen] at h
          rw [h]
          exact Subalgebra.smul_mem _
            (sub_mem (phi_mem_cartanAll _ _ _) (phi_mem_cartanAll _ _ _)) _
        · have h := (Loop.xgen_commute_of_ne (C := C) (q := q) hij l r).eq
          rw [Loop.xgen, Loop.xgen] at h
          rw [h, sub_self]
          exact zero_mem _
      dsimp only
      rw [← sub_add_cancel (toLoop C q (x C q 1 j l) * toLoop C q (x C q (-1) i r))
        (toLoop C q (x C q (-1) i r) * toLoop C q (x C q 1 j l))]
      refine add_mem ?_ (hX (.inr ⟨(i, r), rfl⟩) (Algebra.subset_adjoin (.inr ⟨(j, l), rfl⟩)))
      rw [← one_mul (_ - _)]
      exact hX (.inl rfl) (Algebra.adjoin_mono Set.subset_union_left h)
  · rintro _ ⟨⟨i, r⟩, rfl⟩ _ (⟨⟨t, j⟩, rfl⟩ | ⟨⟨j, l⟩, rfl⟩)
    · obtain ⟨c, hc⟩ := exists_smul_mul_k (C := C) (q := q) 1 t j i r
      dsimp only
      rw [hc]
      exact Submodule.smul_mem _ _ (hX (.inr (.inl ⟨(t, j), rfl⟩))
        (Algebra.subset_adjoin ⟨(i, r), rfl⟩))
    · obtain ⟨c, hc⟩ := hc 1 j i l r
      dsimp only
      rw [← sub_eq_iff_eq_add.2 hc]
      refine sub_mem (hX (.inr (.inr ⟨(j, l), rfl⟩)) (Algebra.subset_adjoin ⟨(i, r), rfl⟩)) ?_
      rw [← one_mul (toLoop C q (x C q 1 i _))]
      exact Submodule.smul_mem _ _ (hX (.inl rfl) (Algebra.subset_adjoin ⟨(i, _), rfl⟩))

end Published2.QuantumLoop
