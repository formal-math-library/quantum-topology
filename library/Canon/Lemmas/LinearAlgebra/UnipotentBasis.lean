/-
A basis in which a monoid of unipotent endomorphisms is unitriangular.
-/
import Canon.Lemmas.LinearAlgebra.UnipotentMonoid
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Unitriangular bases

A monoid of unipotent endomorphisms of a finite-dimensional vector space over an algebraically
closed field is upper unitriangular in some basis: the fixed vector of Kolchin's theorem is the
first one, and the others come from the quotient by its span.

## Main results

* `Module.End.exists_basis_of_forall_isNilpotent`
-/

noncomputable section

namespace Module.End

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- **Kolchin's theorem**: a monoid of unipotent endomorphisms is upper unitriangular in some
basis. -/
theorem exists_basis_of_forall_isNilpotent {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hn : finrank k V = n) (S : Submonoid (Module.End k V))
    (hS : ∀ s ∈ S, IsNilpotent (s - 1)) :
    ∃ b : Basis (Fin n) k V, ∀ s ∈ S, ∀ i j, j ≤ i →
      b.repr (s (b j)) i = if i = j then 1 else 0 := by
  induction n generalizing V with
  | zero => exact ⟨finBasisOfFinrankEq k V hn, fun s _ i => i.elim0⟩
  | succ n ih =>
    have : Nontrivial V := nontrivial_of_finrank_eq_succ hn
    obtain ⟨v, -, hv, hvS⟩ := exists_ne_zero_forall_eq_self_of_isNilpotent S hS ⊤ top_ne_bot
      fun _ _ _ _ => trivial
    let W := Submodule.span k {v}
    have hW : ∀ s ∈ S, ∀ w ∈ W, s w = w := fun s hs w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [map_smul, hvS s hs]
    -- the endomorphisms of the quotient
    let T : Submonoid (Module.End k (V ⧸ W)) :=
      { carrier := {t | ∃ s ∈ S, t ∘ₗ W.mkQ = W.mkQ ∘ₗ s}
        one_mem' := ⟨1, S.one_mem, rfl⟩
        mul_mem' := by
          rintro t t' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
          refine ⟨s * s', S.mul_mem hs hs', LinearMap.ext fun x => ?_⟩
          exact (congrArg t (LinearMap.congr_fun h' x)).trans (LinearMap.congr_fun h (s' x)) }
    have hT : ∀ t ∈ T, IsNilpotent (t - 1) := by
      rintro t ⟨s, hs, h⟩
      obtain ⟨m, hm⟩ := hS s hs
      have key : ∀ (m : ℕ) (x : V), ((t - 1) ^ m) (W.mkQ x) = W.mkQ (((s - 1) ^ m) x) := by
        intro m
        induction m with
        | zero => exact fun _ => rfl
        | succ m ihm =>
          intro x
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ihm]
          refine congrArg _ ?_
          rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
          exact congrArg (· - _) (LinearMap.congr_fun h x)
      refine ⟨m, LinearMap.ext fun y => ?_⟩
      obtain ⟨x, rfl⟩ := W.mkQ_surjective y
      rw [key, hm, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    have hq : finrank k (V ⧸ W) = n := by
      have := W.finrank_quotient_add_finrank
      rw [hn, finrank_span_singleton hv] at this
      omega
    obtain ⟨bQ, hbQ⟩ := ih hq T hT
    let bW : Basis (Fin 1) k W := finBasisOfFinrankEq k W (finrank_span_singleton hv)
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    refine ⟨(bW.sumQuot bQ).reindex e, fun s hs i j hij => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Basis.repr_reindex_apply, Basis.reindex_apply, e.symm_apply_apply,
      e.injective.eq_iff]
    rcases j with j | j
    · rw [Basis.sumQuot_inl, hW s hs _ (bW j).2, ← Basis.sumQuot_inl bW bQ, Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    · rcases i with i | i
      · exact absurd hij (by simp [e, Fin.le_def])
      · rw [Basis.sumQuot_repr_inr]
        have hWW : W ≤ W.comap s := fun w hw => Submodule.mem_comap.2 ((hW s hs w hw).symm ▸ hw)
        have hij' : j ≤ i := by
          have h : 1 + (j : ℕ) ≤ 1 + i := hij
          exact Fin.le_def.2 (by omega)
        refine Eq.trans ?_ ((hbQ (W.mapQ W s hWW) ⟨s, hs, rfl⟩ i j hij').trans
          (if_congr Sum.inr_injective.eq_iff.symm rfl rfl))
        rw [← Basis.sumQuot_inr bW bQ j]
        rfl

end Module.End

end
