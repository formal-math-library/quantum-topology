/-
Finitely many framed tori up to conjugation.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses

/-!
# Finitely many framed tori

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein, no two neighbours
Klein.  The two classes of a framed torus have members in the group of one edge, and there are
finitely many such classes at an edge.  So there are finitely many framed tori up to conjugation.

## Main results

* `UniversalPairing.exists_finite_isTorusMarking`
-/

open Function SimpleGraph MulAction

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}

/-- A class meets the group of an edge when its translate meets that of the translate. -/
theorem PowerClass.Meets.smul_edge {c : PowerClass X} {v w : V}
    (h : c.Meets (stabilizer X v ⊓ stabilizer X w)) (g : X) :
    (g • c).Meets (stabilizer X (g • v) ⊓ stabilizer X (g • w)) := by
  obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := h
  refine ⟨g * k * g⁻¹, ⟨?_, ?_⟩, rfl⟩ <;>
    simp [mul_smul, mem_stabilizer_iff.1 h1, mem_stabilizer_iff.1 h2]

/-- **There are finitely many framed tori up to conjugation.** -/
theorem exists_finite_isTorusMarking (hT : IsTorusTree X T)
    (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
    {C : Set (PowerClass X)} (hC : ∀ c ∈ C, ∃ v t, IsSeifertVertex T v t ∧ c = PowerClass.mk t)
    (hCs : ∀ (g : X), ∀ c ∈ C, g • c ∈ C) (a b : ℤ) :
    ∃ F : Set (Multiplicative (ℤ × ℤ) →* X), F.Finite ∧ ∀ τ, IsTorusMarking C τ a b →
      ∃ g : X, (MulAut.conj g).toMonoidHom.comp τ ∈ F := by
  rcases eq_or_ne b 0 with rfl | hb
  · refine ⟨∅, Set.finite_empty, fun τ hτ => (?_ : False).elim⟩
    have h : τ (.ofAdd (a, 0)) = τ (.ofAdd (1, 0)) ^ a := by
      rw [IsTorusMarking.map_ofAdd, zpow_zero, mul_one]
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨v, t, hv, e⟩ := hC _ hτ.right
      exact hT.mk_ne_mk_one hv.ne_one (by rw [← e, h, zpow_zero])
    · exact hτ.ne (by rw [h, PowerClass.mk_zpow _ ha])
  obtain ⟨s, hs⟩ := hT.finite_edges
  let D : V × V → Set (PowerClass X) := fun e =>
    {c | c ∈ C ∧ c.Meets (stabilizer X e.1 ⊓ stabilizer X e.2)}
  refine ⟨⋃ e ∈ {e | e ∈ s ∧ T.Adj e.1 e.2}, ⋃ c ∈ D e, ⋃ d ∈ D e, {τ | IsTorusMarking C τ a b ∧
    PowerClass.mk (τ (.ofAdd (1, 0))) = c ∧ PowerClass.mk (τ (.ofAdd (a, b))) = d}, ?_, ?_⟩
  · refine (s.finite_toSet.subset fun e he => he.1).biUnion fun e he => ?_
    have hD : (D e).Finite := (finite_fibres_meets hV hT hKK he.2).subset fun c hc =>
      ⟨hC c hc.1, hc.2⟩
    exact hD.biUnion fun c _ => hD.biUnion fun d _ => IsTorusMarking.finite hb c d
  · intro τ hτ
    obtain ⟨v, t, hv, e⟩ := hC _ hτ.left
    obtain ⟨w, t', hw, e'⟩ := hC _ hτ.right
    obtain ⟨p, q, hpq, h1, h2⟩ := exists_adj_meets_of_commute hV hT hv hw
      (fun h => hτ.ne (e.trans (h.trans e'.symm))) e e' ((Commute.all _ _).map τ)
    obtain ⟨g, hg⟩ := hs p q hpq
    refine ⟨g, Set.mem_biUnion (x := (g • p, g • q)) ⟨hg, hT.smul_adj g hpq⟩
      (Set.mem_biUnion ⟨hCs g _ hτ.left, e ▸ h1.smul_edge g⟩
        (Set.mem_biUnion ⟨hCs g _ hτ.right, e' ▸ h2.smul_edge g⟩ ⟨?_, rfl, rfl⟩))⟩
    refine (isTorusMarking_equiv_comp_iff (MulAut.conj g)).2 ?_
    convert hτ using 1
    exact Set.ext fun c => ⟨fun h => inv_smul_smul g c ▸ hCs g⁻¹ (g • c) h, hCs g c⟩

end UniversalPairing
