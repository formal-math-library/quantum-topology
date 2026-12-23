/-
Finitely many marks of the group of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.FiniteKinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.BareTori

/-!
# Finitely many marks

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein, no two neighbours
Klein.  Its solid pieces are the groups of the hyperbolic vertices.  Every other mark is at the
group of an edge: it is a bare torus, or the class of the fibre of a Seifert vertex.  So there are
finitely many marks up to conjugation.

## Main results

* `UniversalPairing.IsTorusTree.isFiniteAt_marks`: finitely many marks up to conjugation.
-/

open Function SimpleGraph MulAction

namespace UniversalPairing

variable {Γ V : Type} [Group Γ] [MulAction Γ V] {T : SimpleGraph V}

/-- **Finitely many marks up to conjugation.** -/
theorem IsTorusTree.isFiniteAt_marks (hT : IsTorusTree Γ T)
    (hV : ∀ v, IsLatticeVertex Γ T v ∨ (∃ t : Γ, IsSeifertVertex T v t) ∨ IsKleinVertex Γ T v)
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex Γ T v → ¬ IsKleinVertex Γ T w) :
    marks.IsFiniteAt Γ := by
  have := hT.finite_quotient
  obtain ⟨s, hs⟩ := hT.finite_edges
  let E (a b : V) : Subgroup Γ := stabilizer Γ a ⊓ stabilizer Γ b
  refine ⟨(⋃ q : orbitRel.Quotient Γ V, {w | w.IsRigid (stabilizer Γ q.out)}) ∪
    ⋃ e ∈ {e | e ∈ s ∧ T.Adj e.1 e.2}, {w | w.IsAt (E e.1 e.2)}, ?_, fun w => ?_⟩
  · refine (Set.finite_iUnion fun q => finite_isRigid _).union
      ((s.finite_toSet.subset fun e he => he.1).biUnion fun e he => finite_isAt ?_)
    exact (finite_fibres_meets hV hT hKK he.2).subset fun c hc =>
      ⟨(hT.isFibreClass_iff hV hKK).1 hc.1, hc.2⟩
  · -- the marks at an edge
    have key : ∀ {a b}, T.Adj a b → w.IsAt (E a b) → ∃ g : Γ, marks.map (MulAut.conj g) w ∈
        (⋃ q : orbitRel.Quotient Γ V, {w | w.IsRigid (stabilizer Γ q.out)}) ∪
          ⋃ e ∈ {e | e ∈ s ∧ T.Adj e.1 e.2}, {w | w.IsAt (E e.1 e.2)} := fun {a b} hab hw => by
      obtain ⟨g, hg⟩ := hs a b hab
      refine ⟨g, .inr (Set.mem_biUnion ⟨hg, hT.smul_adj g hab⟩ ?_)⟩
      have h := hw.map (MulAut.conj g)
      rwa [Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
        ← stabilizer_smul_eq_stabilizer_map_conj, ← stabilizer_smul_eq_stabilizer_map_conj] at h
    cases w with
    | fibre c hc =>
      obtain ⟨v, t, hv, rfl⟩ := (hT.isFibreClass_iff hV hKK).1 hc
      obtain ⟨_, _, _, _, _, _, _, a, hL, -, -, ha, -⟩ := id hv
      exact key (ha ⟨0, hL.bordered⟩) ⟨t, ⟨hv.smul_eq, hv.smul_eq_of_adj (ha _)⟩, rfl⟩
    | rigid K hK =>
      obtain ⟨v, -, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
      obtain ⟨g, hg⟩ : ∃ g : Γ, g • v = (Quotient.mk (orbitRel Γ V) v).out :=
        orbitRel_apply.1 (Quotient.mk_out v)
      refine ⟨g, .inl (Set.mem_iUnion.2 ⟨Quotient.mk _ v, ?_⟩)⟩
      have h : (Mark.rigid _ hK).IsRigid (stabilizer Γ v) := ⟨hK, rfl⟩
      have h' := h.map (MulAut.conj g)
      rwa [← stabilizer_smul_eq_stabilizer_map_conj, hg] at h'
    | torus P hP =>
      obtain ⟨a, b, hab, rfl⟩ := hT.exists_eq_of_isBareTorus hV hKK hP
      exact key hab rfl

end UniversalPairing
