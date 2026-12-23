/-
The chains on the discs of the dual spine in coordinates.
-/
import Canon.Lemmas.Links2.TwistedSpine.Sheets
import Canon.Published2.TwistedSpine.Boundary

/-!
# The chains on the discs of the dual spine

A chain on the discs is given by its coefficients at one sheet of each edge of the triangulation,
and these are arbitrary.

* `Published2.TwistedSpine.edgeChainsEquiv`: the chains on the discs are the families of vectors,
  one in the fibre over a chosen sheet for each edge. -/

universe u v w

open Equiv TuraevViro

noncomputable section

namespace Published2.TwistedSpine

/-- A property invariant under a permutation holds on a whole cycle. -/
theorem iff_of_sameCycle {α : Type*} {p : Perm α} {P : α → Prop} (h : ∀ x, P (p x) ↔ P x)
    {x y : α} (hxy : p.SameCycle x y) : P x ↔ P y := by
  have hnat (n : ℕ) (z : α) : P ((p ^ n) z) ↔ P z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]
  obtain ⟨i, rfl⟩ := hxy
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact (hnat n x).symm
  · rw [← hnat n ((p ^ (-(n : ℤ))) x), ← zpow_natCast, ← Perm.mul_apply, ← zpow_add,
      add_neg_cancel, zpow_zero, Perm.one_apply]

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)]

section Transport

variable {A : ∀ f : T.Face, V (T.side (f, false)).1 ≃ₗ[R] V (T.side (f, true)).1}
  {Y : ∀ t, Fin 4 → Fin 4 → V t} (hY : Y ∈ edgeChains A)
include hY

/-- A coefficient vanishes together with the one at the next sheet. -/
theorem edgeChain_next_eq_zero_iff (s : Sheet T) :
    Y s.next.1.1 s.next.1.2.1 s.next.1.2.2 = 0 ↔ Y s.1.1 s.1.2.1 s.1.2.2 = 0 := by
  have key (s : Sheet T) (f : T.Face) (h : (s.1.1, s.1.2.2) = T.side (f, false)) :
      Y s.next.1.1 s.next.1.2.1 s.next.1.2.2 = 0 ↔ Y s.1.1 s.1.2.1 s.1.2.2 = 0 := by
    rw [Sheet.next_of_side h]
    obtain ⟨⟨t, b, d⟩, hbd⟩ := s
    obtain ⟨rfl, rfl⟩ : (T.side (f, false)).1 = t ∧ (T.side (f, false)).2 = d := by simp [← h]
    rw [hY.2.2 f b hbd]
    exact (A f).map_eq_zero_iff
  have hrev (s : Sheet T) : Y (reverseSheet T s).1.1 (reverseSheet T s).1.2.1
      (reverseSheet T s).1.2.2 = 0 ↔ Y s.1.1 s.1.2.1 s.1.2.2 = 0 := by
    show Y s.1.1 s.1.2.2 s.1.2.1 = 0 ↔ _
    rw [hY.2.1, neg_eq_zero]
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (s.1.1, s.1.2.2)
  cases i
  · exact key s f hf.symm
  · have := key (reverseSheet T s.next) f (by
      show T.neighbourSide s.1.1 s.1.2.2 = _
      rw [← T.neighbourSide_side_true, hf])
    rw [s.next_reverse_next, hrev, hrev] at this
    exact this.symm

/-- A chain that vanishes at one sheet of an edge vanishes at all its sheets. -/
theorem edgeChain_eq_zero_of_edge_eq {s u : Sheet T} (h : s.edge = u.edge)
    (hs : Y s.1.1 s.1.2.1 s.1.2.2 = 0) : Y u.1.1 u.1.2.1 u.1.2.2 = 0 := by
  have key (u : Sheet T) (h : (nextSheet T).SameCycle s u) : Y u.1.1 u.1.2.1 u.1.2.2 = 0 :=
    (iff_of_sameCycle (P := fun s => Y s.1.1 s.1.2.1 s.1.2.2 = 0)
      (edgeChain_next_eq_zero_iff hY) h).1 hs
  rcases Sheet.sameCycle_of_edge_eq h with h | h
  · exact key u h
  · rw [hY.2.1, neg_eq_zero]
    exact key _ h

open scoped Classical in
/-- The part of a chain on the disc across one edge. -/
theorem edgePart_mem (e : T.Edge) :
    (fun t b d => if h : b ≠ d then if Sheet.edge ⟨(t, b, d), h⟩ = e then Y t b d else 0 else 0) ∈
      edgeChains A := by
  refine ⟨fun t b => dif_neg fun h => h rfl, fun t b d => ?_, fun f b hb => ?_⟩
  · by_cases h : b = d
    · simp [h]
    · have he : Sheet.edge ⟨(t, d, b), Ne.symm h⟩ = Sheet.edge ⟨(t, b, d), h⟩ :=
        congrArg (T.edge t) (Sheet.tetEdge_reverse ⟨(t, b, d), h⟩)
      simp only [dif_pos (Ne.symm h : d ≠ b), dif_pos (h : b ≠ d), he]
      split_ifs
      · exact hY.2.1 t b d
      · exact neg_zero.symm
  · have hb' : (T.side (f, true)).2 ≠ T.perm f b := by
      rw [← T.perm_apex]
      exact fun h => hb ((T.perm f).injective h).symm
    let s : Sheet T := ⟨((T.side (f, false)).1, b, (T.side (f, false)).2), hb⟩
    have he : Sheet.edge ⟨((T.side (f, true)).1, (T.side (f, true)).2, T.perm f b), hb'⟩ =
        Sheet.edge s :=
      (congrArg Sheet.edge (Subtype.ext (Sheet.next_of_side (s := s) rfl).symm)).trans
        (Sheet.edge_next_of_side rfl)
    simp only
    rw [dif_pos hb', dif_pos hb, he]
    split_ifs
    · exact hY.2.2 f b hb
    · exact (map_zero _).symm

end Transport

variable (A : Coefficients T R V)

/-- The chains on the discs are the families of vectors, one in the fibre over a chosen sheet `r e`
for each edge `e`. -/
def edgeChainsEquiv (r : T.Edge → Sheet T) (hr : ∀ e, (r e).edge = e) :
    edgeChains A.transport ≃ₗ[R] ∀ e, V (r e).1.1 :=
  .ofBijective
    { toFun Y e := Y.1 (r e).1.1 (r e).1.2.1 (r e).1.2.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } <| by
    classical
    refine ⟨(injective_iff_map_eq_zero _).2 fun Y hY => Subtype.ext ?_, fun v => ?_⟩
    · funext t b d
      by_cases h : b = d
      · rw [h, Y.2.1]; rfl
      · exact edgeChain_eq_zero_of_edge_eq Y.2 (u := ⟨(t, b, d), h⟩) (hr _) (congrFun hY _)
    · choose Y hY hv using fun e => A.exists_edgeChain (r e).1.1 _ _ (r e).2 (v e)
      refine ⟨∑ e, ⟨_, edgePart_mem (hY e) e⟩, funext fun e => ?_⟩
      show (∑ e, (⟨_, edgePart_mem (hY e) e⟩ : edgeChains A.transport)).1 _ _ _ = v e
      rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_eq_single e]
      · exact (dif_pos (r e).2).trans ((if_pos (hr e)).trans (hv e))
      · exact fun e' _ he => (dif_pos (r e).2).trans (if_neg fun h => he ((hr e).symm.trans h).symm)
      · exact fun h => absurd (Finset.mem_univ e) h

end Published2.TwistedSpine
