/-
The ends of a string in the configurations of its state.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation

/-!
# The ends of a string in the configurations of its state

An open string is fused into the edges at its two ends. So each configuration of the state that it
makes of an admissible one comes, at an end, from an admissible configuration by fusing the string
into one edge there.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_config_of_op_apply_ne_zero`
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F Q : Type*} [Fintype D] [DecidableEq D]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {c c' : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D} {s : M}

/-- A fusion rule read from the other end of an edge: if `y` occurs in `s x`, then the dual of `x`
occurs in the product of `s` and the dual of `y`. -/
theorem nonempty_V_dual_dual (B : T.Braiding) {x y : M} (h : Nonempty (T.V s x y)) :
    Nonempty (T.V s (T.dual y) (T.dual x)) := by
  rw [← Fintype.card_pos_iff] at h ⊢
  rwa [B.card_V_comm, T.card_V_dual_left, B.card_V_comm, T.card_V_dual_left, B.card_V_comm] at h

/-- Where a string runs along an edge to one of its vertices, the old label of the edge occurs in
the product of the string and the new label, if both are read away from this vertex. -/
theorem nonempty_V_of_junction (B : T.Braiding) {ψ : Σ a b c, T.V a b c}
    (hold : junctionOld (runsAlong Γ b true d) ψ = T.dartLabel Γ c (b.1 (Γ.edge d)))
    (hnew : junctionNew (runsAlong Γ b true d) ψ = T.dartLabel Γ c' (b.1 (Γ.edge d))) :
    Nonempty (T.V ψ.1 (T.dartLabel Γ c' d) (T.dartLabel Γ c d)) := by
  obtain ⟨s, x, y, v⟩ := ψ
  by_cases h : b.1 (Γ.edge d) = d
  · simp only [runsAlong, h, decide_true, Bool.xor_self, junctionOld, junctionNew, cond_false]
      at hold hnew
    exact ⟨hold ▸ hnew ▸ v⟩
  · rw [b.2.dir_edge_eq_flip h, dartLabel_flip] at hold hnew
    simp only [runsAlong, h, decide_false, Bool.xor_false, junctionOld, junctionNew, cond_true]
      at hold hnew
    rw [← T.dual_dual (T.dartLabel Γ c d), ← T.dual_dual (T.dartLabel Γ c' d), ← hold, ← hnew]
    exact nonempty_V_dual_dual B ⟨v⟩

/-- Let two configurations agree at a vertex but for the label of one edge that is no loop, and let
the first be admissible there. Then the second comes from an admissible one by a change of the label
of this edge alone. -/
theorem exists_config_of_agree [DecidableEq V] [DecidableEq E] (hΓ : Γ.IsTrivalent)
    (hd : Γ.vert (Γ.flip d) ≠ Γ.vert d) (hc : T.IsAdmissibleAt Γ b.1 c (Γ.vert d))
    (h : ∀ d', Γ.vert d' = Γ.vert d → d' ≠ d →
      T.dartLabel Γ c' (b.1 (Γ.edge d')) = T.dartLabel Γ c (b.1 (Γ.edge d')))
    (hv : c' (Sum.inr (Γ.vert d)) = c (Sum.inr (Γ.vert d)))
    (hs : Nonempty (T.V s (T.dartLabel Γ c d) (T.dartLabel Γ c' d))) :
    ∃ d' c₀, Γ.vert d' = Γ.vert d ∧ Γ.vert (Γ.flip d') ≠ Γ.vert d ∧
      T.IsAdmissibleAt Γ b.1 c₀ (Γ.vert d) ∧ (∀ x, x ≠ Sum.inl (Γ.edge d') → c' x = c₀ x) ∧
        Nonempty (T.V s (T.dartLabel Γ c₀ d') (T.dartLabel Γ c' d')) := by
  let c₀ := Function.update c' (Sum.inl (Γ.edge d)) (c (Sum.inl (Γ.edge d)))
  have hoff : ∀ x, x ≠ Sum.inl (Γ.edge d) → c₀ x = c' x := fun x hx => Function.update_of_ne hx _ _
  have hlab {c₁ d'} (h : c₀ (Sum.inl (Γ.edge d')) = c₁ (Sum.inl (Γ.edge d'))) :
      T.dartLabel Γ c₀ d' = T.dartLabel Γ c₁ d' := by
    rw [FusionTheory.dartLabel, FusionTheory.dartLabel, h]
  have hself := hlab (Function.update_self (Sum.inl (Γ.edge d)) (c (Sum.inl (Γ.edge d))) c')
  refine ⟨d, c₀, rfl, hd, ?_, fun x hx => (hoff x hx).symm, hself ▸ hs⟩
  have key : localConfig Γ b.1 c₀ (Γ.vert d) = localConfig Γ b.1 c (Γ.vert d) := by
    refine Prod.ext (funext fun ⟨d', hd'⟩ => ?_) ((hoff _ Sum.inr_ne_inl).trans hv)
    change T.dartLabel Γ c₀ (b.1 (Γ.edge d')) = T.dartLabel Γ c (b.1 (Γ.edge d'))
    by_cases he : d' = d
    · subst he
      by_cases h : b.1 (Γ.edge d') = d'
      · rw [h, hself]
      · rw [b.2.dir_edge_eq_flip h, dartLabel_flip, dartLabel_flip, hself]
    · refine (hlab (hoff _ fun h => ?_)).trans (h d' hd' he)
      rw [Sum.inl.injEq, b.2.1, Γ.edge_eq_iff] at h
      obtain rfl | rfl := h
      exacts [he rfl, hd (by rw [Γ.flip_flip, hd'])]
  rw [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ] at hc ⊢
  rwa [key]

/-- **The ends of a string.** Let a string `s` run along an open path between different vertices.
Each configuration of the state that it makes of an admissible one comes from a configuration that
is admissible at the source by fusing `s` into one edge there, and from one that is admissible at
the target by fusing the dual of `s` into one edge there. -/
theorem StringPath.exists_config_of_op_apply_ne_zero [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {B : T.Braiding} {K : PlaquetteCurves Γ Q} (C : StringPath K)
    (hC : C.stop ≠ C.start) (hne : C.source ≠ C.target)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω)
    (h : C.op T B b s Ω c' ≠ 0) :
    (∃ d c₀, Γ.vert d = C.source ∧ Γ.vert (Γ.flip d) ≠ C.source ∧
      T.IsAdmissibleAt Γ b.1 c₀ C.source ∧ (∀ x, x ≠ Sum.inl (Γ.edge d) → c' x = c₀ x) ∧
        Nonempty (T.V s (T.dartLabel Γ c₀ d) (T.dartLabel Γ c' d))) ∧
    ∃ d c₀, Γ.vert d = C.target ∧ Γ.vert (Γ.flip d) ≠ C.target ∧
      T.IsAdmissibleAt Γ b.1 c₀ C.target ∧ (∀ x, x ≠ Sum.inl (Γ.edge d) → c' x = c₀ x) ∧
        Nonempty (T.V (T.dual s) (T.dartLabel Γ c₀ d) (T.dartLabel Γ c' d)) := by
  obtain ⟨hsrc, htgt⟩ := ends_notMem_vertices hC
  rw [C.source_eq, C.target_eq] at hne ⊢
  rw [op_eq_sum_layOp, if_neg hC] at h
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at h
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, hc, hoff, -, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_of_layOp_apply_ne_zero hC h
  have hadm v : T.IsAdmissibleAt Γ b.1 c v := not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)
  have key {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false) {ψ : Σ a b c, T.V a b c}
      (h₁ : T.stringLabel Γ b (x.1, K.sideOfEnd b x) ψ = s)
      (h₂ : T.innerLabel Γ b (x.1, K.sideOfEnd b x) ψ = T.dartLabel Γ c (b.1 (Γ.edge x.1)))
      (h₃ : T.outerLabel Γ b (x.1, K.sideOfEnd b x) ψ = T.dartLabel Γ c' (b.1 (Γ.edge x.1))) :
      Nonempty (T.V s (T.dartLabel Γ c' x.1) (T.dartLabel Γ c x.1)) := by
    obtain ⟨l₁, l₂, l₃⟩ := labels_junction (T := T) (b := b) hx ψ
    exact l₁.symm.trans h₁ ▸ nonempty_V_of_junction B (l₂.symm.trans h₂) (l₃.symm.trans h₃)
  constructor
  · refine exists_config_of_agree K.trivalent (fun h => hsrc ?_) (hadm _) (fun d hd hd' =>
      hoff.1 _ fun x => C.edge_ne (hd ▸ hsrc) hd' fun h => hne (by rw [← hd, h])) (hoff.2 _ hsrc) ?_
    · rw [← h, Γ.flip_flip]
      exact vert_mem_vertices List.mem_cons_self
    · rw [dartLabel_flip, dartLabel_flip]
      exact nonempty_V_dual_dual B (key C.ends_mid.1 h₁ h₂ h₃)
  · refine exists_config_of_agree K.trivalent (fun h => htgt ?_) (hadm _) (fun d hd hd' =>
      hoff.1 _ fun x => C.edge_ne (hd ▸ htgt) (fun h => hne (by rw [← hd, h])) hd')
      (hoff.2 _ htgt) ?_
    · obtain ⟨x, hx, hx'⟩ := C.exists_vert_flip_eq (y := C.stop) (by simp) C.ends_mid.2
      rw [← h, hx']
      exact vert_mem_vertices hx
    · rw [← Fintype.card_pos_iff, T.card_V_dual_left, T.dual_dual, Fintype.card_pos_iff]
      exact key C.ends_mid.2 h₄ h₅ h₆

end FurtherNotions.BoundaryStrings
