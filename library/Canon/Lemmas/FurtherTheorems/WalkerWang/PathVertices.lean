/-
Strings along paths and the vertex terms of the Walker–Wang model.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.Subsystem
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.FurtherNotions.BoundaryStrings.StringPath

/-!
# Strings along paths and the vertex terms

The operator of a string commutes with the terms of all vertices but its source and its target: at
the vertices that it passes it is zero unless both configurations are admissible, and at the others
it changes neither the labels of the legs nor the state.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.commute_op_vertexProj`
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Behind every point after the start lies a vertex that the path passes. -/
theorem exists_vert_flip_eq {y : Γ.SidePoint K.mid K.corner} (hy : y ∈ C.inner ++ [C.stop])
    (hy0 : y.2.1 = false) : ∃ x ∈ C.start :: C.inner, Γ.vert (Γ.flip y.1) = Γ.vert x.1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have h := List.isChain_iff_getElem.1 C.isChain i (by simpa using hi)
  have hx : (C.start :: (C.inner ++ [C.stop]))[i]'(by simp at hi ⊢; omega) =
      (C.start :: C.inner)[i]'(by simpa using hi) := by
    simp only [← List.cons_append]
    rw [List.getElem_append_left]
  rw [hx] at h
  set y := (C.inner ++ [C.stop])[i]
  set x := (C.start :: C.inner)[i]'(by simpa using hi) with hxdef
  refine ⟨x, List.getElem_mem _, ?_⟩
  have hd : (K.next x).2.1 = false ∧ (K.next x).1 = y.1 := by
    rcases h with h | ⟨d, top, j, k, h, h'⟩
    · exact ⟨h ▸ hy0, congrArg Sigma.fst h.symm⟩
    · exact ⟨h ▸ rfl, (congrArg Sigma.fst h).trans (congrArg Sigma.fst h').symm⟩
  rw [← hd.2, PlaquetteCurves.next, joinPoint_dart_of_mid ((joinPoint_side _).symm.trans hd.1),
    Γ.flip_flip, K.chord_vert]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- At a vertex that it does not pass the path runs along no edge but those at its two ends. -/
theorem edge_ne {d : D} (hd : Γ.vert d ∉ C.vertices) (hs : d ≠ Γ.flip C.start.1)
    (ht : d ≠ C.stop.1) {x : Γ.SidePoint K.mid K.corner} (hx : x ∈ C.stop :: C.start :: C.inner)
    (hx0 : x.2.1 = false) : Γ.edge x.1 ≠ Γ.edge d := by
  have hmem : ∀ x ∈ C.start :: C.inner, Γ.vert x.1 ≠ Γ.vert d := fun x hx h =>
    hd (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, h⟩))
  have hflip : ∀ x ∈ C.inner ++ [C.stop], x.2.1 = false → Γ.flip x.1 ≠ d := fun x hx hx0 h => by
    obtain ⟨y, hy, h'⟩ := C.exists_vert_flip_eq hx hx0
    exact hmem y hy (h'.symm.trans (congrArg Γ.vert h))
  intro he
  rcases (Γ.edge_eq_iff _ _).1 he with h | h
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ht h
    · exact hmem x hx (congrArg Γ.vert h.symm)
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hflip _ (by simp) hx0 h.symm
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hs h
    · exact hflip x (by simp [hx]) hx0 h.symm

variable {C} in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- States at the roots of the vertices of a path are those that two configurations show there. -/
theorem forall_isStateAt_iff {T : FusionTheory M} {b : {dir : E → D // Γ.IsBranching dir}}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {X' X : C.vertices → Σ a b c, T.V a b c} :
    (∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
      T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)) ↔
    (∀ w : C.vertices, localConfig Γ b.1 c' w = stateConfig Γ b.1 w (X' w)) ∧
      ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w) := by
  rw [← forall_and]
  refine forall_congr' fun w => ⟨fun h => ?_, fun h r hr hroot => ?_⟩
  · obtain ⟨r, ⟨hr, hroot⟩, -⟩ := b.2.existsUnique_isRoot K.trivalent w.1
    have h := h r hr hroot
    rwa [isStateAt_iff_localConfig_eq b.2 K.trivalent hroot,
      isStateAt_iff_localConfig_eq b.2 K.trivalent hroot, hr] at h
  · rwa [isStateAt_iff_localConfig_eq b.2 K.trivalent hroot,
      isStateAt_iff_localConfig_eq b.2 K.trivalent hroot, hr]

variable (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- **A string commutes with the vertex terms** away from its source and its target. -/
theorem commute_op_vertexProj (s : M) {v : V} (hs : v ≠ C.source) (ht : v ≠ C.target) :
    Commute (C.op T B b s) (T.vertexProj Γ b v) := by
  have hend : ∀ ψ' ψ, Commute (C.endOp T B b s ψ' ψ) (T.vertexProj Γ b v) := by
    intro ψ' ψ
    refine Commute.map (f := Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_
    ext c' c
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun h => if_congr ?_ rfl rfl)
    obtain ⟨⟨h₁, h₂⟩, h⟩ := ite_ne_right_iff.1 h
    obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h₃, h₄⟩ := forall_isStateAt_iff.1 (ite_ne_right_iff.1 h).1
    rw [isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent,
      isAdmissibleAt_iff_exists_stateConfig b.2 K.trivalent]
    by_cases hv : v ∈ C.vertices
    · exact iff_of_true ⟨_, h₄ ⟨v, hv⟩⟩ ⟨_, h₃ ⟨v, hv⟩⟩
    · have h : localConfig Γ b.1 c' v = localConfig Γ b.1 c v :=
        Prod.ext (funext fun d => h₁ _ fun x => C.edge_ne (by rwa [d.2])
          (fun h => hs (by rw [← d.2, h, C.source_eq])) fun h => ht (by rw [← d.2, h, C.target_eq]))
          (h₂ v hv)
      rw [h]
  rw [op]
  split_ifs
  · exact Commute.sum_left _ _ _ fun ψ _ => hend ψ ψ
  · exact Commute.sum_left _ _ _ fun ψ' _ => Commute.sum_left _ _ _ fun ψ _ => hend ψ' ψ

end FurtherNotions.BoundaryStrings.StringPath
