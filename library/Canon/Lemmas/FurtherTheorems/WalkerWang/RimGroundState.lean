/-
A ground state of the Walker–Wang model on the lattice with a long rim.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimCellulation
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EmptyEnds
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EssentialLoop

/-!
# The ground states on the lattice with a long rim

The plaquette operators of all two-cells, one after another, take the state in which all edges are
empty to a ground state.  It does not vanish if each operator meets an edge that is still empty: the
string on the two-cell fills this edge unless its label is the vacuum, which does nothing.

## Main results

* `FurtherTheorems.WalkerWang.exists_groundState_ne_zero`
* `FurtherTheorems.WalkerWang.Rim.exists_mem_groundSpace_ne_zero`
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P : Type*}
  (S : Γ.PlaquetteSystem P) (b : {dir : E → D // Γ.IsBranching dir})

variable (T) in
/-- The state in which all edges are empty. -/
theorem exists_empty_state : ∃ x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x),
    x ≠ 0 ∧ (∀ v, T.vertexProj Γ b v x = x) ∧ ∀ e, labelPart T b e T.one x = x := by
  have h1 : T.dual T.one = T.one := dual_vacuum T
  let c : (x : E ⊕ V) → T.SiteBasis Γ x := fun
    | Sum.inl _ => ⟨fun _ => T.one, fun _ => h1.symm⟩
    | Sum.inr _ => none
  have hc : ∀ d, T.dartLabel Γ c d = T.one := fun _ => rfl
  refine ⟨EuclideanSpace.single c 1, fun h => ?_, fun v => ?_, fun e => ?_⟩
  · simpa using congrArg (fun x => x c) h
  · have ha : T.IsAdmissibleAt Γ b.1 c v := fun r _ _ => by
      refine ⟨⟨T.one, T.one, T.one, T.unitL T.one⟩, ?_, ?_⟩
      · unfold stateLabels
        split_ifs <;> simp only [hc, h1]
      · exact Fintype.card_eq_one_iff.2 ⟨T.unitL T.one, T.unitL_unique T.one⟩
    refine PiLp.ext fun c' => ?_
    by_cases h : c' = c
    · simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, h, ha]
    · simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, h]
  · refine PiLp.ext fun c' => ?_
    rw [labelPart_apply]
    by_cases h : c' = c
    · rw [h, if_pos (hc _)]
    · simp [h]

/-- A plaquette operator does not kill a state in which the first edge of its two-cell is empty. -/
theorem plaquetteOp_ne_zero {q : P} {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hx : x ≠ 0) (hv : ∀ v, T.vertexProj Γ b v x = x)
    (he : labelPart T b (Γ.edge (S.start q).1) T.one x = x) :
    (ofSystem S).plaquetteOp T B b q x ≠ 0 := by
  have hs : ∀ s, s ≠ T.one →
      labelPart T b (Γ.edge (S.start q).1) T.one ((ofSystem S).loopOp T B b q s x) = 0 := by
    intro s hs
    have h := norm_labelPart_loopOp_le B (L := ofSystem S) (p := q) b (fun y hy hy0 he => by
      obtain ⟨m, rfl⟩ := (ofSystem S).mem_loop_iff_iterate.1 hy
      exact S.once q m 0 hy0 (S.start_mid q) he) s T.one T.one x
    have : IsEmpty (T.V s T.one T.one) := ⟨fun v => hs (T.vacuum_right _ _ v)⟩
    simp only [Bool.cond_self, Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at h
    rw [← he]
    exact norm_le_zero_iff.1 h
  have hD : ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
      ⟨T.one, Finset.mem_univ _⟩).ne'
  intro h0
  have h := congrArg (labelPart T b (Γ.edge (S.start q).1) T.one) h0
  simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, map_smul, map_sum,
    map_zero] at h
  replace h := (smul_eq_zero.1 h).resolve_left (inv_ne_zero hD)
  rw [Fintype.sum_eq_single T.one fun s h => by rw [hs s h, smul_zero],
    loopOp_one_apply B S b q hv, he] at h
  exact hx ((smul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne'))

/-- **Ground states exist.** Let the two-cells be ordered such that no later one runs along the edge
at which an earlier one starts. Then the model has a ground state that does not vanish. -/
theorem exists_groundState_ne_zero {l : List P} (hl : ∀ p, p ∈ l)
    (h : l.Pairwise fun p q => ∀ x ∈ (ofSystem S).loop q, x.2.1 = false →
      Γ.edge x.1 ≠ Γ.edge (S.start p).1) :
    ∃ w ∈ (ofSystem S).groundSpace T B b, w ≠ 0 := by
  obtain ⟨x, hx, hv, he⟩ := exists_empty_state (Γ := Γ) T b
  let w (l : List P) := (l.map fun p => ((ofSystem S).plaquetteOp T B b p).toLinearMap).prod x
  have key : ∀ l : List P, (l.Pairwise fun p q => ∀ x ∈ (ofSystem S).loop q, x.2.1 = false →
      Γ.edge x.1 ≠ Γ.edge (S.start p).1) → w l ≠ 0 ∧ ∀ e, (∀ q ∈ l, ∀ x ∈ (ofSystem S).loop q,
        x.2.1 = false → Γ.edge x.1 ≠ e) → labelPart T b e T.one (w l) = w l := by
    intro l h
    induction l with
    | nil => exact ⟨hx, fun e _ => he e⟩
    | cons q l ih =>
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
      obtain ⟨h₃, h₄⟩ := ih h₂
      have hw : w (q :: l) = (ofSystem S).plaquetteOp T B b q (w l) := rfl
      rw [hw]
      refine ⟨plaquetteOp_ne_zero B S b h₃ (plaquetteOp_list_prod (ofSystem S) l hv).1
        (h₄ _ h₁), fun e he => ?_⟩
      rw [← plaquetteOp_labelPart B b (he q List.mem_cons_self),
        h₄ e fun p hp => he p (List.mem_cons_of_mem _ hp)]
  obtain ⟨h₁, h₂⟩ := plaquetteOp_list_prod (B := B) (ofSystem S) l hv
  refine ⟨w l, ?_, (key l h).1⟩
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe]
  exact ⟨h₁, fun p => h₂ p (hl p)⟩

namespace Rim

/-- Only one square runs along an edge of the rim. -/
theorem eq_of_edge_eq_start (n : ℕ) {j : ZMod (n + 3)} {p : Option (ZMod (n + 3))}
    {x : Side n false} (hx : x ∈ (cells n).loop p) (hx0 : x.2.1 = false)
    (he : (skeleton n).edge x.1 = (skeleton n).edge ((cells n).start (some j)).1) : p = some j := by
  obtain ⟨m, hm⟩ := (cells n).mem_loop_iff_iterate.1 hx
  have hp : label x = some p := (label_eq_of_iterate (Or.inl hm)).trans (label_start p)
  obtain ⟨h₁, h₂⟩ := (by decide +kernel : ∀ x : Point false, x.2.1 = false → edgeOf x.1 = 1 →
    colour x = 0 ∧ rows x = edgeShift x.1) (inRow x) hx0 (congrArg Prod.snd he)
  have he₁ : x.1.1 + (edgeShift (inRow x).1 : ZMod (n + 3)) = j + ((0 : ℤ) : ZMod (n + 3)) :=
    congrArg Prod.fst he
  rw [label, if_pos h₁, h₂, he₁, Int.cast_zero, add_zero] at hp
  exact (Option.some.inj hp).symm

/-- **The long rim.** The model on the lattice with a long rim has a ground state. -/
theorem exists_mem_groundSpace_ne_zero (n : ℕ) {M : Type} [Fintype M] [DecidableEq M]
    (T : FusionTheory M) (B : T.Braiding)
    (b : {dir : ZMod (n + 3) × Fin 3 → Dart n // (skeleton n).IsBranching dir}) :
    ∃ Ω ∈ (cells n).groundSpace T B b, Ω ≠ 0 := by
  let S : (skeleton n).PlaquetteSystem (Option (ZMod (n + 3))) :=
    { cells n with
      once := fun p k m _ _ h => eq_of_edge_eq p ((cells n).mem_loop_iff_iterate.2 ⟨k, rfl⟩)
        ((cells n).mem_loop_iff_iterate.2 ⟨m, rfl⟩) h }
  refine exists_groundState_ne_zero B S b (l := (Finset.univ.toList.map some) ++ [none])
    (fun p => by cases p <;> simp) (List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩)
  · rw [List.pairwise_map]
    refine (Finset.nodup_toList _).imp fun {i j} hij x hx hx0 he => hij ?_
    exact (Option.some.inj (eq_of_edge_eq_start n hx hx0 he)).symm
  · intro p hp q hq x hx hx0 he
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp
    obtain rfl := List.mem_singleton.1 hq
    exact Option.some_ne_none j (eq_of_edge_eq_start n hx hx0 he).symm

end Rim

end FurtherTheorems.WalkerWang
