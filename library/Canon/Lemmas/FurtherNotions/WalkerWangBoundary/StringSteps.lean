/-
The steps of a string with two ends.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringMatrix

/-!
# The steps of a string with two ends

The first visits of a curve are the points before the entry of a later visit, and the product of
the steps along their chords is the product of the matrices of the visits.

## Main results

* `FurtherNotions.WalkerWang.takeWhile_loop`: the points of the first visits.
* `FurtherNotions.WalkerWang.prod_steps_eq_stringTransfer`: the product of their steps.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {p : P} {m : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The points of a curve before the entry of visit number `m` are those of the first `m`
visits. -/
theorem takeWhile_loop (hm : m < L.visitCount p) :
    ((L.loop p).takeWhile fun x => x ≠ L.entryPoint p m) =
      ((List.range m).map (L.entryPoint p)).flatMap L.visitPoints := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hm
  obtain ⟨r, hr⟩ : ∃ r, L.visitPoints (L.entryPoint p m) = L.entryPoint p m :: r := by
    obtain ⟨n, hn⟩ : ∃ n, L.visitLength (L.entryPoint p m) = n + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (L.visitLength_spec (L.entryPoint_side p m)).1).symm⟩
    exact ⟨_, by rw [PlaquetteSystem.visitPoints, hn]; rfl⟩
  have hl : L.loop p = ((List.range m).map (L.entryPoint p)).flatMap L.visitPoints ++
      (L.entryPoint p m :: (r ++ ((List.range k).map fun i =>
        L.entryPoint p (m + (i + 1))).flatMap L.visitPoints)) := by
    rw [L.loop_eq_flatMap, hk, add_assoc, List.range_add, List.range_succ_eq_map]
    simp [List.flatMap_append, hr, Function.comp_def]
  have hnd := L.nodup_loop p
  rw [hl] at hnd ⊢
  rw [List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp), List.append_nil]
  intro x hx
  have := List.disjoint_of_nodup_append hnd hx
  simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro rfl
  exact this List.mem_cons_self

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- If every step acts on the state of its vertex and the junction, the product of the steps of
the first `m` visits is the product of the matrices of these visits. -/
theorem prod_steps_eq_stringTransfer {s : M}
    {f : D ⊕ (D × Bool × Bool) →
      Matrix ((stringVertices L p m → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
        ((stringVertices L p m → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ}
    (hf : ∀ (w : stringVertices L p m) (σ : D ⊕ (D × Bool × Bool)),
      (∀ d, σ = Sum.inl d → Γ.vert d = w) → f σ = liftAt w (T.localStep B Γ b s σ)) :
    (((((List.range m).map (L.entryPoint p)).flatMap L.visitPoints).flatMap fun x =>
      FusionTheory.chordSteps Γ b L x (L.chord x)).map f).reverse.prod =
      stringTransfer B b L p m s := by
  have h : ∀ l : List (Fin m),
      ((((l.map fun i : Fin m => L.entryPoint p i).flatMap L.visitPoints).flatMap fun x =>
        FusionTheory.chordSteps Γ b L x (L.chord x)).map f).reverse.prod =
      ((l.map fun i : Fin m => liftAt
        (⟨_, vert_mem_stringVertices i.isLt⟩ : stringVertices L p m)
        (T.visitMatrix B Γ b L s (L.entryPoint p i))).reverse).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append,
        List.reverse_append, List.prod_append, List.reverse_cons, List.prod_singleton, ih]
      congr 1
      rw [visitMatrix, liftAt_list_prod, List.map_reverse, List.map_map, visitSteps]
      refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ hσ => ?_))
      refine hf _ _ fun d hd => ?_
      obtain ⟨y, hy, hyσ⟩ := List.mem_flatMap.1 hσ
      subst hd
      exact (vert_of_mem_chordSteps hyσ).trans (L.vert_of_mem_visitPoints hy)
  rw [stringTransfer, List.ofFn_eq_map, ← h, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

end FurtherNotions.WalkerWang
