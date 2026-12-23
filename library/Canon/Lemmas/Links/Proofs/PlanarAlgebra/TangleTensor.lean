/-
Two definitions of the tensor of a labelled planar tangle.
-/
import Canon.Lemmas.PlanarAlgebra.TangleEval
import Canon.Published.PlanarAlgebra.TangleTensor

/-!
# The tensor of a labelled planar tangle

Let every label of a planar tangle stand for a tensor.  One definition of the tensor of the tangle
lets its slices act on the module that is free on the words in the indices, a cup by inserting a
pair of equal letters and a cap by contracting one.  The other sums over the states of the tangle.
They give the same matrix to every tangle.
-/

namespace Published.Links.TangleTensor

open PlanarAlgebraB PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}
  (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The entries of the tensor of a slice are the coefficients of its operator on words. -/
theorem kindOp_wd (g : Slice L) (y : Fin g.bot → I) :
    kindOp τ g.2 (wd (List.ofFn y)) =
      ∑ x : Fin g.top → I, PlanarAlgebra.sliceTensor τ g x y • wd (List.ofFn x) := by
  rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩
  · have h (y : Fin 0 → I) : (cupOp (wd (List.ofFn y)) : W K I) =
        ∑ x : Fin 2 → I, (if x 0 = x 1 then (1 : K) else 0) • wd (List.ofFn x) := by
      rw [List.ofFn_zero, wd_nil, cupOp_one, pairElt, ← (finTwoArrowEquiv I).symm.sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [ite_smul]
    exact h y
  · have h (y : Fin 2 → I) : (capOp (wd (List.ofFn y)) : W K I) =
        ∑ x : Fin 0 → I, (if y 0 = y 1 then (1 : K) else 0) • wd (List.ofFn x) := by
      have e : List.ofFn y = [y 0, y 1] := by simp [List.ofFn_succ]
      rw [e, capOp_wd_pair]
      simp [wd_nil]
    exact h y
  · exact matOp_wd_ofFn (τ k l) y

/-- The operator of a slice on a word that is cut at the two ends of the slice. -/
theorem sliceOp_wd (g : Slice L) {p : List I} (hp : p.length = g.pos) (y : Fin g.bot → I)
    (q : List I) :
    sliceOp τ g (wd (p ++ List.ofFn y ++ q)) =
      ∑ x : Fin g.top → I,
        PlanarAlgebra.sliceTensor τ g x y • wd (p ++ List.ofFn x ++ q) := by
  have hb : (List.ofFn y).length = kindBot g.2 := by
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩ <;> exact List.length_ofFn
  rw [wd_append, wd_append, sliceOp, locAt_wd_mul g.1 _ _ p (List.ofFn y) q hp hb, kindOp_wd,
    Finset.mul_sum, Finset.sum_mul]
  simp only [wd_append, mul_smul_comm, smul_mul_assoc]

/-- The coefficients of the operator of a slice, at a word that is cut at its two ends. -/
theorem cf_sliceOp (g : Slice L) {p : List I} (hp : p.length = g.pos) (x : Fin g.top → I)
    (q : List I) {X : W K I} (hX : X ∈ Deg K I (p.length + g.bot + q.length)) :
    cf (p ++ List.ofFn x ++ q) (sliceOp τ g X) =
      ∑ y : Fin g.bot → I,
        PlanarAlgebra.sliceTensor τ g x y * cf (p ++ List.ofFn y ++ q) X := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨t, ht, rfl⟩ := hX
    obtain ⟨p', v, q', hp', hv, rfl⟩ := exists_split p.length g.bot t (by omega)
    obtain ⟨y', rfl⟩ := exists_ofFn_of_length hv
    have key {n : ℕ} (u u' : Fin n → I) :
        p' ++ List.ofFn u ++ q' = p ++ List.ofFn u' ++ q ↔ u = u' ∧ p' = p ∧ q' = q := by
      constructor
      · intro h
        obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [hp'])
        obtain ⟨h₃, h₄⟩ := List.append_inj h₁ hp'
        exact ⟨List.ofFn_injective h₄, h₃, h₂⟩
      · rintro ⟨rfl, rfl, rfl⟩
        rfl
    rw [sliceOp_wd τ g (hp'.trans hp), cf_sum]
    simp only [cf_smul, cf_wd, key]
    by_cases h : p' = p ∧ q' = q
    · simp [h]
    · simp [h]
  | zero => simp [cf_zero]
  | add y z _ _ hy hz => simp only [map_add, cf_add, hy, hz, mul_add, Finset.sum_add_distrib]
  | smul c y _ hy =>
    rw [map_smul, cf_smul, hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [cf_smul]; ring

/-- The coefficients of the operator of a list of slices are its state sums. -/
theorem cf_wordOp {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b) {r r' : List I}
    (hr : r.length = a) (hr' : r'.length = b) :
    cf r (wordOp τ w (wd r')) = PlanarAlgebra.stateSum τ w r r' := by
  induction w generalizing a r with
  | nil =>
    rw [wordOp_nil, LinearMap.id_apply, cf_wd, PlanarAlgebra.stateSum]
    exact if_congr eq_comm rfl rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    obtain ⟨p, x, q, hp, rfl⟩ := PlanarAlgebra.exists_eq_append (hr ▸ hg.pos_add_top_le)
    have hl : a - g.top + g.bot = p.length + g.bot + q.length := by
      simp only [List.length_append, List.length_ofFn] at hr
      omega
    have hX : wordOp τ w (wd r') ∈ Deg K I (p.length + g.bot + q.length) :=
      hl ▸ ((Tensor.wf_of_valid hw).mapsDeg τ).map_mem (wd_mem_Deg' hr')
    rw [wordOp_cons, LinearMap.comp_apply, cf_sliceOp τ g hp x q hX,
      PlanarAlgebra.stateSum_eq_wordOp, PlanarAlgebra.wordOp_cons,
      PlanarAlgebra.sliceOp_append τ g _ hp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih hw (PlanarAlgebra.length_of_fits y hr), PlanarAlgebra.stateSum_eq_wordOp]

/-- The matrix `PlanarAlgebraB.Tensor.eval` of a labelled planar tangle is its tensor
`Published.PlanarAlgebra.tangleTensor`. -/
theorem eval_eq {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    Tensor.eval τ T = PlanarAlgebra.tangleTensor τ T := by
  obtain ⟨w, hw⟩ := T
  ext x y
  exact cf_wordOp τ hw List.length_ofFn List.length_ofFn

end Published.Links.TangleTensor
