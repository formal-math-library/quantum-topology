/-
The signature of the corner form of a diagram with crossings erased.
-/
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Goeritz.Form

/-!
# The corner form and erased crossings

Let `D` be a diagram obtained from a diagram `D'` by erasing some crossings, the strands being
pulled straight through them (`Diagram.PD.Erases`).  The faces of `D` are then the first returns,
to the darts of the remaining crossings, of the permutation `Goeritz.passPerm` of the darts of
`D'`: the face permutation of `D'` preceded by a quarter turn at the erased crossings.  Hence the
functions constant around the faces of `D` are the restrictions of the functions invariant under
`passPerm`, and the signature of the corner form of `D` is computed on `D'`
(`Goeritz.cornerSig_eq_of_erases`).  This reduces the behaviour of the signature under the first
and second Reidemeister moves to statements about one diagram.
-/

open QuadraticMap Module

namespace Goeritz

open Diagram

section Pass

variable (D : PD) (cs : List D.Crossing)

/-- The quarter turn at the crossings of the list `cs`, and the identity at the other crossings,
as a permutation of the darts. -/
def twistPerm : Equiv.Perm D.Dart where
  toFun v := if v.1 ∈ cs then D.rot v else v
  invFun v := if v.1 ∈ cs then (v.1, v.2 - 1) else v
  left_inv v := by
    by_cases h : v.1 ∈ cs
    · simp [h, PD.rot]
    · simp [h]
  right_inv v := by
    by_cases h : v.1 ∈ cs
    · simp [h, PD.rot]
    · simp [h]

/-- The face permutation of a diagram with the strands passing straight through the crossings of
the list `cs`: at these crossings a dart is first turned by a quarter turn. -/
def passPerm : Equiv.Perm D.Dart := D.rotPerm * D.edgePerm * twistPerm D cs

/-- The value of `passPerm`. -/
theorem passPerm_apply (v : D.Dart) :
    passPerm D cs v = D.rot (D.edge (if v.1 ∈ cs then D.rot v else v)) :=
  rfl

variable {D cs}

/-- Following a path straight through the crossings of a list is iterating the permutation
`passPerm` on the darts one quarter turn further. -/
theorem exists_iterate_of_exits {x y : D.Dart} (h : D.Exits cs x y) :
    ∃ k : ℕ, (passPerm D cs)^[k] (D.rot x) = D.rot y ∧
      ∀ j, j < k → ((passPerm D cs)^[j] (D.rot x)).1 ∈ cs := by
  induction h with
  | done hx => exact ⟨0, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | @step x y hx h ih =>
    obtain ⟨k, hk, hj⟩ := ih
    have hstep : passPerm D cs (D.rot x) = D.rot (D.edge (D.opp x)) := by
      rw [passPerm_apply, if_pos (show (D.rot x).1 ∈ cs from hx), D.rot_rot]
    refine ⟨k + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep, hk]
    · intro j hjk
      rcases j with _ | j
      · exact hx
      · rw [Function.iterate_succ_apply, hstep]
        exact hj j (by omega)

/-- From the end of the arc of a dart away from the crossings of a list, the path straight
through these crossings leaves them. -/
theorem exists_exits {v : D.Dart} (hv : v.1 ∉ cs) : ∃ y, D.Exits cs (D.edge v) y := by
  by_contra hcon
  have hall : ∀ j : ℕ, (¬ ∃ y, D.Exits cs ((D.edgePerm * D.oppPerm)^[j] (D.edge v)) y) ∧
      ((D.edgePerm * D.oppPerm)^[j] (D.edge v)).1 ∈ cs := by
    intro j
    induction j with
    | zero =>
      refine ⟨hcon, ?_⟩
      by_contra hx
      exact hcon ⟨_, PD.Exits.done hx⟩
    | succ j ih =>
      have hnot : ¬ ∃ y, D.Exits cs ((D.edgePerm * D.oppPerm)^[j + 1] (D.edge v)) y := by
        rintro ⟨y, hy⟩
        rw [Function.iterate_succ_apply'] at hy
        exact ih.1 ⟨y, PD.Exits.step ih.2 hy⟩
      refine ⟨hnot, ?_⟩
      by_contra hx
      exact hnot ⟨_, PD.Exits.done hx⟩
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_of_finite (D.edgePerm * D.oppPerm)).exists_pow_eq_one
  have h1 : (D.edgePerm * D.oppPerm)^[m] (D.edge v) = D.edge v := by
    rw [← Equiv.Perm.coe_pow, hpow]
    rfl
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply'] at h1
  have h2 : D.opp ((D.edgePerm * D.oppPerm)^[n] (D.edge v)) = v := by
    have h3 : D.edge (D.opp ((D.edgePerm * D.oppPerm)^[n] (D.edge v))) = D.edge v := h1
    have := congrArg D.edge h3
    rwa [D.edge_edge, D.edge_edge] at this
  exact hv (h2 ▸ (hall n).2)

/-- The straightened arc at a dart away from the crossings of a list of different crossings is
found by iterating `passPerm`: the face permutation of the diagram with these crossings erased is
a first-return map of `passPerm`. -/
theorem exists_passPerm_iterate (hcs : cs.Nodup) {v : D.Dart} (hv : v.1 ∉ cs) :
    ∃ k : ℕ, D.rot (D.straightened cs v) = (passPerm D cs ^ (k + 1)) v ∧
      ∀ j, 1 ≤ j → j ≤ k → ((passPerm D cs ^ j) v).1 ∈ cs := by
  obtain ⟨y, hy⟩ := exists_exits hv
  obtain ⟨k, hk, hj⟩ := exists_iterate_of_exits hy
  have h0 : passPerm D cs v = D.rot (D.edge v) := by rw [passPerm_apply, if_neg hv]
  refine ⟨k, ?_, ?_⟩
  · rw [PD.straightened_eq_of_exits hcs hv hy, Equiv.Perm.coe_pow, Function.iterate_succ_apply,
      h0, hk]
  · intro j h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_succ_apply, h0]
    exact hj i (by omega)

end Pass

section Erases

variable {D D' : PD} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
  {r : D.Crossing → ZMod 4}

/-- The embedding of the darts of a diagram into the darts of a larger diagram, given by a map
of the crossings and a rotation of the dart labels at each crossing. -/
def embed (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) : D'.Dart :=
  (f d.1, d.2 + r d.1)

/-- The embedding of darts commutes with the quarter turn. -/
theorem embed_rot (d : D.Dart) : embed f r (D.rot d) = D'.rot (embed f r d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- The embedding of darts commutes with the passage across a crossing. -/
theorem embed_opp (d : D.Dart) : embed f r (D.opp d) = D'.opp (embed f r d) :=
  Prod.ext rfl (add_right_comm _ _ _)

/-- The embedding of darts is injective if the map of crossings is. -/
theorem embed_injective (hf : Function.Injective f) :
    Function.Injective (embed (D := D) (D' := D') f r) := by
  intro d d' h
  have h1 : d.1 = d'.1 := hf (congrArg Prod.fst h)
  have h2 : d.2 + r d.1 = d'.2 + r d'.1 := congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

/-- The darts in the range of the embedding are those at the crossings in the range of the map of
crossings. -/
theorem mem_range_embed {v : D'.Dart} :
    v ∈ Set.range (embed (D := D) (D' := D') f r) ↔ ∃ x, f x = v.1 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d.1, rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨(x, v.2 - r x), Prod.ext hx (sub_add_cancel _ _)⟩

/-- The face permutation of a diagram with the different crossings of a list erased is a
first-return map of `passPerm` on the larger diagram, along the embedding of the darts. -/
theorem exists_passPerm_pow_embed (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) (d : D.Dart) :
    ∃ k, embed f r ((D.rotPerm * D.edgePerm) d) = (passPerm D' cs ^ (k + 1)) (embed f r d) ∧
      ∀ j, 1 ≤ j → j ≤ k → (passPerm D' cs ^ j) (embed f r d) ∉ Set.range (embed f r) := by
  obtain ⟨-, -, hrange, hedge, -⟩ := h
  have hmemcs : ∀ d : D.Dart, (embed f r d).1 ∉ cs := fun d hd => (hrange _).1 hd d.1 rfl
  obtain ⟨k, hk, hj⟩ := exists_passPerm_iterate hcs (hmemcs d)
  refine ⟨k, ?_, ?_⟩
  · rw [← hk]
    change embed f r (D.rot (D.edge d)) = _
    rw [embed_rot]
    exact congrArg D'.rot (hedge d.1 d.2).symm
  · rintro j h1 h2 ⟨d', hd'⟩
    exact hmemcs d' (hd' ▸ hj j h1 h2)

/-- **Erasing crossings.**  Let `D` be the diagram `D'` with the different crossings of the list
`cs` erased.  The signature of the corner form of `D` is the signature, on the functions invariant
under the face permutation of `D'` with the strands passing straight through the crossings of
`cs`, of the corner form of `D'` without the terms of the corners at these crossings. -/
theorem cornerSig_eq_of_erasesVia (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) :
    cornerSig D = sig ((sqForm D'.opp (fun v => if v.1 ∈ cs then 0 else wt D' v)).restrict
      (invSpace fun v => D'.rot (D'.edge (if v.1 ∈ cs then D'.rot v else v)))) := by
  have hret := fun d => exists_passPerm_pow_embed h hcs d
  obtain ⟨-, hf, hrange, -, hover⟩ := h
  have hι := embed_injective (D := D) (D' := D') (r := r) hf
  have hmemcs : ∀ d : D.Dart, (embed f r d).1 ∉ cs := fun d hd => (hrange _).1 hd d.1 rfl
  have hnot : ∀ v : D'.Dart, v ∉ Set.range (embed (D := D) (D' := D') f r) → v.1 ∈ cs := by
    intro v hv
    rw [hrange]
    intro x hx
    exact hv (mem_range_embed.2 ⟨x, hx⟩)
  have hW : ∀ d, wt D' (embed f r d) = wt D d := by
    intro d
    unfold wt
    rw [show embed f r d = (f d.1, d.2 + r d.1) from rfl, hover d.1 d.2]
  let π : (D'.Dart → ℝ) →ₗ[ℝ] (D.Dart → ℝ) := LinearMap.funLeft ℝ ℝ (embed f r)
  have hform : (cornerForm D).comp π =
      sqForm D'.opp (fun v => if v.1 ∈ cs then 0 else wt D' v) := by
    ext x
    change cornerForm D (x ∘ embed f r) = _
    rw [cornerForm_apply, sqForm_apply, sum_eq_sum_range_add (embed f r) hι]
    have hz : (∑ v : D'.Dart, if v ∈ Set.range (embed (D := D) (D' := D') f r) then (0 : ℝ) else
        (if v.1 ∈ cs then 0 else wt D' v) * (x v - x (D'.opp v)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : v ∈ Set.range (embed (D := D) (D' := D') f r)
      · rw [if_pos hv]
      · rw [if_neg hv, if_pos (hnot v hv), zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [if_neg (hmemcs d), Function.comp_apply, Function.comp_apply, embed_opp, hW]
  have hmem : ∀ x ∈ invSpace (passPerm D' cs), π x ∈ faceSpace D := fun x hx =>
    comp_mem_invSpace_of_firstReturn (ψ := D.rotPerm * D.edgePerm) hret hx
  have hsurj : ∀ y ∈ faceSpace D, ∃ x ∈ invSpace (passPerm D' cs), π x = y := fun y hy =>
    exists_mem_invSpace_of_firstReturn (ψ := D.rotPerm * D.edgePerm) hι hret hy
  unfold cornerSig
  rw [← hform]
  exact (sig_restrict_comp_of_surjOn (cornerForm D) π (invSpace (passPerm D' cs)) (faceSpace D)
    hmem hsurj).symm

/-- The signature of the corner form of a diagram with some different crossings erased, in terms
of the larger diagram. -/
theorem cornerSig_eq_of_erases (h : D'.Erases cs D) (hcs : cs.Nodup) :
    cornerSig D = sig ((sqForm D'.opp (fun v => if v.1 ∈ cs then 0 else wt D' v)).restrict
      (invSpace fun v => D'.rot (D'.edge (if v.1 ∈ cs then D'.rot v else v)))) := by
  obtain ⟨f, r, h⟩ := h
  exact cornerSig_eq_of_erasesVia h hcs

end Erases

end Goeritz
