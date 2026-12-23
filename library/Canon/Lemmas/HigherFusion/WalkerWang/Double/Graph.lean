import Canon.CombinatorialMap.Branching
import Canon.FusionTheory.LevinWen
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Two mirror copies of a graph joined outside a set of vertices

For a set `U` of vertices of a branched trivalent ribbon graph, an edge is inner when both its
ends are in `U`. Take the graph and its mirror, keep the inner edges in both copies and replace
every other edge by two edges, which join each of its darts to the mirror of that dart. So the
two copies of a vertex outside `U` can be labelled by the vacuum independently of the labels at
`U`, and the mirror of a vertex in `U` is admissible with it.

## Main definitions

* `HigherFusion.WalkerWang.Inner`: the inner edges.
* `HigherFusion.WalkerWang.doubled`: the doubled graph.
* `HigherFusion.WalkerWang.doubledBranching`: its branching, reversed on the mirror.

## Main results

* `HigherFusion.WalkerWang.doubled_isRoot_iff`: the roots of the two copies are the roots of the
  graph.
-/

open CombinatorialMapB

namespace HigherFusion.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F}

/-- An edge is inner when both its ends are in `U`. -/
def Inner (b : {dir : E → D // Γ.IsBranching dir}) (U : Finset V) (e : E) : Prop :=
  Γ.vert (b.1 e) ∈ U ∧ Γ.vert (Γ.flip (b.1 e)) ∈ U

instance instDecidableInner (b : {dir : E → D // Γ.IsBranching dir}) (U : Finset V) (e : E) :
    Decidable (Inner b U e) := by
  unfold Inner
  infer_instance

variable {b : {dir : E → D // Γ.IsBranching dir}} {U : Finset V}

omit [DecidableEq D] [DecidableEq V] in
/-- A dart leaves its vertex or is the head of its edge. -/
theorem eq_dir_or_eq_flip_dir (b : {dir : E → D // Γ.IsBranching dir}) (d : D) :
    b.1 (Γ.edge d) = d ∨ (b.1 (Γ.edge d) ≠ d ∧ Γ.flip (b.1 (Γ.edge d)) = d) := by
  rcases (Γ.edge_eq_iff (b.1 (Γ.edge d)) d).1 (b.2.1 _) with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨fun e => Γ.flip_ne d ((congrArg Γ.flip e.symm).trans h.symm), h.symm⟩

omit [DecidableEq D] [DecidableEq V] in
/-- An edge is inner when the ends of either of its darts are in `U`. -/
theorem inner_edge_iff (d : D) :
    Inner b U (Γ.edge d) ↔ Γ.vert d ∈ U ∧ Γ.vert (Γ.flip d) ∈ U := by
  rcases eq_dir_or_eq_flip_dir b d with h | ⟨-, h⟩
  · rw [Inner, h]
  · have h' : b.1 (Γ.edge d) = Γ.flip d := by
      conv_rhs => rw [← h, Γ.flip_flip]
    rw [Inner, h, h', and_comm]

section Doubled

/-- The next dart in the doubled graph: the mirror turns the other way. -/
def doubleRot (Γ : CombinatorialMapB D V E F) : Equiv.Perm (D × Bool) where
  toFun x := (if x.2 then Γ.rot.symm x.1 else Γ.rot x.1, x.2)
  invFun x := (if x.2 then Γ.rot x.1 else Γ.rot.symm x.1, x.2)
  left_inv := by rintro ⟨d, _ | _⟩ <;> simp
  right_inv := by rintro ⟨d, _ | _⟩ <;> simp

variable (b U)

/-- The other end in the doubled graph: in the same copy for an inner edge, the mirrored dart for
any other edge. -/
def doubleFlip : Equiv.Perm (D × Bool) :=
  Function.Involutive.toPerm
    (fun x => if Inner b U (Γ.edge x.1) then (Γ.flip x.1, x.2) else (x.1, !x.2)) <| by
    rintro ⟨d, s⟩
    by_cases h : Inner b U (Γ.edge d)
    · simp [h, edge_flip_apply, Γ.flip_flip]
    · simp [h]

omit [DecidableEq D] in
/-- The other end in the doubled graph, at a dart. -/
theorem doubleFlip_apply (d : D) (s : Bool) :
    doubleFlip b U (d, s) =
      if Inner b U (Γ.edge d) then (Γ.flip d, s) else (d, !s) :=
  rfl

/-- The edge of a dart in the doubled graph. -/
def doubleEdge (x : D × Bool) : E × Bool :=
  (Γ.edge x.1, if Inner b U (Γ.edge x.1) then x.2 else decide (b.1 (Γ.edge x.1) ≠ x.1))

/-- The tail of an edge of the doubled graph: the branching is reversed on the mirror. -/
def doubleDir (x : E × Bool) : D × Bool :=
  (if x.2 then Γ.flip (b.1 x.1) else b.1 x.1, x.2)

omit [DecidableEq D] [DecidableEq V] in
/-- The vertices are the cycles of the rotation of the doubled graph. -/
theorem doubleRot_sameCycle_iff (hΓ : Γ.IsTrivalent) (x y : D × Bool) :
    (Γ.vert x.1, x.2) = (Γ.vert y.1, y.2) ↔ (doubleRot Γ).SameCycle x y := by
  have hinv : ∀ (n : ℕ) (x : D × Bool),
      (Γ.vert ((doubleRot Γ ^ n) x).1, ((doubleRot Γ ^ n) x).2) = (Γ.vert x.1, x.2) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      obtain ⟨d, s⟩ := (doubleRot Γ ^ n) x
      cases s
      · simp [doubleRot, vert_rot_apply]
      · have h := (vert_rot_apply Γ (Γ.rot.symm d)).symm
        rw [Equiv.apply_symm_apply] at h
        simp [doubleRot, h]
  constructor
  · obtain ⟨d, s⟩ := x
    obtain ⟨d', s'⟩ := y
    simp only [Prod.mk.injEq]
    rintro ⟨hv, rfl⟩
    have h1 := (Equiv.Perm.SameCycle.refl (doubleRot Γ) (d, s))
    have hs : ∀ z, doubleRot Γ (z, s) = (if s then Γ.rot.symm z else Γ.rot z, s) :=
      fun _ => rfl
    have h2 := Equiv.Perm.sameCycle_apply_right.2 h1
    have h3 := Equiv.Perm.sameCycle_apply_right.2 h2
    rw [hs] at h2 h3
    rw [hs] at h3
    have e1 : Γ.rot.symm d = Γ.rot (Γ.rot d) := by
      rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]
    have e2 : Γ.rot.symm (Γ.rot.symm d) = Γ.rot d := by
      rw [e1, Equiv.symm_apply_apply]
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv.symm with rfl | rfl | rfl <;> cases s
    · exact h1
    · exact h1
    · simpa using h2
    · simpa [e2] using h3
    · simpa using h3
    · simpa [e1] using h2
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact (hinv n x).symm

variable (hΓ : Γ.IsTrivalent)

/-- The doubled graph: `(d, false)` are the darts of the graph and `(d, true)` those of its
mirror. -/
def doubled : CombinatorialMapB (D × Bool) (V × Bool) (E × Bool)
    (Quotient (Equiv.Perm.SameCycle.setoid ((doubleRot Γ)⁻¹ * doubleFlip b U))) where
  rot := doubleRot Γ
  flip := doubleFlip b U
  vert x := (Γ.vert x.1, x.2)
  edge := doubleEdge b U
  face := Quotient.mk _
  flip_flip x := by
    obtain ⟨d, s⟩ := x
    by_cases h : Inner b U (Γ.edge d)
    · simp [doubleFlip_apply, h, edge_flip_apply, Γ.flip_flip]
    · simp [doubleFlip_apply, h]
  flip_ne x := by
    obtain ⟨d, s⟩ := x
    by_cases h : Inner b U (Γ.edge d)
    · simp [doubleFlip_apply, h, Γ.flip_ne d]
    · simp [doubleFlip_apply, h]
  vert_surjective := by
    rintro ⟨v, s⟩
    obtain ⟨d, rfl⟩ := Γ.vert_surjective v
    exact ⟨(d, s), rfl⟩
  edge_surjective := by
    rintro ⟨e, s⟩
    by_cases h : Inner b U e
    · exact ⟨(b.1 e, s), by simp [doubleEdge, b.2.1 e, h]⟩
    · cases s
      · exact ⟨(b.1 e, false), by simp [doubleEdge, b.2.1 e, h]⟩
      · refine ⟨(Γ.flip (b.1 e), false), ?_⟩
        have h' : b.1 e ≠ Γ.flip (b.1 e) := (Γ.flip_ne _).symm
        simp [doubleEdge, edge_flip_apply, b.2.1 e, h, h']
  face_surjective := Quotient.mk_surjective
  vert_eq_iff := doubleRot_sameCycle_iff hΓ
  edge_eq_iff x y := by
    obtain ⟨d, s⟩ := x
    obtain ⟨d', s'⟩ := y
    by_cases h : Inner b U (Γ.edge d)
    · constructor
      · intro he
        have he1 : Γ.edge d = Γ.edge d' := congrArg Prod.fst he
        have h2 : s = s' := by simpa [doubleEdge, h, ← he1] using he
        subst h2
        rcases (Γ.edge_eq_iff d d').1 he1 with rfl | rfl <;> simp [doubleFlip_apply, h]
      · rintro (he | he)
        · rw [he]
        · rw [he]
          simp [doubleFlip_apply, doubleEdge, h, edge_flip_apply]
    · constructor
      · intro he
        have he1 : Γ.edge d = Γ.edge d' := congrArg Prod.fst he
        have h2 : (b.1 (Γ.edge d) = d) ↔ (b.1 (Γ.edge d') = d') := by
          simpa [doubleEdge, h, ← he1] using he
        have hd : d' = d := by
          rw [← he1] at h2
          rcases eq_dir_or_eq_flip_dir b d with hd | ⟨hn, hd⟩
          · exact (h2.1 hd).symm.trans hd
          · rcases (Γ.edge_eq_iff d d').1 he1 with e | e
            · exact e
            · exfalso
              refine hn (h2.2 ?_)
              rw [e]
              conv_rhs => rw [← hd, Γ.flip_flip]
        subst hd
        cases s <;> cases s' <;> simp [doubleFlip_apply, h]
      · rintro (he | he)
        · rw [he]
        · rw [he]
          simp [doubleFlip_apply, doubleEdge, h]
  face_eq_iff _ _ := Quotient.eq

variable {b U}

/-- The doubled graph is trivalent. -/
theorem doubled_isTrivalent : (doubled b U hΓ).IsTrivalent := by
  rintro ⟨d, s⟩
  have h1 : Γ.rot.symm (Γ.rot.symm (Γ.rot.symm d)) = d := by
    simp only [Equiv.symm_apply_eq]
    exact (hΓ.rot_rot_rot d).symm
  have h2 : Γ.rot.symm d ≠ d := fun h =>
    hΓ.rot_ne d (((Equiv.symm_apply_eq _).1 h).symm)
  cases s <;> simp [doubled, doubleRot, hΓ.rot_rot_rot, hΓ.rot_ne, h1, h2]

/-- A dart leaves its vertex in the doubled graph exactly when it does in the graph, with the
answer reversed on the mirror. -/
theorem doubleDir_doubleEdge_eq_iff (d : D) (s : Bool) :
    doubleDir b (doubleEdge b U (d, s)) = (d, s) ↔ Xor (b.1 (Γ.edge d) = d) (s = true) := by
  rcases eq_dir_or_eq_flip_dir b d with h | ⟨hn, h⟩
  · by_cases hi : Inner b U (Γ.edge d) <;> cases s <;>
      simp [doubleDir, doubleEdge, hi, h, Γ.flip_ne d, Xor]
  · by_cases hi : Inner b U (Γ.edge d) <;> cases s <;>
      simp [doubleDir, doubleEdge, hi, hn, h, Xor]

variable (b U)

/-- The branching of the doubled graph. -/
def doubledBranching : {dir : E × Bool → D × Bool // (doubled b U hΓ).IsBranching dir} :=
  ⟨doubleDir b, fun x => by
    obtain ⟨e, s⟩ := x
    have h' : b.1 e ≠ Γ.flip (b.1 e) := (Γ.flip_ne _).symm
    cases s <;> by_cases h : Inner b U e <;>
      simp [doubled, doubleDir, doubleEdge, edge_flip_apply, b.2.1 e, h, h'],
  fun ⟨v, s⟩ => by
    obtain ⟨⟨d₁, hv₁, ho₁⟩, d₂, hv₂, ho₂⟩ := b.2.2 v
    cases s
    · exact ⟨⟨(d₁, false), by simp [doubled, hv₁],
          (doubleDir_doubleEdge_eq_iff (U := U) d₁ false).2 (by simp [ho₁, Xor])⟩,
        (d₂, false), by simp [doubled, hv₂],
          fun h => ho₂
            (by simpa [Xor] using (doubleDir_doubleEdge_eq_iff (U := U) d₂ false).1 h)⟩
    · exact ⟨⟨(d₂, true), by simp [doubled, hv₂],
          (doubleDir_doubleEdge_eq_iff (U := U) d₂ true).2 (by simp [ho₂, Xor])⟩,
        (d₁, true), by simp [doubled, hv₁],
          fun h => by
            simpa [ho₁, Xor] using (doubleDir_doubleEdge_eq_iff (U := U) d₁ true).1 h⟩⟩

variable {b U}

/-- The roots of the two copies are the roots of the graph. -/
theorem doubled_isRoot_iff (d : D) (s : Bool) :
    (doubled b U hΓ).IsRoot (doubledBranching b U hΓ).1 (d, s) ↔ Γ.IsRoot b.1 d := by
  have key : ∀ d s, (doubledBranching b U hΓ).1 ((doubled b U hΓ).edge (d, s)) =
      (d, s) ↔ Xor (b.1 (Γ.edge d) = d) (s = true) := doubleDir_doubleEdge_eq_iff
  cases s
  · rw [IsRoot, key, show (doubled b U hΓ).rot (d, false) = (Γ.rot d, false) from rfl,
      show (doubled b U hΓ).rot (Γ.rot d, false) = (Γ.rot (Γ.rot d), false) from rfl,
      ne_eq, ne_eq, key, key, IsRoot]
    simp [Xor]
  · have e1 : Γ.rot.symm d = Γ.rot (Γ.rot d) := by
      rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]
    have e2 : Γ.rot.symm (Γ.rot.symm d) = Γ.rot d := by rw [e1, Equiv.symm_apply_apply]
    rw [IsRoot, key, show (doubled b U hΓ).rot (d, true) = (Γ.rot.symm d, true) from rfl,
      show (doubled b U hΓ).rot (Γ.rot.symm d, true) = (Γ.rot.symm (Γ.rot.symm d), true)
        from rfl,
      e2, e1, ne_eq, ne_eq, key, key, IsRoot]
    by_cases h0 : b.1 (Γ.edge d) = d <;>
      by_cases h1 : b.1 (Γ.edge (Γ.rot d)) = Γ.rot d <;>
      by_cases h2 : b.1 (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) <;>
      simp [h0, h1, h2, Xor]

end Doubled

end HigherFusion.WalkerWang
