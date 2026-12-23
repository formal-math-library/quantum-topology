/-
The antisymmetry relation for Jacobi diagrams, from the STU relation.
-/
import Canon.Lemmas.JacobiGroup.Class

/-!
# The antisymmetry relation

The group `A_k` of strict uni-trivalent graphs on a 1-manifold is defined by the STU relation and
framing independence. The antisymmetry relation follows: reversing the cyclic order at one trivalent
vertex changes the sign of a graph.

The proof is by induction on the number of half-edges. A graph with a trivalent vertex has a leg at
one. If this is the vertex in question, then the STU relation exchanges its two resolutions; if not,
then the STU relation at the leg reduces the claim to graphs with fewer half-edges.

## Main definitions

* `UniTrivalentGraph.flip`: the graph with the cyclic order at one vertex reversed.

## Main results

* `UniTrivalentGraph.jacobiClass_flip`, `UniTrivalentGraph.jacobiClass_asMove`: antisymmetry.
-/

open Set unitInterval

namespace UniTrivalentGraph

section Flip

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The half-edge `h` is at the vertex of the half-edge `w`. -/
def IsAt (w h : D.HalfEdge) : Prop := h = w ∨ h = D.rot w ∨ h = D.rot (D.rot w)

instance (w h : D.HalfEdge) : Decidable (D.IsAt w h) := inferInstanceAs (Decidable (_ ∨ _))

variable {D} {w h : D.HalfEdge}

theorem isAt_rot : D.IsAt w (D.rot h) ↔ D.IsAt w h := by
  have h1 : D.rot h = w ↔ h = D.rot (D.rot w) :=
    ⟨eq_rot_rot, fun e => by rw [e, D.rot_rot_rot]⟩
  rw [IsAt, IsAt, h1, D.rot_injective.eq_iff, D.rot_injective.eq_iff]
  tauto

theorem IsAt.symm (hw : D.IsAt w h) : D.IsAt h w := by
  rcases hw with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (D.rot_rot_rot w).symm)
  · exact .inr (.inl (D.rot_rot_rot w).symm)

theorem IsAt.trans {h' : D.HalfEdge} (hw : D.IsAt w h) (hh : D.IsAt h h') : D.IsAt w h' := by
  rcases hh with rfl | rfl | rfl
  exacts [hw, isAt_rot.2 hw, isAt_rot.2 (isAt_rot.2 hw)]

variable (D w) in
/-- The graph `D` with the cyclic order at the vertex of `w` reversed. -/
abbrev flip : UniTrivalentGraph α :=
  { D with
    rot := fun h => if D.IsAt w h then D.rot (D.rot h) else D.rot h
    rot_rot_rot := fun h => by
      by_cases hw : D.IsAt w h
      · simp only [hw, isAt_rot, if_true, D.rot_rot_rot]
      · simp only [hw, isAt_rot, if_false, D.rot_rot_rot]
    rot_eq_of_foot := fun h a ha => by
      have h1 := D.rot_eq_of_foot h a ha
      rw [h1, h1, ite_self] }

theorem flip_rot_of_isAt (hw : D.IsAt w h) : (D.flip w).rot h = D.rot (D.rot h) := if_pos hw

theorem flip_rot_of_not_isAt (hw : ¬ D.IsAt w h) : (D.flip w).rot h = D.rot h := if_neg hw

theorem flip_rot_eq_iff : (D.flip w).rot h = h ↔ D.rot h = h := by
  by_cases hw : D.IsAt w h
  · rw [flip_rot_of_isAt hw]
    exact ⟨fun e => (congrArg D.rot e).symm.trans (D.rot_rot_rot h), fun e => by rw [e, e]⟩
  · exact iff_of_eq (congrArg (· = h) (flip_rot_of_not_isAt hw))

theorem flip_flip_rot : ((D.flip w).flip w).rot h = D.rot h := by
  have h1 : (D.flip w).IsAt w h ↔ D.IsAt w h := by
    have h2 : (D.flip w).rot w = D.rot (D.rot w) := flip_rot_of_isAt (.inl rfl)
    rw [IsAt, h2, flip_rot_of_isAt (isAt_rot.2 (isAt_rot.2 (.inl rfl))), D.rot_rot_rot, IsAt]
    tauto
  by_cases hw : D.IsAt w h
  · rw [flip_rot_of_isAt (h1.2 hw), flip_rot_of_isAt hw,
      flip_rot_of_isAt (isAt_rot.2 (isAt_rot.2 hw)), D.rot_rot_rot]
  · rw [flip_rot_of_not_isAt (h1.not.2 hw), flip_rot_of_not_isAt hw]

theorem IsStrict.flip (hD : D.IsStrict) : (D.flip w).IsStrict := by
  refine hD.of_map (fun x hx => hD.1 x (flip_rot_eq_iff.1 hx)) id (fun x hx => hx)
    (fun x => ⟨.single (.inl rfl), ?_⟩) Function.surjective_id
  by_cases hx : D.IsAt w x
  · refine .tail (.single (.inr rfl)) (.inr ?_)
    rw [id, id, flip_rot_of_isAt hx, flip_rot_of_isAt (isAt_rot.2 (isAt_rot.2 hx)), D.rot_rot_rot]
  · exact .single (.inr (flip_rot_of_not_isAt hx).symm)

variable {h₀ : D.HalfEdge} {T : UniTrivalentGraph α} {a b : α}

/-- Reversing the cyclic order at the vertex that is resolved exchanges the two points. -/
theorem IsSTUResolution.flip_self (hT : D.IsSTUResolution T h₀ a b) (hw : D.IsAt w (D.pair h₀))
    (hx : D.rot (D.pair h₀) ≠ D.pair h₀) : (D.flip w).IsSTUResolution T h₀ b a := by
  obtain ⟨e, he, hr, hc⟩ := hT
  refine ⟨e, he, hr, fun t => ⟨(hc t).1, ?_⟩⟩
  have h1 : (D.flip w).rot ((D.flip w).pair h₀) = D.rot (D.rot (D.pair h₀)) := flip_rot_of_isAt hw
  have h2 : (D.flip w).rot ((D.flip w).rot ((D.flip w).pair h₀)) = D.rot (D.pair h₀) := by
    rw [h1, flip_rot_of_isAt (isAt_rot.2 (isAt_rot.2 hw)), D.rot_rot_rot]
  rw [h2, h1]
  have h3 := (hc t).2
  split_ifs at h3 ⊢ with c1 c2
  · exact absurd (D.rot_injective (c2.symm.trans c1)).symm hx
  · exact h3
  · exact h3
  · refine ⟨?_, h3.2⟩
    rw [flip_rot_of_not_isAt, h3.1]
    intro h4
    rcases hw.symm.trans h4 with h5 | h5 | h5
    exacts [((hr _).1 ⟨t, rfl⟩).2 h5, by tauto, by tauto]

/-- A resolution at another vertex can be made before or after a reversal. -/
theorem IsSTUResolution.flip (hT : D.IsSTUResolution T h₀ a b) (hw : ¬ D.IsAt w (D.pair h₀))
    (hx : D.rot w ≠ w) (h : D.IsLeg h₀) :
    ∃ t, T.rot t ≠ t ∧ (D.flip w).IsSTUResolution (T.flip t) h₀ a b := by
  obtain ⟨e, he, hr, hc⟩ := hT
  obtain ⟨t₀, ht₀⟩ := (hr w).2 ⟨fun e => hx (e ▸ h.rot_self), fun e => hw (e ▸ .inl rfl)⟩
  have hrot (t : T.HalfEdge) (ht : D.IsAt w (e t)) : e (T.rot t) = D.rot (e t) := by
    have h1 := (hc t).2
    rw [if_neg, if_neg] at h1
    · exact h1.1.symm
    · intro h2
      rw [h2, isAt_rot, isAt_rot] at ht
      exact hw ht
    · intro h2
      rw [h2, isAt_rot] at ht
      exact hw ht
  have h1 : e (T.rot t₀) = D.rot w := by rw [hrot t₀ (ht₀ ▸ .inl rfl), ht₀]
  have h2 : e (T.rot (T.rot t₀)) = D.rot (D.rot w) := by
    rw [hrot _ (h1 ▸ .inr (.inl rfl)), h1]
  have hat (t : T.HalfEdge) : D.IsAt w (e t) ↔ T.IsAt t₀ t := by
    rw [IsAt, IsAt, ← ht₀, he.eq_iff, ht₀, ← h1, he.eq_iff, h1, ← h2, he.eq_iff]
  refine ⟨t₀, fun h3 => hx (by rw [← h1, h3, ht₀]), e, he, hr, fun t => ⟨(hc t).1, ?_⟩⟩
  have h3 : (D.flip w).rot ((D.flip w).pair h₀) = D.rot (D.pair h₀) := flip_rot_of_not_isAt hw
  have h4 : (D.flip w).rot ((D.flip w).rot ((D.flip w).pair h₀)) = D.rot (D.rot (D.pair h₀)) := by
    rw [h3, flip_rot_of_not_isAt (isAt_rot.not.2 hw)]
  rw [h4, h3]
  have h5 := (hc t).2
  by_cases ht : T.IsAt t₀ t
  · have ht' := (hat t).2 ht
    rw [if_neg, if_neg] at h5 ⊢
    · refine ⟨?_, h5.2⟩
      rw [flip_rot_of_isAt ht', flip_rot_of_isAt ht, hrot _ ((hat _).2 (isAt_rot.2 ht)), hrot _ ht']
    all_goals
      intro h2
      rw [h2] at ht'
      simp only [isAt_rot] at ht'
      exact hw ht'
  · rw [flip_rot_of_not_isAt ht, flip_rot_of_not_isAt ((hat t).not.2 ht)]
    exact h5

/-- The graph with two half-edges at a trivalent vertex exchanged is the graph with the cyclic order
there reversed, up to the names of the half-edges. -/
theorem exists_equiv_asMove (hw : D.rot w ≠ w) : ∃ τ : Equiv.Perm D.HalfEdge, ∀ x,
    (D.asMove w).pair (τ x) = τ (D.pair x) ∧ D.rot (τ x) = τ ((D.flip w).rot x) ∧
      D.foot (τ x) = D.foot x := by
  have hw' : D.rot (D.rot w) ≠ w := fun e => hw ((congrArg D.rot e).symm.trans (D.rot_rot_rot w))
  have hw'' : D.rot (D.rot w) ≠ D.rot w := fun e => hw (D.rot_injective e)
  let τ : Equiv.Perm D.HalfEdge := Equiv.swap (D.rot w) (D.rot (D.rot w))
  have hw0 : τ w = w := Equiv.swap_apply_of_ne_of_ne hw.symm hw'.symm
  have hw1 : τ (D.rot w) = D.rot (D.rot w) := Equiv.swap_apply_left _ _
  have hw2 : τ (D.rot (D.rot w)) = D.rot w := Equiv.swap_apply_right _ _
  have hτ (x : D.HalfEdge) (hx : ¬ D.IsAt w x) : τ x = x :=
    Equiv.swap_apply_of_ne_of_ne (fun e => hx (.inr (.inl e))) fun e => hx (.inr (.inr e))
  refine ⟨τ, fun x => ⟨congrArg τ (congrArg D.pair (τ.symm_apply_apply x)), ?_, ?_⟩⟩
  · by_cases hx : D.IsAt w x
    · rw [flip_rot_of_isAt hx]
      rcases hx with rfl | rfl | rfl
      · rw [hw0, hw2]
      · rw [hw1, D.rot_rot_rot, hw0]
      · rw [hw2, D.rot_rot_rot, hw1]
    · rw [flip_rot_of_not_isAt hx, hτ x hx, hτ _ (isAt_rot.not.2 hx)]
  · by_cases hx : D.IsAt w x
    · have hn (y : D.HalfEdge) (hy : D.IsAt w y) : D.foot y = none := by
        by_contra hn
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hn
        have e := D.rot_eq_of_foot y a ha
        rcases hy with rfl | rfl | rfl
        exacts [hw e, hw'' e, hw'' (D.rot_injective e)]
      rw [hn x hx]
      rcases hx with rfl | rfl | rfl
      · rw [hw0, hn _ (.inl rfl)]
      · rw [hw1, hn _ (.inr (.inr rfl))]
      · rw [hw2, hn _ (.inr (.inl rfl))]
    · rw [hτ x hx]

end Flip

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ} {D : UniTrivalentGraph P.Source} {w : D.HalfEdge}

theorem IsGenerator.flip (hD : IsGenerator P k D) : IsGenerator P k (D.flip w) := by
  refine ⟨hD.1.flip, ?_, hD.2.2⟩
  rw [← hD.2.1, degree, degree, Finset.filter_congr fun x _ => flip_rot_eq_iff (w := w),
    Finset.filter_congr fun x _ => (flip_rot_eq_iff (w := w)).not]

/-- Reversing the cyclic order at a trivalent vertex changes the sign. -/
theorem jacobiClass_flip (hw : D.rot w ≠ w) :
    jacobiClass k (D.flip w) = -jacobiClass k D := by
  by_cases hD : IsGenerator P k D
  · induction hn : Fintype.card D.HalfEdge using Nat.strong_induction_on generalizing D with
    | _ n ih =>
      obtain ⟨h₀, f, T, U, h, hf, hT, hU, hT', hU', h1, h2⟩ := hD.exists_isSTUResolution hw
      have h' : (D.flip w).IsLeg h₀ :=
        ⟨flip_rot_eq_iff.2 h.rot_self, flip_rot_eq_iff.not.2 h.rot_pair_ne⟩
      have hf' : IsFreeArc (D.flip w).foot h₀ f := hf
      rw [jacobiClass_eq_sub hD h hf rfl rfl hT hU, neg_sub]
      by_cases hx : D.IsAt w (D.pair h₀)
      · exact jacobiClass_eq_sub hD.flip h' hf' rfl rfl (hU.flip_self hx h.rot_pair_ne)
          (hT.flip_self hx h.rot_pair_ne)
      · obtain ⟨t, ht, hTt⟩ := hT.flip hx hw h
        obtain ⟨u, hu, hUu⟩ := hU.flip hx hw h
        rw [jacobiClass_eq_sub hD.flip h' hf' rfl rfl hTt hUu, ih _ (hn ▸ h1) ht hT' rfl,
          ih _ (hn ▸ h2) hu hU' rfl]
        abel
  · have hD' : ¬ IsGenerator P k (D.flip w) := fun h => hD
      ((IsGenerator.flip (D := D.flip w) (w := w) h).of_equiv (.refl _)
        fun x => ⟨rfl, flip_flip_rot.symm, rfl⟩)
    rw [jacobiClass_of_not_isGenerator hD, jacobiClass_of_not_isGenerator hD', neg_zero]

theorem IsGenerator.asMove (hD : IsGenerator P k D) (hw : D.rot w ≠ w) :
    IsGenerator P k (D.asMove w) := by
  obtain ⟨τ, hτ⟩ := exists_equiv_asMove hw
  exact (hD.flip (w := w)).of_equiv τ hτ

/-- **Antisymmetry.** The graph with two half-edges at a trivalent vertex exchanged is the negative
of the graph. -/
theorem jacobiClass_asMove (hw : D.rot w ≠ w) :
    jacobiClass k (D.asMove w) = -jacobiClass k D := by
  obtain ⟨τ, hτ⟩ := exists_equiv_asMove hw
  rw [← jacobiClass_flip hw]
  exact (jacobiClass_eq_of_equiv (D := D.flip w) (D' := D.asMove w) τ hτ).symm

end UniTrivalentGraph
