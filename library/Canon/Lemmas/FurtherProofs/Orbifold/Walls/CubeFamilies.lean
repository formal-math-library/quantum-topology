/-
Families of equations on the parts of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeParts
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FaceFamilies

/-!
# The families of a cube

Between two links of a cube the parameters of the equations are the times of the changes.  They tend
to infinity along a face for each link in between.  If two changes happen in one ball, there is one
more face, at which the part inside of the wall round them splits off.  The families are found one
after the other, by the number of changes.

## Main definitions

* `FurtherProofs.Orbifold.HasFaces`: the faces of a family between two links.
* `FurtherProofs.Orbifold.CubeParts.IsSystem`: families which may be given.

## Main result

* `FurtherProofs.Orbifold.CubeParts.IsSystem.exists_families`: **the families of a cube exist**.
-/

open scoped Manifold ContDiff
open Manifold Filter
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism SingularCube

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

section HasFaces

variable {S : (Fin n → Fin (m + 1)) → FloerSlice} {K : ∀ v, Wall F (S v).datum r}

/-- Near its faces the family between `v` and `u` is joined from those before and after the links in
between, and on the rest of infinity there are no solutions of dimension one. -/
def HasFaces (p : ∀ ⦃v u⦄, u < v → Passage (K v) (K u))
    (k : ∀ ⦃v w u⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h)) (L : Slab r)
    (P : ∀ ⦃v u⦄ (h : u < v), Family (p h).bundle (Times (changes v u)))
    ⦃v u : Fin n → Fin (m + 1)⦄ (h : u < v) : Prop :=
  ∃ g : ∀ w, Times (changes v w) × Times (changes w u) → ℝ, (∀ w, ContDiff ℝ ∞ (g w)) ∧
    (∀ w (h₁ : u < w) (h₂ : w < v), (k h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁)
      (isCut_changes h₁ h₂).equiv (g w)) ∧
    ∃ ℱ, (P h).HasDimensionsAlong (p h).ends ℱ 2 ∧ cocompact (Times (changes v u)) ≤
      (⨆ w : {w // u < w ∧ w < v},
        comap (faceTime (isCut_changes w.2.1 w.2.2).equiv (g w.1)) atTop) ⊔ ℱ

end HasFaces

/-- Lengths which differ by a constant tend to infinity together. -/
private theorem comap_add_const {α : Type*} (f : α → ℝ) (d : ℝ) :
    comap (fun x => f x + d) atTop = comap f atTop := by
  conv_rhs => rw [← (OrderIso.addRight d).comap_atTop, comap_comap]
  rfl

/-- The times of a face which differ by a constant tend to infinity together. -/
theorem comap_faceTime_add_const {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (e : (Λ' × ℝ) ≃L[ℝ] Λ) (g : Λ' → ℝ) (d : ℝ) :
    comap (faceTime e fun l => g l + d) atTop = comap (faceTime e g) atTop := by
  rw [← comap_add_const _ d]
  exact congrArg (comap · atTop) (funext fun l => by rw [faceTime_add_const, sub_add_cancel])

/-- Choices one after the other. -/
private theorem exists_forall_of_measure {α : Type*} {β : α → Type*} (hβ : ∀ a, Nonempty (β a))
    (μ : α → ℕ) {C : ∀ a, (∀ b, μ b < μ a → β b) → β a → Prop}
    (h : ∀ a (f : ∀ b, β b), (∀ b, μ b < μ a → C b (fun c _ => f c) (f b)) →
      ∃ x, C a (fun b _ => f b) x) : ∃ f : ∀ a, β a, ∀ a, C a (fun b _ => f b) (f a) := by
  classical
  let F : ∀ a, β a := (measure μ).wf.fix fun a f =>
    if h : ∃ x, C a f x then h.choose else (hβ a).some
  refine ⟨F, fun a => (measure μ).wf.induction (C := fun a => C a (fun b _ => F b) (F a)) a
    fun a ih => ?_⟩
  have h1 := h a F ih
  have hF : F a = if h : ∃ x, C a (fun b _ => F b) x then h.choose else (hβ a).some :=
    (measure μ).wf.fix_eq _ a
  rw [hF, dif_pos h1]
  exact h1.choose_spec

namespace CubeParts

variable {S : (Fin n → Fin (m + 2)) → FloerSlice} {H : Fin n × Fin m → FloerSlice}
  {K : ∀ v, Wall F (S v).datum r} {J : ∀ z, Wall F (H z).datum r} {X : CubeParts K J}
  {z : Fin n × Fin m} {v w w' u : Fin n → Fin (m + 2)}

/-! ### Necks outside of the wall round two changes -/

variable (X) in
/-- The necks outside of the walls round two changes, at the links before and after them. -/
private structure OuterNecks where
  before ⦃z : Fin n × Fin m⦄ ⦃v w u : Fin n → Fin (m + 2)⦄ (hz : IsDouble z v u) (h₁ : u < w)
    (h₂ : w < v) (hw : (w z.1 : ℕ) = z.2 + 2) :
    (X.outside hz.happenBetween).Neck (X.passage h₂).toWallPart
      (X.outside (hz.of_le le_rfl h₁.le h₂.le hw hz.eq).happenBetween) (K w)
      (fun _ : Unit => (S v).datum)
      (Sum.elim (fun _ : Unit => (H z).datum) fun _ : Unit => (S u).datum) (fun _ => -1)
      (Sum.elim (fun _ => -1) fun _ => 1) swapFirst (Equiv.sumComm Unit Unit) swapFirst
  after ⦃z : Fin n × Fin m⦄ ⦃v w u : Fin n → Fin (m + 2)⦄ (hz : IsDouble z v u) (h₁ : u < w)
    (h₂ : w < v) (hw : (w z.1 : ℕ) = z.2) :
    (X.outside hz.happenBetween).Neck
      (X.outside (hz.of_le h₁.le h₂.le le_rfl hz.eq_add_two hw).happenBetween)
      (X.passage h₁).toWallPart (K w)
      (Sum.elim (fun _ : Unit => (H z).datum) fun _ : Unit => (S v).datum)
      (fun _ : Unit => (S u).datum) (Sum.elim (fun _ => -1) fun _ => -1) (fun _ => 1)
      (Equiv.sumAssoc _ _ _) ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)) (Equiv.refl _)

variable (X) in
private theorem nonempty_outerNecks (hr : 0 < r) : Nonempty (OuterNecks X) :=
  ⟨⟨fun _ _ _ _ hz h₁ h₂ _ => (X.nonempty_neck_before hr h₁ h₂ hz.happenBetween _).some,
    fun _ _ _ _ hz h₁ h₂ _ => (X.nonempty_neck_after hr h₁ h₂ hz.happenBetween _).some⟩⟩

/-! ### Joined families -/

variable (X) in
/-- Families between all links. -/
private abbrev Passages : Type _ :=
  ∀ ⦃v u : Fin n → Fin (m + 2)⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))

variable (X) in
/-- Families outside of the wall round two changes. -/
private abbrev OuterFamily (hz : IsDouble z v u) : Type _ :=
  Family (X.outside hz.happenBetween).bundle
    (EqualTimes (firstChange z) (secondChange z) (changes v u))

variable (X) in
/-- Families outside of all these walls. -/
private abbrev Outsides : Type _ :=
  ∀ ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ (hz : IsDouble z v u), X.OuterFamily hz

variable (X) in
/-- Families between the links with less than `k` changes. -/
private abbrev PassagesBelow (k : ℕ) : Type _ := ∀ ⦃v u : Fin n → Fin (m + 2)⦄ (h : u < v),
  (changes v u).card < k → Family (X.passage h).bundle (Times (changes v u))

variable (X) in
/-- Families outside of the walls round two of less than `k` changes. -/
private abbrev OutsidesBelow (k : ℕ) : Type _ :=
  ∀ ⦃z : Fin n × Fin m⦄ ⦃v u : Fin n → Fin (m + 2)⦄ (hz : IsDouble z v u),
    (changes v u).card < k → X.OuterFamily hz

/-- The family outside of the wall round two changes is joined from given ones. -/
private structure IsOuterJoined (N : OuterNecks X) (L : Slab r) (b d : ℝ) (hz : IsDouble z v u)
    (P : PassagesBelow X (changes v u).card) (Q : OutsidesBelow X (changes v u).card)
    (q : X.OuterFamily hz) : Prop where
  isComplete : (X.outside hz.happenBetween).IsComplete q (b + 14 * (changes v u).card - 7)
  before (w : Fin n → Fin (m + 2)) (h₁ : u < w) (h₂ : w < v) (hw : (w z.1 : ℕ) = z.2 + 2) :
    ∃ e g, IsFace (changes v w) (changes w u) id e g ∧ (N.before hz h₁ h₂ hw).IsJoinedAlong L q
      (P h₂ (card_changes_left_lt h₁ h₂))
      (Q (hz.of_le le_rfl h₁.le h₂.le hw hz.eq) (card_changes_right_lt h₁ h₂)) e fun l => g l + d
  after (w : Fin n → Fin (m + 2)) (h₁ : u < w) (h₂ : w < v) (hw : (w z.1 : ℕ) = z.2) :
    ∃ e g, IsFace (changes v w) (changes w u) id e g ∧ (N.after hz h₁ h₂ hw).IsJoinedAlong L q
      (Q (hz.of_le h₁.le h₂.le le_rfl hz.eq_add_two hw) (card_changes_left_lt h₁ h₂))
      (P h₁ (card_changes_right_lt h₁ h₂)) e fun l => g l + d

/-- The families between two links are joined from given ones. -/
private structure IsJoined (N : OuterNecks X) (L : Slab r) (b d : ℝ)
    (V : ∀ z, Family (X.inside z).bundle Unit) (h : u < v)
    (P : PassagesBelow X (changes v u).card) (Q : OutsidesBelow X (changes v u).card)
    (p : Family (X.passage h).bundle (Times (changes v u)))
    (q : ∀ z (hz : IsDouble z v u), X.OuterFamily hz) : Prop where
  isComplete : (X.passage h).IsComplete p (b + 14 * (changes v u).card)
  exists_isJoinedAlong (w : Fin n → Fin (m + 2)) (h₁ : u < w) (h₂ : w < v) :
    ∃ g, IsFace (changes v w) (changes w u) (order v u) (isCut_changes h₁ h₂).equiv g ∧
      (X.neck h₁ h₂).IsJoinedAlong L p (P h₂ (card_changes_left_lt h₁ h₂))
        (P h₁ (card_changes_right_lt h₁ h₂)) (isCut_changes h₁ h₂).equiv fun l => g l + d
  isJoinedAlong (z : Fin n × Fin m) (hz : IsDouble z v u) :
    (X.pairNeck hz.happenBetween).IsJoinedAlong L p (V z) (q z hz) hz.isPair.equiv fun _ => 0
  isOuterJoined (z : Fin n × Fin m) (hz : IsDouble z v u) : IsOuterJoined N L b d hz P Q (q z hz)

variable {N : OuterNecks X} {L : Slab r} {V : ∀ z, Family (X.inside z).bundle Unit}
  {P : Passages X} {Q : Outsides X} {b c d : ℝ}

/-! ### Outside of the wall round two changes -/

variable (N L P Q d) in
/-- The condition `p` at the function `f` says that a family outside of the wall round two changes
is joined at the link `w` before or after them. -/
private def IsOuterFace (hz : IsDouble z v u) (h₁ : u < w) (h₂ : w < v)
    (f : EqualTimes (firstChange z) (secondChange z) (changes v u) → ℝ)
    (p : X.OuterFamily hz → Prop) : Prop :=
  (∃ (hw : (w z.1 : ℕ) = z.2 + 2) (e : _) (g : _), IsFace (changes v w) (changes w u) id e g ∧
    f = faceTime e (fun l => g l + d) ∧ ∀ q, p q → (N.before hz h₁ h₂ hw).IsJoinedAlong L q (P h₂)
      (Q (hz.of_le le_rfl h₁.le h₂.le hw hz.eq)) e fun l => g l + d) ∨
  ∃ (hw : (w z.1 : ℕ) = z.2) (e : _) (g : _), IsFace (changes v w) (changes w u) id e g ∧
    f = faceTime e (fun l => g l + d) ∧ ∀ q, p q → (N.after hz h₁ h₂ hw).IsJoinedAlong L q
      (Q (hz.of_le h₁.le h₂.le le_rfl hz.eq_add_two hw)) (P h₁) e fun l => g l + d

private theorem isMorse (N N' : FloerSlice) :
    ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
  Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse

private theorem isMorse' (N N' N'' : FloerSlice) : ∀ k, (Sum.elim (fun _ : Unit => N''.datum)
    (slice (fun _ : Unit => N) fun _ : Unit => N') k).IsMorse :=
  Sum.rec (fun _ => N''.isMorse) (isMorse N N')

private theorem exists_isOuterFace (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hc : 2 ≤ c)
    (hr : c + 2 ≤ r) (hL : c ≤ L.lower) (hL' : L.upper + c ≤ 2 * r) (hz : IsDouble z v u)
    (h₁ : u < w) (h₂ : w < v) (hw : (w z.1 : ℕ) ≠ z.2 + 1)
    (hP₁ : (X.passage h₁).IsComplete (P h₁) c) (hP₂ : (X.passage h₂).IsComplete (P h₂) c)
    (hQ₁ : ∀ h : IsDouble z w u, (X.outside h.happenBetween).IsComplete (Q h) c)
    (hQ₂ : ∀ h : IsDouble z v w, (X.outside h.happenBetween).IsComplete (Q h) c) :
    ∃ f p, (X.outside hz.happenBetween).HasFace (c + 5) f p ∧
      IsOuterFace N L P Q d hz h₁ h₂ f p := by
  have h3 : (u z.1 : ℕ) ≤ w z.1 := h₁.le z.1
  have h4 : (w z.1 : ℕ) ≤ v z.1 := h₂.le z.1
  rw [hz.eq] at h3
  rw [hz.eq_add_two] at h4
  have h5 : (w z.1 : ℕ) = z.2 + 2 ∨ (w z.1 : ℕ) = z.2 := by omega
  rcases h5 with h5 | h5
  · have hz' : IsDouble z w u := hz.of_le le_rfl h₁.le h₂.le h5 hz.eq
    obtain ⟨e, g, hg⟩ := (isCut_changes h₁ h₂).exists_isFace_right hz'.firstChange_mem
      hz'.secondChange_mem
    exact ⟨_, _, (N.before hz h₁ h₂ h5).hasFace hM (S w).isMorse (isMorse' _ _ _) hc hr hL hL' hP₂
      (hQ₁ hz') e (hg.contDiff.add contDiff_const), .inl ⟨h5, e, g, hg, rfl, fun _ => id⟩⟩
  · have hz' : IsDouble z v w := hz.of_le h₁.le h₂.le le_rfl hz.eq_add_two h5
    obtain ⟨e, g, hg⟩ := (isCut_changes h₁ h₂).exists_isFace_left hz'.firstChange_mem
      hz'.secondChange_mem
    exact ⟨_, _, (N.after hz h₁ h₂ h5).hasFace hM (S w).isMorse (isMorse' _ _ _) hc hr hL hL'
      (hQ₂ hz') hP₁ e (hg.contDiff.add contDiff_const), .inr ⟨h5, e, g, hg, rfl, fun _ => id⟩⟩

section Step

variable (hd : 0 ≤ d) (hs : IsShort v u)
  (ih : ∀ ⦃v' u'⦄ (h' : u' < v'), (changes v' u').card < (changes v u).card → IsShort v' u' →
    IsJoined N L b d V h' (fun _ _ h _ => P h) (fun _ _ _ h _ => Q h) (P h') fun _ hz => Q hz)
include hd hs ih

/-- Corners outside of the wall round two changes. -/
private theorem exists_coincidesAt_outside (hz : IsDouble z v u) (hc : 0 ≤ c) (hcr : c < r)
    (hc' : b + 14 * ((changes v u).card : ℝ) - 14 ≤ c) (h₁ : u < w') (h₂ : w' < w) (h₃ : w < v)
    {f f' : EqualTimes (firstChange z) (secondChange z) (changes v u) → ℝ}
    {p p' : X.OuterFamily hz → Prop}
    (h : IsOuterFace N L P Q d hz (h₁.trans h₂) h₃ f p)
    (h' : IsOuterFace N L P Q d hz h₁ (h₂.trans h₃) f' p')
    {q q' : X.OuterFamily hz} (hq : p q) (hq' : p' q') :
    ∃ a, ∀ l, a ≤ f l → a ≤ f' l → q.CoincidesAt l q' l := by
  have h₁₂ := h₁.trans h₂
  have h₂₃ := h₂.trans h₃
  have hs' := hs.left h₁.le h₂₃.le
  have ih₁ := ih h₂₃ (card_changes_left_lt h₁ h₂₃) hs'
  have ih₂ := ih h₁₂ (card_changes_right_lt h₁₂ h₃) (hs.right h₁₂.le h₃.le)
  have h4 := (card_changes_right_lt h₂ h₃).trans (card_changes_left_lt h₁ h₂₃)
  have ih₃ := ih h₂ h4 (hs'.right h₂.le h₃.le)
  have h5 : b + 14 * ((changes w w').card : ℝ) ≤ c := by
    have h6 : ((changes w w').card : ℝ) + 1 ≤ (changes v u).card := by exact_mod_cast h4
    linarith
  have h6 : (w' z.1 : ℕ) ≤ w z.1 := h₂.le z.1
  rcases h with ⟨hw, e, g, hg, rfl, hp⟩ | ⟨hw, e, g, hg, rfl, hp⟩ <;>
    rcases h' with ⟨hw', e', g', hg', rfl, hp'⟩ | ⟨hw', e', g', hg', rfl, hp'⟩
  · obtain ⟨g₁₂, k₁₂, j₁₂⟩ := ih₁.exists_isJoinedAlong w h₂ h₃
    obtain ⟨e₂₃, g₂₃, k₂₃, j₂₃⟩ :=
      (ih₂.isOuterJoined z (hz.of_le le_rfl h₁₂.le h₃.le hw hz.eq)).before w' h₁ h₂ hw'
    rw [hs.order_eq_id hz h₁.le le_rfl fun h => by have := h.eq; omega] at k₁₂
    exact WallPart.Neck.exists_coincidesAt_of_isFace (X.areApart_left h₁ h₂) hd (hp q hq) j₂₃
      (hp' q' hq') j₁₂ hc hcr (ih₃.isComplete.mono h5).isCylindricalAfter hg k₂₃ hg' k₁₂
      (isCut_changes h₂ h₃) (isCut_changes h₁ h₂)
  · obtain ⟨e₁₂, g₁₂, k₁₂, j₁₂⟩ :=
      (ih₁.isOuterJoined z (hz.of_le h₁.le h₂₃.le le_rfl hz.eq_add_two hw')).before w h₂ h₃ hw
    obtain ⟨e₂₃, g₂₃, k₂₃, j₂₃⟩ :=
      (ih₂.isOuterJoined z (hz.of_le le_rfl h₁₂.le h₃.le hw hz.eq)).after w' h₁ h₂ hw'
    exact WallPart.Neck.exists_coincidesAt_of_isFace (X.areApart_left h₁ h₂) hd (hp q hq) j₂₃
      (hp' q' hq') j₁₂ hc hcr ((ih₃.isOuterJoined z (hz.of_le h₁.le h₂.le h₃.le hw
        hw')).isComplete.mono (by linarith)).isCylindricalAfter hg k₂₃ hg' k₁₂ (isCut_changes h₂ h₃)
      (isCut_changes h₁ h₂)
  · omega
  · obtain ⟨e₁₂, g₁₂, k₁₂, j₁₂⟩ :=
      (ih₁.isOuterJoined z (hz.of_le h₁.le h₂₃.le le_rfl hz.eq_add_two hw')).after w h₂ h₃ hw
    obtain ⟨g₂₃, k₂₃, j₂₃⟩ := ih₂.exists_isJoinedAlong w' h₁ h₂
    rw [hs.order_eq_id hz le_rfl h₃.le fun h => by have := h.eq_add_two; omega] at k₂₃
    exact WallPart.Neck.exists_coincidesAt_of_isFace (X.areApart_left h₁ h₂) hd (hp q hq) j₂₃
      (hp' q' hq') j₁₂ hc hcr (ih₃.isComplete.mono h5).isCylindricalAfter hg k₂₃ hg' k₁₂
      (isCut_changes h₂ h₃) (isCut_changes h₁ h₂)

/-- The families outside of the wall round two changes exist. -/
private theorem exists_isOuterJoined (hb : 0 ≤ b) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hz : IsDouble z v u) (hc : b + 14 * ((changes v u).card : ℝ) ≤ c) (hr : c + 2 ≤ r)
    (hL : c ≤ L.lower) (hL' : L.upper + c ≤ 2 * r) :
    ∃ q, IsOuterJoined N L b d hz (fun _ _ h _ => P h) (fun _ _ _ h _ => Q h) q := by
  set c₀ : ℝ := b + 14 * (changes v u).card - 14 with hc₀
  have h2 : (2 : ℝ) ≤ (changes v u).card := by
    exact_mod_cast Finset.one_lt_card.2
      ⟨_, hz.firstChange_mem, _, hz.secondChange_mem, firstChange_ne_secondChange z⟩
  have hk {v' u' : Fin n → Fin (m + 2)} (h : (changes v' u').card < (changes v u).card) :
      b + 14 * ((changes v' u').card : ℝ) ≤ c₀ := by
    have h6 : ((changes v' u').card : ℝ) + 1 ≤ (changes v u).card := by exact_mod_cast h
    linarith
  have h3 (w : {w : Fin n → Fin (m + 2) // u < w ∧ w < v ∧ (w z.1 : ℕ) ≠ z.2 + 1}) :
      ∃ f p, (X.outside hz.happenBetween).HasFace (c₀ + 5) f p ∧
        IsOuterFace N L P Q d hz w.2.1 w.2.2.1 f p := by
    have k₁ := ih w.2.1 (card_changes_right_lt w.2.1 w.2.2.1) (hs.right w.2.1.le w.2.2.1.le)
    have k₂ := ih w.2.2.1 (card_changes_left_lt w.2.1 w.2.2.1) (hs.left w.2.1.le w.2.2.1.le)
    have k₃ := hk (card_changes_right_lt w.2.1 w.2.2.1)
    have k₄ := hk (card_changes_left_lt w.2.1 w.2.2.1)
    exact exists_isOuterFace hM (by linarith) (by linarith) (by linarith) (by linarith) hz w.2.1
      w.2.2.1 w.2.2.2 (k₁.isComplete.mono k₃) (k₂.isComplete.mono k₄)
      (fun h => (k₁.isOuterJoined z h).isComplete.mono (by linarith))
      fun h => (k₂.isOuterJoined z h).isComplete.mono (by linarith)
  choose f p h4 h5 using h3
  have hf (w) (τ : EqualTimes (firstChange z) (secondChange z) (changes v u))
      (h : 2 ≤ f w τ ∨ 2 ≤ gap (changes v w.1) (changes w.1 u) τ.1) :
      f w τ + d = gap (changes v w.1) (changes w.1 u) τ.1 := by
    rcases h5 w with ⟨-, e, g, hg, hf, -⟩ | ⟨-, e, g, hg, hf, -⟩ <;>
    · rw [hf, faceTime_add_const] at h ⊢
      rw [sub_add_cancel]
      exact hg.time_eq τ (h.imp_left fun h => by linarith)
  have h6 {w w'} {q q'} (h : w'.1 < w.1) (hq : p w q) (hq' : p w' q') :
      ∃ a, ∀ l, a ≤ f w l → a ≤ f w' l → q.CoincidesAt l q' l :=
    exists_coincidesAt_outside hd hs ih (c := c₀) hz (by linarith) (by linarith) le_rfl w'.2.1 h
      w.2.2.1 (h5 w) (h5 w') hq hq'
  have h7 (w w' q q') (hne : w ≠ w') (hq : p w q) (hq' : p w' q') :
      ∃ a, ∀ l, a ≤ f w l → a ≤ f w' l → q.CoincidesAt l q' l := by
    by_cases h7 : w.1 ≤ w'.1 ∨ w'.1 ≤ w.1
    · rcases h7 with h7 | h7
      · obtain ⟨a, ha⟩ := h6 (lt_of_le_of_ne h7 fun h => hne (Subtype.ext h)) hq' hq
        exact ⟨a, fun l hl hl' => (ha l hl' hl).symm⟩
      · exact h6 (lt_of_le_of_ne h7 fun h => hne (Subtype.ext h.symm)) hq hq'
    · refine ⟨2, fun l hl hl' => (h7 (le_or_le_of_le_gap w.2.1.le w.2.2.1.le w'.2.1.le w'.2.2.1.le
        (τ := l.1) ?_ ?_)).elim⟩
      · rw [← hf w l (.inl hl)]
        linarith
      · rw [← hf w' l (.inl hl')]
        linarith
  obtain ⟨q, hq, hq'⟩ := WallPart.exists_isComplete_of_hasFace (isMorse' (S v) (S u) (H z))
    (Sum.rec (fun _ => (H z).exists_detects) (Sum.rec (fun _ => (S v).exists_detects)
      fun _ => (S u).exists_detects)) (c := c₀ + 5) (by linarith) h4
    ((hz.cocompact_le_iSup_comap hs fun w τ h => hf w τ (.inr h)).trans_eq
      (iSup_congr fun w => comap_add_const (f w) d)) h7
  refine ⟨q, hq.mono (by linarith), fun w h₁ h₂ hw => ?_, fun w h₁ h₂ hw => ?_⟩ <;>
    rcases h5 ⟨w, h₁, h₂, by omega⟩ with ⟨hw', e, g, hg, -, hp⟩ | ⟨hw', e, g, hg, -, hp⟩
  · exact ⟨e, g, hg, hp q (hq' _)⟩
  · exact absurd (hw.symm.trans hw') (by omega)
  · exact absurd (hw.symm.trans hw') (by omega)
  · exact ⟨e, g, hg, hp q (hq' _)⟩

/-! ### Between two links -/

/-- Corners between the faces at two links. -/
private theorem exists_coincidesAt_links (hc : 0 ≤ c) (hcr : c < r)
    (hc' : b + 14 * ((changes v u).card : ℝ) - 14 ≤ c) (h₁ : u < w') (h₂ : w' < w) (h₃ : w < v)
    {g : Times (changes v w) × Times (changes w u) → ℝ} (hg : IsFace (changes v w) (changes w u)
      (order v u) (isCut_changes (h₁.trans h₂) h₃).equiv g)
    {g' : Times (changes v w') × Times (changes w' u) → ℝ} (hg' : IsFace (changes v w')
      (changes w' u) (order v u) (isCut_changes h₁ (h₂.trans h₃)).equiv g')
    {p p' : Family (X.passage (h₁.trans (h₂.trans h₃))).bundle (Times (changes v u))}
    (hp : (X.neck (h₁.trans h₂) h₃).IsJoinedAlong L p (P h₃) (P (h₁.trans h₂))
      (isCut_changes (h₁.trans h₂) h₃).equiv fun l => g l + d)
    (hp' : (X.neck h₁ (h₂.trans h₃)).IsJoinedAlong L p' (P (h₂.trans h₃)) (P h₁)
      (isCut_changes h₁ (h₂.trans h₃)).equiv fun l => g' l + d) :
    ∃ a, ∀ l, a ≤ faceTime (isCut_changes (h₁.trans h₂) h₃).equiv (fun l => g l + d) l →
      a ≤ faceTime (isCut_changes h₁ (h₂.trans h₃)).equiv (fun l => g' l + d) l →
        p.CoincidesAt l p' l := by
  have h4 := (card_changes_right_lt h₂ h₃).trans (card_changes_left_lt h₁ (h₂.trans h₃))
  have h5 : b + 14 * ((changes w w').card : ℝ) ≤ c := by
    have h6 : ((changes w w').card : ℝ) + 1 ≤ (changes v u).card := by exact_mod_cast h4
    linarith
  have hs' := hs.left h₁.le (h₂.trans h₃).le
  obtain ⟨g₁₂, k₁₂, j₁₂⟩ := (ih (h₂.trans h₃) (card_changes_left_lt h₁ (h₂.trans h₃))
    hs').exists_isJoinedAlong w h₂ h₃
  obtain ⟨g₂₃, k₂₃, j₂₃⟩ := (ih (h₁.trans h₂) (card_changes_right_lt (h₁.trans h₂) h₃)
    (hs.right (h₁.trans h₂).le h₃.le)).exists_isJoinedAlong w' h₁ h₂
  exact WallPart.Neck.exists_coincidesAt_of_row (X.areApart_left h₁ h₂) hp j₂₃ hp' j₁₂ hc hcr
    ((ih h₂ h4 (hs'.right h₂.le h₃.le)).isComplete.mono h5).isCylindricalAfter (a := 2)
    fun l ht ht' => by
      rw [faceTime_add_const] at ht ht'
      simp only [faceTime_add_const, faceMap_add_const]
      exact exists_corner hs h₁ h₂ h₃ hg hg' k₁₂ k₂₃ (by linarith) (by linarith)

/-- Corners between the face at a link and the face at the wall round two changes. -/
private theorem exists_coincidesAt_double (hz : IsDouble z v u) (hc : 0 ≤ c) (hcr : c < r)
    (hc' : b + 14 * ((changes v u).card : ℝ) - 14 ≤ c) (h₁ : u < w) (h₂ : w < v)
    {q : X.OuterFamily hz}
    (hq : IsOuterJoined N L b d hz (fun _ _ h _ => P h) (fun _ _ _ h _ => Q h) q)
    {g : Times (changes v w) × Times (changes w u) → ℝ} (hg : IsFace (changes v w) (changes w u)
      (order v u) (isCut_changes h₁ h₂).equiv g)
    {p p' : Family (X.passage (h₁.trans h₂)).bundle (Times (changes v u))}
    (hp : (X.pairNeck hz.happenBetween).IsJoinedAlong L p (V z) q hz.isPair.equiv fun _ => 0)
    (hp' : (X.neck h₁ h₂).IsJoinedAlong L p' (P h₂) (P h₁)
      (isCut_changes h₁ h₂).equiv fun l => g l + d) :
    ∃ a, ∀ l, a ≤ faceTime hz.isPair.equiv (fun _ => 0) l →
      a ≤ faceTime (isCut_changes h₁ h₂).equiv (fun l => g l + d) l → p.CoincidesAt l p' l := by
  have ih₁ := ih h₁ (card_changes_right_lt h₁ h₂) (hs.right h₁.le h₂.le)
  have ih₂ := ih h₂ (card_changes_left_lt h₁ h₂) (hs.left h₁.le h₂.le)
  have hk {v' u' : Fin n → Fin (m + 2)} (h : (changes v' u').card < (changes v u).card) :
      b + 14 * ((changes v' u').card : ℝ) - 7 ≤ c := by
    have h6 : ((changes v' u').card : ℝ) + 1 ≤ (changes v u).card := by exact_mod_cast h
    linarith
  have h3 : (u z.1 : ℕ) ≤ w z.1 := h₁.le z.1
  have h4 : (w z.1 : ℕ) ≤ v z.1 := h₂.le z.1
  rw [hz.eq] at h3
  rw [hz.eq_add_two] at h4
  rw [order_of_isDouble hs hz] at hg
  have h5 : (w z.1 : ℕ) = z.2 + 2 ∨ (w z.1 : ℕ) = z.2 ∨ (w z.1 : ℕ) = z.2 + 1 := by omega
  rcases h5 with h5 | h5 | h5
  · have hz' : IsDouble z w u := hz.of_le le_rfl h₁.le h₂.le h5 hz.eq
    obtain ⟨e₂₃, g₂₃, k₂₃, j₂₃⟩ := hq.before w h₁ h₂ h5
    exact WallPart.Neck.exists_coincidesAt_of_fork (X.areApart_first hz'.happenBetween) hp j₂₃ hp'
      (ih₁.isJoinedAlong z hz') hc hcr ((ih₁.isOuterJoined z hz').isComplete.mono
        (hk (card_changes_right_lt h₁ h₂))).isCylindricalAfter (a := 2) fun l ht ht' => by
          rw [faceTime_add_const] at ht'
          simp only [faceTime_add_const, faceMap_add_const]
          exact hz.isPair.exists_corner_right hg (by linarith) ht hz'.isPair
            (fun h => (firstChange_mem_changes.1 h).1.not_gt (by omega))
            (fun h => (secondChange_mem_changes.1 h).1.not_gt (by omega)) k₂₃
  · have hz' : IsDouble z v w := hz.of_le h₁.le h₂.le le_rfl hz.eq_add_two h5
    obtain ⟨e₂₃, g₂₃, k₂₃, j₂₃⟩ := hq.after w h₁ h₂ h5
    exact WallPart.Neck.exists_coincidesAt_of_row (X.areApart_last hz'.happenBetween) hp j₂₃ hp'
      (ih₂.isJoinedAlong z hz') hc hcr ((ih₂.isOuterJoined z hz').isComplete.mono
        (hk (card_changes_left_lt h₁ h₂))).isCylindricalAfter (a := 2) fun l ht ht' => by
          rw [faceTime_add_const] at ht'
          simp only [faceTime_add_const, faceMap_add_const]
          exact hz.isPair.exists_corner_left hg (by linarith) ht hz'.isPair
            (fun h => (firstChange_mem_changes.1 h).2.not_ge (by omega))
            (fun h => (secondChange_mem_changes.1 h).2.not_ge (by omega)) k₂₃
  · refine ⟨2, fun l ht ht' => ?_⟩
    rw [faceTime_add_const] at ht'
    have h6 : 2 ≤ gap (changes v w) (changes w u) (reorder (firstChange z) (secondChange z) l.1) :=
      (hg.time_eq l (.inl (by linarith))) ▸ (by linarith)
    have h7 := add_one_le_of_le_gap h6
      (firstChange_mem_changes.2 ⟨h5.le, by rw [hz.eq_add_two]; omega⟩)
      (secondChange_mem_changes.2 ⟨hz.eq.le, by omega⟩)
    rw [reorder_eq_self (firstChange_ne_secondChange z) h7] at h7
    rw [hz.isPair.faceTime_equiv] at ht
    linarith

/-- The families between two links exist. -/
private theorem exists_isJoined (hb : 0 ≤ b) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hV : ∀ z, (X.inside z).IsComplete (V z) 7) (h : u < v)
    (hc : b + 14 * ((changes v u).card : ℝ) ≤ c) (hr : c + 2 ≤ r) (hL : c ≤ L.lower)
    (hL' : L.upper + c ≤ 2 * r) :
    ∃ p q, IsJoined N L b d V h (fun _ _ h _ => P h) (fun _ _ _ h _ => Q h) p q := by
  have h0 : (1 : ℝ) ≤ (changes v u).card := by exact_mod_cast (changes_nonempty h).card_pos
  have hk {v' u' : Fin n → Fin (m + 2)} (h : (changes v' u').card < (changes v u).card) :
      b + 14 * ((changes v' u').card : ℝ) ≤ b + 14 * (changes v u).card - 7 := by
    have h6 : ((changes v' u').card : ℝ) + 1 ≤ (changes v u).card := by exact_mod_cast h
    linarith
  choose q hq using fun z (hz : IsDouble z v u) =>
    exists_isOuterJoined hd hs ih hb hM hz hc hr hL hL'
  have h1 (w : Fin n → Fin (m + 2)) : ∃ g : Times (changes v w) × Times (changes w u) → ℝ,
      ∀ (h₁ : u < w) (h₂ : w < v), IsFace (changes v w) (changes w u) (order v u)
        (isCut_changes h₁ h₂).equiv g := by
    by_cases hw : u < w ∧ w < v
    · obtain ⟨g, hg⟩ := exists_isFace hs hw.1 hw.2
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨0, fun h₁ h₂ => (hw ⟨h₁, h₂⟩).elim⟩
  choose g hg using h1
  let f : {w : Fin n → Fin (m + 2) // u < w ∧ w < v} ⊕ {z // IsDouble z v u} →
      Times (changes v u) → ℝ :=
    Sum.elim (fun w => faceTime (isCut_changes w.2.1 w.2.2).equiv fun l => g w.1 l + d)
      fun z => faceTime z.2.isPair.equiv fun _ => 0
  let C : {w : Fin n → Fin (m + 2) // u < w ∧ w < v} ⊕ {z // IsDouble z v u} →
      Family (X.passage h).bundle (Times (changes v u)) → Prop :=
    Sum.elim (fun w p => (X.neck w.2.1 w.2.2).IsJoinedAlong L p (P w.2.2) (P w.2.1)
      (isCut_changes w.2.1 w.2.2).equiv fun l => g w.1 l + d) fun z p =>
        (X.pairNeck z.2.happenBetween).IsJoinedAlong L p (V z.1) (q z.1 z.2) z.2.isPair.equiv
          fun _ => 0
  have h2 (i) : (X.passage h).HasFace (b + 14 * (changes v u).card - 7 + 5) (f i) (C i) := by
    obtain ⟨w, h₁, h₂⟩ | ⟨z, hz⟩ := i
    · exact (X.neck h₁ h₂).hasFace hM (S w).isMorse (isMorse _ _) (by linarith) (by linarith)
        (by linarith) (by linarith) ((ih h₂ (card_changes_left_lt h₁ h₂)
          (hs.left h₁.le h₂.le)).isComplete.mono (hk (card_changes_left_lt h₁ h₂)))
        ((ih h₁ (card_changes_right_lt h₁ h₂) (hs.right h₁.le h₂.le)).isComplete.mono
          (hk (card_changes_right_lt h₁ h₂))) _ ((hg w h₁ h₂).contDiff.add contDiff_const)
    · exact (X.pairNeck hz.happenBetween).hasFace hM (H z).isMorse (isMorse _ _) (by linarith)
        (by linarith) (by linarith) (by linarith) ((hV z).mono (by linarith)) (hq z hz).isComplete _
        contDiff_const
  have h3 {w w'} {p p'} (h5 : w'.1 < w.1) (hp : C (.inl w) p) (hp' : C (.inl w') p') :
      ∃ a, ∀ l, a ≤ f (.inl w) l → a ≤ f (.inl w') l → p.CoincidesAt l p' l :=
    exists_coincidesAt_links hd hs ih (c := b + 14 * (changes v u).card - 7) (by linarith)
      (by linarith) (by linarith) w'.2.1 h5 w.2.2 (hg w.1 w.2.1 w.2.2) (hg w'.1 w'.2.1 w'.2.2) hp
      hp'
  have h4 {z w} {p p'} (hp : C (.inr z) p) (hp' : C (.inl w) p') :
      ∃ a, ∀ l, a ≤ f (.inr z) l → a ≤ f (.inl w) l → p.CoincidesAt l p' l :=
    exists_coincidesAt_double hd hs ih (c := b + 14 * (changes v u).card - 7) z.2 (by linarith)
      (by linarith) (by linarith) w.2.1 w.2.2 (hq z.1 z.2) (hg w.1 w.2.1 w.2.2) hp hp'
  have hgap (w) {l} (hl : 2 ≤ f (.inl w) l) :
      2 ≤ gap (changes v w.1) (changes w.1 u) (order v u l.1) := by
    have h5 : 2 ≤ faceTime _ (g w.1) l - d := hl.trans_eq (faceTime_add_const _ _ _ _)
    rw [← (hg w.1 w.2.1 w.2.2).time_eq l (.inl (by linarith))]
    linarith
  have h5 (b b' p p') (hne : b ≠ b') (hp : C b p) (hp' : C b' p') :
      ∃ a, ∀ l, a ≤ f b l → a ≤ f b' l → p.CoincidesAt l p' l := by
    obtain w | z := b <;> obtain w' | z' := b'
    · by_cases h7 : w.1 ≤ w'.1 ∨ w'.1 ≤ w.1
      · rcases h7 with h7 | h7
        · obtain ⟨a, ha⟩ := h3 (lt_of_le_of_ne h7 fun h => hne (congrArg _ (Subtype.ext h))) hp' hp
          exact ⟨a, fun l hl hl' => (ha l hl' hl).symm⟩
        · exact h3 (lt_of_le_of_ne h7 fun h => hne (congrArg _ (Subtype.ext h.symm))) hp hp'
      · exact ⟨2, fun l hl hl' => (h7 (le_or_le_of_le_gap w.2.1.le w.2.2.le w'.2.1.le w'.2.2.le
          (τ := order v u l.1) (hgap w hl) (hgap w' hl'))).elim⟩
    · obtain ⟨a, ha⟩ := h4 hp' hp
      exact ⟨a, fun l hl hl' => (ha l hl' hl).symm⟩
    · exact h4 hp hp'
    · exact (hne (congrArg _ (Subtype.ext (hs.eq_of_isDouble z.2 z'.2)))).elim
  obtain ⟨p, hp, hp'⟩ := WallPart.exists_isComplete_of_hasFace (isMorse (S v) (S u))
    (Sum.rec (fun _ => (S v).exists_detects) fun _ => (S u).exists_detects) (by linarith) h2
    (by
      rw [iSup_sum]
      refine (cocompact_le_iSup_comap_links hs h hg).trans_eq (congrArg (· ⊔ _) ?_)
      exact iSup_congr fun w => (comap_faceTime_add_const _ _ _).symm) h5
  exact ⟨p, q, hp.mono (by linarith), fun w h₁ h₂ => ⟨g w, hg w h₁ h₂, hp' (.inl ⟨w, h₁, h₂⟩)⟩,
    fun z hz => hp' (.inr ⟨z, hz⟩), hq⟩

end Step

/-- **A system of families** which start from the links in `B`.  All links below these belong to
`B`, and there is at most one change in each ball.  The families are complete, and near their faces
they are joined from those before and after the links in between.  The necks are shorter than the
gaps between the changes by a constant. -/
structure IsSystem (X : CubeParts K J) (L : Slab r) (b : ℝ) (B : Set (Fin n → Fin (m + 2)))
    (P : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))) : Prop where
  isLowerSet : IsLowerSet B
  le_one : ∀ v ∈ B, ∀ i, (v i : ℕ) ≤ 1
  isComplete ⦃v u : Fin n → Fin (m + 2)⦄ (h : u < v) : v ∈ B → (X.passage h).IsComplete (P h) b
  exists_isJoinedAlong : ∃ d, 0 ≤ d ∧ ∀ ⦃v w u : Fin n → Fin (m + 2)⦄ (h₁ : u < w) (h₂ : w < v),
    v ∈ B → ∃ g, IsFace (changes v w) (changes w u) id (isCut_changes h₁ h₂).equiv g ∧
      (X.neck h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁) (isCut_changes h₁ h₂).equiv
        fun l => g l + d

/-- No families are given. -/
theorem isSystem_empty (X : CubeParts K J) (L : Slab r) :
    X.IsSystem L 0 ∅ fun _ _ h => (X.passage h).late.family _ :=
  ⟨isLowerSet_empty, fun _ h => h.elim, fun _ _ _ h => h.elim, 0, le_rfl,
    fun _ _ _ _ _ h => h.elim⟩

/-- The families of a system are joined from each other. -/
private theorem IsSystem.isJoined {B : Set (Fin n → Fin (m + 2))}
    {G : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))}
    (hG : X.IsSystem L b B G)
    (hd : ∀ ⦃v w u : Fin n → Fin (m + 2)⦄ (h₁ : u < w) (h₂ : w < v), v ∈ B →
      ∃ g, IsFace (changes v w) (changes w u) id (isCut_changes h₁ h₂).equiv g ∧
        (X.neck h₁ h₂).IsJoinedAlong L (G (h₁.trans h₂)) (G h₂) (G h₁) (isCut_changes h₁ h₂).equiv
          fun l => g l + d) (h : u < v) (hv : v ∈ B)
    {P : PassagesBelow X (changes v u).card} {Q : OutsidesBelow X (changes v u).card}
    (hP : ∀ ⦃v' u'⦄ (h' : u' < v') (hc : (changes v' u').card < (changes v u).card), v' ∈ B →
      P h' hc = G h') (q : ∀ z (hz : IsDouble z v u), X.OuterFamily hz) :
    IsJoined N L b d V h P Q (G h) q := by
  have h1 (z) : ¬IsDouble z v u := fun hz => by
    have h1 := hG.le_one v hv z.1
    have h2 := hz.eq_add_two
    omega
  refine ⟨(hG.isComplete h hv).mono ?_, fun w h₁ h₂ => ?_, fun z hz => (h1 z hz).elim,
    fun z hz => (h1 z hz).elim⟩
  · have h2 : (0 : ℝ) ≤ (changes v u).card := Nat.cast_nonneg _
    linarith
  · rw [hP _ _ hv, hP _ _ (hG.isLowerSet h₂.le hv), show order v u = id from
      funext (order_of_not_isDouble h1)]
    exact hd h₁ h₂ hv

/-- **The families of a cube exist.**  Between two links of a tower with at most two changes in its
ball, the families have their faces at the links in between and at the wall round the two
changes.  Those of a system may be given. -/
theorem IsSystem.exists_families {B : Set (Fin n → Fin (m + 2))}
    {G : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u))}
    (hG : X.IsSystem L b B G) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hb : 0 ≤ b)
    (hc : b + 14 * ((n : ℝ) + 1) ≤ c) (hr : c + 2 ≤ r) (hL : c ≤ L.lower)
    (hL' : L.upper + c ≤ 2 * r) (hV : ∀ z, (X.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (X.inside z).ends ⊤ 1) :
    ∃ (P : ∀ ⦃v u⦄ (h : u < v), Family (X.passage h).bundle (Times (changes v u)))
      (Q : ∀ ⦃z v u⦄ (hz : IsDouble z v u), Family (X.outside hz.happenBetween).bundle
        (EqualTimes (firstChange z) (secondChange z) (changes v u))),
      (∀ ⦃v u⦄ (h : u < v), v ∈ B → P h = G h) ∧ ∀ ⦃v u⦄ (h : u < v), IsShort v u →
        (X.passage h).IsComplete (P h) c ∧ HasFaces X.passage X.neck L P h ∧
          ∀ z (hz : IsDouble z v u), (X.outside hz.happenBetween).IsComplete (Q hz) c ∧
            (X.pairNeck hz.happenBetween).IsJoinedAlong L (P h) (V z) (Q hz) hz.isPair.equiv
              fun _ => 0 := by
  obtain ⟨d, hd, hGd⟩ := hG.exists_isJoinedAlong
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hc' {v u : Fin n → Fin (m + 2)} (hs : IsShort v u) (h : u < v) :
      b + 14 * ((changes v u).card : ℝ) ≤ c := by
    have h2 : ((changes v u).card : ℝ) ≤ n + 1 := by exact_mod_cast hs.card_changes_le h.le
    linarith
  obtain ⟨N⟩ := nonempty_outerNecks X (by linarith)
  refine Exists.elim (exists_forall_of_measure
    (α := {a : (Fin n → Fin (m + 2)) × (Fin n → Fin (m + 2)) // a.2 < a.1})
    (β := fun a => Family (X.passage a.2).bundle (Times (changes a.1.1 a.1.2)) ×
      ∀ z (hz : IsDouble z a.1.1 a.1.2), X.OuterFamily hz)
    (fun a => ⟨((X.passage a.2).late.family _,
      fun z hz => (X.outside hz.happenBetween).late.family _)⟩)
    (fun a => (changes a.1.1 a.1.2).card)
    (C := fun a f x => (a.1.1 ∈ B → x.1 = G a.2) ∧ (IsShort a.1.1 a.1.2 → IsJoined N L b d V a.2
      (fun v u h h' => (f ⟨(v, u), h⟩ h').1) (fun z v u hz h' => (f ⟨(v, u), hz.lt⟩ h').2 z hz)
      x.1 x.2)) fun a f ih => ?_) fun f hf => ?_
  · by_cases hB : a.1.1 ∈ B
    · exact ⟨(G a.2, (f a).2), fun _ => rfl, fun _ => hG.isJoined hGd a.2 hB
        (fun v' u' h' hc' => (ih ⟨(v', u'), h'⟩ hc').1) _⟩
    by_cases hs : IsShort a.1.1 a.1.2
    · obtain ⟨p, q, h⟩ := exists_isJoined (P := fun v u h => (f ⟨(v, u), h⟩).1)
        (Q := fun z v u hz => (f ⟨(v, u), hz.lt⟩).2 z hz) hd hs
        (fun v' u' h' h => (ih ⟨(v', u'), h'⟩ h).2) hb hM hV a.2 (hc' hs a.2) hr hL hL'
      exact ⟨(p, q), fun h => (hB h).elim, fun _ => h⟩
    · exact ⟨f a, fun h => (hB h).elim, fun h => (hs h).elim⟩
  · refine ⟨fun v u h => (f ⟨(v, u), h⟩).1, fun z v u hz => (f ⟨(v, u), hz.lt⟩).2 z hz,
      fun v u h => (hf ⟨(v, u), h⟩).1, fun v u h hs => ?_⟩
    have h1 := (hf ⟨(v, u), h⟩).2 hs
    have h2 := hc' hs h
    have hQ (z) (hz : IsDouble z v u) :=
      (h1.isOuterJoined z hz).isComplete.mono (by linarith : _ ≤ c)
    refine ⟨h1.isComplete.mono h2, ?_, fun z hz => ⟨hQ z hz, h1.isJoinedAlong z hz⟩⟩
    have h3 (w : Fin n → Fin (m + 2)) : ∃ g : Times (changes v w) × Times (changes w u) → ℝ,
        ContDiff ℝ ∞ g ∧ ∀ (h₁ : u < w) (h₂ : w < v), IsFace (changes v w) (changes w u) (order v u)
          (isCut_changes h₁ h₂).equiv g ∧ (X.neck h₁ h₂).IsJoinedAlong L (f ⟨(v, u), h⟩).1
            (f ⟨(v, w), h₂⟩).1 (f ⟨(w, u), h₁⟩).1 (isCut_changes h₁ h₂).equiv fun l => g l + d := by
      by_cases hw : u < w ∧ w < v
      · obtain ⟨g, hg, hg'⟩ := h1.exists_isJoinedAlong w hw.1 hw.2
        exact ⟨g, hg.contDiff, fun _ _ => ⟨hg, hg'⟩⟩
      · exact ⟨0, contDiff_const, fun h₁ h₂ => (hw ⟨h₁, h₂⟩).elim⟩
    choose g hg hg' using h3
    refine ⟨fun w l => g w l + d, fun w => (hg w).add contDiff_const,
      fun w h₁ h₂ => (hg' w h₁ h₂).2, _, .iSup fun z : {z // IsDouble z v u} => ?_,
      (cocompact_le_iSup_comap_links hs h fun w h₁ h₂ => (hg' w h₁ h₂).1).trans_eq
        (congrArg (· ⊔ _) (iSup_congr fun w => (comap_faceTime_add_const _ _ _).symm))⟩
    exact (h1.isJoinedAlong z.1 z.2).hasDimensionsAlong_comap hM (H z.1).isMorse (isMorse _ _)
      (isMorse' _ _ _) (by linarith) hr hL hL' contDiff_const h1.isComplete.isIn.toIsOver
      ((hV z.1).mono (by linarith)) (hV' z.1) (hQ z.1 z.2)

end CubeParts

end FurtherProofs.Orbifold
