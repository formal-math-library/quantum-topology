/-
A wall in a part between walls is a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsPart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Neck

/-!
# Walls inside of parts between walls

A wall inside of a part between walls is a neck between the parts on both sides of it.

## Main results

* `FurtherProofs.Orbifold.WallPart.nonempty_neck`: necks in parts between walls.
* `FurtherProofs.Orbifold.Passage.nonempty_neck`: necks in passages.
-/

open scoped Manifold
open Set Manifold TopologicalSpace Function

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r : ℝ}
  {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r}
  {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ}

/-- The walls of a part in another order. -/
theorem IsPiece.of_isReindexed {O : Opens M} {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) O 4}
    {F₁ : QuaternionBundle T₁} {W : F₁.Ends N ε} {W₁ : F₁.Ends N₁ ε₁} {e : κ₁ ≃ κ}
    (h : IsPiece w W) (hW : W₁.IsReindexed W e) (hw : ∀ k, HEq (w₁ k) (w (e k))) :
    IsPiece w₁ W₁ := by
  refine hW.elim (motive := fun {N₁ ε₁} W₁ => ∀ w₁ : ∀ k, Wall F (N₁ k) r,
    (∀ k, HEq (w₁ k) (w (e k))) → IsPiece w₁ W₁) (fun w₁ hw => ?_) w₁ hw
  obtain rfl : w₁ = fun k => w (e k) := funext fun k => eq_of_heq (hw k)
  obtain ⟨G, j, h1, h2, h3, h4⟩ := h.exists_isIdentification
  exact ⟨h.mem_iff.trans e.forall_congr_right.symm,
    fun k l hkl => h.disjoint_core (e.injective.ne hkl),
    fun hkl => h.place_le (e.injective.ne hkl), fun k => h.coe_map (e k), G, j, fun k => h1 (e k),
    fun x hx => h2 x (e.forall_congr_right.1 hx),
    h3.trans (ext fun x => e.forall_congr_right.symm), h4⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **A wall inside of a part** is a neck between the parts on both sides. -/
theorem WallPart.nonempty_neck (X : WallPart w ε) (Y : WallPart w₁ ε₁) (Z : WallPart w₂ ε₂)
    {K : SliceDatum (𝓡 3)} [Nonempty K.Slice] {u : Wall F K r} (hr : 0 < r)
    {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
    {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
    (hN : ∀ k, Sum.elim N' N'' k = N (i k))
    (hε : ∀ k, Sum.elim ε' ε'' k = ε (i k)) (hN₁ : ∀ k, Sum.elim (fun _ => K) N' k = N₁ (i₁ k))
    (hε₁ : ∀ k, Sum.elim (fun _ => 1) ε' k = ε₁ (i₁ k))
    (hN₂ : ∀ k, Sum.elim (fun _ => K) N'' k = N₂ (i₂ k))
    (hε₂ : ∀ k, Sum.elim (fun _ => -1) ε'' k = ε₂ (i₂ k)) (hw₁ : HEq (w₁ (i₁ (.inl ()))) u)
    (hw₁' : ∀ k, HEq (w₁ (i₁ (.inr k))) (w (i (.inl k)))) (hw₂ : HEq (w₂ (i₂ (.inl ()))) u)
    (hw₂' : ∀ k, HEq (w₂ (i₂ (.inr k))) (w (i (.inr k))))
    (hl : ∀ k, u.AreApart (w (i (.inl k))) (-1) (ε (i (.inl k))))
    (hl' : ∀ k, u.AreApart (w (i (.inr k))) 1 (ε (i (.inr k)))) :
    Nonempty (X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) := by
  obtain rfl : N' = fun k => N (i (.inl k)) := funext fun k => hN (.inl k)
  obtain rfl : N'' = fun k => N (i (.inr k)) := funext fun k => hN (.inr k)
  obtain rfl : ε' = fun k => ε (i (.inl k)) := funext fun k => hε (.inl k)
  obtain rfl : ε'' = fun k => ε (i (.inr k)) := funext fun k => hε (.inr k)
  obtain ⟨W, hW⟩ := X.ends.exists_isReindexed i hN hε
  obtain ⟨W', hW'⟩ := Y.ends.exists_isReindexed i₁ hN₁ hε₁
  obtain ⟨W'', hW''⟩ := Z.ends.exists_isReindexed i₂ hN₂ hε₂
  have h := X.isPiece.of_isReindexed (w₁ := Sum.rec (fun k => w (i (.inl k)))
    fun k => w (i (.inr k))) hW (Sum.rec (fun _ => .rfl) fun _ => .rfl)
  have h' := Y.isPiece.of_isReindexed (w₁ := Sum.rec (fun _ => u) fun k => w (i (.inl k))) hW'
    (Sum.rec (fun _ => hw₁.symm) fun k => (hw₁' k).symm)
  have h'' := Z.isPiece.of_isReindexed (w₁ := Sum.rec (fun _ => u) fun k => w (i (.inr k))) hW''
    (Sum.rec (fun _ => hw₂.symm) fun k => (hw₂' k).symm)
  -- the wall lies in both parts
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ u.core, u.place x = 0 := by
    have h1 : ((0 : ℝ), Classical.arbitrary K.Slice) ∈ u.map.source := by
      rw [u.source_eq]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    exact ⟨_, u.target_subset (u.map.map_source h1), u.place_map h1⟩
  have hY : Nonempty Y.part := ⟨x, h'.mem_iff.2 (Sum.rec (fun _ => by
    show 1 * u.place x < r + 3
    linarith) fun k => by
      linarith [h'.place_le (k := .inl ()) (l := .inr k) Sum.inl_ne_inr hx])⟩
  have hZ : Nonempty Z.part := ⟨x, h''.mem_iff.2 (Sum.rec (fun _ => by
    show -1 * u.place x < r + 3
    linarith) fun k => by
      linarith [h''.place_le (k := .inl ()) (l := .inr k) Sum.inl_ne_inr hx])⟩
  obtain ⟨s, hs⟩ := W'.isEndSystem.exists_isEndTime fun _ : Unit => .inl ()
  obtain ⟨s', hs'⟩ := W''.isEndSystem.exists_isEndTime fun _ : Unit => .inl ()
  obtain rfl : s = fun x : Y.part => placeTime r (u.place x) := funext fun x =>
    (h'.endTime_eq hr.le (.inl ()) hs x).trans (congrArg (placeTime r) (one_mul _))
  obtain rfl : s' = fun x : Z.part => placeTime r (-u.place x) := funext fun x =>
    (h''.endTime_eq hr.le (.inl ()) hs' x).trans (congrArg (placeTime r) (neg_one_mul _))
  obtain ⟨G, n, hG, h1, h2, h3, h4, h5, h6⟩ := h.exists_joinsEnds h' h'' hr
    (fun x k hx => (hl' k).place_le (by rwa [one_mul]))
    (fun x k hx => (hl k).place_le (by linarith)) hs hs'
  have hG' (x : X.part) (hx : 0 < X.ends.time x) : G.toFun x = 1 := hG x (hW.time_eq ▸ hx)
  exact ⟨{
    heq_left := hw₁
    heq_left_inr := hw₁'
    heq_right := hw₂
    heq_right_inr := hw₂'
    areApart_left := hl
    areApart_right := hl'
    metric := G
    metric_eq_one := hG'
    metric_eq := h5
    neck := n
    outerEnds := W.stretch le_rfl hG
    leftEnds := W'
    rightEnds := W''
    isReindexed_outerEnds := hW.elim (motive := fun {N' ε'} W => ∀ hG : ∀ x, 0 < W.time x →
      G.toFun x = 1, (W.stretch le_rfl hG).IsReindexed (X.ends.inFrames hG') i)
        (fun _ => ⟨fun _ => rfl, fun _ => rfl, rfl, fun _ => .rfl⟩) hG
    isReindexed_leftEnds := hW'
    isReindexed_rightEnds := hW''
    joinsEnds := h1
    hasOuterEnds := h2
    coe_left := h3
    coe_right := h4
    isStraight := fun S _ ht => h6 S ht }⟩

variable {N N' N'' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}
  {w'' : Wall F N''.datum r}

/-- **The neck at a wall in a passage.** -/
theorem Passage.nonempty_neck (p : Passage w w'') (a : Passage w w') (b : Passage w' w'')
    (hr : 0 < r) (h : w.AreApart w' 1 1) (h' : w'.AreApart w'' 1 1) : Nonempty (p.Neck a b) :=
  have := N'.connectedSpace.toNonempty
  p.toWallPart.nonempty_neck a.toWallPart b.toWallPart hr (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl (fun _ => .rfl) .rfl (fun _ => .rfl)
    (fun _ => h.symm) fun _ => h'

end FurtherProofs.Orbifold
