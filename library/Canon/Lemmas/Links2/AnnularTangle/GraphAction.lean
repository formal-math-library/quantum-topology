/-
Caps, cups and the rotation in the planar algebra of a bipartite graph.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.HalfTop
import Canon.Published2.AnnularTangle

/-!
# Annular tangles in the planar algebra of a graph

The elements of the planar algebra of a bipartite graph are functions on loops.  Here the action of
the caps, the cups and the rotation on them is computed.

## Main results

* `Published2.AnnularTangle.act_cap`, `act_lastCap_zero`, `act_lastCap_succ`, `act_cup`,
  `act_capCup`, `act_rotation`.
* `Published2.AnnularTangle.act_lastCap_eq_zero_iff`: the kernel of the last cap.
-/

open ShadedPlanar BipartiteMultigraph

namespace Published2.AnnularTangle

universe u

variable {V : Type u} [Fintype V] {G : BipartiteMultigraph V} {lam : V → ℝ}
  (hlam : IsSpinVector lam) {s : Bool} {m : ℕ}

omit [Fintype V] in
/-- An edge that is run through back and forth can be inserted into a path. -/
theorem isPath_insert {v w : V} {α β : List G.Dart} {d : G.Dart} (h : IsPath v (α ++ β) w)
    (hd : vertexAt (v, α ++ β) α.length = d.src) : IsPath v (α ++ d :: d.rev :: β) w := by
  induction α generalizing v with
  | nil => exact ⟨hd.symm, rfl, show IsPath d.src β w from hd ▸ h⟩
  | cons c α ih =>
    refine ⟨h.1, ih h.2 ?_⟩
    rw [← hd]
    rcases α with - | ⟨a, α⟩ <;> simp [vertexAt, List.getLast?_cons]

omit [Fintype V] in
/-- It can be left out of a path. -/
theorem isPath_remove {v w : V} {α β : List G.Dart} {d : G.Dart}
    (h : IsPath v (α ++ d :: d.rev :: β) w) :
    vertexAt (v, α ++ β) α.length = d.src ∧ IsPath v (α ++ β) w := by
  refine ⟨?_, ?_⟩
  · rw [← Checks.HalfTop.vertexAt_of_isPath h]
    simp [vertexAt]
  · induction α generalizing v with
    | nil => exact h.1 ▸ h.2.2
    | cons c α ih => exact ⟨h.1, ih h.2⟩

/-- A cap sums over the edges that can be inserted into a loop, run through back and forth. -/
theorem act_cap (f : G.Loop (s, m + 1) → ℂ) (i : Fin (2 * m + 1)) (l : G.Loop (s, m)) :
    (G.planarAlgebra lam hlam).act (cap s m i) (fun _ => f) l =
      ∑ e : Σ w : V, Fin (G.adj (vertexAt l.1 i) w),
        (Real.sqrt (lam e.1 / lam (vertexAt l.1 i)) : ℂ) * extend f (l.1.1, l.1.2.take i ++
          ([⟨vertexAt l.1 i, e.1, e.2⟩, Dart.rev ⟨vertexAt l.1 i, e.1, e.2⟩] ++ l.1.2.drop i)) := by
  have hr := l.2.2.1
  let X : Unit → Colour := fun _ => (s, m + 1)
  show sliceStep (X := X) lam (fun _ => f) (Slice.max i)
    (stateSum (X := X) lam (fun _ => f) [Slice.disc 0 ()]) l.1 = _
  simp only [sliceStep, List.append_assoc]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Checks.HalfTop.stateSum_disc]
  simp [hr]
  omega

/-- A maximum inserts an edge that is run through back and forth. -/
theorem sliceStep_max {ι : Type} {X : ι → Colour} (f : ∀ i, G.Loop (X i) → ℂ) (Ψ : G.Row → ℂ)
    {v u : V} {α β : List G.Dart} {p : ℕ} (hα : α.length = p) (hu : vertexAt (v, α ++ β) p = u) :
    sliceStep lam f (Slice.max p) Ψ (v, α ++ β) =
      ∑ e : Σ w : V, Fin (G.adj u w), (Real.sqrt (lam e.1 / lam u) : ℂ) *
        Ψ (v, α ++ (⟨u, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨u, e.1, e.2⟩ :: β) := by
  subst hα hu
  simp [sliceStep]

/-- The last cap of a disc with two points sums over the edges that end at a vertex. -/
theorem act_lastCap_zero (f : G.Loop (s, 1) → ℂ) {v : V} (h : G.IsLoop (!s, 0) (v, [])) :
    (G.planarAlgebra lam hlam).act (lastCap s 0) (fun _ => f) ⟨_, h⟩ =
      ∑ e : Σ w : V, Fin (G.adj v w), (lam e.1 / lam v : ℂ) * ((Real.sqrt (lam e.1 / lam v) : ℂ) *
        extend f (e.1, [Dart.rev ⟨v, e.1, e.2⟩, ⟨v, e.1, e.2⟩])) := by
  let X : Unit → Colour := fun _ => (s, 1)
  show sliceStep (X := X) lam (fun _ => f) (Slice.max 0)
    (sliceStep (X := X) lam (fun _ => f) (Slice.max 0)
      (stateSum (X := X) lam (fun _ => f) [Slice.min 0, Slice.disc 1 ()])) (v, []) = _
  have hΨ := fun γ d e hγ =>
    Checks.HalfTop.stateSum_min_disc lam (c := (s, 1)) f (v := v) (γ := γ) d e hγ
  generalize stateSum lam _ [Slice.min 0, Slice.disc 1 ()] = Ψ at hΨ ⊢
  refine (sliceStep_max (X := X) (fun _ => f) _ (α := []) (β := []) rfl (u := v) rfl).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  have key := sliceStep_max (lam := lam) (X := X) (fun _ => f) Ψ (α := [])
    (β := [⟨v, e.1, e.2⟩, Dart.rev ⟨v, e.1, e.2⟩]) (p := 0) rfl (u := v) rfl
  refine (congrArg _ (key.trans (Finset.sum_eq_single e (fun e' _ he => ?_) (by simp)))).trans ?_
  · refine mul_eq_zero_of_right _ ((hΨ [Dart.rev ⟨v, e'.1, e'.2⟩, ⟨v, e.1, e.2⟩] ⟨v, e'.1, e'.2⟩
      (Dart.rev ⟨v, e.1, e.2⟩) rfl).trans (mul_eq_zero_of_right _ (if_neg fun h => he ?_)))
    have h := congrArg Dart.rev h
    rw [Dart.rev_rev, Dart.rev_rev, Dart.mk.injEq] at h
    exact (Sigma.ext h.2.1 h.2.2).symm
  · have h₁ := hΨ [Dart.rev ⟨v, e.1, e.2⟩, ⟨v, e.1, e.2⟩] ⟨v, e.1, e.2⟩ (Dart.rev ⟨v, e.1, e.2⟩) rfl
    have h₂ := Checks.HalfTop.sqrt_mul_sqrt_div lam hlam e.1 v
    rw [if_pos rfl] at h₁
    simp only [List.nil_append, List.cons_append] at h₁ ⊢
    rw [h₁, ← h₂]
    ring

omit [Fintype V] in
/-- If the list `α ++ d :: e :: β` of edges has the length of a loop, so has `α ++ β`. -/
theorem length_of_isLoop {v : V} {α β : List G.Dart} {d e : G.Dart}
    (h : G.IsLoop (s, m + 1) (v, α ++ d :: e :: β)) : (α ++ β).length = 2 * m := by
  have := h.2.1
  simp at this ⊢
  omega

open Classical in
/-- A cup asks for an edge that is run through back and forth, and leaves it out. -/
theorem act_cup (f : G.Loop (s, m) → ℂ) {v : V} {α β : List G.Dart} {d e : G.Dart}
    (hα : α.length < 2 * m + 1) (h : G.IsLoop (s, m + 1) (v, α ++ d :: e :: β)) :
    (G.planarAlgebra lam hlam).act (cup s m ⟨α.length, hα⟩) (fun _ => f) ⟨_, h⟩ =
      if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) * extend f (v, α ++ β) else 0 := by
  have hl := length_of_isLoop h
  show sliceStep (X := fun _ : Unit => ((s, m) : Colour)) lam (fun _ => f) (Slice.min α.length)
    (stateSum (X := fun _ : Unit => ((s, m) : Colour)) lam (fun _ => f) [Slice.disc 0 ()])
      (v, α ++ d :: e :: β) = _
  rw [← Checks.HalfTop.stateSum_disc (c := (s, m)) lam f hl]
  generalize stateSum lam _ [Slice.disc 0 ()] = Ψ
  simp [sliceStep]

open Classical in
/-- A cap and a cup together exchange an edge that is run through back and forth. -/
theorem act_capCup (f : G.Loop (s, m + 1) → ℂ) {v u : V} {α β : List G.Dart} {d e : G.Dart}
    (hα : α.length < 2 * m + 1) (hu : d.src = u) (h : G.IsLoop (s, m + 1) (v, α ++ d :: e :: β)) :
    (G.planarAlgebra lam hlam).act (capCup s m ⟨α.length, hα⟩) (fun _ => f) ⟨_, h⟩ =
      if e = d.rev then (Real.sqrt (lam d.dst / lam u) : ℂ) * ∑ e' : Σ w : V, Fin (G.adj u w),
        (Real.sqrt (lam e'.1 / lam u) : ℂ) *
          extend f (v, α ++ ⟨u, e'.1, e'.2⟩ :: Dart.rev ⟨u, e'.1, e'.2⟩ :: β) else 0 := by
  subst hu
  have hl := length_of_isLoop h
  have hv : vertexAt (v, α ++ β) α.length = d.src := by
    rw [← Checks.HalfTop.vertexAt_of_isPath h.2.2]
    simp [vertexAt]
  let X : Unit → Colour := fun _ => (s, m + 1)
  have key := sliceStep_max (lam := lam) (X := X) (fun _ => f)
    (stateSum (X := X) lam (fun _ => f) [Slice.disc 0 ()]) rfl hv
  show sliceStep (X := X) lam (fun _ => f) (Slice.min α.length)
    (sliceStep (X := X) lam (fun _ => f) (Slice.max α.length)
      (stateSum (X := X) lam (fun _ => f) [Slice.disc 0 ()])) (v, α ++ d :: e :: β) = _
  generalize sliceStep lam _ (Slice.max _) _ = Φ at key ⊢
  have h₁ : sliceStep (X := X) lam (fun _ => f) (Slice.min α.length) Φ (v, α ++ d :: e :: β) =
      if e = d.rev then (Real.sqrt (lam d.dst / lam d.src) : ℂ) * Φ (v, α ++ β) else 0 := by
    simp [sliceStep]
  rw [h₁, key]
  refine if_congr Iff.rfl (congrArg _ (Finset.sum_congr rfl fun e' _ => ?_)) rfl
  rw [Checks.HalfTop.stateSum_disc]
  simp at hl ⊢
  omega

open Classical in
/-- The state sum of a disc with two strands around it. -/
theorem stateSum_min_min_disc {c : Colour} (f : G.Loop c → ℂ) {v : V} {γ : List G.Dart}
    (d e e' d' : G.Dart) (hγ : γ.length = 2 * c.2) :
    stateSum (X := fun _ : Unit => c) lam (fun _ => f) [Slice.min 0, Slice.min 1, Slice.disc 2 ()]
      (v, d :: e :: (γ ++ [e', d'])) = extend f (e.dst, γ) *
        if e' = e.rev ∧ d' = d.rev then
          (Real.sqrt (lam e.dst / lam e.src) * Real.sqrt (lam d.dst / lam d.src) : ℂ) else 0 := by
  have h : List.drop (2 + γ.length) (d :: e :: (γ ++ [e', d'])) = [e', d'] := by
    rw [Nat.add_comm]
    simp
  simp [stateSum, sliceStep, vertexAt, ← hγ, h, ite_and]

omit [Fintype V] in
/-- An edge is determined by its reversal. -/
theorem sigma_eq_of_rev_eq {v w w' : V} {k : Fin (G.adj v w)} {k' : Fin (G.adj v w')}
    (h : Dart.rev ⟨v, w', k'⟩ = Dart.rev ⟨v, w, k⟩) :
    (⟨w', k'⟩ : Σ w, Fin (G.adj v w)) = ⟨w, k⟩ := by
  have h := congrArg Dart.rev h
  rw [Dart.rev_rev, Dart.rev_rev, Dart.mk.injEq] at h
  exact Sigma.ext h.2.1 h.2.2

/-- The last cap of a disc with at least four points sums over the edges that start like the last
edge of a loop.  The loop is turned by this edge. -/
theorem act_lastCap_succ (f : G.Loop (s, m + 2) → ℂ) {v w : V} {k : Fin (G.adj v w)}
    {γ : List G.Dart} (h : G.IsLoop (s, m + 1) (w, γ ++ [⟨v, w, k⟩])) :
    (G.planarAlgebra lam hlam).act (lastCap s (m + 1)) (fun _ => f) ⟨_, h⟩ =
      (lam v / lam w : ℂ) * ∑ e : Σ w : V, Fin (G.adj v w), (lam e.1 / lam v : ℂ) *
        ((Real.sqrt (lam e.1 / lam v) : ℂ) * extend f (e.1, Dart.rev ⟨v, e.1, e.2⟩ ::
          ((⟨v, w, k⟩ : G.Dart) :: γ ++ [⟨v, e.1, e.2⟩]))) := by
  classical
  have hl : γ.length = 2 * m + 1 := by
    have := h.2.1
    simp at this
    omega
  let X : Unit → Colour := fun _ => (s, m + 2)
  have hΨ := fun γ d e e' d' hγ =>
    stateSum_min_min_disc (lam := lam) (c := (s, m + 2)) f (v := w) (γ := γ) d e e' d' hγ
  have h0 : (G.planarAlgebra lam hlam).act (lastCap s (m + 1)) (fun _ => f) ⟨_, h⟩ =
      sliceStep (X := X) lam (fun _ => f) (Slice.max 0)
        (sliceStep (X := X) lam (fun _ => f) (Slice.max (2 * m + 3))
          (sliceStep (X := X) lam (fun _ => f) (Slice.max 1)
            (stateSum (X := X) lam (fun _ => f) [Slice.min 0, Slice.min 1, Slice.disc 2 ()])))
        (w, γ ++ [⟨v, w, k⟩]) := rfl
  rw [h0]
  generalize stateSum lam _ [Slice.min 0, Slice.min 1, Slice.disc 2 ()] = Ψ at hΨ ⊢
  have key (e : Σ y, Fin (G.adj w y)) :
      sliceStep (X := X) lam (fun _ => f) (Slice.max (2 * m + 3))
        (sliceStep (X := X) lam (fun _ => f) (Slice.max 1) Ψ)
        (w, (⟨w, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨w, e.1, e.2⟩ :: (γ ++ [⟨v, w, k⟩])) =
        ∑ e' : Σ x, Fin (G.adj v x), (Real.sqrt (lam e'.1 / lam v) : ℂ) *
          ∑ e'' : Σ z, Fin (G.adj e.1 z), (Real.sqrt (lam e''.1 / lam e.1) : ℂ) *
            (extend f (e''.1, Dart.rev ⟨e.1, e''.1, e''.2⟩ :: Dart.rev ⟨w, e.1, e.2⟩ ::
              (γ ++ [⟨v, e'.1, e'.2⟩])) *
              if Dart.rev ⟨v, e'.1, e'.2⟩ = Dart.rev ⟨e.1, e''.1, e''.2⟩ ∧
                ⟨v, w, k⟩ = Dart.rev ⟨w, e.1, e.2⟩ then
              (Real.sqrt (lam e''.1 / lam e.1) * Real.sqrt (lam e.1 / lam w) : ℂ) else 0) := by
    have hv : vertexAt (w, ((⟨w, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨w, e.1, e.2⟩ :: γ) ++
        [⟨v, w, k⟩]) (2 * m + 3) = v := by
      have := Checks.HalfTop.vertexAt_of_isPath (v := w) (w := w) (d := ⟨v, w, k⟩) (β := [])
        (α := (⟨w, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨w, e.1, e.2⟩ :: γ) ⟨rfl, rfl, h.2.2⟩
      simpa [hl] using this
    refine (sliceStep_max (X := X) (fun _ => f) _
      (α := (⟨w, e.1, e.2⟩ : G.Dart) :: Dart.rev ⟨w, e.1, e.2⟩ :: γ) (β := [⟨v, w, k⟩])
      (by simp [hl]) hv).trans (Finset.sum_congr rfl fun e' _ => congrArg _ ?_)
    refine (sliceStep_max (X := X) (fun _ => f) _ (α := [⟨w, e.1, e.2⟩])
      (β := Dart.rev ⟨w, e.1, e.2⟩ :: (γ ++ [⟨v, e'.1, e'.2⟩, Dart.rev ⟨v, e'.1, e'.2⟩, ⟨v, w, k⟩]))
      rfl (u := e.1) (by simp [vertexAt])).trans (Finset.sum_congr rfl fun e'' _ => congrArg _ ?_)
    refine Eq.trans (congrArg (fun l => Ψ (w, l)) ?_) (hΨ (Dart.rev ⟨e.1, e''.1, e''.2⟩ ::
      Dart.rev ⟨w, e.1, e.2⟩ :: (γ ++ [⟨v, e'.1, e'.2⟩])) ⟨w, e.1, e.2⟩ ⟨e.1, e''.1, e''.2⟩
        (Dart.rev ⟨v, e'.1, e'.2⟩) ⟨v, w, k⟩ (by simp [hl]; omega))
    simp
  refine (sliceStep_max (X := X) (fun _ => f) _ (α := []) rfl (u := w) rfl).trans
    ((Finset.sum_congr rfl fun e _ => congrArg _ (key e)).trans ?_)
  clear key h0
  set c : G.Dart := ⟨v, w, k⟩ with hc
  rw [Finset.sum_eq_single ⟨v, c.rev.index⟩ (fun e _ he => ?_) (by simp), Finset.mul_sum,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e (fun e' _ he => ?_) (by simp)]
    · rw [if_pos ⟨rfl, (Dart.rev_rev c).symm⟩]
      have h₁ := Checks.HalfTop.sqrt_mul_sqrt_div lam hlam v w
      have h₂ := Checks.HalfTop.sqrt_mul_sqrt_div lam hlam e.1 v
      have h₃ : Dart.rev ⟨w, v, c.rev.index⟩ = c := Dart.rev_rev c
      dsimp only
      rw [h₃, ← h₁, ← h₂, List.cons_append]
      ring
    · rw [if_neg fun h => he (sigma_eq_of_rev_eq h.1).symm, mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun e' _ => ?_, mul_zero]
    rw [Finset.sum_eq_zero fun e'' _ => ?_, mul_zero]
    rw [if_neg fun h => he (sigma_eq_of_rev_eq (h.2.symm.trans (Dart.rev_rev c).symm)), mul_zero,
      mul_zero]

omit [Fintype V] in
/-- The last edge of a path. -/
theorem isPath_concat_iff {u w : V} {d : G.Dart} {γ : List G.Dart} :
    IsPath u (γ ++ [d]) w ↔ IsPath u γ d.src ∧ d.dst = w := by
  induction γ generalizing u with
  | nil => exact and_congr eq_comm Iff.rfl
  | cons e γ ih => exact (and_congr Iff.rfl ih).trans and_assoc.symm

omit [Fintype V] in
/-- A loop turned by one edge is a loop, which starts at the other side. -/
theorem isLoop_turn_iff {v w : V} {k : Fin (G.adj v w)} {γ : List G.Dart} :
    G.IsLoop (!s, m) (v, ⟨v, w, k⟩ :: γ) ↔ G.IsLoop (s, m) (w, γ ++ [⟨v, w, k⟩]) := by
  have h : G.side v = !G.side w := Bool.eq_not.2 (G.side_ne v w k.pos.ne')
  refine and_congr ?_ (and_congr (by simp) ?_)
  · change G.side v = !s ↔ G.side w = s
    rw [h, Bool.not_inj_iff]
  · exact ⟨fun h => isPath_concat_iff.2 ⟨h.2, rfl⟩, fun h => ⟨rfl, (isPath_concat_iff.1 h).1⟩⟩

/-- The last cap sends a function on loops to zero exactly when its sums over the edges that lead to
the base of a shorter loop from another vertex are zero. -/
theorem act_lastCap_eq_zero_iff (f : G.Loop (s, m + 1) → ℂ) :
    (G.planarAlgebra lam hlam).act (lastCap s m) (fun _ => f) = 0 ↔
      ∀ (v : V) (γ : List G.Dart), G.IsLoop (!s, m) (v, γ) →
        ∑ e : Σ w : V, Fin (G.adj v w), (lam e.1 / lam v : ℂ) *
          ((Real.sqrt (lam e.1 / lam v) : ℂ) *
            extend f (e.1, Dart.rev ⟨v, e.1, e.2⟩ :: (γ ++ [⟨v, e.1, e.2⟩]))) = 0 := by
  rcases m with _ | m
  · refine ⟨fun h v γ hγ => ?_, fun h => funext fun ⟨⟨v, γ⟩, hγ⟩ => ?_⟩
    · obtain rfl := List.length_eq_zero_iff.1 hγ.2.1
      exact (act_lastCap_zero hlam f hγ).symm.trans (congrFun h ⟨_, hγ⟩)
    · obtain rfl := List.length_eq_zero_iff.1 hγ.2.1
      exact (act_lastCap_zero hlam f hγ).trans (h v [] hγ)
  · refine ⟨fun h v γ hγ => ?_, fun h => funext fun ⟨⟨w, γ⟩, hγ⟩ => ?_⟩
    · match γ, hγ with
      | ⟨_, w, k⟩ :: γ, hγ =>
        obtain rfl := hγ.2.2.1
        have h1 := (act_lastCap_succ hlam f (isLoop_turn_iff.1 hγ)).symm.trans (congrFun h ⟨_, _⟩)
        exact (mul_eq_zero.1 h1).resolve_left (div_ne_zero
          (Complex.ofReal_ne_zero.2 (hlam _).ne') (Complex.ofReal_ne_zero.2 (hlam w).ne'))
    · obtain ⟨γ, ⟨v, x, k⟩, rfl⟩ := γ.eq_nil_or_concat'.resolve_left
        fun h => by simpa [h, lastColour] using hγ.2.1
      obtain rfl : x = w := (isPath_concat_iff.1 hγ.2.2).2
      exact (act_lastCap_succ hlam f hγ).trans
        (mul_eq_zero_of_right _ (h v _ (isLoop_turn_iff.2 hγ)))

/-- The rotation turns a loop by two edges.  The factor is the weight of the new base over that of
the old one. -/
theorem act_rotation (f : G.Loop (s, m + 1) → ℂ) {v w x : V} {k : Fin (G.adj v w)}
    {k' : Fin (G.adj w x)} {γ : List G.Dart}
    (h : G.IsLoop (s, m + 1) (v, ⟨v, w, k⟩ :: ⟨w, x, k'⟩ :: γ)) :
    (G.planarAlgebra lam hlam).act (rotation s m) (fun _ => f) ⟨_, h⟩ =
      (lam x / lam v : ℂ) * extend f (x, γ ++ [⟨v, w, k⟩, ⟨w, x, k'⟩]) := by
  have hl : γ.length = 2 * m := length_of_isLoop (α := []) h
  have hp := h.2.2.2.2
  classical
  let X : Unit → Colour := fun _ => (s, m + 1)
  show sliceStep (X := X) lam (fun _ => f) (Slice.max (2 * m + 2))
    (sliceStep (X := X) lam (fun _ => f) (Slice.max (2 * m + 3))
      (stateSum (X := X) lam (fun _ => f) [Slice.min 0, Slice.min 1, Slice.disc 2 ()]))
      (v, ⟨v, w, k⟩ :: ⟨w, x, k'⟩ :: γ) = _
  have hΨ := fun γ d e e' d' hγ =>
    stateSum_min_min_disc (lam := lam) (c := (s, m + 1)) f (v := v) (γ := γ) d e e' d' hγ
  generalize stateSum lam _ [Slice.min 0, Slice.min 1, Slice.disc 2 ()] = Ψ at hΨ ⊢
  have hv : vertexAt (v, (⟨v, w, k⟩ : G.Dart) :: ⟨w, x, k'⟩ :: γ ++ []) (2 * m + 2) = v := by
    have := Checks.HalfTop.vertexAt_length_of_isPath (v := v) (w := v)
      (l := ⟨v, w, k⟩ :: ⟨w, x, k'⟩ :: γ) ⟨rfl, rfl, hp⟩
    simpa [hl] using this
  have key (e : Σ w, Fin (G.adj v w)) :
      sliceStep (X := X) lam (fun _ => f) (Slice.max (2 * m + 3)) Ψ
        (v, (⟨v, w, k⟩ : G.Dart) :: ⟨w, x, k'⟩ :: γ ++
          ⟨v, e.1, e.2⟩ :: Dart.rev ⟨v, e.1, e.2⟩ :: []) =
        ∑ e' : Σ y, Fin (G.adj e.1 y), (Real.sqrt (lam e'.1 / lam e.1) : ℂ) *
          (extend f (x, γ ++ [⟨v, e.1, e.2⟩, ⟨e.1, e'.1, e'.2⟩]) *
            if Dart.rev ⟨e.1, e'.1, e'.2⟩ = Dart.rev ⟨w, x, k'⟩ ∧
              Dart.rev ⟨v, e.1, e.2⟩ = Dart.rev ⟨v, w, k⟩ then
            (Real.sqrt (lam x / lam w) * Real.sqrt (lam w / lam v) : ℂ) else 0) := by
    have hv' : vertexAt (v, ((⟨v, w, k⟩ : G.Dart) :: ⟨w, x, k'⟩ :: γ ++ [⟨v, e.1, e.2⟩]) ++
        [Dart.rev ⟨v, e.1, e.2⟩]) (2 * m + 3) = e.1 := by
      have := Checks.HalfTop.vertexAt_append_cons v ((⟨v, w, k⟩ : G.Dart) :: ⟨w, x, k'⟩ :: γ)
        ⟨v, e.1, e.2⟩ [Dart.rev ⟨v, e.1, e.2⟩]
      simpa [hl] using this
    have := sliceStep_max (lam := lam) (X := X) (fun _ => f) Ψ (by simp [hl]) hv'
    rw [List.append_assoc] at this
    refine this.trans (Finset.sum_congr rfl fun e' _ => congrArg _ ?_)
    refine Eq.trans (congrArg (fun l => Ψ (v, l)) ?_)
      (hΨ (γ ++ [⟨v, e.1, e.2⟩, ⟨e.1, e'.1, e'.2⟩]) ⟨v, w, k⟩ ⟨w, x, k'⟩
        (Dart.rev ⟨e.1, e'.1, e'.2⟩) (Dart.rev ⟨v, e.1, e.2⟩) (by simp [hl]; omega))
    simp
  rw [← List.append_nil (_ :: _ :: γ), sliceStep_max _ _ (by simp [hl]) hv]
  simp only [key]
  rw [Finset.sum_eq_single ⟨w, k⟩ (fun e _ he => ?_) (by simp),
    Finset.sum_eq_single ⟨x, k'⟩ (fun e _ he => ?_) (by simp)]
  · rw [if_pos ⟨rfl, rfl⟩]
    have h₁ := Checks.HalfTop.sqrt_mul_sqrt_div lam hlam x w
    have h₂ := Checks.HalfTop.sqrt_mul_sqrt_div lam hlam w v
    have h₃ : (lam x / lam v : ℂ) = (lam x / lam w) * (lam w / lam v) :=
      (div_mul_div_cancel₀ (Complex.ofReal_ne_zero.2 (hlam w).ne')).symm
    rw [h₃, ← h₁, ← h₂]
    ring
  · rw [if_neg fun h => he (sigma_eq_of_rev_eq h.1), mul_zero, mul_zero]
  · rw [Finset.sum_eq_zero fun e' _ => ?_, mul_zero]
    rw [if_neg fun h => he (sigma_eq_of_rev_eq h.2), mul_zero, mul_zero]

end Published2.AnnularTangle
