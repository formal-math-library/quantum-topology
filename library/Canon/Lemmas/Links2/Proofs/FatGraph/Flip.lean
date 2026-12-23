/-
The flips of fat graphs and the official flips of trivalent ribbon graphs.
-/
import Canon.Lemmas.Links2.FockGoncharov.Flip
import Canon.Lemmas.Links2.Proofs.FatGraph.RibbonGraph
import Canon.Lemmas.Surface.FatGraph.Flip

/-!
# Flips of fat graphs

A trivalent fat graph without marked vertices is an official trivalent ribbon graph, once its edges
and their ends are named: the darts are named by the pairs `(k, b)` of an edge `k` and a Boolean, so
that the reversal exchanges `(k, false)` and `(k, true)`. The official rotation is the reversed one,
since the rotation of a fat graph is clockwise.

The relation `Surface.FatGraph.IsFlipPair` of the proofs then says that the second graph is the
official flip `FockGoncharov.TrivalentRibbonGraph.flip` of the first one at an edge that is no loop.

## Main definitions

* `Published2.Links.FatGraph.toTrivalent`: the trivalent ribbon graph of a fat graph with named
  edges.
* `Published2.Links.FatGraph.ofTrivalent`: the fat graph of a finite trivalent ribbon graph.

## Main results

* `Published2.Links.FatGraph.isFlipPair_iff`: the flip pairs are the official flips.
* `Published2.Links.FatGraph.isFlipPair_ofTrivalent_iff`: the same for two official graphs.
* `Published2.Links.FatGraph.exists_names`, `Published2.Links.FatGraph.isTrivalent_left`,
  `Published2.Links.FatGraph.isTrivalent_right`: the graphs of every flip pair are of this kind.
-/

open FockGoncharov Surface.FatGraph

namespace Published2.Links.FatGraph

/-- A fat graph all of whose vertices have valence three and are not marked. -/
structure IsTrivalent (G : Surface.FatGraph) : Prop where
  marked_eq : G.marked = ∅
  σ_three : ∀ d, G.σ (G.σ (G.σ d)) = d
  σ_ne : ∀ d, G.σ d ≠ d

/-- The dart before a dart of a trivalent fat graph. -/
theorem IsTrivalent.symm_apply {G : Surface.FatGraph} (hG : IsTrivalent G) (d : G.Dart) :
    G.σ.symm d = G.σ (G.σ d) := by
  rw [Equiv.symm_apply_eq, hG.σ_three]

/-- The official trivalent ribbon graph of a trivalent fat graph whose darts are named by the ends
of edges. -/
def toTrivalent {E : Type*} {G : Surface.FatGraph} (hG : IsTrivalent G) (f : E × Bool ≃ G.Dart) :
    TrivalentRibbonGraph E where
  rot := f.symm.permCongr G.σ.symm
  rot_rot_rot x := by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq,
      hG.σ_three]
  rot_ne x h := by
    rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq, Equiv.symm_apply_eq] at h
    exact hG.σ_ne _ h.symm

section

variable {E : Type*} {G H : Surface.FatGraph} (hG : IsTrivalent G) (f : E × Bool ≃ G.Dart)

/-- The rotation of the ribbon graph is the reversed rotation of the fat graph. -/
theorem apply_rot (x : E × Bool) : f ((toTrivalent hG f).rot x) = G.σ (G.σ (f x)) := by
  rw [← hG.symm_apply]
  simp [toTrivalent, Equiv.permCongr_apply]

/-- Two steps of the rotation of the ribbon graph are one step in the fat graph. -/
theorem apply_rot_rot (x : E × Bool) :
    f ((toTrivalent hG f).rot ((toTrivalent hG f).rot x)) = G.σ (f x) := by
  rw [apply_rot, apply_rot, hG.σ_three]

variable (hf : ∀ k b, f (k, !b) = G.τ (f (k, b)))

include hf

/-- An edge is a loop of the ribbon graph exactly when its two darts leave one vertex. -/
theorem isLoop_iff (k : E) (b : Bool) :
    (toTrivalent hG f).IsLoop k ↔ G.SameVertex (f (k, b)) (G.τ (f (k, b))) := by
  have key : ∀ b, (toTrivalent hG f).rot (k, b) = (k, !b) ↔
      G.σ (G.σ (f (k, b))) = f (k, !b) := fun b => by
    rw [← apply_rot hG, f.injective.eq_iff]
  have h2 : ∀ b, G.σ (G.σ (f (k, !b))) = f (k, b) ↔ G.σ (f (k, b)) = f (k, !b) := fun b =>
    ⟨fun h => by rw [← h, hG.σ_three], fun h => by rw [← h, hG.σ_three]⟩
  have h3 : (toTrivalent hG f).IsLoop k ↔
      G.σ (f (k, b)) = f (k, !b) ∨ G.σ (G.σ (f (k, b))) = f (k, !b) := by
    cases b
    · exact (or_congr (key false) ((key true).trans (h2 false))).trans or_comm
    · exact or_congr ((key false).trans (h2 true)) (key true)
  rw [h3, ← hf]
  constructor
  · rintro (h | h) <;> rw [← h]
    · exact sameVertex_σ _
    · exact (sameVertex_σ _).trans (sameVertex_σ _)
  · intro h
    rcases eq_or_eq_or_eq_of_sameVertex (hG.σ_three _) h with h | h | h
    · exact absurd (f.injective h) (by simp)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

variable [DecidableEq E] (hH : IsTrivalent H) (e : G.Dart ≃ H.Dart)
  (he : ∀ d, e (G.τ d) = H.τ (e d)) (k : E) (b : Bool)

include he

/-- **Flip pairs are official flips.** Let the darts of two trivalent fat graphs be identified by a
bijection `e` that respects the reversal, and let the darts be named by the ends of edges. Then the
second graph differs from the first by the flip at the edge of the dart `(k, b)`, in the sense of
the proofs, exactly when `k` is no loop and the ribbon graph of the second graph is the official
flip of that of the first at `k`. -/
theorem isFlipPair_iff : IsFlipPair G H e (f (k, b)) ↔
    ¬ (toTrivalent hG f).IsLoop k ∧
      toTrivalent hH (f.trans e) = (toTrivalent hG f).flip k := by
  have hrot : toTrivalent hH (f.trans e) = (toTrivalent hG f).flip k ↔
      ∀ x, H.σ (e (f (((toTrivalent hG f).flip k).rot x))) = e (f x) := by
    constructor
    · intro h x
      have := apply_rot hH (f.trans e) x
      rw [Equiv.trans_apply] at this
      rw [← h, this, hH.σ_three, Equiv.trans_apply]
    · intro h
      refine FockGoncharov.eq_of_rot_eq fun x => (f.trans e).injective ?_
      rw [apply_rot, ← hH.symm_apply, Equiv.symm_apply_eq]
      exact (h x).symm
  have hmem : ∀ n, n = f (k, b) ∨ n = G.τ (f (k, b)) ↔ ∃ c, n = f (k, c) := fun n => by
    rw [← hf, Bool.exists_bool]
    cases b
    · rfl
    · exact or_comm
  -- the darts at neither end of the edge
  have hne : ∀ x, (∀ c, x ≠ (k, c) ∧ x ≠ (toTrivalent hG f).rot (k, c) ∧
      x ≠ (toTrivalent hG f).rot ((toTrivalent hG f).rot (k, c))) ↔
      ∀ c, ¬ G.SameVertex (f (k, c)) (f x) := fun x => forall_congr' fun c => by
    rw [← f.injective.ne_iff, ← f.injective.ne_iff (y := (toTrivalent hG f).rot (k, c)),
      ← f.injective.ne_iff (y := (toTrivalent hG f).rot _), apply_rot_rot, apply_rot, ← not_or,
      ← not_or]
    refine not_congr ⟨?_, fun h => ?_⟩
    · rintro (h | h | h)
      exacts [h ▸ SameVertex.refl G _, h ▸ (sameVertex_σ _).trans (sameVertex_σ _),
        h ▸ sameVertex_σ _]
    · rcases eq_or_eq_or_eq_of_sameVertex (hG.σ_three _) h with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  rw [hrot]
  constructor
  · intro h
    have hl : ¬ (toTrivalent hG f).IsLoop k := (isLoop_iff hG f hf k b).not.2 h.not_sameVertex
    refine ⟨hl, fun x => ?_⟩
    by_cases hx : ∀ c, x ≠ (k, c) ∧ x ≠ (toTrivalent hG f).rot (k, c) ∧
      x ≠ (toTrivalent hG f).rot ((toTrivalent hG f).rot (k, c))
    · have hx' := (hne x).1 hx
      have hy : ∀ c, ¬ G.SameVertex (f (k, c)) (G.σ (G.σ (f x))) := fun c hc =>
        hx' c (hc.trans ((sameVertex_σ _).trans (sameVertex_σ _)).symm)
      rw [FockGoncharov.flip_rot_of_ne _ hl hx, apply_rot, h.map_σ _ (hy b), hG.σ_three]
      rw [← hf]
      exact hy _
    · push Not at hx
      obtain ⟨c, hx⟩ := hx
      obtain ⟨h1, h2, -⟩ := FockGoncharov.flip_rot _ hl c
      obtain ⟨-, -, h3⟩ := FockGoncharov.flip_rot _ hl !c
      by_cases hx1 : x = (k, c)
      · rw [hx1, h1, apply_rot_rot, h.σ_kept _ ((hmem _).2 ⟨c, rfl⟩)]
      by_cases hx2 : x = (toTrivalent hG f).rot (k, c)
      · rw [Bool.not_not] at h3
        rw [hx2, h3, apply_rot, h.σ_new _ ((hmem _).2 ⟨!c, rfl⟩), ← hf, Bool.not_not]
      · rw [hx hx1 hx2, h2, apply_rot, apply_rot_rot, hf, h.σ_moved _ ((hmem _).2 ⟨c, rfl⟩)]
  · rintro ⟨hl, h⟩
    refine
      { marked_eq := hG.marked_eq
        marked_eq' := hH.marked_eq
        σ_three := hG.σ_three
        σ_two := fun d hd => hG.σ_ne d (by rw [← hd, hG.σ_three, hd])
        not_sameVertex := (isLoop_iff hG f hf k b).not.1 hl
        map_τ := he
        map_σ := fun d h1 h2 => ?_
        σ_new := fun n hn => ?_
        σ_moved := fun n hn => ?_
        σ_kept := fun n hn => ?_ }
    · have hd : ∀ c, ¬ G.SameVertex (f (k, c)) d := fun c => by
        rcases (hmem _).2 ⟨c, rfl⟩ with hc | hc <;> rwa [hc]
      have := h (f.symm (G.σ d))
      rwa [FockGoncharov.flip_rot_of_ne _ hl ((hne _).2 fun c hc => hd c ?_), apply_rot,
        f.apply_symm_apply, hG.σ_three] at this
      rw [f.apply_symm_apply] at hc
      exact hc.trans (sameVertex_σ d).symm
    · obtain ⟨c, rfl⟩ := (hmem n).1 hn
      have := h ((toTrivalent hG f).rot (k, !c))
      rwa [(FockGoncharov.flip_rot _ hl c).2.2, apply_rot, hf] at this
    · obtain ⟨c, rfl⟩ := (hmem n).1 hn
      have := h ((toTrivalent hG f).rot ((toTrivalent hG f).rot (k, c)))
      rwa [(FockGoncharov.flip_rot _ hl c).2.1, apply_rot, apply_rot_rot, hf] at this
    · obtain ⟨c, rfl⟩ := (hmem n).1 hn
      have := h (k, c)
      rwa [(FockGoncharov.flip_rot _ hl c).1, apply_rot_rot] at this

end

/-- The fat graph of an official trivalent ribbon graph with finitely many edges: the darts are the
ends of the edges, and no vertex is marked. -/
def ofTrivalent {E : Type} [Finite E] (Γ : TrivalentRibbonGraph E) : Surface.FatGraph where
  Dart := E × Bool
  σ := Γ.rot.symm
  τ := otherEnd
  τ_τ := by rintro ⟨k, b⟩; simp [otherEnd]
  τ_ne := by rintro ⟨k, b⟩; simp [otherEnd]
  marked := ∅
  σ_mem_marked _ := Iff.rfl

/-- The fat graph of a trivalent ribbon graph is trivalent. -/
theorem isTrivalent_ofTrivalent {E : Type} [Finite E] (Γ : TrivalentRibbonGraph E) :
    IsTrivalent (ofTrivalent Γ) where
  marked_eq := rfl
  σ_three := by
    have h : ∀ x : E × Bool, Γ.rot.symm (Γ.rot.symm (Γ.rot.symm x)) = x := fun x => by
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Equiv.symm_apply_eq, Γ.rot_rot_rot]
    exact h
  σ_ne d h := Γ.rot_ne d ((Equiv.symm_apply_eq _).1 h).symm

/-- **Official flips are flip pairs**: a trivalent ribbon graph with the same finite set of edges
is the flip of another one at an edge `k` that is no loop exactly when the two fat graphs differ by
a flip in the sense of the proofs, at either dart of `k`. -/
theorem isFlipPair_ofTrivalent_iff {E : Type} [Finite E] [DecidableEq E]
    (Γ Γ' : TrivalentRibbonGraph E) (k : E) (b : Bool) :
    IsFlipPair (ofTrivalent Γ) (ofTrivalent Γ') (Equiv.refl (E × Bool)) (k, b) ↔
      ¬ Γ.IsLoop k ∧ Γ' = Γ.flip k :=
  isFlipPair_iff (isTrivalent_ofTrivalent Γ) (Equiv.refl _) (fun _ _ => rfl)
    (isTrivalent_ofTrivalent Γ') (Equiv.refl _) (fun _ => rfl) k b

/-- The darts of every fat graph can be named by the ends of edges, so that the reversal exchanges
the two ends of an edge. -/
theorem exists_names (G : Surface.FatGraph) :
    ∃ (E : Type) (f : E × Bool ≃ G.Dart), ∀ k b, f (k, !b) = G.τ (f (k, b)) := by
  obtain ⟨f, -, hf⟩ := CombinatorialMap.exists_signs (toRibbonGraph G)
  have key : ∀ x, f.symm (x.1, !x.2) = (toRibbonGraph G).opp (f.symm x) := fun x => by
    rw [Equiv.symm_apply_eq, hf, f.apply_symm_apply]
  exact ⟨_, f.symm, fun k b => key (k, b)⟩

/-- The first graph of a flip pair is trivalent. -/
theorem isTrivalent_left {G H : Surface.FatGraph} {e : G.Dart ≃ H.Dart} {m : G.Dart}
    (h : IsFlipPair G H e m) : IsTrivalent G :=
  ⟨h.marked_eq, h.σ_three, fun d hd => h.σ_two d (by rw [hd, hd])⟩

/-- The second graph of a flip pair is trivalent. -/
theorem isTrivalent_right {G H : Surface.FatGraph} {e : G.Dart ≃ H.Dart} {m : G.Dart}
    (h : IsFlipPair G H e m) : IsTrivalent H := by
  suffices key : ∀ d, H.σ (H.σ (H.σ (e d))) = e d ∧ H.σ (e d) ≠ e d from
    ⟨h.marked_eq', fun x => by simpa using (key (e.symm x)).1,
      fun x => by simpa using (key (e.symm x)).2⟩
  have hG := isTrivalent_left h
  -- the new vertex of a dart of the edge
  have hnew : ∀ n, n = m ∨ n = G.τ m → ∀ d, d = n ∨ d = G.σ n ∨ d = G.σ (G.σ (G.τ n)) →
      H.σ (H.σ (H.σ (e d))) = e d ∧ H.σ (e d) ≠ e d := by
    intro n hn d hd
    have h1 := h.σ_new n hn
    have h2 := h.σ_moved n hn
    have h3 := h.σ_kept n hn
    have hv := h.not_sameVertex_τ hn
    have hv2 : G.SameVertex (G.τ n) (G.σ (G.σ (G.τ n))) :=
      (sameVertex_σ _).trans (sameVertex_σ _)
    rcases hd with rfl | rfl | rfl
    · refine ⟨by rw [h1, h2, h3], fun hd => hv ?_⟩
      rw [h1, e.injective.eq_iff] at hd
      exact (hd ▸ hv2).symm
    · exact ⟨by rw [h3, h1, h2], fun hd => hG.σ_ne n (e.injective (hd.symm.trans h3))⟩
    · refine ⟨by rw [h2, h3, h1], fun hd => hv ?_⟩
      rw [h2, e.injective.eq_iff] at hd
      exact (sameVertex_σ n).trans (hd ▸ hv2.symm)
  intro d
  by_cases hd : ∃ n, (n = m ∨ n = G.τ m) ∧ G.SameVertex n d
  · obtain ⟨n, hn, hv⟩ := hd
    rcases eq_or_eq_or_eq_of_sameVertex (h.σ_three n) hv with hd | hd | hd
    · exact hnew n hn d (Or.inl hd)
    · exact hnew n hn d (Or.inr (Or.inl hd))
    · exact hnew _ (IsFlipPair.τ_mem hn) d (Or.inr (Or.inr (by rw [G.τ_τ, hd])))
  · push Not at hd
    have hs : ∀ d, (∀ n, n = m ∨ n = G.τ m → ¬ G.SameVertex n d) →
        H.σ (e d) = e (G.σ d) ∧ ∀ n, n = m ∨ n = G.τ m → ¬ G.SameVertex n (G.σ d) := fun d hd =>
      ⟨h.map_σ d (hd _ (Or.inl rfl)) (hd _ (Or.inr rfl)), fun n hn hv =>
        hd n hn (hv.trans (sameVertex_σ d).symm)⟩
    obtain ⟨h1, hd1⟩ := hs d hd
    obtain ⟨h2, hd2⟩ := hs _ hd1
    rw [h1, h2, (hs _ hd2).1, h.σ_three]
    exact ⟨rfl, fun h' => hG.σ_ne d (e.injective h')⟩

end Published2.Links.FatGraph
