/-
The maps of fat graphs that collapse an edge, in the proofs and in the official sense.
-/
import Canon.Lemmas.Links2.FatGraphMoves.BoundaryWalk
import Canon.Lemmas.Links2.FatGraphMoves.Edge
import Canon.Lemmas.Links2.Proofs.FatGraph.Collapsible
import Canon.Lemmas.Links2.Proofs.GraphHomology.Faces
import Canon.Lemmas.Surface.FatGraph.Collapse.Squeeze
import Canon.Published2.FatGraphMoves.Collapse

/-!
# Collapses of an edge of a fat graph

In the proofs on mapping classes a map of fat graphs collapses an edge with different ends if it
sends the other darts bijectively to darts and keeps the boundary cycles.  The official notion asks
which vertices are identified, instead of asking that the edge is not a whole component.

## Main results

* `Published2.Links.FatGraph.isEdgeCollapse_iff`: the collapses of an edge agree.
-/

open Equiv.Perm

namespace Published2.Links.FatGraph

open FatGraphMap (graph graphMap)
open Links.GraphHomology (fatGraph facePerm_fatGraph)
open Surface.FatGraph (SameVertex sameVertex_σ WalkMap)
open Surface.FatGraph.WalkMap.IsEdgeCollapse (image next_prev owner pos prev prev_next)

variable {G H : Surface.FatGraph} {w : WalkMap G H} {e a d : G.Dart}

/-- Two darts leave one vertex, or vertices at the ends of the edge. -/
def Merged (e a b : G.Dart) : Prop :=
  G.SameVertex a b ∨ (G.SameVertex a e ∨ G.SameVertex a (G.τ e)) ∧
    (G.SameVertex b e ∨ G.SameVertex b (G.τ e))

theorem Merged.trans {a b c : G.Dart} (h : Merged e a b) (h' : Merged e b c) : Merged e a c := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact .inl (h.trans h')
    · exact .inr ⟨h'.1.imp h.trans h.trans, h'.2⟩
  · rcases h' with h' | h'
    · exact .inr ⟨h.1, h.2.imp h'.symm.trans h'.symm.trans⟩
    · exact .inr ⟨h.1, h'.2⟩

theorem Merged.symm {a b : G.Dart} (h : Merged e a b) : Merged e b a :=
  h.imp SameVertex.symm And.symm

/-- Merged vertices are joined by a path in the edge. -/
theorem Merged.mem_component {a b : G.Dart} (h : Merged e a b) :
    Quotient.mk _ b ∈ FatGraphMoves.component (graph G) {e, G.τ e} (Quotient.mk _ a) := by
  rcases h with h | ⟨h | h, h' | h'⟩
  · exact ⟨[], Quotient.sound h, by simp⟩
  · exact ⟨[], Quotient.sound (h.trans h'.symm), by simp⟩
  · exact ⟨[e], FatGraphMap.isEdgePath_iff.2 ⟨h, h'.symm⟩, by simp⟩
  · exact ⟨[G.τ e], FatGraphMap.isEdgePath_iff.2 ⟨h, by rw [G.τ_τ]; exact h'.symm⟩, by simp⟩
  · exact ⟨[], Quotient.sound (h.trans h'.symm), by simp⟩

/-- The darts without image start at the ends of the edge. -/
theorem sameVertex_of_nil (hw : w.IsEdgeCollapse e) (ha : w.word a = []) :
    G.SameVertex a e ∨ G.SameVertex a (G.τ e) := by
  rcases (hw.word_eq_nil a).1 ha with rfl | rfl
  exacts [.inl (SameVertex.refl G _), .inr (SameVertex.refl G _)]

/-- The rotation takes the image of a dart to the image of a dart at a merged vertex. -/
theorem exists_image_σ (hw : w.IsEdgeCollapse e) (ha : w.word a ≠ []) :
    ∃ b, w.word b ≠ [] ∧ Merged e a b ∧ H.σ (image w a) = image w b := by
  have hτ : w.word (G.τ a) = [H.τ (image w a)] := by
    rw [w.word_τ, hw.word_eq_image ha]
    rfl
  have hσ : H.σ (image w a) = H.next (H.τ (image w a)) := congrArg H.σ (H.τ_τ _).symm
  have hn : G.next (G.τ a) = G.σ a := congrArg G.σ (G.τ_τ a)
  rw [hσ]
  by_cases h₁ : w.word (G.σ a) = []
  · have ha' := (sameVertex_of_nil hw h₁).imp (sameVertex_σ a).trans (sameVertex_σ a).trans
    by_cases h₂ : w.word (G.next (G.σ a)) = []
    · obtain ⟨h₃, h₄⟩ := hw.next_of_nil h₁ h₂
      have h₅ : G.SameVertex (G.next (G.next (G.σ a))) (G.σ a) := by
        rw [h₃, Surface.FatGraph.next, G.τ_τ]
        exact (sameVertex_σ _).symm
      refine ⟨_, h₄, .inr ⟨ha', (sameVertex_of_nil hw h₁).imp h₅.trans h₅.trans⟩,
        hw.next_eq (G.τ a) _ 3 hτ (by omega) (fun i hi hi' => ?_) _
          (by simpa [hn] using hw.word_eq_image h₄)⟩
      obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      exacts [by simpa [hn] using h₁, by simpa [hn] using h₂]
    · have h₅ : G.SameVertex (G.next (G.σ a)) (G.τ (G.σ a)) := (sameVertex_σ _).symm
      have h₆ : w.word (G.τ (G.σ a)) = [] := by rw [w.word_τ, h₁]; rfl
      refine ⟨_, h₂, .inr ⟨ha', (sameVertex_of_nil hw h₆).imp h₅.trans h₅.trans⟩,
        hw.next_eq (G.τ a) _ 2 hτ (by omega) (fun i hi hi' => ?_) _
          (by simpa [hn] using hw.word_eq_image h₂)⟩
      obtain rfl : i = 1 := by omega
      simpa [hn] using h₁
  · exact ⟨_, h₁, .inl (sameVertex_σ a), hw.next_eq (G.τ a) _ 1 hτ (by omega)
      (fun i hi hi' => by omega) _ (by simpa [hn] using hw.word_eq_image h₁)⟩

/-- Every vertex is merged with one from which a dart off the edge starts. -/
theorem exists_merged (hw : w.IsEdgeCollapse e) (d : G.Dart) :
    ∃ a, w.word a ≠ [] ∧ Merged e d a ∧ H.SameVertex (w.base d) (image w a) := by
  have key : ∀ a, w.word a ≠ [] → H.SameVertex (w.base a) (image w a) := fun a ha => by
    have := w.isWalk a
    rw [hw.word_eq_image ha] at this
    exact this.1
  by_cases hd : w.word d = []
  · have he : w.word e = [] := (hw.word_eq_nil e).2 (.inl rfl)
    have hb : H.SameVertex (w.base e) (w.base (G.τ e)) := by
      have := w.isWalk e
      rwa [he] at this
    have hde : H.SameVertex (w.base d) (w.base e) := by
      rcases (hw.word_eq_nil d).1 hd with rfl | rfl
      exacts [SameVertex.refl H _, hb.symm]
    rcases hw.not_isolated with h | h
    · have h' : w.word (G.σ e) ≠ [] := fun h' => ((hw.word_eq_nil _).1 h').elim h fun h₁ =>
        hw.not_loop (h₁ ▸ sameVertex_σ e)
      exact ⟨_, h', .inr ⟨sameVertex_of_nil hw hd, .inl (sameVertex_σ e).symm⟩,
        hde.trans ((w.base_σ e).trans (key _ h'))⟩
    · have h' : w.word (G.σ (G.τ e)) ≠ [] := fun h' => ((hw.word_eq_nil _).1 h').elim (fun h₁ =>
        hw.not_loop (h₁ ▸ sameVertex_σ (G.τ e)).symm) h
      exact ⟨_, h', .inr ⟨sameVertex_of_nil hw hd, .inr (sameVertex_σ _).symm⟩,
        hde.trans (hb.trans ((w.base_σ _).trans (key _ h')))⟩
  · exact ⟨d, hd, .inl (SameVertex.refl G d), key d hd⟩

/-- Vertices with the same image are merged. -/
theorem merged_of_sameVertex (hw : w.IsEdgeCollapse e) {b : G.Dart}
    (h : H.SameVertex (w.base a) (w.base b)) : Merged e a b := by
  obtain ⟨a', ha, haa, hwa⟩ := exists_merged hw a
  obtain ⟨b', hb, hbb, hwb⟩ := exists_merged hw b
  obtain ⟨n, hn⟩ := (hwa.symm.trans (h.trans hwb)).exists_nat_pow_eq
  refine haa.trans (Merged.trans ?_ hbb.symm)
  clear haa hwa
  induction n generalizing a' with
  | zero => exact .inl (hw.image_injective ha hb hn ▸ SameVertex.refl G a')
  | succ n ih =>
    obtain ⟨c, hc, hac, hσ⟩ := exists_image_σ hw ha
    exact hac.trans (ih c hc (by rw [← hσ, ← mul_apply, ← pow_succ]; exact hn))

/-- The images of a stretch of a boundary cycle in which only the last dart has an image. -/
theorem flatMap_iterate {n : ℕ} (h : ∀ i < n, w.word (G.next^[i] a) = []) :
    (List.iterate G.next a (n + 1)).flatMap w.word = w.word (G.next^[n] a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.iterate, List.flatMap_cons, ih fun i hi => h (i + 1) (by omega),
      show w.word a = [] from h 0 n.succ_pos]
    rfl

/-- **The collapses of an edge agree**: a map of fat graphs of the proofs collapses an edge exactly
if the official map of the official fat graphs contracts it, for all maps and all edges. -/
theorem isEdgeCollapse_iff :
    FatGraphMoves.IsEdgeCollapse (Γ := fatGraph G) (Δ := fatGraph H) (graphMap w) e ↔
      w.IsEdgeCollapse e := by
  have hface : ⇑(fatGraph G).facePerm = G.next := congrArg _ (facePerm_fatGraph G)
  have hsource : ∀ d : G.Dart, (fatGraph G).source d = Quotient.mk _ d := FatGraphMap.source_graph
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, -, h₅, h₆⟩, h₇⟩
    have hs : ∀ k, ∃ a, w.word a = [k] := fun k => by
      obtain ⟨⟨a, n⟩, ha, -⟩ := h₃ k
      refine ⟨a, ?_⟩
      have hl : (w.word a).length ≤ 1 := h₇ a
      have ha : (w.word a)[n]? = some k := ha
      match hw : w.word a, n with
      | [], n => simp [hw] at ha
      | [k'], 0 => simpa [hw] using ha
      | [k'], n + 1 => simp [hw] at ha
      | k' :: k'' :: p, n => simp [hw] at hl
    have hl : ¬ G.SameVertex e (G.τ e) := fun h => by
      have := h₁.eq_nil (Quotient.mk _ e) [e]
        (FatGraphMap.isEdgePath_iff.2 ⟨SameVertex.refl G e, h.symm⟩) (.singleton e)
        (List.forall_mem_singleton.2 (.inl rfl))
      simp at this
    refine ⟨hl, ?_, h₂, h₇, hs, fun a b k ha hb => ?_, fun a k n ha hn h k' hk => ?_⟩
    · by_contra! h
      obtain ⟨a, ha⟩ := hs (w.base e)
      have hv : (graphMap w).onVertex (Quotient.mk _ e) = (graphMap w).onVertex (Quotient.mk _ a) :=
        Quotient.sound (by
          have := w.isWalk a
          rw [ha] at this
          exact this.1.symm)
      obtain ⟨p, hp, -⟩ := h₅ _ _ hv
      have := (h₂ a).2 (eq_or_eq_of_isWalk h.1 h.2 (.inl rfl) (FatGraphMap.isEdgePath_iff.1 hp)).2
      exact List.cons_ne_nil _ _ (ha.symm.trans this)
    · have h := (h₃ k).unique (y₁ := (a, 0)) (y₂ := (b, 0)) (by
        change (w.word a)[0]? = _
        rw [ha]; rfl) (by
        change (w.word b)[0]? = _
        rw [hb]; rfl)
      exact congrArg Prod.fst h
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h' := h₆ a (n + 2)
      rw [hface] at h'
      change ((List.iterate G.next a (n + 2)).flatMap w.word).IsChain _ at h'
      rw [List.iterate, List.flatMap_cons,
        flatMap_iterate fun i hi => h (i + 1) i.succ_pos (by omega), ha,
        ← Function.iterate_succ_apply, hk] at h'
      exact (DFunLike.congr_fun (facePerm_fatGraph H) k).symm.trans (List.isChain_pair.1 h').symm
  · intro hw
    refine ⟨⟨FatGraphMoves.isContractible_edge ?_, hw.word_eq_nil, fun k => ?_, fun v => ?_, ?_,
      ?_⟩, hw.length_le⟩
    · rw [hsource]
      exact fun h => hw.not_loop (Quotient.exact h)
    · obtain ⟨a, ha⟩ := hw.surjective k
      refine ⟨(a, 0), by change (w.word a)[0]? = _; rw [ha]; rfl, ?_⟩
      rintro ⟨b, n⟩ hb
      have hb : (w.word b)[n]? = some k := hb
      have hl := hw.length_le b
      match hwb : w.word b, n with
      | [], n => simp [hwb] at hb
      | [k'], 0 => exact Prod.ext (hw.injective b a k (by simp_all) ha) rfl
      | [k'], n + 1 => simp [hwb] at hb
      | k' :: k'' :: p, n => simp [hwb] at hl
    · obtain ⟨a, rfl⟩ := Quotient.mk_surjective v
      obtain ⟨b, hb⟩ := hw.surjective a
      refine ⟨fun _ d h => ?_, fun _ => ⟨Quotient.mk _ b, Quotient.sound ?_⟩⟩
      · obtain ⟨k, hk, -⟩ := List.mem_map.1 h
        have hk : k ∈ (w.word d).dropLast := hk
        rw [List.eq_nil_of_length_eq_zero
          (List.length_dropLast.trans (Nat.sub_eq_zero_of_le (hw.length_le d)))] at hk
        exact List.not_mem_nil hk
      · have := w.isWalk b
        rw [hb] at this
        exact this.1
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
      exact (merged_of_sameVertex hw (Quotient.exact hxy)).mem_component
    · rw [hface]
      refine FatGraphMoves.isChain_flatMap_iterate (fun d => H.next (image w (owner w (prev d))))
        fun d => ?_
      rw [prev_next]
      by_cases hd : w.word d = []
      · have h := (hw.pos_next (prev d)).resolve_right (by rw [next_prev]; exact fun h => h.1 hd)
        rw [next_prev] at h
        change (w.word d ++ _).head? = _ ∧ (w.word d ++ _).IsChain _
        rw [hd, h.2.2]
        exact ⟨rfl, .singleton _⟩
      · have h := hw.image_next (d := prev d) (by rwa [next_prev])
        rw [next_prev] at h
        have ho : owner w d = d := by simp [owner, pos, hd]
        change (w.word d ++ _).head? = _ ∧ (w.word d ++ _).IsChain _
        rw [hw.word_eq_image hd, h, ho]
        exact ⟨rfl, List.isChain_pair.2 (DFunLike.congr_fun (facePerm_fatGraph H) _).symm⟩

end Published2.Links.FatGraph
