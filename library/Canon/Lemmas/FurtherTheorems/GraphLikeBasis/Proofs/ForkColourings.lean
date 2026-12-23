/-
Small colourings of lollipop trees without a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkCut

/-!
# Small colourings of lollipop trees without a fork

* `FurtherTheorems.GraphLikeBasis.IsForkCut.mem_lollipopColourings`: a small colouring is one of the
  tree without a fork, with the colour of the third edge at the new point, and an admissible triple
  at the fork.
* `FurtherTheorems.GraphLikeBasis.IsForkCut.exists_equiv`: the small colourings of the tree are those
  of the rest for all colours of the new point.
* `FurtherTheorems.GraphLikeBasis.IsForkCut.relLollipopFactor_comp`,
  `FurtherTheorems.GraphLikeBasis.IsForkCut.loopExponent_comp`: the powers in the graph-like vectors
  are the same.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool}

/-- Admissible triples may be permuted. -/
theorem admissible_of_perm {r i j k : ℕ} (h : TuraevViro.Admissible r i j k) :
    TuraevViro.Admissible r i j k ∧ TuraevViro.Admissible r j k i ∧ TuraevViro.Admissible r k i j ∧
      TuraevViro.Admissible r j i k ∧ TuraevViro.Admissible r i k j ∧
        TuraevViro.Admissible r k j i := by
  simp only [TuraevViro.Admissible, Nat.even_iff] at h ⊢
  omega

/-- The loops of a lollipop tree have equal ends. -/
theorem IsGraphLikeTree.ends_loop (hG : IsGraphLikeTree G loop) (i : Fin g) :
    G.ends (loop i) false = G.ends (loop i) true := by
  rcases hG with h | ⟨rfl, -⟩
  · exact (h.2.2.2.1 _).2 ⟨i, rfl⟩
  · exact i.elim0

/-- A fork is at no loop. -/
theorem IsFork.ends_loop_ne (hf : IsFork G h₁ h₂ h₃)
    (hl : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (i : Fin g) :
    G.ends (loop i) false ≠ G.ends h₃.1 h₃.2 := by
  intro h
  have key : ∀ {x : Fin nE × Bool}, G.ends x.1 x.2 ≠ G.ends x.1 (!x.2) → ∀ b, (loop i, b) ≠ x := by
    rintro x hx b rfl
    cases b
    exacts [hx (hl i), hx (hl i).symm]
  have h1 : ∀ b, (loop i, b) = h₃ := fun b => by
    have : (loop i, b) ∈ G.halfEdges (G.ends h₃.1 h₃.2) := by
      cases b <;> simp [Skein.StripGraph.halfEdges, ← h, hl]
    rw [hf.eq] at this
    simpa [key hf.fst_ne.2.2, key hf.symm.fst_ne.2.2] using this
  simpa using (h1 false).trans (h1 true).symm

namespace IsForkCut

variable {G' : Skein.StripGraph F nV' nE'} {loop' : Fin g → Fin nE'} {f : Fin nV' ↪ Fin nV}
  {k : Fin nE' ↪ Fin nE} (hc : IsForkCut G loop h₁ h₂ G' loop' f k) (hf : IsFork G h₁ h₂ h₃)
  (hl : ∀ i, G.ends (loop i) false = G.ends (loop i) true) (σ : Fin nE → ℕ)

include hc hf hl

/-- The sticks have the same colours. -/
theorem stickColour_comp (i : Fin g) :
    WRT.stickColour G' loop' (σ ∘ k) i = WRT.stickColour G loop σ i := by
  have h := hc.map_halfEdges hf (w := G'.ends (loop' i) false) (by
    rw [hc.ends, hc.loops]
    exact hf.ends_loop_ne hl i)
  rw [hc.ends, hc.loops] at h
  rw [WRT.stickColour, WRT.stickColour, ← h, Finset.filter_map, Finset.sum_map]
  refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun x _ => rfl
  simp [← hc.loops]

theorem loopExponent_comp (i : Fin g) :
    WRT.loopExponent G' loop' (σ ∘ k) i = WRT.loopExponent G loop σ i := by
  rw [WRT.loopExponent, WRT.loopExponent, hc.stickColour_comp hf hl, comp_apply, hc.loops]

theorem halfStickColouring_comp :
    WRT.halfStickColouring G' loop' (σ ∘ k) = WRT.halfStickColouring G loop σ ∘ k := by
  funext e
  have hp : (fun i => loop' i = e) = fun i => loop i = k e :=
    funext fun i => propext (by rw [← hc.loops, k.injective.eq_iff])
  have hchoose : ∀ {q : Fin g → Prop} (_ : (fun i => loop' i = e) = q) (h : ∃ i, loop' i = e)
      (h' : ∃ i, q i), h.choose = h'.choose := by
    rintro _ rfl h h'
    rfl
  have hiff : (∃ i, loop' i = e) ↔ ∃ i, loop i = k e := exists_congr fun i => (congrFun hp i).to_iff
  rw [comp_apply, WRT.halfStickColouring, WRT.halfStickColouring]
  by_cases h : ∃ i, loop' i = e
  · rw [dif_pos h, dif_pos (hiff.1 h), hc.stickColour_comp hf hl, hchoose hp h (hiff.1 h)]
  · rw [dif_neg h, dif_neg (mt hiff.2 h), comp_apply]

omit hl in
theorem trunkHalf_comp : WRT.trunkHalf G' loop' (σ ∘ k) = WRT.trunkHalf G loop σ := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_vertex hf
  obtain ⟨e, he⟩ := hc.exists_edge hf
  rw [WRT.trunkHalf, WRT.trunkHalf,
    if_pos ⟨w, by rw [hc.halfEdges_eq hf hw he, Finset.card_singleton]⟩, if_pos ⟨_, hf.left⟩]
  refine congrArg (· / 2) ((Finset.sum_map _ k σ).symm.trans ?_)
  refine Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, h, rfl⟩
    exact (hc.isTrunk_iff hf e).1 h
  · intro h
    obtain ⟨e, rfl⟩ := hc.exists_apply_eq (fun h' => hf.not_isTrunk (loop := loop) (h' ▸ h))
      fun h' => hf.symm.not_isTrunk (loop := loop) (h' ▸ h)
    exact ⟨e, (hc.isTrunk_iff hf e).2 h, rfl⟩

theorem relLollipopFactor_comp (A : ℂˣ) :
    WRT.relLollipopFactor G' loop' A (σ ∘ k) = WRT.relLollipopFactor G loop A σ := by
  rw [WRT.relLollipopFactor, WRT.relLollipopFactor, hc.trunkHalf_comp hf]
  simp only [hc.stickColour_comp hf hl]

/-- **Small colourings without a fork.**  A small colouring of the tree has the colours of the two
points of the fork and an admissible triple there, and it is a small colouring of the rest, where
the new point has the colour of the third edge. -/
theorem mem_lollipopColourings {p : ℕ} {point : Fin nV → ℕ} {w : Fin nV'}
    (hw : f w = G.ends h₃.1 h₃.2) : σ ∈ WRT.lollipopColourings G loop p point ↔
      (σ h₁.1 = point (G.ends h₁.1 !h₁.2) ∧ σ h₂.1 = point (G.ends h₂.1 !h₂.2)) ∧
      TuraevViro.Admissible p (σ h₁.1) (σ h₂.1) (σ h₃.1) ∧
      σ ∘ k ∈ WRT.lollipopColourings G' loop' p (update (point ∘ f) w (σ h₃.1)) := by
  obtain ⟨e, he⟩ := hc.exists_edge hf
  have hmem : ∀ x : Fin nE × Bool, x ∈ G.halfEdges (G.ends x.1 x.2) := fun x => by
    simp [Skein.StripGraph.halfEdges]
  have hw1 : (G'.halfEdges w).card = 1 := by rw [hc.halfEdges_eq hf hw he, Finset.card_singleton]
  have hne : ∀ {w'}, w' ≠ w → f w' ≠ G.ends h₃.1 h₃.2 := fun h h' =>
    h (f.injective (h'.trans hw.symm))
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2 _ hf.left (_, !h₁.2) (hmem _), h2 _ hf.right (_, !h₂.2) (hmem _)⟩,
      h3 _ hf.card h₁ (by simp [hf.eq]) h₂ (by simp [hf.eq]) h₃ (by simp [hf.eq]) hf.ne.1 hf.ne.2.2
        hf.ne.2.1.symm, fun i => ?_, fun w' hw' x hx => ?_, fun w' hw' => ?_⟩
    · rw [hc.stickColour_comp hf hl, comp_apply, hc.loops]
      exact h1 i
    · by_cases h : w' = w
      · subst h
        rw [hc.halfEdges_eq hf hw he, Finset.mem_singleton] at hx
        rw [hx, comp_apply, he, update_self]
      · rw [update_of_ne h]
        exact h2 _ ((hc.card_halfEdges hf (hne h)).symm.trans hw') _ (hc.mem_halfEdges.1 hx)
    · have h : w' ≠ w := fun h => by
        rw [h, hw1] at hw'
        omega
      intro x hx y hy z hz hxy hyz hzx
      have hinj : Injective fun x : Fin nE' × Bool => (k x.1, x.2) :=
        k.injective.prodMap injective_id
      exact h3 _ ((hc.card_halfEdges hf (hne h)).symm.trans hw') _ (hc.mem_halfEdges.1 hx) _
        (hc.mem_halfEdges.1 hy) _ (hc.mem_halfEdges.1 hz) (hinj.ne hxy) (hinj.ne hyz) (hinj.ne hzx)
  · rintro ⟨⟨ha, hb⟩, hadm, h1, h2, h3⟩
    have hcut : ∀ {v}, v ≠ G.ends h₁.1 (!h₁.2) → v ≠ G.ends h₂.1 (!h₂.2) → v ≠ G.ends h₃.1 h₃.2 →
        ∃ w', w' ≠ w ∧ f w' = v ∧
          (G'.halfEdges w').map (k.prodMap (.refl Bool)) = G.halfEdges v := fun {v} h h' h'' => by
      obtain ⟨w', rfl⟩ := hc.exists_vertex_eq h h'
      exact ⟨w', fun h => h'' (h ▸ hw), rfl, hc.map_halfEdges hf h''⟩
    refine ⟨fun i => ?_, fun v hv x hx => ?_, fun v hv x hx y hy z hz hxy hyz hzx => ?_⟩
    · have := h1 i
      rwa [hc.stickColour_comp hf hl, comp_apply, hc.loops] at this
    · by_cases hv1 : v = G.ends h₁.1 !h₁.2
      · have h := eq_of_card_eq_one (h := (h₁.1, !h₁.2)) (h' := x) hf.left
          ((Finset.mem_filter.1 hx).2.trans hv1)
        rw [h, hv1]
        exact ha
      by_cases hv2 : v = G.ends h₂.1 !h₂.2
      · have h := eq_of_card_eq_one (h := (h₂.1, !h₂.2)) (h' := x) hf.right
          ((Finset.mem_filter.1 hx).2.trans hv2)
        rw [h, hv2]
        exact hb
      obtain ⟨w', hw', rfl, hmap⟩ := hcut hv1 hv2 fun h => by
        rw [h, hf.card] at hv
        omega
      rw [← hmap] at hv hx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      have := h2 w' (by rwa [Finset.card_map] at hv) x hx'
      rwa [update_of_ne hw'] at this
    · by_cases hv3 : v = G.ends h₃.1 h₃.2
      · rw [hv3, hf.eq] at hx hy hz
        have := admissible_of_perm hadm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> tauto
      have hne1 : ∀ {h : Fin nE × Bool}, (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
          v ≠ G.ends h.1 !h.2 := fun h1 h => by
        rw [h, h1] at hv
        omega
      obtain ⟨w', hw', rfl, hmap⟩ := hcut (hne1 hf.left) (hne1 hf.right) hv3
      rw [← hmap] at hv hx hy hz
      obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨z, hz', rfl⟩ := Finset.mem_map.1 hz
      exact h3 w' (by rwa [Finset.card_map] at hv) x hx' y hy' z hz' (ne_of_apply_ne _ hxy)
        (ne_of_apply_ne _ hyz) (ne_of_apply_ne _ hzx)

omit σ in
/-- **The colours of the third edge.**  The small colourings of the tree are those of the rest, for
all colours of the new point that are admissible with the two points of the fork. -/
theorem exists_equiv {p : ℕ} {point : Fin nV → ℕ} {w : Fin nV'} (hw : f w = G.ends h₃.1 h₃.2) :
    ∃ φ : (Σ c : ((Finset.range p).filter (TuraevViro.Admissible p
        (point (G.ends h₁.1 !h₁.2)) (point (G.ends h₂.1 !h₂.2))) : Finset ℕ),
          WRT.lollipopColourings G' loop' p (update (point ∘ f) w c)) ≃
        WRT.lollipopColourings G loop p point,
      ∀ x, (φ x : Fin nE → ℕ) ∘ k = x.2 ∧ (φ x : Fin nE → ℕ) h₃.1 = x.1 := by
  obtain ⟨e, he⟩ := hc.exists_edge hf
  have hw1 := hc.halfEdges_eq hf hw he
  let ext (τ : Fin nE' → ℕ) : Fin nE → ℕ := extend k τ fun e =>
    if e = h₁.1 then point (G.ends h₁.1 !h₁.2) else point (G.ends h₂.1 !h₂.2)
  have hk : ∀ τ, ext τ ∘ k = τ := fun τ => Function.extend_comp k.injective _ _
  have h1 : ∀ τ, ext τ h₁.1 = point (G.ends h₁.1 !h₁.2) := fun τ => by
    rw [show ext τ h₁.1 = _ from extend_apply' _ _ _ fun ⟨e, h⟩ => (hc.apply_ne e).1 h, if_pos rfl]
  have h2 : ∀ τ, ext τ h₂.1 = point (G.ends h₂.1 !h₂.2) := fun τ => by
    rw [show ext τ h₂.1 = _ from extend_apply' _ _ _ fun ⟨e, h⟩ => (hc.apply_ne e).2 h,
      if_neg hf.fst_ne.1.symm]
  have h3 : ∀ {c} {τ : Fin nE' → ℕ},
      τ ∈ WRT.lollipopColourings G' loop' p (update (point ∘ f) w c) → ext τ h₃.1 = c := by
    intro c τ hτ
    have := hτ.2.1 w (by rw [hw1, Finset.card_singleton]) (e, h₃.2) (by simp [hw1])
    rw [update_self] at this
    rw [← he, ← this]
    exact congrFun (hk τ) e
  have hmem : ∀ x : (Σ c : ((Finset.range p).filter (TuraevViro.Admissible p
      (point (G.ends h₁.1 !h₁.2)) (point (G.ends h₂.1 !h₂.2))) : Finset ℕ),
        WRT.lollipopColourings G' loop' p (update (point ∘ f) w c)),
      ext x.2 ∈ WRT.lollipopColourings G loop p point := fun x => by
    rw [hc.mem_lollipopColourings hf hl _ hw, h1, h2, h3 x.2.2, hk]
    exact ⟨⟨rfl, rfl⟩, (Finset.mem_filter.1 x.1.2).2, x.2.2⟩
  refine ⟨Equiv.ofBijective (fun x => ⟨ext x.2, hmem x⟩) ⟨fun x y hxy => ?_, fun σ => ?_⟩,
    fun x => ⟨hk _, h3 x.2.2⟩⟩
  · obtain ⟨⟨c, hc'⟩, τ, hτ⟩ := x
    obtain ⟨⟨c', hc''⟩, τ', hτ'⟩ := y
    have hext : ext τ = ext τ' := congrArg Subtype.val hxy
    obtain rfl : c = c' := (h3 hτ).symm.trans ((congrFun hext _).trans (h3 hτ'))
    obtain rfl : τ = τ' := by rw [← hk τ, hext, hk]
    rfl
  · obtain ⟨σ, hσ⟩ := σ
    obtain ⟨⟨ha, hb⟩, hadm, hσk⟩ := (hc.mem_lollipopColourings hf hl _ hw).1 hσ
    refine ⟨⟨⟨σ h₃.1, ?_⟩, σ ∘ k, hσk⟩, Subtype.ext (funext fun e => ?_)⟩
    · rw [Finset.mem_filter, Finset.mem_range, ← ha, ← hb]
      exact ⟨by have := hadm.2.2.1; omega, hadm⟩
    · show ext (σ ∘ k) e = σ e
      by_cases he1 : e = h₁.1
      · rw [he1, h1, ha]
      by_cases he2 : e = h₂.1
      · rw [he2, h2, hb]
      obtain ⟨e, rfl⟩ := hc.exists_apply_eq he1 he2
      exact congrFun (hk (σ ∘ k)) e

end IsForkCut

end FurtherTheorems.GraphLikeBasis
