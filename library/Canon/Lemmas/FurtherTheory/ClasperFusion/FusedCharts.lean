/-
The charts of the clasper that arises from Y-graphs by joining bands.
-/
import Canon.Jacobi.Operations
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.FurtherTheory.ClasperFusion.JoinedBand
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceAtlas

/-!
# Fusing Y-graphs

Disjoint Y-graphs with star charts, one for each vertex of a diagram, are joined along the inner
edges of the diagram: for each such edge a band is given that begins and ends as the bands of the
two leaves do and runs in a ball between.  The charts near the pieces of the new surface fit
together.

## Main definitions and results

* `FurtherTheory.ClasperFusion.IsYSystem`: star charts of disjoint Y-graphs.
* `FurtherTheory.ClasperFusion.IsYSystem.exists_isSurfaceAtlas`: the charts of the joined surface.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

theorem stdBand_subset_stdOverlap : stdBand ⊆ stdOverlap := fun p ⟨h1, h2, h3, h4⟩ =>
  ⟨by rw [h1]; norm_num, by linarith, by linarith, by linarith⟩

theorem stdOverlap_subset_leafDomain : stdOverlap ⊆ leafDomain := fun p ⟨h1, h2, h3, h4⟩ =>
  ⟨.inr ⟨h1, by linarith, h3, h4⟩, lt_of_lt_of_le (by linarith) (Complex.re_le_norm p.2)⟩

theorem stdAnnulus_subset_leafDomain : stdAnnulus ⊆ leafDomain := fun p ⟨⟨h1, h2, _⟩, h3⟩ =>
  ⟨.inl ⟨by rw [h1]; norm_num, by linarith⟩, by linarith⟩

theorem stdDisc_subset_nodeDomain : stdDisc ⊆ nodeDomain := fun p ⟨h1, h2, _⟩ =>
  .inl ⟨by rw [h1]; norm_num, by linarith⟩

variable {M : Type*}

open Classical in
/-- A node chart with new bands at the slots. -/
def spliceNode (N : ℝ × ℂ → M) (β : Fin 3 → ℝ × ℂ → M) (p : ℝ × ℂ) : M :=
  if h : ∃ k, 81 / 40 < (slotRotInv k p).2.re then β h.choose (slotRotInv h.choose p) else N p

theorem spliceNode_of_le {N : ℝ × ℂ → M} {β : Fin 3 → ℝ × ℂ → M} {p : ℝ × ℂ}
    (h : ∀ k, (slotRotInv k p).2.re ≤ 81 / 40) : spliceNode N β p = N p :=
  dif_neg fun ⟨k, hk⟩ => (h k).not_gt hk

theorem spliceNode_slotRot {N : ℝ × ℂ → M} {β : Fin 3 → ℝ × ℂ → M} {k : Fin 3} {q : ℝ × ℂ}
    (hβ : q.2.re < 41 / 20 → β k q = N (slotRot k q)) (hq : q ∈ stdOverlap) :
    spliceNode N β (slotRot k q) = β k q := by
  have hn := slotRot_mem_nodeDomain hq k
  have hk : ∀ j ≠ k, (slotRotInv j (slotRot k q)).2.re ≤ 3 / 2 := fun j hj =>
    re_slotRotInv_le_of_ne hn hj (by rw [slotRotInv_slotRot]; linarith [hq.2.1])
  by_cases h : ∃ j, 81 / 40 < (slotRotInv j (slotRot k q)).2.re
  · have hc : h.choose = k := by
      by_contra hne
      linarith [hk _ hne, h.choose_spec]
    rw [spliceNode, dif_pos h, hc, slotRotInv_slotRot]
  · rw [spliceNode, dif_neg h]
    refine (hβ ?_).symm
    have := not_lt.1 fun h' => h ⟨k, h'⟩
    rw [slotRotInv_slotRot] at this
    linarith

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {V Λ F : Type*}

/-- Star charts `L` of leaves and `N` of nodes of disjoint Y-graphs; the leaf `(v, i)` hangs at the
slot `i` of the node `v`. -/
structure IsYSystem (o : Manifold.Orientation (𝓡 3) M) (L : V × Fin 3 → ℝ × ℂ → M)
    (N : V → ℝ × ℂ → M) : Prop where
  leaf_smooth : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (L x) leafDomain
  leaf_pos : ∀ x, ∀ p ∈ leafDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt o (L x) p
  node_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (N v) nodeDomain
  node_pos : ∀ v, ∀ p ∈ nodeDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex).PreservesAt o (N v) p
  leaf_eq : ∀ x y, ∀ p ∈ leafDomain, ∀ q ∈ leafDomain, L x p = L y q → x = y ∧ p = q
  node_eq : ∀ v w, ∀ p ∈ nodeDomain, ∀ q ∈ nodeDomain, N v p = N w q → v = w ∧ p = q
  leaf_node : ∀ x v, ∀ p ∈ leafDomain, ∀ q ∈ nodeDomain, L x p = N v q →
    v = x.1 ∧ p ∈ stdOverlap ∧ q = slotRot x.2 (stdFlip false p)
  band : ∀ x, ∀ p ∈ stdOverlap, L x p = N x.1 (slotRot x.2 (stdFlip false p))

/-- Two half-edges at vertices of a diagram belong to the same edge. -/
def SameEdge (D : Jacobi.Diagram V Λ) (x y : V × Fin 3) : Prop := x = y ∨ D.pair (.inl x) = .inl y

theorem SameEdge.symm {D : Jacobi.Diagram V Λ} {x y : V × Fin 3} (h : SameEdge D x y) :
    SameEdge D y x :=
  h.imp Eq.symm fun h => (D.pair_eq_iff.1 h).symm

theorem SameEdge.trans {D : Jacobi.Diagram V Λ} {x y z : V × Fin 3} (h : SameEdge D x y)
    (h' : SameEdge D y z) : SameEdge D x z := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · rw [← h, D.pair_pair] at h'
      exact .inl (Sum.inl_injective h')

/-- Bands `E a`, one for the first half `a ∈ A` of each inner edge of the diagram, join the Y-graphs
in disjoint open sets `U a` that miss the other pieces. -/
structure IsFusion (o : Manifold.Orientation (𝓡 3) M) (D : Jacobi.Diagram V Λ)
    (L : V × Fin 3 → ℝ × ℂ → M) (N : V → ℝ × ℂ → M) (A : Set (V × Fin 3)) (U : V × Fin 3 → Set M)
    (E : V × Fin 3 → ℝ × ℂ → M) : Prop where
  exists_pair : ∀ a ∈ A, ∃ b, D.pair (.inl a) = .inl b
  mem_iff : ∀ a b, D.pair (.inl a) = .inl b → (a ∈ A ↔ b ∉ A)
  joined : ∀ a ∈ A, ∀ b, D.pair (.inl a) = .inl b → IsJoinedBand o (L a) (L b) (U a) (E a)
  leaf_notMem : ∀ a ∈ A, ∀ y, ¬ SameEdge D a y → ∀ p ∈ stdAnnulus ∪ stdBand, L y p ∉ U a
  node_notMem : ∀ a ∈ A, ∀ v, ∀ p ∈ stdDisc, N v p ∉ U a
  disjoint : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → Disjoint (U a) (U a')

open Classical in
/-- The band at a half-edge after the fusion. -/
def fusedBand (D : Jacobi.Diagram V Λ) (N : V → ℝ × ℂ → M) (A : Set (V × Fin 3))
    (E : V × Fin 3 → ℝ × ℂ → M) (x : V × Fin 3) : ℝ × ℂ → M :=
  if x ∈ A then E x else
    Sum.elim (fun y => E y ∘ stdFlip false) (fun _ => N x.1 ∘ slotRot x.2) (D.pair (.inl x))

variable {o : Manifold.Orientation (𝓡 3) M} {D : Jacobi.Diagram V Λ}
  {L : V × Fin 3 → ℝ × ℂ → M} {N : V → ℝ × ℂ → M} {A : Set (V × Fin 3)} {U : V × Fin 3 → Set M}
  {E : V × Fin 3 → ℝ × ℂ → M}

/-- The three kinds of half-edges. -/
theorem IsFusion.cases (h : IsFusion o D L N A U E) (x : V × Fin 3) :
    (∃ b, x ∈ A ∧ D.pair (.inl x) = .inl b ∧ fusedBand D N A E x = E x) ∨
      (∃ a ∈ A, D.pair (.inl a) = .inl x ∧ fusedBand D N A E x = E a ∘ stdFlip false) ∨
      ∃ l, D.pair (.inl x) = .inr l ∧ fusedBand D N A E x = N x.1 ∘ slotRot x.2 := by
  by_cases hx : x ∈ A
  · obtain ⟨b, hb⟩ := h.exists_pair x hx
    exact .inl ⟨b, hx, hb, if_pos hx⟩
  · refine .inr ?_
    rcases hy : D.pair (.inl x) with y | l
    · refine .inl ⟨y, by_contra fun hyA => hx ((h.mem_iff x y hy).2 hyA), ?_, ?_⟩
      · rw [← hy, D.pair_pair]
      · rw [fusedBand, if_neg hx, hy, Sum.elim_inl]
    · exact .inr ⟨l, rfl, by rw [fusedBand, if_neg hx, hy, Sum.elim_inr]⟩

theorem stdFlip_re (q : ℝ × ℂ) : (stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [stdFlip]

/-- The new band begins as the old one. -/
theorem IsFusion.fusedBand_of_lt (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    (x : V × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) (hq' : q.2.re < 41 / 20) :
    fusedBand D N A E x q = N x.1 (slotRot x.2 q) := by
  have hfl : L x (stdFlip false q) = N x.1 (slotRot x.2 q) := by
    rw [hS.band x _ (stdOverlap_stdFlip_mem false hq), stdFlip_stdFlip]
  rcases h.cases x with ⟨b, hx, hb, e⟩ | ⟨a, ha, hb, e⟩ | ⟨l, -, e⟩ <;> rw [e]
  · rw [(h.joined x hx b hb).left q hq', hfl]
  · rw [Function.comp_apply, (h.joined a ha x hb).right _ (by rw [stdFlip_re]; linarith), hfl]
  · rfl

/-- The new band is positive near the standard band. -/
theorem IsFusion.posAt_fusedBand (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    (x : V × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    ∀ᶠ p in 𝓝 q, PosAt o (fusedBand D N A E x) p := by
  rcases h.cases x with ⟨b, hx, hb, e⟩ | ⟨a, ha, hb, e⟩ | ⟨l, -, e⟩ <;> rw [e]
  · exact (h.joined x hx b hb).posAt q hq
  · filter_upwards [(smoothPosAt_stdFlip q).continuousAt.eventually
      ((h.joined a ha x hb).posAt _ (stdFlip_mem_stdBand false hq))] with p hp
    exact hp.comp (smoothPosAt_stdFlip p)
  · filter_upwards [isOpen_stdOverlap.mem_nhds (stdBand_subset_stdOverlap hq)] with p hp
    exact (posAt_of_mem isOpen_nodeDomain (hS.node_smooth x.1) (hS.node_pos x.1)
      (slotRot_mem_nodeDomain hp x.2)).comp (smoothPosAt_slotRot x.2 p)

/-- The new band is embedded. -/
theorem IsFusion.injOn_fusedBand (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    (x : V × Fin 3) : InjOn (fusedBand D N A E x) stdBand := by
  intro p hp q hq hpq
  rcases h.cases x with ⟨b, hx, hb, e⟩ | ⟨a, ha, hb, e⟩ | ⟨l, -, e⟩ <;> rw [e] at hpq
  · exact (h.joined x hx b hb).injOn hp hq hpq
  · rw [← stdFlip_stdFlip false p, (h.joined a ha x hb).injOn (stdFlip_mem_stdBand false hp)
      (stdFlip_mem_stdBand false hq) hpq, stdFlip_stdFlip]
  · exact slotRot_injective x.2 (hS.node_eq _ _ _
      (slotRot_mem_nodeDomain (stdBand_subset_stdOverlap hp) x.2) _
      (slotRot_mem_nodeDomain (stdBand_subset_stdOverlap hq) x.2) hpq).2

/-- A point of the new band lies on an old band of the edge or in its open set. -/
theorem IsFusion.fusedBand_mem (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    (x : V × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    ∃ y, SameEdge D x y ∧ ((∃ r ∈ stdBand, fusedBand D N A E x q = L y r) ∨
      y ∈ A ∧ fusedBand D N A E x q ∈ U y) := by
  have key : ∀ a ∈ A, ∀ b, D.pair (.inl a) = .inl b → ∀ p ∈ stdBand,
      ∃ y, SameEdge D a y ∧ ((∃ r ∈ stdBand, E a p = L y r) ∨ y ∈ A ∧ E a p ∈ U y) :=
    fun a ha b hb p hp => by
      rcases (h.joined a ha b hb).image_subset ⟨p, hp, rfl⟩ with (⟨r, hr, e⟩ | ⟨r, hr, e⟩) | hU
      · exact ⟨a, .inl rfl, .inl ⟨r, hr, e.symm⟩⟩
      · exact ⟨b, .inr hb, .inl ⟨r, hr, e.symm⟩⟩
      · exact ⟨a, .inl rfl, .inr ⟨ha, hU⟩⟩
  rcases h.cases x with ⟨b, hx, hb, e⟩ | ⟨a, ha, hb, e⟩ | ⟨l, -, e⟩ <;> rw [e]
  · exact key x hx b hb q hq
  · obtain ⟨y, hy, h1⟩ := key a ha x hb _ (stdFlip_mem_stdBand false hq)
    exact ⟨y, SameEdge.trans (SameEdge.symm (.inr hb)) hy, h1⟩
  · refine ⟨x, .inl rfl, .inl ⟨_, stdFlip_mem_stdBand false hq, ?_⟩⟩
    rw [hS.band x _ (stdBand_subset_stdOverlap (stdFlip_mem_stdBand false hq)), stdFlip_stdFlip]
    rfl

/-- The two halves of an edge see its band from its two ends. -/
theorem IsFusion.fusedBand_pair (h : IsFusion o D L N A U E) {a b : V × Fin 3}
    (hab : D.pair (.inl a) = .inl b) (q : ℝ × ℂ) :
    fusedBand D N A E a q = fusedBand D N A E b (stdFlip false q) := by
  have hba : D.pair (.inl b) = .inl a := by rw [← hab, D.pair_pair]
  by_cases ha : a ∈ A
  · rw [fusedBand, if_pos ha, fusedBand, if_neg ((h.mem_iff a b hab).1 ha), hba, Sum.elim_inl,
      Function.comp_apply, stdFlip_stdFlip]
  · rw [fusedBand, if_neg ha, hab, Sum.elim_inl, fusedBand,
      if_pos (by_contra fun hb => ha ((h.mem_iff a b hab).2 hb))]
    rfl

/-- The new bands of different edges are disjoint. -/
theorem IsFusion.sameEdge_of_eq (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    {x y : V × Fin 3} {p q : ℝ × ℂ} (hp : p ∈ stdBand) (hq : q ∈ stdBand)
    (e : fusedBand D N A E x p = fusedBand D N A E y q) : SameEdge D x y := by
  have hl : ∀ z ∈ stdBand, z ∈ leafDomain := fun z hz =>
    stdOverlap_subset_leafDomain (stdBand_subset_stdOverlap hz)
  obtain ⟨x', hx, ⟨r, hr, e1⟩ | ⟨hxA, hxU⟩⟩ := h.fusedBand_mem hS x hp <;>
    obtain ⟨y', hy, ⟨s, hs, e2⟩ | ⟨hyA, hyU⟩⟩ := h.fusedBand_mem hS y hq
  · obtain ⟨rfl, -⟩ := hS.leaf_eq x' y' r (hl r hr) s (hl s hs) (e1.symm.trans (e.trans e2))
    exact hx.trans hy.symm
  · have h1 : SameEdge D y' x' := by
      by_contra h1
      refine h.leaf_notMem y' hyA x' h1 r (.inr hr) ?_
      rwa [← e1, e]
    exact hx.trans (h1.symm.trans hy.symm)
  · have h1 : SameEdge D x' y' := by
      by_contra h1
      refine h.leaf_notMem x' hxA y' h1 s (.inr hs) ?_
      rwa [← e2, ← e]
    exact hx.trans (h1.trans hy.symm)
  · have h1 : x' = y' := by
      by_contra h1
      exact disjoint_left.1 (h.disjoint x' hxA y' hyA h1) hxU (by rwa [e])
    subst h1
    exact hx.trans hy.symm

/-- At a leg the band is the old one. -/
theorem IsFusion.fusedBand_leg (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    {x : V × Fin 3} {l : Λ} (hx : D.pair (.inl x) = .inr l) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    L x q = fusedBand D N A E x (stdFlip false q) := by
  rcases h.cases x with ⟨b, -, hb, -⟩ | ⟨a, -, hb, -⟩ | ⟨l', -, e⟩
  · exact absurd (hb.symm.trans hx) Sum.inl_ne_inr
  · exact absurd ((D.pair_eq_iff.1 hb).trans hx) Sum.inl_ne_inr
  · rw [e, hS.band x q hq]
    rfl

/-- **The charts of the joined surface.** -/
theorem IsFusion.exists_isSurfaceAtlas (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
    (hD : D.LegsOnVertices) {ends : Λ ⊕ V × Fin 3 ≃ F × Bool}
    (hends : ∀ x y, (ends x.swap).1 = (ends y.swap).1 ↔ x = y ∨ x = D.pair y) :
    ∃ ψ : Λ ⊕ V → ℝ × ℂ → M, IsSurfaceAtlas o ends ψ ∧ (∀ v, EqOn (ψ (.inr v)) (N v) stdDisc) ∧
      (∀ l x, D.pair (.inr l) = .inl x → ψ (.inl l) = L x) ∧
      ∀ x : V × Fin 3, ∀ q ∈ stdBand, ψ (.inr x.1) (slotRot x.2 q) = fusedBand D N A E x q := by
  choose r hr using hD
  set β := fusedBand D N A E with hβ
  set ψ : Λ ⊕ V → ℝ × ℂ → M :=
    Sum.elim (fun l => L (r l)) fun v => spliceNode (N v) fun k => β (v, k) with hψ
  have hr' : ∀ l, D.pair (.inl (r l)) = .inr l := fun l => by rw [← hr l, D.pair_pair]
  -- places and edges
  have hsame : ∀ x y, (ends x).1 = (ends y).1 → x ≠ y → D.pair x.swap = y.swap := by
    intro x y hxy hne
    rw [← x.swap_swap, ← y.swap_swap, hends] at hxy
    rcases hxy with e | e
    · exact absurd (by rw [← x.swap_swap, e, Sum.swap_swap]) hne
    · exact D.pair_eq_iff.2 e
  have hedge : ∀ {y z}, SameEdge D y z → (ends (.inr y)).1 = (ends (.inr z)).1 := fun {y z} e =>
    (hends (.inl y) (.inl z)).2 (e.imp (congrArg _) D.pair_eq_iff.1)
  have hleg : ∀ l, (ends (.inl l)).1 = (ends (.inr (r l))).1 := fun l =>
    (hends (.inr l) (.inl (r l))).2 (.inr (D.pair_eq_iff.1 (hr l)))
  -- the bands of the joined surface
  have hband : ∀ x : V × Fin 3, ∀ q ∈ stdOverlap, ψ (.inr x.1) (slotRot x.2 q) = β x q :=
    fun x q hq => spliceNode_slotRot (N := N x.1) (β := fun k => β (x.1, k)) (k := x.2)
      (fun hq' => h.fusedBand_of_lt hS x hq hq') hq
  have hlegband : ∀ l, ∀ q ∈ stdOverlap, L (r l) q = β (r l) (stdFlip false q) := fun l q hq =>
    h.fusedBand_leg hS (hr' l) hq
  have hsub := stdBand_subset_stdOverlap
  have hnode : ∀ v p, (∀ k, (slotRotInv k p).2.re ≤ 81 / 40) → ψ (.inr v) p = N v p := fun v p hp =>
    spliceNode_of_le (N := N v) (β := fun k => β (v, k)) hp
  have hdisc : ∀ v, EqOn (ψ (.inr v)) (N v) stdDisc := fun v p hp => hnode v p fun k =>
    (hp.2.2 k : (slotRotInv k p).2.re ≤ 2).trans (by norm_num)
  have hplace : ∀ x, ∃ y : V × Fin 3, (ends x).1 = (ends (.inr y)).1 ∧ ∀ q ∈ stdBand,
      ∃ q' ∈ stdBand, ψ (placeStar x) (slotRot (placeSlot x) q) = β y q' := by
    rintro (l | y)
    · refine ⟨r l, hleg l, fun q hq => ⟨_, stdFlip_mem_stdBand false hq, ?_⟩⟩
      show L (r l) (slotRot 0 q) = _
      rw [slotRot_zero, hlegband l q (hsub hq)]
    · exact ⟨y, rfl, fun q hq => ⟨q, hq, hband y q (hsub hq)⟩⟩
  refine ⟨ψ, .of_pieces ?_ ?_ ?_ ?_ ?_ ?_, ?_, fun l x hx => ?_, fun x q hq => hband x q (hsub hq)⟩
  · -- the charts are positive
    rintro (l | v) p hp
    · have hpl : p ∈ leafDomain := by
        rcases hp with hp | hp
        · exact stdAnnulus_subset_leafDomain hp
        · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hp
          rcases x with l' | y
          · show slotRot 0 q ∈ _
            rw [slotRot_zero]
            exact stdOverlap_subset_leafDomain (hsub hq)
          · exact absurd hx (by simp [placeStar])
      filter_upwards [isOpen_leafDomain.mem_nhds hpl] with q hq
      exact posAt_of_mem isOpen_leafDomain (hS.leaf_smooth _) (hS.leaf_pos _) hq
    · rcases hp with hp | hp
      · have hk : ∀ᶠ q in 𝓝 p, ∀ k, (slotRotInv k q).2.re < 81 / 40 := by
          rw [eventually_all]
          intro k
          have h1 : (slotRotInv k p).2.re ≤ 2 := hp.2.2 k
          exact ((Complex.continuous_re.comp continuous_snd).continuousAt.comp
            (smoothPosAt_slotRotInv k p).continuousAt).eventually_lt_const
            (show ((Complex.re ∘ Prod.snd) ∘ slotRotInv k) p < 81 / 40 by
              simp only [Function.comp_apply]
              linarith)
        filter_upwards [hk.eventually_nhds,
          isOpen_nodeDomain.mem_nhds (stdDisc_subset_nodeDomain hp)] with q h1 h2
        exact (posAt_of_mem isOpen_nodeDomain (hS.node_smooth v) (hS.node_pos v) h2).congr
          (h1.mono fun z hz => (hnode v z fun k => (hz k).le).symm)
      · obtain ⟨x, hx, q, hq, rfl⟩ := mem_iUnion₂.1 hp
        rcases x with l' | y
        · exact absurd hx (by simp [placeStar])
        · obtain rfl : y.1 = v := Sum.inr_injective hx
          have ht : Tendsto (slotRotInv y.2) (𝓝 (slotRot y.2 q)) (𝓝 q) := by
            have := (smoothPosAt_slotRotInv y.2 (slotRot y.2 q)).continuousAt.tendsto
            rwa [slotRotInv_slotRot] at this
          filter_upwards [ht.eventually (h.posAt_fusedBand hS y hq),
            (ht.eventually (isOpen_stdOverlap.mem_nhds (hsub hq))).eventually_nhds] with z h1 h2
          refine (h1.comp (smoothPosAt_slotRotInv y.2 z)).congr (h2.mono fun w hw => ?_)
          have := hband y _ hw
          rw [slotRot_slotRotInv] at this
          exact this.symm
  · -- the bands agree
    intro x y hne hxy q hq
    filter_upwards [isOpen_stdOverlap.mem_nhds (hsub hq)] with p hp
    have hp' := stdOverlap_stdFlip_mem false hp
    have e := hsame x y hxy hne
    rcases x with l | a <;> rcases y with l' | b
    · exact absurd ((hr l).symm.trans e) (by simp)
    · obtain rfl : r l = b := Sum.inl_injective ((hr l).symm.trans e)
      show L (r l) (slotRot 0 p) = ψ (.inr (r l).1) (slotRot (r l).2 _)
      rw [slotRot_zero, hlegband l p hp, hband _ _ hp']
    · obtain rfl : r l' = a := Sum.inl_injective ((hr l').symm.trans (D.pair_eq_iff.1 e).symm)
      show ψ (.inr (r l').1) (slotRot (r l').2 p) = L (r l') (slotRot 0 _)
      rw [slotRot_zero, hlegband l' _ hp', hband _ _ hp, stdFlip_stdFlip]
    · show ψ (.inr a.1) (slotRot a.2 p) = ψ (.inr b.1) (slotRot b.2 _)
      rw [hband a p hp, hband b _ hp']
      exact h.fusedBand_pair e p
  · -- the pieces are disjoint and embedded
    have hrinj : ∀ {l l'}, r l = r l' → l = l' := fun {l l'} e =>
      Sum.inr_injective (D.pair_injective (by rw [hr, hr, e]))
    have hmix : ∀ l v, ∀ p ∈ stdAnnulus, ∀ q ∈ stdDisc, L (r l) p ≠ ψ (.inr v) q := by
      intro l v p hp q hq e
      rw [hdisc v hq] at e
      obtain ⟨-, -, e1⟩ := hS.leaf_node _ _ p (stdAnnulus_subset_leafDomain hp) q
        (stdDisc_subset_nodeDomain hq) e
      have h1 : (slotRotInv (r l).2 q).2.re ≤ 2 := hq.2.2 _
      have h2 : (slotRotInv 0 p).2.re ≤ 2 := hp.1.2.2 0
      rw [← slotRot_zero p, slotRotInv_slotRot] at h2
      rw [e1, slotRotInv_slotRot, stdFlip_re] at h1
      linarith
    rintro (l | v) (l' | w) p q hp hq e
    · obtain ⟨e1, e2⟩ := hS.leaf_eq _ _ p (stdAnnulus_subset_leafDomain hp) q
        (stdAnnulus_subset_leafDomain hq) e
      exact ⟨by rw [hrinj e1], e2⟩
    · exact absurd e (hmix l w p hp q hq)
    · exact absurd e.symm (hmix l' v q hq p hp)
    · rw [hdisc v hp, hdisc w hq] at e
      obtain ⟨e1, e2⟩ := hS.node_eq _ _ p (stdDisc_subset_nodeDomain hp) q
        (stdDisc_subset_nodeDomain hq) e
      exact ⟨by rw [e1], e2⟩
  · -- the bands are embedded
    rintro (l | y) p hp q hq e
    · have e' : L (r l) (slotRot 0 p) = L (r l) (slotRot 0 q) := e
      rw [slotRot_zero, slotRot_zero] at e'
      exact (hS.leaf_eq _ _ p (stdOverlap_subset_leafDomain (hsub hp)) q
        (stdOverlap_subset_leafDomain (hsub hq)) e').2
    · have e' : ψ (.inr y.1) (slotRot y.2 p) = ψ (.inr y.1) (slotRot y.2 q) := e
      rw [hband y p (hsub hp), hband y q (hsub hq)] at e'
      exact h.injOn_fusedBand hS y hp hq e'
  · -- the bands of different edges are disjoint
    intro x y p hp q hq e
    obtain ⟨x', hx, hx'⟩ := hplace x
    obtain ⟨y', hy, hy'⟩ := hplace y
    obtain ⟨p', hp', e1⟩ := hx' p hp
    obtain ⟨q', hq', e2⟩ := hy' q hq
    rw [e1, e2] at e
    rw [hx, hy, hedge (h.sameEdge_of_eq hS hp' hq' e)]
  · -- a band meets the pieces at its ends only
    intro c x p hp q hq e
    obtain ⟨x', hx, hx'⟩ := hplace x
    obtain ⟨q', hq', e1⟩ := hx' q hq
    rw [e1] at e
    obtain ⟨y, hy, ⟨s, hs, e2⟩ | ⟨hyA, hyU⟩⟩ := h.fusedBand_mem hS x' hq'
    · rw [hβ, e2] at e
      rcases c with l | v
      · obtain ⟨rfl, rfl⟩ := hS.leaf_eq _ y p (stdAnnulus_subset_leafDomain hp) s
          (stdOverlap_subset_leafDomain (hsub hs)) e
        refine ⟨.inl l, ?_, rfl, p, hs, (slotRot_zero p).symm⟩
        rw [hleg, hx, hedge hy]
      · rw [hdisc v hp] at e
        obtain ⟨rfl, -, e3⟩ := hS.leaf_node y v s (stdOverlap_subset_leafDomain (hsub hs)) p
          (stdDisc_subset_nodeDomain hp) e.symm
        exact ⟨.inr y, by rw [hx, hedge hy], rfl, _, stdFlip_mem_stdBand false hs, e3⟩
    · rcases c with l | v
      · exfalso
        refine h.leaf_notMem y hyA (r l) ?_ p (.inl hp) ?_
        · obtain ⟨b, hb⟩ := h.exists_pair y hyA
          rintro (e3 | e3)
          · rw [e3, hr' l] at hb
            exact absurd hb (by simp)
          · exact absurd ((D.pair_eq_iff.1 e3).trans (hr' l)) (by simp)
        · exact (show L (r l) p = _ from e) ▸ hyU
      · exfalso
        rw [hdisc v hp] at e
        exact h.node_notMem y hyA v p hp (e ▸ hyU)
  · exact hdisc
  · show L (r l) = L x
    rw [Sum.inl_injective ((hr l).symm.trans hx)]

section Surface

variable {ψ : Λ ⊕ V → ℝ × ℂ → M} (hS : IsYSystem o L N) (h : IsFusion o D L N A U E)
  (hψv : ∀ v, EqOn (ψ (.inr v)) (N v) stdDisc)
  (hψl : ∀ l x, D.pair (.inr l) = .inl x → ψ (.inl l) = L x)
  (hψb : ∀ x : V × Fin 3, ∀ q ∈ stdBand, ψ (.inr x.1) (slotRot x.2 q) = fusedBand D N A E x q)

include hS h hψv hψl hψb

/-- The joined surface consists of the nodes, the leaves at legs and the new bands. -/
theorem IsFusion.mem_iUnion_closedStar (hD : D.LegsOnVertices) {y : M} :
    y ∈ ⋃ c, ψ c '' closedStar c ↔ (∃ v, y ∈ N v '' stdDisc) ∨
      (∃ l x, D.pair (.inl x) = .inr l ∧ y ∈ L x '' stdAnnulus) ∨
      ∃ x, y ∈ fusedBand D N A E x '' stdBand := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨l | v, p, hp | hp, rfl⟩
    · obtain ⟨x, hx⟩ := hD l
      exact .inr (.inl ⟨l, x, (D.pair_eq_iff.1 hx).symm, p, hp, by rw [hψl l x hx]⟩)
    · obtain ⟨x, hx⟩ := hD l
      obtain ⟨z, hz, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      rcases z with l' | z
      · refine .inr (.inr ⟨x, _, stdFlip_mem_stdBand false hq, ?_⟩)
        rw [← h.fusedBand_leg hS (D.pair_eq_iff.1 hx).symm (stdBand_subset_stdOverlap hq),
          hψl l x hx]
        exact congrArg (L x) (slotRot_zero q).symm
      · exact absurd hz Sum.inr_ne_inl
    · exact .inl ⟨v, p, hp, (hψv v hp).symm⟩
    · obtain ⟨z, hz, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      rcases z with l' | z
      · exact absurd hz Sum.inl_ne_inr
      · obtain rfl : z.1 = v := Sum.inr_injective hz
        exact .inr (.inr ⟨z, q, hq, (hψb z q hq).symm⟩)
  · rintro (⟨v, p, hp, rfl⟩ | ⟨l, x, hx, p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩)
    · exact ⟨.inr v, p, .inl hp, hψv v hp⟩
    · exact ⟨.inl l, p, .inl hp, by rw [hψl l x (D.pair_eq_iff.1 hx).symm]⟩
    · exact ⟨.inr x.1, _, .inr (mem_iUnion₂.2 ⟨.inr x, rfl, q, hq, rfl⟩), hψb x q hq⟩

/-- The joined surface agrees with the Y-graphs outside the open sets of the inner edges. -/
theorem IsFusion.iUnion_closedStar_diff (hD : D.LegsOnVertices)
    (hin : ∀ a ∈ A, ∀ y, SameEdge D a y → L y '' stdAnnulus ⊆ U a) :
    (⋃ c, ψ c '' closedStar c) \ ⋃ a ∈ A, U a =
      (⋃ v, N v '' stdDisc ∪ ⋃ i, L (v, i) '' (stdAnnulus ∪ stdBand)) \ ⋃ a ∈ A, U a := by
  ext y
  rw [Set.mem_sdiff, Set.mem_sdiff, h.mem_iUnion_closedStar hS hψv hψl hψb hD]
  refine and_congr_left fun hy => ?_
  have hyU : ∀ a ∈ A, y ∉ U a := fun a ha hya => hy (mem_iUnion₂.2 ⟨a, ha, hya⟩)
  constructor
  · rintro (⟨v, hv⟩ | ⟨l, x, hx, hl⟩ | ⟨x, q, hq, rfl⟩)
    · exact mem_iUnion.2 ⟨v, .inl hv⟩
    · exact mem_iUnion.2 ⟨x.1, .inr (mem_iUnion.2 ⟨x.2, image_mono subset_union_left hl⟩)⟩
    · obtain ⟨z, -, ⟨r, hr, e⟩ | ⟨hzA, hzU⟩⟩ := h.fusedBand_mem hS x hq
      · exact mem_iUnion.2 ⟨z.1, .inr (mem_iUnion.2 ⟨z.2, r, .inr hr, e.symm⟩)⟩
      · exact absurd hzU (hyU z hzA)
  · intro hy'
    obtain ⟨v, hv | hv⟩ := mem_iUnion.1 hy'
    · exact .inl ⟨v, hv⟩
    · obtain ⟨i, p, hp | hp, rfl⟩ := mem_iUnion.1 hv
      · rcases h.cases (v, i) with ⟨b, hx, -, -⟩ | ⟨a, ha, hb, -⟩ | ⟨l, hl, -⟩
        · exact absurd (hin _ hx _ (.inl rfl) ⟨p, hp, rfl⟩) (hyU _ hx)
        · exact absurd (hin _ ha _ (.inr hb) ⟨p, hp, rfl⟩) (hyU _ ha)
        · exact .inr (.inl ⟨l, _, hl, p, hp, rfl⟩)
      · refine .inr (.inr ⟨(v, i), ?_⟩)
        rcases h.cases (v, i) with ⟨b, hx, hb, e⟩ | ⟨a, ha, hb, e⟩ | ⟨l, hl, -⟩
        · rw [e]
          exact (h.joined _ hx b hb).subset_image (.inl ⟨p, hp, rfl⟩)
        · rw [e, image_comp, stdFlip_image_stdBand]
          exact (h.joined a ha _ hb).subset_image (.inr ⟨p, hp, rfl⟩)
        · exact ⟨_, stdFlip_mem_stdBand false hp,
            (h.fusedBand_leg hS hl (stdBand_subset_stdOverlap hp)).symm⟩

/-- The open set of an inner edge meets the joined surface in the new band of that edge only. -/
theorem IsFusion.iUnion_closedStar_inter (hD : D.LegsOnVertices) {a : V × Fin 3} (ha : a ∈ A) :
    (⋃ c, ψ c '' closedStar c) ∩ U a ⊆ ψ (.inr a.1) '' (slotRot a.2 '' stdBand) := by
  rintro y ⟨hy, hyU⟩
  rw [h.mem_iUnion_closedStar hS hψv hψl hψb hD] at hy
  obtain ⟨b, hb⟩ := h.exists_pair a ha
  rcases hy with ⟨v, p, hp, rfl⟩ | ⟨l, x, hx, p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
  · exact absurd hyU (h.node_notMem a ha v p hp)
  · refine absurd hyU (h.leaf_notMem a ha x ?_ p (.inl hp))
    rintro (rfl | e)
    · exact Sum.inl_ne_inr (hb.symm.trans hx)
    · exact Sum.inl_ne_inr ((D.pair_eq_iff.1 e).trans hx)
  · by_cases hax : SameEdge D a x
    · rw [image_image]
      rcases hax with rfl | e
      · exact ⟨q, hq, hψb a q hq⟩
      · refine ⟨_, stdFlip_mem_stdBand false hq, ?_⟩
        refine (hψb a _ (stdFlip_mem_stdBand false hq)).trans ?_
        rw [h.fusedBand_pair e, stdFlip_stdFlip]
    · obtain ⟨z, hz, ⟨r, hr, e⟩ | ⟨hzA, hzU⟩⟩ := h.fusedBand_mem hS x hq
      · refine absurd (e ▸ hyU) (h.leaf_notMem a ha z (fun e' => hax ?_) r (.inr hr))
        exact e'.trans hz.symm
      · have hne : a ≠ z := fun e' => hax (e' ▸ hz.symm)
        exact absurd hzU (disjoint_left.1 (h.disjoint a ha z hzA hne) hyU)

end Surface

end FurtherTheory.ClasperFusion

end
