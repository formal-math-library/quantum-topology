import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Admissible claspers are tame

Surgery on a tree clasper with a disk-leaf gives the manifold back, by slam-dunks that spread from
the disk-leaf over the tree.  This works for every admissible graph clasper, with several components
and with loops: at a node with an end removed the disc of the next hairpin meets no component that
is left, also if the edge at this end runs back to the third end of the node.  The chart along such
an edge is still injective near the disc and the two components of the edge.

## Main results

* `Published3.Links.ClasperSurgery.exists_edgeSlamDunk`: the slam-dunk at an edge.
* `Published3.Links.ClasperSurgery.exists_isTamingMap_eqOn`,
  `Published3.Links.ClasperSurgery.exists_isTamingMap_of_isAdmissible`: admissible claspers are
  tame.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Published3.Links.ClasperSurgery

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : Canon.ManifoldOrientation (𝓡 3) M} {G : Canon.GraphClasper o}

/-- Some edges being removed, one of the others has an end without a hole at which the disc of its
hairpin meets no component of the link that is left: the end before it is removed, or there is
none. -/
theorem exists_next_end (h : G.IsAdmissible) {P : Finset (Fin G.numEdges)} (hP : P ≠ Finset.univ) :
    ∃ i : Fin G.numEdges × Bool, i.1 ∉ P ∧ G.kind (G.attach i).1 ≠ .leaf ∧
      ∀ k : Fin G.numEdges × Bool, k.1 ∉ P → (G.attach i).1 = (G.attach k).1 →
        ((G.attach k).2 : ℕ) ≠ ((G.attach i).2 + 2) % 3 := by
  by_contra! hcon
  -- the end before an end that is left is left too
  have hprev (x) (a : Fin (G.kind x).numEnds) (ha : (G.endEquiv ⟨x, a⟩).1 ∉ P)
      (hx : G.kind x ≠ .leaf) : ∃ c : Fin (G.kind x).numEnds,
        (c : ℕ) = (a + 2) % 3 ∧ (G.endEquiv ⟨x, c⟩).1 ∉ P := by
    have hat : G.attach (G.endEquiv ⟨x, a⟩) = ⟨x, a⟩ := G.endEquiv.symm_apply_apply _
    obtain ⟨k, hk, h1, h2⟩ := hcon (G.endEquiv ⟨x, a⟩) ha (by rwa [hat])
    rw [hat] at h1 h2
    have hk' : G.endEquiv (G.attach k) = k := G.endEquiv.apply_symm_apply k
    revert h1 h2 hk'
    rcases G.attach k with ⟨y, c⟩
    rintro (rfl : x = y) h2 rfl
    exact ⟨c, h2, hk⟩
  -- so all the ends of a constituent are left if one is
  have hall (x) (a : Fin (G.kind x).numEnds) (ha : (G.endEquiv ⟨x, a⟩).1 ∉ P)
      (c : Fin (G.kind x).numEnds) : (G.endEquiv ⟨x, c⟩).1 ∉ P := by
    have h3 := (G.kind x).numEnds_le
    by_cases hx : G.kind x = .leaf
    · have h1 : (G.kind x).numEnds = 1 := by rw [hx]; rfl
      rwa [show c = a from Fin.ext (by omega)]
    · obtain ⟨d, hd, hdP⟩ := hprev x a ha hx
      obtain ⟨d', hd', hdP'⟩ := hprev x d hdP hx
      obtain h | h | h : c = a ∨ c = d ∨ c = d' := by
        simp only [Fin.ext_iff]
        omega
      exacts [h ▸ ha, h ▸ hdP, h ▸ hdP']
  obtain ⟨e, he⟩ : ∃ e, e ∉ P := by
    by_contra! h
    exact hP (Finset.eq_univ_of_forall h)
  have he' : (G.endEquiv (G.attach (e, false))).1 ∉ P := by
    rwa [show G.endEquiv (G.attach (e, false)) = (e, false) from G.endEquiv.apply_symm_apply _]
  have hend (y) (hy : G.InSameComponent (G.attach (e, false)).1 y) :
      ∀ c, (G.endEquiv ⟨y, c⟩).1 ∉ P := by
    induction hy with
    | refl => exact hall _ (G.attach (e, false)).2 he'
    | tail _ hadj ih =>
      obtain ⟨p, q, hpq⟩ := hadj
      exact hall _ q (hpq ▸ ih p)
  obtain ⟨r, hr, hleaf⟩ := h (G.attach (e, false)).1
  have h1 : (G.kind r).numEnds = 1 := by rw [hleaf]; rfl
  obtain ⟨d, hd, -⟩ := hprev r ⟨0, by omega⟩ (hend r hr _) (by rw [hleaf]; decide)
  have := d.isLt
  simp at hd
  omega

/-- A neighbourhood of the disc at the end `i` of an edge and of the component of the other half of
this edge, in the box about the edge. -/
def discRoom (G : Canon.GraphClasper o) (i : Fin G.numEdges × Bool) : Set V :=
  {x | x ∈ G.armDomain i.1 ∧
    (6 < endCoord true i.2 x 0 ∨
      |endCoord true i.2 x 1| < 5 / 4 ∧ |endCoord true i.2 x 2| < 1 / 4) ∧
    (6 < endCoord true (!i.2) x 0 ∨ 1 / 4 < |endCoord true (!i.2) x 1| ∨
      endCoord true (!i.2) x 0 < -5 / 4)}

/-- This neighbourhood is open. -/
theorem isOpen_discRoom (i : Fin G.numEdges × Bool) : IsOpen (discRoom G i) := by
  have h (b : Bool) (j : Fin 3) := continuous_endCoord_apply true b j
  exact (G.isOpen_armDomain i.1).inter (((isOpen_lt continuous_const (h _ 0)).union
    ((isOpen_lt (h _ 1).abs continuous_const).inter (isOpen_lt (h _ 2).abs continuous_const))).inter
      ((isOpen_lt continuous_const (h _ 0)).union
        ((isOpen_lt continuous_const (h _ 1).abs).union (isOpen_lt (h _ 0) continuous_const))))

/-- The disc at an end without a hole lies in its neighbourhood. -/
theorem ovalDisc_subset_discRoom {i : Fin G.numEdges × Bool} (hi : G.kind (G.attach i).1 ≠ .leaf) :
    ovalDisc i.2 ⊆ discRoom G i := by
  intro x hx
  refine ⟨mem_armDomain hx fun h => absurd h hi, Or.inr ⟨?_, ?_⟩, Or.inl ?_⟩
  · exact hx.2.2.trans_lt (by norm_num)
  · rw [hx.1]
    norm_num
  · rw [endCoord_not true true]
    linarith [hx.2.1.2]

/-- The component of the other half of the edge lies in the neighbourhood. -/
theorem oval_subset_discRoom (i : Fin G.numEdges × Bool) : oval (!i.2) ⊆ discRoom G i := by
  intro x hx
  obtain ⟨hd, -⟩ := oval_subset _ hx
  refine ⟨oval_subset_armDomain _ hx, Or.inl ?_, ?_⟩
  · rw [← Bool.not_not i.2, endCoord_not true true]
    linarith [hd.2.1.2]
  · refine (lt_or_ge 6 (endCoord true (!i.2) x 0)).imp_right fun h6 => ?_
    obtain ⟨-, h1, -⟩ := ((mem_oval true).1 h6).1 hx
    refine (lt_or_ge (endCoord true (!i.2) x 0) (-5 / 4)).symm.imp_left fun h => ?_
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs, h1]
    rcases le_or_gt (endCoord true (!i.2) x 0) (-1) with h' | h'
    · rw [profile_eq_of_le h']
      linarith
    · linarith [half_le_profile h'.le]

/-- A point near an end of an edge that lies in the region of an edge lies on the joint. -/
theorem four_le_of_mem_edgeRegion {e f : Fin G.numEdges} {x : V} (hx : x ∈ G.armDomain e) {b : Bool}
    (h6 : endCoord true b x 0 ≤ 6) (h : G.armChart e x ∈ G.edgeChart f '' edgeRegion) :
    4 ≤ endCoord true b x 0 := by
  obtain ⟨hr, hd⟩ := turn_endCoord_mem hx h6
  rw [armChart_eq_near hx h6] at h
  obtain ⟨j, -, _, ⟨r, hrj, rfl⟩, he⟩ := by
    simpa only [mem_iUnion] using G.inter_subset _ f ⟨mem_image_of_mem _ hr, h⟩
  obtain ⟨-, -, h1, h2⟩ := armDomain_endCoord hx (G.reversal (e, b)) b
  obtain ⟨-, rfl⟩ := turn_joint_eq_turn hrj ⟨h1, h2⟩
    ((G.constituentChart_isPositiveEmbeddingOn _).injOn (Constituent.turn_mem _ _
      ⟨⟨by linarith [hrj.1.1], hrj.1.2⟩, hrj.2⟩ (by nlinarith [hrj.1.1, sq_nonneg (r 1)])).2 hd he)
  rw [← (endCoord_coords (G.reversal (e, b)) b x).1]
  exact hrj.1.1

/-- At a node the disc of a hairpin misses the next hairpin, with room to spare. -/
theorem nodeTurn_ne {a : Fin 3} {p q : V} (hp : |p 1| < 5 / 4 ∧ |p 2| < 1 / 4)
    (hq : 1 / 4 < |q 1| ∨ q 0 < -5 / 4) : nodeTurn a p ≠ nodeTurn (a + 1) q := by
  intro h
  have h1 := congrArg (fun r : V => r (a + 1)) h
  have h2 := congrArg (fun r : V => r (a + 2)) h
  have key : ∀ a : Fin 3, a + 1 - a = 1 ∧ a + 2 - a = 2 ∧ a + 2 - (a + 1) = 1 := by decide
  simp only [nodeTurn, key, sub_self] at h1 h2
  rcases hq with hq | hq
  · exact hq.not_ge (h2 ▸ hp.2.le)
  · linarith [(abs_lt.1 hp.1).1]

/-- The chart along an edge is injective near the disc at one end and the component of the other
half, unless this other half has the end before it at the same node. -/
theorem injOn_armChart_discRoom {i : Fin G.numEdges × Bool}
    (hi : (G.attach i).1 = (G.attach (i.1, !i.2)).1 →
      ((G.attach (i.1, !i.2)).2 : ℕ) ≠ ((G.attach i).2 + 2) % 3) :
    InjOn (G.armChart i.1) (discRoom G i) := by
  obtain ⟨e, b⟩ := i
  dsimp only at hi ⊢
  have hfar {x : V} (hx : x ∈ discRoom G (e, b)) (h : ∀ c, 4 ≤ endCoord true c x 0) :
      G.armChart e x = G.edgeChart e x ∧ G.armChart e x ∈ G.edgeChart e '' edgeRegion := by
    rw [armChart_eq_edge hx.1 h]
    exact ⟨rfl, mem_image_of_mem _ (mem_edgeRegion_of_le hx.1 h)⟩
  -- points near different ends
  have hne {x y : V} (hx : x ∈ discRoom G (e, b)) (hy : y ∈ discRoom G (e, b))
      (hx4 : endCoord true b x 0 < 4) (hy4 : endCoord true (!b) y 0 < 4) :
      G.armChart e x ≠ G.armChart e y := by
    have habs (s c : Bool) (x : V) : |endCoord s c x 2| = |endCoord true c x 2| := by
      cases s <;> cases c <;> simp [endCoord]
    have hp := hx.2.1.resolve_left (by dsimp only; linarith)
    have hq := hy.2.2.resolve_left (by dsimp only; linarith)
    dsimp only at hp hq
    rw [← (endCoord_coords (G.reversal (e, b)) b x).2.2.1, ← habs (G.reversal (e, b))] at hp
    obtain ⟨h0, -, h1, -⟩ := endCoord_coords (G.reversal (e, !b)) (!b) y
    rw [← h1, ← h0] at hq
    have hr := (turn_endCoord_mem hx.1 (b := b) (by linarith)).1
    have hr' := (turn_endCoord_mem hy.1 (b := !b) (by linarith)).1
    rw [armChart_eq_near hx.1 (b := b) (by linarith),
      armChart_eq_near hy.1 (b := !b) (by linarith), nearChart, nearChart]
    have hXY : G.attach (e, b) ≠ G.attach (e, !b) := fun h =>
      Bool.not_ne_self b (congrArg Prod.snd (G.endEquiv.symm.injective h)).symm
    dsimp only at hr hr'
    revert hr hr' hXY hi
    generalize endCoord (G.reversal (e, b)) b x = p at hp ⊢
    generalize endCoord (G.reversal (e, !b)) (!b) y = q at hq ⊢
    generalize G.attach (e, b) = X
    generalize G.attach (e, !b) = Y
    obtain ⟨v, a⟩ := X
    obtain ⟨w, c⟩ := Y
    intro hi hr hr' hXY h
    obtain rfl : v = w := by
      by_contra hvw
      exact disjoint_left.1 (G.constituents_disjoint hvw) (mem_image_of_mem _ hr) ⟨_, hr', h.symm⟩
    have key : ∀ s t : Fin 3, s ≠ t → (t : ℕ) ≠ (s + 2) % 3 → t = s + 1 := by decide
    have hac := key (Fin.castLE (G.kind v).numEnds_le a) (Fin.castLE (G.kind v).numEnds_le c)
      (fun h => hXY (congrArg (Sigma.mk v) (Fin.castLE_injective _ h))) (hi rfl)
    have h' := (G.constituentChart_isPositiveEmbeddingOn v).injOn
      (Constituent.region_subset_domain _ hr) (Constituent.region_subset_domain _ hr') h
    rw [Constituent.turn_eq, Constituent.turn_eq, hac] at h'
    exact nodeTurn_ne hp hq h'
  intro x hx y hy h
  by_cases hx4 : ∀ c, 4 ≤ endCoord true c x 0 <;> by_cases hy4 : ∀ c, 4 ≤ endCoord true c y 0
  · rw [(hfar hx hx4).1, (hfar hy hy4).1] at h
    exact (G.edgeChart_isPositiveEmbeddingOn _).injOn (mem_univ _) (mem_univ _) h
  · push Not at hy4
    obtain ⟨c, hc⟩ := hy4
    exact absurd (four_le_of_mem_edgeRegion hy.1 (by linarith) (h ▸ (hfar hx hx4).2)) hc.not_ge
  · push Not at hx4
    obtain ⟨c, hc⟩ := hx4
    exact absurd (four_le_of_mem_edgeRegion hx.1 (by linarith) (h ▸ (hfar hy hy4).2)) hc.not_ge
  · push Not at hx4 hy4
    obtain ⟨c, hc⟩ := hx4
    obtain ⟨d, hd⟩ := hy4
    obtain rfl | hcd := eq_or_ne c d
    · rw [armChart_eq_near hx.1 (b := c) (by linarith),
        armChart_eq_near hy.1 (b := c) (by linarith)] at h
      have h' := nodeTurn_injective _ ((G.constituentChart_isPositiveEmbeddingOn _).injOn
        (turn_endCoord_mem hx.1 (by linarith)).2 (turn_endCoord_mem hy.1 (by linarith)).2 h)
      rw [← edgeTurn_joinMap_endCoord (G.reversal (e, c)) c x, h', edgeTurn_joinMap_endCoord]
    · obtain rfl := Bool.eq_not_of_ne hcd
      obtain rfl | rfl := Bool.eq_or_eq_not d b
      · exact absurd h.symm (hne hy hx hd hc)
      · exact absurd h (hne hx hy (by rwa [Bool.not_not] at hc) hd)

variable [T2Space M]

/-- **The slam-dunk at an edge**, which may join an end of a node to the next one.  The half `i` has
an end without a hole, and its disc there misses the closed set `A`, which the other half misses
too: surgery on the two components of the edge gives the manifold back by a map that is the identity
near `A` and outside the neighbourhood of the clasper. -/
theorem exists_edgeSlamDunk {i : Fin G.numEdges × Bool} (hk : G.kind (G.attach i).1 ≠ .leaf)
    (hi : (G.attach i).1 = (G.attach (i.1, !i.2)).1 →
      ((G.attach (i.1, !i.2)).2 : ℕ) ≠ ((G.attach i).2 + 2) % 3) {A : Set M} (hA : IsClosed A)
    (hcore : Disjoint (G.halfEdgeImage (i.1, !i.2) hairpin) A)
    (hdisc : Disjoint (G.halfEdgeImage i hairpinBox) A) :
    ∃ (τ σ : Bool → Circle × ℂ → M) (ψ : M → M) (K : Set M),
      IsFramedSurgeryGluing o o τ σ ψ ∧ IsCompact K ∧ K ⊆ interior G.region ∧ Disjoint K A ∧
      (∀ p ∉ K, ψ p = p) ∧ ∀ c, range (τ c) ⊆ K ∧
        coreCircle (τ c) = G.halfEdgeImage (i.1, c) hairpin ∧
        ∀ z (t : ℝ), τ c (z, (t : ℂ)) ∈ G.halfEdgeImage (i.1, c) framingPlane := by
  obtain ⟨e, b⟩ := i
  dsimp only at hcore ⊢
  have hinj := injOn_armChart_discRoom hi
  have hopen := isOpen_discRoom (G := G) (e, b)
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G.armChart e) (discRoom G (e, b)) := fun x hx =>
    (armChart_smooth hx.1).1.contMDiffWithinAt
  have hcore' := oval_subset_discRoom (G := G) (e, b)
  have hdisc' := ovalDisc_subset_discRoom hk
  obtain ⟨Φ, hΦ, hΦO, hre, hone, hcirc⟩ := exists_ovalPairTube (!b)
    (hsm.continuousOn.isOpen_inter_preimage hopen hA.isOpen_compl)
    (fun x hx => ⟨hcore' hx, fun h => disjoint_left.1 hcore
      (armChart_image_oval (G := G) (e := e) (!b) ▸ mem_image_of_mem _ hx) h⟩)
    (by
      rw [Bool.not_not]
      exact fun x hx => ⟨hdisc' hx, fun h => disjoint_left.1 hdisc
        (armChart_image_ovalDisc hk (mem_image_of_mem _ hx)) h⟩)
  have hΦU := hΦO.trans inter_subset_left
  have hT := hΦ.comp_of_subset (o₁ := o) hΦU hinj
    (fun x hx => isLocalDiffeomorphAt_of_injOn hopen hsm hinj
      (fun y hy => (armChart_smooth hy.1).2.bijective) hx) fun x hx => (armChart_smooth hx.1).2
  obtain ⟨R, ψ, h, hfix⟩ := SlamDunk.exists_isFramedSurgeryGluing hT
  obtain ⟨hzero, hreal, hmer, hnorm⟩ := SlamDunk.pairTube_props
  -- the half `b` is the meridian of the pair, the other half is its core
  let f : Bool ≃ Bool :=
    (show Involutive (· == b) from fun c => by cases c <;> cases b <;> rfl).toPerm
  let D (c : Bool) : Circle × ℂ → Circle × ℂ := SlamDunk.pairTube (f c)
  have hf (c : Bool) : c = b ∧ D c = SlamDunk.pairTube true ∨
      c = !b ∧ D c = SlamDunk.pairTube false := by
    cases c <;> cases b <;> simp [D, f]
  have hoval (c : Bool) : range (fun z => Φ (D c (z, 0))) = oval c := by
    rcases hf c with ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · simpa only [hD, (hzero _).2, Bool.not_not] using hcirc
    · simpa only [hD, (hzero _).1] using hΦ.range_core
  have hplane (c : Bool) (z : Circle) (t : ℝ) : endCoord true c (Φ (D c (z, (t : ℂ)))) 2 = 0 := by
    rcases hf c with ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · have := hone (SlamDunk.pairTube true (z, (t : ℂ))).2
      rwa [Bool.not_not, ← hmer z t, Prod.mk.eta, ← hD] at this
    · obtain ⟨s, hs⟩ := hreal z t
      rw [hD, hs]
      exact hre z s
  -- thin tubes, whose real annuli lie where the planes of the hairpins frame them
  obtain ⟨τ, σ, hτ, hrange, hcoreτ, hline⟩ := (h.reindex f).exists_thin
    (W := fun c => (G.armChart e ∘ Φ) '' (Φ ⁻¹' ovalWindow c))
    (fun c => hT.isOpenEmbedding.isOpenMap _
      ((isOpen_ovalWindow c).preimage hΦ.isOpenEmbedding.continuous))
    fun c => by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (oval_subset c (hoval c ▸ mem_range_self z)).2, rfl⟩
  have hK : IsCompact {q : Circle × ℂ | ‖q.2‖ ≤ max R 2} := by
    have h : {q : Circle × ℂ | ‖q.2‖ ≤ max R 2} = univ ×ˢ Metric.closedBall 0 (max R 2) := by
      ext
      simp
    exact h ▸ isCompact_univ.prod (isCompact_closedBall _ _)
  refine ⟨τ, σ, ψ, (G.armChart e ∘ Φ) '' {q | ‖q.2‖ ≤ max R 2}, hτ,
    hK.image hT.isOpenEmbedding.continuous, ?_, ?_, fun p hp => hfix p fun h => hp ?_,
    fun c => ⟨?_, ?_, fun z t => ?_⟩⟩
  · refine (image_subset_range _ _).trans (interior_maximal ?_ hT.isOpenEmbedding.isOpen_range)
    exact range_subset_iff.2 fun q => armChart_mem_region (hΦU (mem_range_self q)).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩
    exact (hΦO (mem_range_self q)).2
  · exact image_mono (fun q hq => hq.trans (le_max_left R 2)) h
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := (hrange c (mem_range_self p)).2
    exact ⟨D c q, (hnorm _ _).trans (le_max_right R 2), hq⟩
  · rw [hcoreτ, ← armChart_image_oval, ← hoval c, ← range_comp]
    rfl
  · obtain ⟨s, hs⟩ := hline c z t
    obtain ⟨q, hq, hq'⟩ := (hrange c (mem_range_self (z, (t : ℂ)))).1
    rw [← hq']
    refine armChart_mem_framingPlane (hΦU (mem_range_self q)).1 hq ?_
    rw [hT.isOpenEmbedding.injective (hq'.trans hs)]
    exact hplane c z s

/-- **Admissible claspers are tame away from a closed set** `A` that misses the associated link and
the discs of its hairpins at the nodes and disk-leaves. -/
theorem exists_isTamingMap_eqOn (h : G.IsAdmissible) {A : Set M} (hA : IsClosed A)
    (hcore : ∀ i, Disjoint (G.halfEdgeImage i hairpin) A)
    (hdisc : ∀ i, G.kind (G.attach i).1 ≠ .leaf → Disjoint (G.halfEdgeImage i hairpinBox) A) :
    ∃ ψ, G.IsTamingMap ψ ∧ EqOn ψ id A := by
  classical
  obtain ⟨hclosed, hdisj⟩ := G.halfEdgeImage_hairpin_props
  -- the edges at which surgery gives the manifold back, off the components of the other edges
  let Done (P : Finset (Fin G.numEdges)) : Prop :=
    ∃ (τ σ : {i : Fin G.numEdges × Bool // i.1 ∈ P} → Circle × ℂ → M) (ψ : M → M) (K : Set M),
      IsFramedSurgeryGluing o o τ σ ψ ∧ IsCompact K ∧ K ⊆ interior G.region ∧ Disjoint K A ∧
      (∀ i, i.1 ∉ P → Disjoint K (G.halfEdgeImage i hairpin)) ∧ (∀ p ∉ K, ψ p = p) ∧
      ∀ x, range (τ x) ⊆ K ∧ coreCircle (τ x) = G.halfEdgeImage x hairpin ∧
        ∀ z (t : ℝ), τ x (z, (t : ℂ)) ∈ G.halfEdgeImage x framingPlane
  have h0 : Done ∅ := by
    have : IsEmpty {i : Fin G.numEdges × Bool // i.1 ∈ (∅ : Finset (Fin G.numEdges))} :=
      ⟨fun i => Finset.notMem_empty _ i.2⟩
    exact ⟨isEmptyElim, isEmptyElim, id, ∅, .of_isEmpty _ _, isCompact_empty, empty_subset _,
      empty_disjoint _, fun _ _ => empty_disjoint _, fun _ _ => rfl, isEmptyElim⟩
  obtain ⟨P, ⟨τ, σ, ψ, K, g, hK, hKr, hKA, hKC, hfix, hτ⟩, hmax⟩ :=
    (Set.toFinite {P | Done P}).exists_maximal ⟨∅, h0⟩
  by_cases hP : P = Finset.univ
  · subst hP
    let F : Fin G.numEdges × Bool ≃ {i : Fin G.numEdges × Bool // i.1 ∈ Finset.univ} :=
      (Equiv.subtypeUnivEquiv fun i : Fin G.numEdges × Bool => Finset.mem_univ i.1).symm
    exact ⟨ψ, ⟨_, _, ⟨(g.reindex F).link, fun i => ⟨(hτ (F i)).1.trans hKr, (hτ (F i)).2.1,
      fun z t _ => (hτ (F i)).2.2 z t⟩⟩, g.reindex F,
      fun x hx => hfix x fun h => hx (interior_subset (hKr h))⟩,
      fun x hx => hfix x fun h => disjoint_left.1 hKA h hx⟩
  · obtain ⟨i, hi, hleaf, hnext⟩ := exists_next_end h hP
    -- a slam-dunk at a further edge, off the components of the edges that are left after it
    let A' : Set M := A ∪ ⋃ k : {k : Fin G.numEdges × Bool // k.1 ∉ insert i.1 P},
      G.halfEdgeImage k hairpin
    have hne (k : {k : Fin G.numEdges × Bool // k.1 ∉ insert i.1 P}) : i.1 ≠ k.1.1 ∧ k.1.1 ∉ P := by
      have := k.2
      rw [Finset.mem_insert, not_or] at this
      exact ⟨Ne.symm this.1, this.2⟩
    obtain ⟨τ₁, σ₁, φ, K₁, g₁, hK₁, hK₁r, hK₁A, hφ, h₁⟩ := exists_edgeSlamDunk hleaf
      (hnext (i.1, !i.2) hi) (A := A') (hA.union (isClosed_iUnion_of_finite fun k => hclosed _))
      (disjoint_union_right.2 ⟨hcore _, disjoint_iUnion_right.2 fun k =>
        hdisj fun h => (hne k).1 (Prod.ext_iff.1 h).1⟩)
      (disjoint_union_right.2 ⟨hdisc _ hleaf, disjoint_iUnion_right.2 fun k =>
        disjoint_halfEdgeImage (hne k).1 hleaf (hnext k (hne k).2)⟩)
    obtain ⟨τ₂, σ₂, g₂, hr₂, hc₂, hl₂⟩ := g₁.exists_thin (W := fun _ => Kᶜ)
      (fun _ => hK.isClosed.isOpen_compl) fun c x hx hm =>
        disjoint_left.1 (hKC (i.1, c) hi) hm ((h₁ c).2.1.subset hx)
    have hin (c : Bool) (q : Circle × ℂ) : τ₂ c q ∈ K₁ ∧ τ₂ c q ∉ K :=
      ⟨(h₁ c).1 (hr₂ c (mem_range_self q)).2, (hr₂ c (mem_range_self q)).1⟩
    obtain ⟨σ', g'⟩ := g.combine_of_fixed g₂ (fun a c => disjoint_left.2 (by
        rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
        exact (hin c q).2 (hq ▸ (hτ a).1 (mem_range_self p)))) fun c q => hfix _ (hin c q).2
    let F : {k : Fin G.numEdges × Bool // k.1 ∈ P} ⊕ Bool ≃
        {k : Fin G.numEdges × Bool // k.1 ∈ insert i.1 P} :=
      Equiv.ofBijective (Sum.elim (fun k => ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        fun c => ⟨(i.1, c), Finset.mem_insert_self _ _⟩) ⟨Injective.sumElim
          (fun _ _ h => Subtype.ext (congrArg (·.1) h)) (fun _ _ h => congrArg (·.1.2) h)
          fun k c h => hi ((congrArg (·.1.1) h : k.1.1 = i.1) ▸ k.2), by
          rintro ⟨⟨f, c⟩, hf⟩
          rcases Finset.mem_insert.1 hf with h | h
          exacts [⟨.inr c, Subtype.ext (Prod.ext h.symm rfl)⟩, ⟨.inl ⟨(f, c), h⟩, rfl⟩]⟩
    have hdone : Done (insert i.1 P) := by
      refine ⟨_, _, φ ∘ ψ, K ∪ K₁, g'.reindex F.symm, hK.union hK₁, union_subset hKr hK₁r,
        disjoint_union_left.2 ⟨hKA, hK₁A.mono_right subset_union_left⟩, fun k hk => ?_,
        fun p hp => ?_, F.surjective.forall.2 fun x => ?_⟩
      · exact disjoint_union_left.2 ⟨hKC k fun h => hk (Finset.mem_insert_of_mem h),
          hK₁A.mono_right ((subset_iUnion (fun k : {k : Fin G.numEdges × Bool //
            k.1 ∉ insert i.1 P} => G.halfEdgeImage k hairpin) ⟨k, hk⟩).trans subset_union_right)⟩
      · rw [comp_apply, hfix p fun h => hp (.inl h), hφ p fun h => hp (.inr h)]
      · rw [comp_apply, F.symm_apply_apply]
        rcases x with k | c
        · exact ⟨(hτ k).1.trans subset_union_left, (hτ k).2⟩
        · refine ⟨(hr₂ c).trans (inter_subset_right.trans ((h₁ c).1.trans subset_union_right)),
            (hc₂ c).trans (h₁ c).2.1, fun z t => ?_⟩
          obtain ⟨s, hs⟩ := hl₂ c z t
          rw [Sum.elim_inr, hs]
          exact (h₁ c).2.2 z s
    exact absurd (hmax hdone (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)) hi

/-- **Admissible claspers are tame.** -/
theorem exists_isTamingMap_of_isAdmissible (h : G.IsAdmissible) : ∃ ψ, G.IsTamingMap ψ :=
  (exists_isTamingMap_eqOn h isClosed_empty (fun _ => disjoint_empty _)
    fun _ _ => disjoint_empty _).imp fun _ => And.left

end Published3.Links.ClasperSurgery
