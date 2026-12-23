/-
Disks between two smoothings survive closing.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.ClosingCircles
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Vanishing
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# Dotted disks have no torsion

A family of disks between two smoothings, one bounded by each circle of the boundary curve and
each carrying at most one dot, is closed by the pairing of its bottom to a surface each component
of which is a disk of the family with strips attached.  Such a component has genus `0` and at
most one circle at the top, so one matrix entry of the closed surface is `1`, and no nonzero
scalar kills the family.

## Main results

* `FoamCat.dottedEntry_closedDisks`: the entry.
* `FoamCat.smul_homMk_disks_eq_zero`: no scalar kills a family of dotted disks.
-/

open CategoryTheory BarNatan Finset

namespace FoamCat

variable {k : ℕ}

/-- A function of boundary points constant along both pairings is constant on the circles of a
closure. -/
theorem apply_eq_of_circleAt_eq {α : Type*} (Q O : Smoothing k) (φ : Fin k → α)
    (hQ : ∀ p, φ (Q.pair p) = φ p) (hO : ∀ p, φ (O.pair p) = φ p) {p q : Fin k}
    (h : Q.circleAt O p = Q.circleAt O q) : φ p = φ q :=
  apply_eq_of_curveSetoid
    (ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O.toArcDiagram)
    ArcDiagram.substSeam_involutive
    (Sum.elim (Sum.elim (fun x => x.elim0) fun y => φ y.2)
      fun y => Sum.elim φ (fun z => z.1.elim0) y.2)
    (by
      rintro ((x | ⟨i, a⟩) | ⟨i, (a | y)⟩)
      · exact x.elim0
      · exact hQ a
      · exact hO a
      · exact y.1.elim0)
    (by
      rintro ((x | ⟨i, a⟩) | ⟨i, (a | y)⟩)
      · exact x.elim0
      · rfl
      · rfl
      · exact y.1.elim0)
    (Quotient.exact (congrArg Subtype.val h))

variable (O O' : Smoothing k)

/-- The pairing of the bottom, by which a family of disks is closed. -/
abbrev closer : Smoothing k := O.arcPairing.smoothing

/-- The closed arcs of the closing diagram: none. -/
theorem isEmpty_closerLoops : IsEmpty (Fin (closer O).closing.loops) :=
  ⟨fun l => (Fin.cast (Fintype.card_fin 0) l).elim0⟩

/-- Points on one circle of the boundary curve are on one circle of the closed top. -/
theorem circleAt_eq_of_sameCircle {p q : Fin k} (h : O.SameCircle O' p q) :
    (closer O).circleAt O' p = (closer O).circleAt O' q := by
  have hb : ∀ r, (closer O).circleAt O' (O.pair r) = (closer O).circleAt O' r :=
    fun r => (closer O).circleAt_pair O' r
  have ht : ∀ n : ℕ, (closer O).circleAt O' ((O.turn O')^[n] p) = (closer O).circleAt O' p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Smoothing.turn, (closer O).circleAt_pair', hb, ih]
  obtain ⟨n, rfl | rfl⟩ := h
  · exact (ht _).symm
  · rw [hb, ht]

/-- The port of the disks at a place of the closed surface: itself for a port in the hole, the
loop for a loop of either smoothing, a boundary point for a circle made of arcs. -/
noncomputable def closedPort :
    (closer O).closing.MapVertex (fun _ => O) (fun _ => O') → Port O O'
  | Sum.inl (Sum.inl q) => q.elim0
  | Sum.inl (Sum.inr (Sum.inl (Sum.inl l))) => (isEmpty_closerLoops O).elim l
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inl ⟨_, l⟩)))) => Sum.inr (Sum.inl l)
  | Sum.inl (Sum.inr (Sum.inl (Sum.inr (Sum.inr γ)))) =>
      Sum.inl (((closer O).circleAt_surjective O γ).choose)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl l))) => (isEmpty_closerLoops O).elim l
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, l⟩)))) => Sum.inr (Sum.inr l)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))) =>
      Sum.inl (((closer O).circleAt_surjective O' γ).choose)
  | Sum.inr ⟨_, p⟩ => p

variable {O O'}

/-- The class of a port among the disks. -/
abbrev diskCls (x : Port O O') : Finset (Port O O') :=
  univ.filter (O.OnCircle O' x)

/-- Two classes agree exactly for ports on one circle. -/
theorem diskCls_eq_iff {x y : Port O O'} : diskCls x = diskCls y ↔ O.OnCircle O' x y := by
  refine ⟨fun h => ?_, fun h => filter_congr fun z _ =>
    ⟨O.onCircle_trans O' (O.onCircle_symm O' h), O.onCircle_trans O' h⟩⟩
  have hy : y ∈ diskCls y := mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' y⟩
  rw [← h] at hy
  exact (mem_filter.1 hy).2

/-- The class of a point of a circle of the closed bottom is that of the circle. -/
theorem diskCls_of_circleAt_bot {p q : Fin k}
    (h : (closer O).circleAt O p = (closer O).circleAt O q) :
    diskCls (O := O) (O' := O') (Sum.inl p) = diskCls (Sum.inl q) :=
  apply_eq_of_circleAt_eq _ _ (fun r => diskCls (O' := O') (Sum.inl r))
    (fun r => diskCls_eq_iff.2 (O.onCircle_symm O' (O.sameCircle_pair O' r)))
    (fun r => diskCls_eq_iff.2 (O.onCircle_symm O' (O.sameCircle_pair O' r))) h

/-- The class of a point of a circle of the closed top is that of the circle. -/
theorem diskCls_of_circleAt_top {p q : Fin k}
    (h : (closer O).circleAt O' p = (closer O).circleAt O' q) :
    diskCls (O := O) (O' := O') (Sum.inl p) = diskCls (Sum.inl q) :=
  apply_eq_of_circleAt_eq _ _ (fun r => diskCls (Sum.inl r))
    (fun r => diskCls_eq_iff.2 (O.onCircle_symm O' (O.sameCircle_pair O' r)))
    (fun r => diskCls_eq_iff.2 (O.onCircle_symm O' (O.sameCircle_pair' O' r))) h

/-- The label of a circle of the closed top through a boundary point. -/
theorem diskCls_closedPort_top (p : Fin k) :
    diskCls (closedPort O O' ((closer O).closing.topLoop (fun _ => O) (fun _ => O')
      (Sum.inr (Sum.inr ((closer O).circleAt O' p))))) = diskCls (Sum.inl p) :=
  diskCls_of_circleAt_top ((closer O).circleAt_surjective O' _).choose_spec

/-- The label of a circle of the closed bottom through a boundary point. -/
theorem diskCls_closedPort_bot (p : Fin k) :
    diskCls (closedPort O O' ((closer O).closing.botLoop (fun _ => O) (fun _ => O')
      (Sum.inr (Sum.inr ((closer O).circleAt O p))))) = diskCls (Sum.inl p) :=
  diskCls_of_circleAt_bot ((closer O).circleAt_surjective O _).choose_spec

/-- A seam point is the vertical line over a boundary point on its circle. -/
theorem exists_seamVertex_eq (P : Smoothing k)
    (z : ArcDiagram.SubstEnd (Fin 1) (fun _ => k) 0 (fun _ => Fin 0) (fun _ i => i.elim0)) :
    ∃ p, (closer O).closing.seamVertex (fun _ => O) (fun _ => O') z =
        (closer O).closing.holePort (fun _ => O) (fun _ => O') 0 (Sum.inl p) ∧
      ∀ γ : (closer O).closing.SubstLoop (fun _ => P.toArcDiagram), Quotient.mk _ z = γ.1 →
        (closer O).circleAt P p = γ := by
  rcases z with (x | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact x.elim0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨p, rfl, fun γ h => Subtype.ext h⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨p, rfl, fun γ h => Subtype.ext ((Quotient.sound (curveSetoid_seam
      (ArcDiagram.substArc_involutive (closer O).closing fun _ => P.toArcDiagram)
      ArcDiagram.substSeam_involutive (Sum.inr ⟨0, Sum.inl p⟩))).trans h)⟩
  · exact y.1.elim0

variable (δ : Port O O' → ℕ) (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y)

/-- The closed surface of a family of disks. -/
abbrev closedDisks : DottedCobordism ((closer O).closing.smoothing fun _ => O)
    ((closer O).closing.smoothing fun _ => O') :=
  (closer O).closing.dotMap fun _ => DottedCobordism.disks O O' δ hδ

/-- The surfaces in the hole. -/
abbrev holeDisks : ∀ _ : Fin 1, Cobordism O O' :=
  fun _ => (DottedCobordism.disks O O' δ hδ).toCobordism

/-- Adjacent places have one label. -/
theorem diskCls_eq_of_mapAdj {u v} (h : (closer O).closing.mapAdj (holeDisks δ hδ) u v) :
    diskCls (closedPort O O' u) = diskCls (closedPort O O' v) := by
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact diskCls_eq_iff.2 h
  · rcases x with q | ⟨i, p⟩
    · exact q.elim0
    · exact diskCls_eq_iff.2 (O.sameCircle_pair O' p)
  · exact (isEmpty_closerLoops O).elim l
  · rfl
  · rfl
  · obtain ⟨p, e, hp⟩ := exists_seamVertex_eq (O' := O') O z
    rw [e, ← hp γ hz]
    exact diskCls_closedPort_bot p
  · obtain ⟨p, e, hp⟩ := exists_seamVertex_eq (O := O) O' z
    rw [e, ← hp γ hz]
    exact diskCls_closedPort_top p
  · exact q.elim0
  · exact q.elim0

/-- A place is glued to its port in the hole. -/
theorem mapGlue_closedPort (u : (closer O).closing.MapVertex (fun _ => O) (fun _ => O')) :
    ((closer O).closing.mapGlue (holeDisks δ hδ)).r u
      ((closer O).closing.holePort (fun _ => O) (fun _ => O') 0 (closedPort O O' u)) := by
  rcases u with (q | (l | ⟨i, l⟩ | γ) | (l | ⟨i, l⟩ | γ)) | ⟨i, p⟩
  · exact q.elim0
  · exact (isEmpty_closerLoops O).elim l
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, l, rfl, rfl⟩)
  · exact .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, Sum.inl (Sum.inr ⟨0, ((closer O).circleAt_surjective O γ).choose⟩),
        congrArg Subtype.val ((closer O).circleAt_surjective O γ).choose_spec, rfl, rfl⟩)
  · exact (isEmpty_closerLoops O).elim l
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, l, rfl, rfl⟩)
  · exact .rel _ _ (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, Sum.inl (Sum.inr ⟨0, ((closer O).circleAt_surjective O' γ).choose⟩),
        congrArg Subtype.val ((closer O).circleAt_surjective O' γ).choose_spec, rfl, rfl⟩)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Relation.EqvGen.refl _

/-- **The components of the closed surface are the disks.** -/
theorem mapGlue_iff (u v : (closer O).closing.MapVertex (fun _ => O) (fun _ => O')) :
    ((closer O).closing.mapGlue (holeDisks δ hδ)).r u v ↔
      diskCls (closedPort O O' u) = diskCls (closedPort O O' v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b h => exact diskCls_eq_of_mapAdj δ hδ h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · exact ((closer O).closing.mapGlue _).trans (mapGlue_closedPort δ hδ u)
      (((closer O).closing.mapGlue _).trans
        (.rel _ _ (Or.inl ⟨0, _, _, rfl, rfl, diskCls_eq_iff.1 h⟩))
        (((closer O).closing.mapGlue _).symm (mapGlue_closedPort δ hδ v)))

/-- The places on a component. -/
theorem mem_mapCls_iff (u v : (closer O).closing.MapVertex (fun _ => O) (fun _ => O')) :
    v ∈ (closer O).closing.mapCls (holeDisks δ hδ) u ↔
      diskCls (closedPort O O' u) = diskCls (closedPort O O' v) :=
  ((closer O).closing.mem_mapCls _).trans (mapGlue_iff δ hδ u v)

/-- A component meets the hole in one disk. -/
theorem image_cls_filter_mapCls (u : (closer O).closing.MapVertex (fun _ => O) (fun _ => O')) :
    (univ.filter fun p => (closer O).closing.holePort (fun _ => O) (fun _ => O') 0 p ∈
        (closer O).closing.mapCls (holeDisks δ hδ) u).image
      (holeDisks δ hδ 0).cls = {diskCls (closedPort O O' u)} := by
  have hc : ∀ p, (holeDisks δ hδ 0).cls p = diskCls p := fun p => by
    ext y
    simp only [Cobordism.cls, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  ext r
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_mapCls_iff, mem_singleton, hc]
  exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp.symm, fun e => ⟨_, rfl, e.symm⟩⟩

/-- A disk has one circle. -/
theorem circleCount_diskCls (y : Port O O') : circleCount O O' (diskCls y) = 1 := by
  rcases y with i | l
  · have h₁ : ((univ.filter fun j : Fin k =>
          Sum.inl j ∈ diskCls (O := O) (O' := O') (Sum.inl i)).image
        fun j => univ.filter (O.SameCircle O' j)) = {univ.filter (O.SameCircle O' i)} := by
      ext r
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact filter_congr fun z _ =>
          ⟨(Smoothing.sameCircle_equivalence O O').trans hj,
            (Smoothing.sameCircle_equivalence O O').trans
              ((Smoothing.sameCircle_equivalence O O').symm hj)⟩
      · exact fun e => ⟨i, (Smoothing.sameCircle_equivalence O O').refl i, e.symm⟩
    have h₂ : (univ.filter fun l : O.Loop ⊕ O'.Loop =>
        Sum.inr l ∈ diskCls (O := O) (O' := O') (Sum.inl i)) = ∅ :=
      filter_false_of_mem fun l _ h => (mem_filter.1 h).2
    unfold circleCount
    rw [h₁, h₂]
    rfl
  · have h₁ : (univ.filter fun j : Fin k =>
        Sum.inl j ∈ diskCls (O := O) (O' := O') (Sum.inr l)) = ∅ :=
      filter_false_of_mem fun l _ h => (mem_filter.1 h).2
    have h₂ : (univ.filter fun m : O.Loop ⊕ O'.Loop =>
        Sum.inr m ∈ diskCls (O := O) (O' := O') (Sum.inr l)) = {l} := by
      ext m
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    unfold circleCount
    rw [h₁, h₂]
    rfl

/-- The closed components have enough circles: one more than the arcs of the bottom on them. -/
theorem pointCount_diskCls_lt (y : Port O O') :
    pointCount (diskCls y) / 2 + 1 ≤
      #{l : ((closer O).closing.SmoothingLoop fun _ => O) ⊕
          ((closer O).closing.SmoothingLoop fun _ => O') |
        diskCls (closedPort O O' (Sum.inl (Sum.inr l))) = diskCls y} := by
  classical
  set L := univ.filter fun l : ((closer O).closing.SmoothingLoop fun _ => O) ⊕
      ((closer O).closing.SmoothingLoop fun _ => O') =>
    diskCls (closedPort O O' (Sum.inl (Sum.inr l))) = diskCls y
  rcases y with i | l
  · let g : Fin k → ((closer O).closing.SmoothingLoop fun _ => O) ⊕
        ((closer O).closing.SmoothingLoop fun _ => O') :=
      fun p => Sum.inl (Sum.inr (Sum.inr ((closer O).circleAt O p)))
    set P := univ.filter fun p : Fin k => Sum.inl p ∈ diskCls (O := O) (O' := O') (Sum.inl i)
    have hsub :
        insert (Sum.inr (Sum.inr (Sum.inr ((closer O).circleAt O' i)))) (P.image g) ⊆ L := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨mem_univ _, diskCls_closedPort_top i⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact mem_filter.2 ⟨mem_univ _, (diskCls_closedPort_bot p).trans
          (diskCls_eq_iff.2 (O.onCircle_symm O' (mem_filter.1 (mem_filter.1 hp).2).2))⟩
    have hnot : Sum.inr (Sum.inr (Sum.inr ((closer O).circleAt O' i))) ∉ P.image g := by
      intro h
      obtain ⟨p, -, e⟩ := mem_image.1 h
      exact Sum.inl_ne_inr e
    have hfib : P.card ≤ 2 * #(P.image g) := by
      refine card_le_mul_card_image _ _ fun b hb => ?_
      obtain ⟨p, -, rfl⟩ := mem_image.1 hb
      refine (card_le_card (t := {p, O.pair p}) fun q hq => ?_).trans card_le_two
      have e : (closer O).circleAt O q = (closer O).circleAt O p :=
        Sum.inr_injective (Sum.inr_injective (Sum.inl_injective (mem_filter.1 hq).2))
      have key : ({q, O.pair q} : Finset (Fin k)) = {p, O.pair p} :=
        apply_eq_of_circleAt_eq _ _ (fun r => ({r, O.pair r} : Finset (Fin k)))
          (fun r => by
            show ({O.pair r, O.pair (O.pair r)} : Finset (Fin k)) = {r, O.pair r}
            rw [O.pair_pair, pair_comm])
          (fun r => by
            show ({O.pair r, O.pair (O.pair r)} : Finset (Fin k)) = {r, O.pair r}
            rw [O.pair_pair, pair_comm]) e
      exact key ▸ mem_insert_self _ _
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hc
    change P.card / 2 + 1 ≤ _
    omega
  · have h0 : pointCount (diskCls (O := O) (O' := O') (Sum.inr l)) = 0 :=
      card_eq_zero.2 (filter_false_of_mem fun l _ h => (mem_filter.1 h).2)
    rw [h0]
    refine one_le_card.2 ?_
    rcases l with l | l
    · exact ⟨Sum.inl (Sum.inr (Sum.inl ⟨0, l⟩)), mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨0, l⟩)), mem_filter.2 ⟨mem_univ _, rfl⟩⟩

set_option synthInstance.maxSize 1024 in
/-- **The closed surface has genus `0`.** -/
theorem genus_closedDisks
    (x : Port ((closer O).closing.smoothing fun _ => O)
      ((closer O).closing.smoothing fun _ => O')) :
    (closedDisks δ hδ).genus x = 0 := by
  obtain ⟨t, ht⟩ := (closer O).closing_isDrawable.exists_isCheckerboard fun _ => O.even
  have h := (closer O).closing.two_mul_mapGenus (O := fun _ : Fin 1 => O)
    (O' := fun _ : Fin 1 => O')
    t ht (fun q => q.elim0) (fun q => q.elim0) (holeDisks δ hδ)
    ((closer O).closing.outPort _ _ x)
  set u := (closer O).closing.outPort (fun _ : Fin 1 => O) (fun _ : Fin 1 => O') x
  have hw : (closer O).closing.mapWeight (holeDisks δ hδ)
      ((closer O).closing.mapCls (holeDisks δ hδ) u) =
      1 - (pointCount (diskCls (closedPort O O' u)) / 2 : ℕ) := by
    unfold ArcDiagram.mapWeight
    rw [Fin.sum_univ_one, image_cls_filter_mapCls, sum_singleton]
    unfold partWeight
    rw [circleCount_diskCls,
      show (diskCls (closedPort O O' u)).sup (holeDisks δ hδ 0).genus = 0 from
        Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)]
    push_cast
    ring
  have hcc : pointCount (diskCls (closedPort O O' u)) / 2 + 1 ≤
      circleCount ((closer O).closing.smoothing fun _ => O)
        ((closer O).closing.smoothing fun _ => O')
        (univ.filter fun y => (closer O).closing.outPort _ _ y ∈
          (closer O).closing.mapCls (holeDisks δ hδ) u) := by
    unfold circleCount
    refine (pointCount_diskCls_lt (closedPort O O' u)).trans
      ((card_le_card fun l hl => ?_).trans (Nat.le_add_left _ _))
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact Finset.mem_filter.2 ⟨mem_univ _, (mem_mapCls_iff δ hδ _ _).2 hl.symm⟩
  have hp : pointCount (univ.filter fun y => (closer O).closing.outPort _ _ y ∈
      (closer O).closing.mapCls (holeDisks δ hδ) u) = 0 :=
    card_eq_zero.2 (eq_empty_of_forall_notMem fun q => q.elim0)
  rw [hw, hp] at h
  change (closer O).closing.mapGenus (holeDisks δ hδ)
    ((closer O).closing.mapCls (holeDisks δ hδ) u) = 0
  omega

/-- The dots of the closed surface are those of the disks. -/
theorem dots_closedDisks
    (x : Port ((closer O).closing.smoothing fun _ => O)
      ((closer O).closing.smoothing fun _ => O')) :
    (closedDisks δ hδ).dots x =
      δ (closedPort O O' ((closer O).closing.outPort _ _ x)) := by
  set u := (closer O).closing.outPort (fun _ : Fin 1 => O) (fun _ : Fin 1 => O') x
  change (closer O).closing.mapDots (fun _ : Fin 1 => DottedCobordism.disks O O' δ hδ)
    ((closer O).closing.mapCls (holeDisks δ hδ) u) = _
  unfold ArcDiagram.mapDots
  rw [Fin.sum_univ_one, image_cls_filter_mapCls, sum_singleton]
  refine le_antisymm (Finset.sup_le fun y hy => le_of_eq (hδ _ _ ?_).symm)
    (le_sup (f := δ) (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' _⟩))
  exact (mem_filter.1 hy).2

/-- The bottom state of a family of disks: the loops of the bottom on disks without dots. -/
noncomputable def botState : Finset ((closer O).closing.smoothing fun _ => O).Loop :=
  (univ.filter fun m : O.Loop => δ (Sum.inr (Sum.inl m)) = 0).image
    fun m => (Sum.inr (Sum.inl ⟨0, m⟩) : (closer O).closing.SmoothingLoop fun _ => O)

/-- The top state of a family of disks: the loops of the closed top on dotted disks. -/
noncomputable def topState : Finset ((closer O).closing.smoothing fun _ => O').Loop :=
  univ.filter fun l => δ (closedPort O O'
    ((closer O).closing.topLoop (fun _ => O) (fun _ => O') l)) = 1

/-- A disk dotted less than twice has one mark for each missing dot. -/
theorem markCount_closedDisks (hδ : ∀ x y, O.OnCircle O' x y → δ x = δ y) (h1 : ∀ y, δ y ≤ 1)
    (y : Port O O') :
    #{l ∈ botState δ | diskCls (closedPort O O'
        ((closer O).closing.botLoop (fun _ => O) (fun _ => O') l)) = diskCls y} +
      #{l ∈ (topState δ)ᶜ | diskCls (closedPort O O'
        ((closer O).closing.topLoop (fun _ => O) (fun _ => O') l)) = diskCls y} = 1 - δ y := by
  classical
  have hd : ∀ {z : Port O O'}, diskCls z = diskCls y → δ z = δ y := fun h =>
    hδ _ _ (diskCls_eq_iff.1 h)
  by_cases h0 : δ y = 1
  · rw [h0, Nat.sub_self, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero]
    refine ⟨filter_eq_empty_iff.2 fun l hl e => ?_, filter_eq_empty_iff.2 fun l hl e => ?_⟩
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hl
      exact absurd ((mem_filter.1 hm).2.symm.trans (hd e)) (by omega)
    · exact (mem_compl.1 hl) (mem_filter.2 ⟨mem_univ _, (hd e).trans h0⟩)
  have h0' : δ y = 0 := by have := h1 y; omega
  have htop : ∀ l, diskCls (closedPort O O'
      ((closer O).closing.topLoop (fun _ => O) (fun _ => O') l)) = diskCls y →
      l ∈ (topState δ)ᶜ := fun l e => mem_compl.2 fun hl =>
    absurd ((mem_filter.1 hl).2.symm.trans ((hd e).trans h0')) (by omega)
  rw [h0', Nat.sub_zero]
  rcases y with i | m | m
  · refine (congrArg₂ (· + ·) (card_eq_zero.2 (filter_eq_empty_iff.2 fun l hl e => ?_))
      (card_eq_one.2 ?_)).trans (zero_add 1)
    rotate_left
    · refine ⟨Sum.inr (Sum.inr ((closer O).circleAt O' i)), ?_⟩
      ext l
      rw [mem_filter, mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ ⟨htop _ (diskCls_closedPort_top i),
        diskCls_closedPort_top i⟩⟩
      rcases l with l | ⟨j, l⟩ | γ
      · exact (isEmpty_closerLoops O).elim l
      · exact (diskCls_eq_iff.1 h.2 : False).elim
      · obtain ⟨p, rfl⟩ := (closer O).circleAt_surjective O' γ
        exact congrArg (fun γ => Sum.inr (Sum.inr γ)) (circleAt_eq_of_sameCircle O O'
          (diskCls_eq_iff.1 ((diskCls_closedPort_top p).symm.trans h.2)))
    · obtain ⟨m, -, rfl⟩ := mem_image.1 hl
      exact (diskCls_eq_iff.1 e : False)
  · refine (congrArg₂ (· + ·) (card_eq_one.2 ⟨Sum.inr (Sum.inl ⟨0, m⟩), ?_⟩)
      (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ e => ?_))).trans (add_zero 1)
    rotate_left
    · rcases l with l | ⟨j, l⟩ | γ
      · exact (isEmpty_closerLoops O).elim l
      · exact absurd (diskCls_eq_iff.1 e : (Sum.inr l : O.Loop ⊕ O'.Loop) = Sum.inl m)
          Sum.inr_ne_inl
      · exact (diskCls_eq_iff.1 e : False)
    · ext l
      refine Iff.trans mem_filter (Iff.trans ?_ mem_singleton.symm)
      refine ⟨fun h => ?_, fun h => h ▸ ⟨mem_image.2 ⟨m, mem_filter.2 ⟨mem_univ _, h0'⟩, rfl⟩,
        rfl⟩⟩
      obtain ⟨m', -, rfl⟩ := mem_image.1 h.1
      have e : (Sum.inl m' : O.Loop ⊕ O'.Loop) = Sum.inl m := diskCls_eq_iff.1 h.2
      rw [Sum.inl_injective e]
  · refine (congrArg₂ (· + ·) (card_eq_zero.2 (filter_eq_empty_iff.2 fun l hl e => ?_))
      (card_eq_one.2 ?_)).trans (zero_add 1)
    rotate_left
    · refine ⟨Sum.inr (Sum.inl ⟨0, m⟩), ?_⟩
      ext l
      rw [mem_filter, mem_singleton]
      refine ⟨fun h => ?_, fun h => h ▸ ⟨htop _ rfl, rfl⟩⟩
      rcases l with l | ⟨j, l⟩ | γ
      · exact (isEmpty_closerLoops O).elim l
      · obtain rfl : j = 0 := Subsingleton.elim _ _
        have e : (Sum.inr l : O.Loop ⊕ O'.Loop) = Sum.inr m := diskCls_eq_iff.1 h.2
        rw [Sum.inr_injective e]
      · exact (diskCls_eq_iff.1 h.2 : False).elim
    · obtain ⟨m', -, rfl⟩ := mem_image.1 hl
      exact absurd (diskCls_eq_iff.1 e : (Sum.inl m' : O.Loop ⊕ O'.Loop) = Sum.inr m) Sum.inl_ne_inr

/-- **The entry of the closed disks.** -/
theorem dottedEntry_closedDisks (h1 : ∀ y, δ y ≤ 1) :
    (closedDisks δ hδ).dottedEntry (botState δ) (topState δ) = 1 := by
  classical
  refine (DottedCobordism.dottedEntry_eq_prod_label (closedDisks δ hδ)
    (fun x => diskCls (closedPort O O' ((closer O).closing.outPort _ _ x))) (fun _ => 0)
    (fun c => c.sup δ) (fun x y => mapGlue_iff δ hδ _ _) (genus_closedDisks δ hδ)
    (fun x => (dots_closedDisks δ hδ x).trans (le_antisymm
      (le_sup (f := δ) (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' _⟩))
      (Finset.sup_le fun y hy => le_of_eq (hδ _ _ (mem_filter.1 hy).2).symm))) _ _).trans ?_
  have hc : (closedDisks δ hδ).closed = 0 :=
    (Fin.sum_univ_one fun _ : Fin 1 => (DottedCobordism.disks O O' δ hδ).closed).trans rfl
  rw [hc, Multiset.map_zero, Multiset.prod_zero, mul_one]
  refine prod_eq_one fun c hcm => ?_
  obtain ⟨x, -, rfl⟩ := mem_image.1 hcm
  set y := closedPort O O' ((closer O).closing.outPort (fun _ => O) (fun _ => O') x)
  have hsup : (diskCls y).sup δ = δ y := le_antisymm
    (Finset.sup_le fun z hz => le_of_eq (hδ _ _ (mem_filter.1 hz).2).symm)
    (le_sup (f := δ) (mem_filter.2 ⟨mem_univ _, O.onCircle_refl O' _⟩))
  have hm := markCount_closedDisks δ hδ h1 y
  unfold DottedCobordism.dotFactor
  rw [if_pos]
  · rfl
  · rw [hsup]
    refine (congrArg (0 + δ y + ·) hm).trans ?_
    have := h1 y
    omega

variable (R : Type) [CommRing R]

/-- **No nonzero scalar kills a family of dotted disks.** -/
theorem smul_homMk_disks_eq_zero (h1 : ∀ y, δ y ≤ 1) {r : R}
    (h : r • Cob3Dotl.homMk R (DottedCobordism.disks O O' δ hδ) = 0) : r = 0 := by
  classical
  let z := Cob3Dotl.homMk R (DottedCobordism.disks O O' δ hδ)
  have e : ∀ x : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O',
      Function.update (fun _ : Fin 1 => z) 0 x = fun _ => x := fun x => by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Function.update_self _ _ _
  have hs : ∀ a : R, (closer O).closing.dotlMap R (closer O).closing_isDrawable
      (X := fun _ => Cob3Dotl.of R O) (Y := fun _ => Cob3Dotl.of R O') (fun _ : Fin 1 => a • z) =
      a • Cob3Dotl.homMk R (closedDisks δ hδ) := fun a => by
    have h := (closer O).closing.dotlMap_update_smul R (closer O).closing_isDrawable
      (X := fun _ => Cob3Dotl.of R O) (Y := fun _ => Cob3Dotl.of R O')
      (fun _ : Fin 1 => z) 0 a z
    rw [e, e] at h
    exact h.trans (congrArg (a • ·) ((closer O).closing.dotlMap_homMk R _ _))
  have h' : r • Cob3Dotl.homMk R (closedDisks δ hδ) = 0 := by
    rw [← hs, show r • z = (0 : R) • z from h.trans (zero_smul R z).symm, hs, zero_smul]
  have h'' := congrArg (fun φ : Cob3Dotl.of R ((closer O).closing.smoothing fun _ => O) ⟶
    Cob3Dotl.of R ((closer O).closing.smoothing fun _ => O') => ((dottedFunctor R).map φ).hom
    (Pi.single (botState δ : Finset ((closer O).closing.smoothing fun _ => O).Loop) (1 : R))
    (topState δ : Finset ((closer O).closing.smoothing fun _ => O').Loop)) h'
  rw [show (dottedFunctor R).map (r • Cob3Dotl.homMk R (closedDisks δ hδ)) =
    r • (dottedFunctor R).map (Cob3Dotl.homMk R (closedDisks δ hδ)) from Functor.map_smul ..,
    show (dottedFunctor R).map (0 : Cob3Dotl.of R ((closer O).closing.smoothing fun _ => O) ⟶
      Cob3Dotl.of R ((closer O).closing.smoothing fun _ => O')) = 0 from Functor.map_zero ..] at h''
  change r * ((dottedFunctor R).map (Cob3Dotl.homMk R (closedDisks δ hδ))).hom
    (Pi.single (botState δ) 1) (topState δ) = 0 at h''
  have hv := (dottedFunctor_map_homMk R (closedDisks δ hδ)
    (Pi.single (botState δ) (1 : R)) (topState δ)).trans
    ((Finset.sum_eq_single (botState δ)
      (fun S _ hS => by rw [Pi.single_eq_of_ne hS, zero_mul])
      (fun hn => absurd (Finset.mem_univ _) hn)).trans
      (by rw [Pi.single_eq_same, one_mul, dottedEntry_closedDisks δ hδ h1, Int.cast_one]))
  exact (mul_one r).symm.trans ((congrArg (r * ·) hv).symm.trans h'')

end FoamCat
