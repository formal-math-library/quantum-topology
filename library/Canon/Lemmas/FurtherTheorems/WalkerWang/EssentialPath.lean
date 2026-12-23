/-
Closed paths round the boundary of a solid torus.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.AddedPieces
import Canon.Lemmas.FurtherTheorems.WalkerWang.EdgeChains

/-!
# Closed paths round a solid torus

On the boundary surface of a lattice in a solid torus there is a closed path for strings, just above
the surface, that is not null-homologous in the solid torus.

Some closed path does not separate the surface. If it bounds a combination of two-cells, then this
combination meets the closed paths on the surface, and it meets some of them with a number other
than zero, as a path from one side of the first path to the other shows.

## Main results

* `FurtherTheorems.WalkerWang.exists_surfacePath`
-/

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  LatticeConjectures.SimplexGluing FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

namespace GapLoop

variable {n : ℕ} (c : GapLoop L n) (hL : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
    y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hc : (c.gap (Fin.last n)).2.1 = false)

/-- A flag of the old curves as one of all curves. -/
noncomputable def flag (f : L.Flag) : (c.curves hL hc).Flag :=
  (⟨c.point hL hc (Sum.inl f.1.1), f.1.2⟩, f.2)

/-- The curves are followed as before. -/
theorem iterate_next_point (x : Γ.SidePoint L.mid L.corner) (m : ℕ) :
    (c.curves hL hc).next^[m] (c.point hL hc (Sum.inl x)) =
      c.point hL hc (Sum.inl (L.next^[m] x)) := by
  refine (Semiconj.iterate_right (f := fun x => c.point hL hc (Sum.inl x)) (fun x => ?_) m x).symm
  change _ = joinPoint ((c.curves hL hc).chord (c.point hL hc (Sum.inl x)))
  rw [chord_point, joinPoint_point]
  rfl

/-- The change of the vertex is the old one. -/
theorem flag_otherEnd (f : L.Flag) :
    c.flag hL hc (L.otherEnd f) = (c.curves hL hc).otherEnd (c.flag hL hc f) := by
  rw [L.otherEnd_eq, otherEnd_eq]
  exact Prod.ext (Subtype.ext (c.joinPoint_point hL hc (Sum.inl f.1.1)).symm) rfl

/-- The change of the edge is the old one. -/
theorem flag_otherEdge (f : L.Flag) :
    c.flag hL hc (L.otherEdge f) = (c.curves hL hc).otherEdge (c.flag hL hc f) := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  have h : ∀ j, ((c.curves hL hc).next^[j] (c.flag hL hc f).1.1).2.1 =
      (L.next^[j] f.1.1).2.1 := fun j =>
    congrArg (fun x => x.2.1) (c.iterate_next_point hL hc f.1.1 j)
  rw [L.otherEdge_eq f hk hend, otherEdge_eq _ _ (fun j hj => (h _).trans (hk j hj))
    ((h _).trans hend)]
  refine Prod.ext (Subtype.ext ?_) rfl
  change _ = (c.curves hL hc).chord ((c.curves hL hc).next^[k] (c.point hL hc (Sum.inl f.1.1)))
  rw [iterate_next_point, chord_point]
  rfl

/-- Let a function on the gaps between all curves agree on each piece at a vertex. Across a gap the
values next to the old curves agree exactly if those on both sides of the path do. -/
theorem apply_sidedGap_otherCell {h : (c.curves hL hc).Gap → ℤ}
    (hh : ∀ {a b}, (c.curves hL hc).vertexPiece a = (c.curves hL hc).vertexPiece b → h a = h b)
    (f : L.Flag) (hf : ∀ k, (c.place k).2.1 = false → (c.place k).1 = f.1.1.1 →
      c.place k = L.sidedGap (f.1.1, f.2)) :
    h ((c.curves hL hc).sidedGap ((c.flag hL hc (L.otherCell f)).1.1, (L.otherCell f).2)) =
        h ((c.curves hL hc).sidedGap ((c.flag hL hc f).1.1, f.2)) ↔
      h (c.lastPart hL hc (L.sidedGap (f.1.1, f.2))) =
        h (c.firstPart hL hc (L.sidedGap (f.1.1, f.2))) := by
  let K := c.curves hL hc
  let φ : L.Flag → ℤ := fun f => h (K.sidedGap ((c.flag hL hc f).1.1, f.2))
  have hφ : ∀ x hx, φ (⟨x, hx⟩, true) = h (c.firstPart hL hc (gapAfter L x)) ∧
      φ (⟨x, hx⟩, false) = h (c.lastPart hL hc (gapBefore L x)) := fun x hx =>
    ⟨congrArg h (c.firstPart_gapAfter hL hc x).symm, rfl⟩
  have hother := apply_otherCell (L := L) (lo := fun g => h (c.firstPart hL hc g))
    (hi := fun g => h (c.lastPart hL hc g))
    (fun d t => by simp only [firstPart_zero]; exact hh (K.vertexPiece_zero d t))
    (fun d t => by simp only [lastPart_last]; exact hh (K.vertexPiece_last d t)) hφ f
    fun g hg hg' hne => congrArg h (c.lastPart_eq_firstPart hL hc fun k hk => by
      subst hk
      exact hne (hf k hg' hg)).symm
  change φ (L.otherCell f) = φ f ↔ _
  rw [hother]
  obtain ⟨⟨x, hx⟩, _ | _⟩ := f
  · rw [(hφ x hx).2]
    exact eq_comm
  · rw [(hφ x hx).1]
    rfl

/-- Where the path is after some steps. -/
theorem iterate_next_start (m : ℕ) :
    (c.curves hL hc).next^[m] ((c.curves hL hc).start none) =
      c.point hL hc (Sum.inr ((· + 1)^[m] (Fin.last n), true)) :=
  (OrderedSystem.iterate_point (S := c.system hL hc) (start none) m).trans
    (congrArg (c.point hL hc) (iterate_start_none m))

/-- The regions of the path in order. -/
theorem val_iterate_last {m : ℕ} (hm : m ≤ n) : ((· + 1)^[m + 1] (Fin.last n)).val = m := by
  induction m with
  | zero => exact congrArg Fin.val (Fin.last_add_one n)
  | succ m ih =>
    have h := ih (by omega)
    have hlt : (· + 1)^[m + 1] (Fin.last n) < Fin.last n := Fin.lt_def.2 (h.trans_lt hm)
    rw [iterate_succ_apply', Fin.val_add_one_of_lt hlt, h]

/-- The numbers of the old points of a side among all points. -/
noncomputable def embedding (d : D) (s t : Bool) : Fin (Γ.sidePoints L.mid L.corner d s t) ↪o
    Fin (Γ.sidePoints (c.curves hL hc).mid (c.curves hL hc).corner d s t) :=
  OrderEmbedding.ofStrictMono (fun i => (c.point hL hc (Sum.inl ⟨d, s, t, i⟩)).2.2.2) fun i j hij =>
    (OrderedSystem.index_lt_index_iff (S := c.system hL hc) (y := Sum.inl ⟨d, s, t, i⟩)
      (z := Sum.inl ⟨d, s, t, j⟩) rfl).2 (Int.ofNat_lt.2 (by
        change 2 * (i : ℕ) + 1 < 2 * (j : ℕ) + 1
        have : (i : ℕ) < j := hij
        omega))

/-- The old curves are among all curves. -/
theorem isSubsystem_embedding : IsSubsystem some L (c.curves hL hc) (c.embedding hL hc) :=
  ⟨fun x => (c.chord_point hL hc (Sum.inl x)).symm,
    fun x => (c.joinPoint_point hL hc (Sum.inl x)).symm, fun _ => rfl⟩

/-- The path comes back to its start. -/
theorem start_cons_iterate : let K := c.curves hL hc
    K.start none :: (List.iterate K.next (K.next (K.start none)) n ++ [K.start none]) =
      List.iterate K.next (K.start none) (n + 2) := by
  intro K
  have h : K.next^[n] (K.next (K.start none)) = K.start none := by
    rw [← iterate_succ_apply, c.iterate_next_start hL hc]
    exact congrArg (fun i => c.point hL hc (Sum.inr (i, true)))
      (Fin.ext (val_iterate_last le_rfl))
  rw [List.iterate, List.iterate_add, h]
  rfl

/-- **The path as one along which a string can be laid**, if it is on the boundary surface. -/
noncomputable def surfacePath [DecidableEq V] {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)
    (hc : (c.gap (Fin.last n)).2.1 = false)
    (hout : ∀ i, Quot.mk L.AreAdjacent (c.gap i) ∈ S.outside) :
    SurfacePath S (c.curves S.once hc) some none where
  start := (c.curves S.once hc).start none
  inner := List.iterate (c.curves S.once hc).next
    ((c.curves S.once hc).next ((c.curves S.once hc).start none)) n
  stop := (c.curves S.once hc).start none
  source := Γ.vert (Γ.flip ((c.curves S.once hc).start none).1)
  target := Γ.vert ((c.curves S.once hc).start none).1
  ends_mid := ⟨(c.curves S.once hc).start_mid none, (c.curves S.once hc).start_mid none⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by
    rw [c.start_cons_iterate]
    refine List.isChain_iff_getElem.2 fun i hi => Or.inl ?_
    rw [List.getElem_iterate, List.getElem_iterate, iterate_succ_apply']
  once := by
    change (List.iterate (c.curves S.once hc).next ((c.curves S.once hc).start none)
      (n + 1)).Pairwise _
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij h₁ h₂ h₃ => ?_
    rw [List.getElem_iterate, c.iterate_next_start] at h₁ h₂
    rw [List.getElem_iterate, List.getElem_iterate, c.iterate_next_start, c.iterate_next_start]
      at h₃
    rw [List.length_iterate] at hj
    have h := congrArg Fin.val (c.once ((joinGap_side _).1.symm.trans h₁)
      ((joinGap_side _).1.symm.trans h₂)
      ((joinGap_side _).2.symm.trans (h₃.trans (joinGap_side _).2)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [val_iterate_last (by omega)] at h
    obtain _ | i := i
    · rw [iterate_zero_apply, Fin.val_last] at h
      omega
    · rw [val_iterate_last (by omega)] at h
      omega
  closed_or_open := Or.inl rfl
  sourceCells := {p | Γ.vert (Γ.flip ((c.curves S.once hc).start none).1) ∈ L.plaquetteVertices p}
  targetCells := {p | Γ.vert ((c.curves S.once hc).start none).1 ∈ L.plaquetteVertices p}
  ne_curve p := Option.some_ne_none p
  start_eq := rfl
  follows := by
    rw [c.start_cons_iterate, List.length_iterate]
  isAbove := ⟨c.embedding S.once hc, c.isSubsystem_embedding S.once hc, fun x hx => by
    rw [c.start_cons_iterate, List.mem_iterate] at hx
    obtain ⟨m, -, rfl⟩ := hx
    rw [c.iterate_next_start]
    generalize (· + 1)^[m] (Fin.last n) = i
    refine ⟨(c.place (i, true)).2.2.2, fun j => ?_, ?_⟩
    · refine (OrderedSystem.index_lt_index_iff (S := c.system S.once hc) (y := Sum.inl ⟨_, _, _, j⟩)
        (z := Sum.inr (i, true)) rfl).trans (Int.ofNat_lt.trans ?_)
      change 2 * (j : ℕ) + 1 < 2 * ((c.place (i, true)).2.2.2 : ℕ) ↔
        (j : ℕ) < ((c.place (i, true)).2.2.2 : ℕ)
      omega
    · have h : Quot.mk L.AreAdjacent (c.gap i) = Quot.mk _ (L.joinGap (c.gap i)) :=
        Quot.sound (Or.inl rfl)
      exact h ▸ hout i⟩
  mem_sourceCells _ := Iff.rfl
  mem_targetCells _ := Iff.rfl

/-- The sum of an antisymmetric function along the path. -/
theorem sum_iterate_next {m : D → ℤ} (hm : ∀ d, m (Γ.flip d) = -m d) :
    ((List.iterate (c.curves hL hc).next ((c.curves hL hc).start none) (n + 1)).map fun x =>
      if x.2.1 then 0 else m x.1).sum = -∑ i, if (c.gap i).2.1 then 0 else m (c.gap i).1 := by
  let F : Fin (n + 1) → ℤ := fun i => if (c.gap i).2.1 then 0 else m (c.gap i).1
  have hF : ∀ k, (fun x : Γ.SidePoint _ _ => if x.2.1 then 0 else m x.1)
      ((c.curves hL hc).next^[k] ((c.curves hL hc).start none)) = -F ((· + 1)^[k] (Fin.last n)) :=
    fun k => by
      rw [c.iterate_next_start hL hc]
      generalize (· + 1)^[k] (Fin.last n) = i
      change (if (L.joinGap (c.gap i)).2.1 then 0 else m (L.joinGap (c.gap i)).1) = -F i
      simp only [F, (joinGap_side _).1]
      cases h : (c.gap i).2.1
      · simp [joinGap_dart _ h, hm]
      · simp
  rw [← List.range_map_iterate, List.map_map]
  refine Eq.trans (b := ∑ k ∈ Finset.range (n + 1), -F ((· + 1)^[k] (Fin.last n))) ?_ ?_
  · exact congrArg List.sum (List.map_congr_left fun k _ => hF k)
  · rw [Finset.sum_neg_distrib, Finset.sum_range_succ', Finset.sum_range, Fin.sum_univ_castSucc F]
    refine congrArg (fun a => -(a + F (Fin.last n))) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg F (Fin.ext (val_iterate_last i.isLt.le))

/-- If the path bounds a combination of two-cells, then some function on the gaps, constant on each
piece at a vertex, changes across the path, and across the edges it changes by a cocycle. -/
theorem exists_height [Fintype P] {N : P → ℤ}
    (hN : edgeChain ((c.curves hL hc).loop none) = ∑ p, N p • edgeChain (L.loop p)) :
    ∃ (h : (c.curves hL hc).Gap → ℤ) (m : D → ℤ), (∀ d, m (Γ.flip d) = -m d) ∧
      (∀ p, ∑ d, m d * edgeChain (L.loop p) d = 0) ∧
      (∀ {a b}, (c.curves hL hc).vertexPiece a = (c.curves hL hc).vertexPiece b → h a = h b) ∧
      (∀ g, g.2.1 = false → h ((c.curves hL hc).joinGap g) = h g + m g.1) ∧
      h (c.lastPart hL hc (c.gap (Fin.last n))) ≠ h (c.firstPart hL hc (c.gap (Fin.last n))) := by
  let K := c.curves hL hc
  have hsub : ∀ p, edgeChain (K.loop (some p)) = edgeChain (L.loop p) :=
    edgeChain_subsystem (c.isSubsystem_embedding hL hc)
  let s := curveWeight K.chord joinPoint K.start fun q => q.elim (-1) N
  have hs : ∀ x, s (K.chord x) = -s x := K.isCurveFamily.curveWeight_chord _
  have hs' : ∀ x, s (joinPoint x) = -s x := K.isCurveFamily.curveWeight_join _
  obtain ⟨h, hh⟩ := exists_isLocalPotential (sheetJump_chord hs) (sheetJump_corner hs') fun d => by
    have : ∑ top, ∑ i, s ⟨d, false, top, i⟩ = 0 := by
      rw [sum_curveWeight K, Fintype.sum_option, congrFun hN d]
      simp [hsub]
    rw [Fintype.sum_bool] at this
    simp only [sheetJump, if_true, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
    linarith
  have hm := crossing_flip hs' hh
  refine ⟨h, crossing K h, hm, fun p => ?_, fun {a b} hab => ?_, fun g hg => ?_, fun he => ?_⟩
  · rw [← hsub, sum_mul_edgeChain hm, sum_crossing_loop hs hs' hh, mul_zero]
  · refine (Setoid.eqvGen_le ?_ : K.vertexPieceSetoid ≤ Setoid.ker h) (Quotient.exact hab)
    rintro a b (hab | ⟨ha, rfl⟩)
    · exact apply_eq_of_sameCycle (potential_cutTurn hs hh) hab
    · change h a = h (K.joinGap a)
      rw [potential_joinGap hs' hh, if_pos ha, add_zero]
  · rw [potential_joinGap hs' hh, if_neg (by rw [hg]; exact Bool.false_ne_true)]
  · have h₁ := (hh.jump (c.point hL hc (Sum.inr (Fin.last n, false)))).symm.trans
      ((congrArg h (c.lastPart_place hL hc (Fin.last n, false))).symm.trans he)
    have h₂ : s (K.start none) = -1 := K.isCurveFamily.curveWeight_start _ none
    rw [show K.start none = joinPoint (c.point hL hc (Sum.inr (Fin.last n, false))) from
      (c.joinPoint_point hL hc (Sum.inr (Fin.last n, false))).symm, hs'] at h₂
    rw [← c.firstPart_place hL hc] at h₁
    have h₃ := add_eq_left.1 h₁
    unfold sheetJump at h₃
    split_ifs at h₃ <;> linarith

end GapLoop

/-- **A closed path round the solid torus.** On the boundary surface of every lattice in a solid
torus there is a closed path for strings, along one more curve beside those of the two-cells, that
is not null-homologous in the solid torus. -/
theorem exists_surfacePath [DecidableEq V] [Fintype P] {X : Type*} [TopologicalSpace X]
    (S : LatticeIn L X)
    (e : X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    ∃ (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none), C.stop = C.start ∧
      ∀ n : P → ℤ, edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p) := by
  obtain ⟨O, hout, hcard, honce⟩ := exists_outer_surface S e
  let d := classChange L.change {i | i ≠ 3} O Fin.castSucc castSucc_ne_three
  have : Nonempty (ClassFlag L.change {i | i ≠ 3} O) := ⟨⟨O.out, O.out_eq⟩⟩
  have hside : ∀ f : L.Flag, (L.sidedGap (f.1.1, f.2)).2.1 = false ∧
      (L.sidedGap (f.1.1, f.2)).1 = f.1.1.1 := by
    rintro ⟨⟨⟨d, c, t, i⟩, hc⟩, _ | _⟩ <;> exact ⟨hc, rfl⟩
  have hend : ∀ f : L.Flag, L.flagPiece (L.change 0 f) =
      L.vertexPiece (L.joinGap (L.sidedGap (f.1.1, f.2))) := fun f =>
    congrArg L.vertexPiece (sidedGap_otherEnd f)
  -- one gap for each edge of the surface
  let γ : Quotient (changeSetoid d {j | j ≠ 1}) → L.Gap := fun y =>
    L.sidedGap (y.out.1.1.1, y.out.1.2)
  have hmid : ∀ y, (γ y).2.1 = false := fun y => (hside y.out.1).1
  have hclass : ∀ {y} {f : ClassFlag L.change {i | i ≠ 3} O},
      Γ.edge (γ y).1 = Γ.edge f.1.1.1.1 → y = Quotient.mk _ f := fun {y f} h => by
    rw [← y.out_eq]
    exact Quotient.sound (honce _ _ ((congrArg Γ.edge (hside y.out.1).2).symm.trans h))
  have hinj : ∀ {y y'}, Γ.edge (γ y).1 = Γ.edge (γ y').1 → y = y' := fun {y y'} h =>
    (hclass (h.trans (congrArg Γ.edge (hside y'.out.1).2))).trans y'.out_eq
  by_contra! hno
  have hspan : ∀ (n : ℕ) (c : GapLoop L n) (hc : (c.gap (Fin.last n)).2.1 = false),
      (∀ i, (c.gap i).2.1 = false → ∃ y, c.gap i = γ y ∨ c.gap i = L.joinGap (γ y)) →
      let K := c.curves S.once hc
      K.loop none = List.iterate K.next (K.start none) (n + 1) ∧
        ∃ N : P → ℤ, edgeChain (K.loop none) = ∑ p, N p • edgeChain (L.loop p) := by
    intro n c hc hγ K
    let C := c.surfacePath S hc fun i => by
      rw [c.piece_gap]
      obtain ⟨y, hy | hy⟩ := hγ _ hc
      · exact hy ▸ hout y.out
      · have h : Quot.mk L.AreAdjacent (γ y) = Quot.mk _ (L.joinGap (γ y)) :=
          Quot.sound (Or.inl rfl)
        rw [hy, ← h]
        exact hout y.out
    have h : K.loop none = List.iterate K.next (K.start none) (n + 1) := C.loop_none rfl
    exact ⟨h, h ▸ hno K C rfl⟩
  -- a closed path that does not separate the surface
  obtain ⟨Y, w, hwY, hfaces, hpath⟩ := exists_closing_edge (d := d)
    (fun i f => Subtype.ext (L.involutive_change i.castSucc f.1))
    (fun f => Subtype.ext (L.change_zero_two f.1))
    (FlagSurface.changeSetoid_classChange_univ Fin.castSucc image_castSucc_ne.2.2.2 O) hcard
  obtain ⟨n, c, hlast, hcY⟩ := exists_gapLoop_of_joined hmid hinj hwY fun r hr => by
    rw [← hend]
    refine hpath (r.comap fun f => L.flagPiece f.1)
      (fun f => by
        change r _ (L.flagPiece (L.otherEdge f.1))
        rw [L.flagPiece_otherEdge])
      (fun f => by
        change r _ (L.flagPiece (L.otherCell f.1))
        rw [L.flagPiece_otherCell])
      (fun y hy => ⟨y.out, y.out_eq, ?_⟩) w.out w.out_eq
    have := hr y hy
    rwa [← hend] at this
  have hc : (c.gap (Fin.last n)).2.1 = false := hlast ▸ hmid w
  obtain ⟨-, N, hN⟩ := hspan n c hc fun i hi => (hcY i hi).elim (fun h => ⟨w, Or.inl h⟩)
    fun ⟨y, _, h⟩ => ⟨y, h⟩
  obtain ⟨h, m, hm, hmL, hh, hjoin, hne⟩ := c.exists_height S.once hc hN
  -- the cocycle vanishes on all closed paths, so it is a difference on the surface
  obtain ⟨u, hu⟩ := exists_potential hmid hinj hm fun n' c' hc' hγ => by
    obtain ⟨h', N', hN'⟩ := hspan n' c' hc' hγ
    have h₁ := sum_mul_edgeChain hm ((c'.curves S.once hc').loop none)
    rw [hN', h', c'.sum_iterate_next S.once hc' hm] at h₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h₁
    rw [Finset.sum_comm] at h₁
    simp only [mul_left_comm _ (N' _), ← Finset.mul_sum, hmL, mul_zero, Finset.sum_const_zero] at h₁
    linarith
  have hR : ∀ f : ClassFlag L.change {i | i ≠ 3} O,
      u (L.flagPiece (L.change 0 f.1)) = u (L.flagPiece f.1) + m f.1.1.1.1 := fun f => by
    have h₀ := hu (Quotient.mk _ f)
    rw [← hend, (hside _).2] at h₀
    refine (changeSetoid_induction d (fun f : ClassFlag L.change {i | i ≠ 3} O =>
      u (L.flagPiece (L.change 0 f.1)) = u (L.flagPiece f.1) + m f.1.1.1.1)
      (fun i hi a => propext ?_) (Quotient.mk_out f)).mp h₀
    fin_cases i
    · change u (L.flagPiece (L.change 0 (L.change 0 a.1))) = u (L.flagPiece (L.change 0 a.1)) +
        m (L.otherEnd a.1).1.1.1 ↔ _
      rw [L.involutive_change 0, L.dart_otherEnd, hm]
      constructor <;> intro h <;> linarith
    · exact absurd rfl hi
    · change u (L.flagPiece (L.change 0 (L.change 2 a.1))) = u (L.flagPiece (L.change 2 a.1)) +
        m (L.change 2 a.1).1.1.1 ↔ _
      rw [L.change_zero_two, L.dart_change (by simp)]
      change u (L.flagPiece (L.otherCell _)) = u (L.flagPiece (L.otherCell _)) + _ ↔ _
      rw [L.flagPiece_otherCell, L.flagPiece_otherCell]
  -- the two functions differ by a constant beside the path, which is absurd
  let K := c.curves S.once hc
  let ψ : ClassFlag L.change {i | i ≠ 3} O → ℤ := fun f =>
    h (K.sidedGap ((c.flag S.once hc f.1).1.1, f.1.2)) - u (L.flagPiece f.1)
  have hplace : ∀ k, (c.place k).2.1 = (c.gap k.1).2.1 ∧
      Γ.edge (c.place k).1 = Γ.edge (c.gap k.1).1 := by
    rintro ⟨i, _ | _⟩
    exacts [⟨rfl, rfl⟩, joinGap_side _]
  have hother := fun f : ClassFlag L.change {i | i ≠ 3} O =>
    c.apply_sidedGap_otherCell S.once hc hh f.1
  have hψ : ∀ f, ψ (d 2 f) = ψ f ↔
      h (K.sidedGap ((c.flag S.once hc (L.otherCell f.1)).1.1, (L.otherCell f.1).2)) =
        h (K.sidedGap ((c.flag S.once hc f.1).1.1, f.1.2)) := fun f => by
    change _ - u (L.flagPiece (L.otherCell f.1)) = _ ↔ _
    rw [L.flagPiece_otherCell]
    exact sub_left_inj
  have hend' := hfaces (Setoid.ker ψ) (fun f => ?_) (fun f => ?_) (fun f hfw hfY => ?_)
    w.out (d 2 w.out)
  · refine hne (hlast ▸ (hother w.out fun k hk hk' => ?_).1 ((hψ _).1 hend'.symm))
    obtain ⟨i, b⟩ := k
    obtain rfl : i = Fin.last n := c.once ((hplace _).1.symm.trans hk) hc
      ((hplace _).2.symm.trans (congrArg Γ.edge (hk'.trans ((hside _).2.symm.trans
        (congrArg (fun g : L.Gap => g.1) hlast.symm)))))
    cases b
    · exact hlast
    · refine absurd ((joinGap_dart _ hc).symm.trans hk') ?_
      rw [hlast, (hside _).2]
      exact Γ.flip_ne _
  · have hK : (K.sidedGap ((c.flag S.once hc f.1).1.1, f.1.2)).2.1 = false ∧
        (K.sidedGap ((c.flag S.once hc f.1).1.1, f.1.2)).1 = f.1.1.1.1 := by
      obtain ⟨⟨⟨x, hx⟩, _ | _⟩, hf⟩ := f <;> exact ⟨hx, rfl⟩
    have h₁ := ((congrArg h (sidedGap_otherEnd (c.flag S.once hc f.1))).trans
      (hjoin _ hK.1)).trans (congrArg (fun a => _ + m a) hK.2)
    rw [show K.change 0 (c.flag S.once hc f.1) = _ from (c.flag_otherEnd S.once hc f.1).symm] at h₁
    change _ = h _ - u (L.flagPiece (L.change 0 f.1))
    rw [hR]
    exact (add_sub_add_right_eq_sub _ _ _).symm.trans (congrArg (· - _) h₁.symm)
  · have h₁ := hh (K.flagPiece_otherEdge (c.flag S.once hc f.1))
    rw [← c.flag_otherEdge S.once hc] at h₁
    change _ = h _ - u (L.flagPiece (L.otherEdge f.1))
    rw [L.flagPiece_otherEdge]
    exact congrArg (· - _) h₁.symm
  · have h₁ : ∀ k, (c.place k).2.1 = false → (c.place k).1 ≠ f.1.1.1.1 := fun k hk hk' => by
      have h := (hplace k).2.symm.trans (congrArg Γ.edge hk')
      obtain h' | ⟨y, hy, h' | h'⟩ := hcY k.1 ((hplace k).1.symm.trans hk) <;> rw [h'] at h
      · exact hfw (hclass h).symm
      · exact hfY (hclass h ▸ hy)
      · exact hfY (hclass ((joinGap_side _).2.symm.trans h) ▸ hy)
    exact ((hψ f).2 ((hother f fun k hk hk' => absurd hk' (h₁ k hk)).2 (congrArg h
      (c.lastPart_eq_firstPart S.once hc fun k hk =>
        h₁ k (hk ▸ (hside f.1).1) (hk ▸ (hside f.1).2))))).symm

end FurtherTheorems.WalkerWang
