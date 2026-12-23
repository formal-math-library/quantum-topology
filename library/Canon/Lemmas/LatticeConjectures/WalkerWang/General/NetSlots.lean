/-
The junctions of all points as chains of the rings and of the corners.
-/
import Canon.Lemmas.LatticeConjectures.Modular.ChainJunctions
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetJunctionSum
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetWeight

/-!
# The junctions of the rings and corners

With all curves selected, labels of the pieces and a junction at each point, from the gap after
it to the gap before it and the same seen from the other end of a middle, are the same as rings
on the edges and chains on the corners of the roots: the rims of a ring are the pieces at the two
ends of the edge, and a corner of an outgoing root is seen from across it.

## Main definitions and results

* `LatticeConjectures.Modular.NetStates`: rings on the edges and chains on the corners.
* `LatticeConjectures.Modular.CarriesJunctions`: they carry labels and junctions.
* `LatticeConjectures.Modular.exists_carriesJunctions`: every fitting junctions are carried.
* `LatticeConjectures.Modular.CarriesJunctions.hasJunctions_wordChain`: the junctions round a
  root.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB FusionTheory

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)
  {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)

/-- Rings on the edges and chains on the corners of the roots. -/
abbrev NetStates :=
  Σ σ : ∀ e, NetRingIndex L act dir T lab e,
    ∀ r : {r // Γ.IsRoot dir r},
      CornerChains L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ

variable {T}

/-- The junction at a point of the open vertex of a root: from across a corner when it goes
out. -/
def slotJunction (J : Γ.SidePoint L.mid L.corner → Junction T) (out : Bool)
    (x : Γ.SidePoint L.mid L.corner) : Junction T :=
  bif x.2.1 && out then Junction.flip (J (joinPoint x)) else J x

/-- Junctions that lead from the gap after each point to the gap before it. -/
def FitsPieces (m : Quot L.AreAdjacent → M) (J : Γ.SidePoint L.mid L.corner → Junction T) : Prop :=
  ∀ x, (J x).1 = pointLabel L lab x ∧
    (J x).2.1 = sheetLabel T x.2.2.1 (m (gapPiece L (gapAfter L x))) ∧
    (J x).2.2.1 = sheetLabel T x.2.2.1 (m (gapPiece L (gapBefore L x)))

/-- Both ends of a middle have the same junction, seen from the two sides. -/
def MidsFlip (J : Γ.SidePoint L.mid L.corner → Junction T) : Prop :=
  ∀ x, x.2.1 = false → J (joinPoint x) = Junction.flip (J x)

/-- The rings and corners carry the labels of the pieces and the junctions. -/
def CarriesJunctions (X : NetStates L act dir T lab) (m : Quot L.AreAdjacent → M)
    (J : Γ.SidePoint L.mid L.corner → Junction T) : Prop :=
  (∀ e, (X.1 e).1 = m (rimPiece L (dir e)) ∧ (X.1 e).2.1 = m (rimPiece L (Γ.flip (dir e))) ∧
    HasJunctions (X.1 e).2.2.1 J ∧ HasJunctions (X.1 e).2.2.2 J) ∧
  ∀ r : {r // Γ.IsRoot dir r},
    let S := slotJunction L J (decide (dir (Γ.edge r.1) = r.1))
    HasJunctions (X.2 r).1.1 S ∧ HasJunctions (X.2 r).1.2 S ∧
      HasJunctions (X.2 r).2.1.1 S ∧ HasJunctions (X.2 r).2.1.2 S ∧
        HasJunctions (X.2 r).2.2.1 S ∧ HasJunctions (X.2 r).2.2.2 S

variable {L act dir lab}

/-- With all curves selected no point is left out. -/
theorem selectPoints_eq_self (hact : ∀ p, act p = true)
    (l : List (Γ.SidePoint L.mid L.corner)) : selectPoints L act l = l :=
  List.filter_eq_self.2 fun _ _ => hact _

/-- A point of a bundle is in the middle. -/
theorem mid_of_mem_bundleWord {e : E} {top : Bool} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ bundleWord L act dir e top) : x.2.1 = false :=
  (mem_sideWord.1 (List.mem_of_mem_filter hx)).2.1

/-- A bundle has no point twice. -/
theorem nodup_bundleWord (e : E) (top : Bool) : (bundleWord L act dir e top).Nodup :=
  (nodup_sideWord _ _ _ _).filter _

/-- A corner has no point twice. -/
theorem nodup_cornerSheet (r : D) (out : Bool) (i : Fin 3) (top : Bool) :
    (cornerSheet L act r out i top).Nodup := by
  have h : (cornerWord L act r out i).Nodup := (nodup_sideWord _ _ _ _).filter _
  cases top
  · exact h
  · exact h.map (Function.Involutive.injective joinPoint_joinPoint)

/-- The word of an open vertex has no point twice. -/
theorem nodup_vertexWord (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) (top : Bool) :
    (vertexWord L act dir r (decide (dir (Γ.edge r) = r)) top).Nodup := by
  rw [vertexWord_eq (L := L) (act := act) hdir hr (by simp) top]
  refine ((nodup_hexagonWord _ _ _).filter _).map ?_
  cases decide (dir (Γ.edge r) = r)
  · exact Function.injective_id
  · exact Function.Involutive.injective joinPoint_joinPoint

/-- Round a corner the piece after a middle goes on. -/
theorem gapPiece_corner_zero (hL : L.IsCellulation) [Fintype V] [Fintype E] [Fintype P] (d : D)
    (t : Bool) : gapPiece L ⟨d, true, t, 0⟩ = rimPiece L d := by
  rw [← gapPiece_mid_last L hL d t]
  refine (Quot.sound ?_).symm
  exact Or.inr (Or.inl ⟨d, t, rfl, rfl⟩)

/-- Across a corner the gap after a point is in the piece of the gap after the other side. -/
theorem gapPiece_gapAfter_joinPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = true) :
    gapPiece L (gapAfter L (joinPoint x)) = gapPiece L (gapAfter L x) := by
  obtain ⟨d, _ | _, t, i⟩ := x
  · exact absurd hx Bool.false_ne_true
  · exact gapPiece_joinGap L ⟨d, true, t, i.succ⟩

/-- Across a corner the gap before a point is in the piece of the gap before the other side. -/
theorem gapPiece_gapBefore_joinPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = true) :
    gapPiece L (gapBefore L (joinPoint x)) = gapPiece L (gapBefore L x) := by
  obtain ⟨d, _ | _, t, i⟩ := x
  · exact absurd hx Bool.false_ne_true
  · exact gapPiece_joinGap L ⟨d, true, t, i.castSucc⟩

/-- The rims of the rings at a root as labels at the ends of its corners. -/
theorem cornerEnds (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) (ρ : D → M)
    (σ : ∀ e, NetRingIndex L act dir T lab e)
    (hg : ∀ e, (σ e).1 = ρ (dir e)) (hh : ∀ e, (σ e).2.1 = ρ (Γ.flip (dir e))) :
    let out := decide (dir (Γ.edge r) = r)
    let left := fun i => ρ (bif out then wordCorner Γ r out i
      else Γ.flip (Γ.rot (wordCorner Γ r out i)))
    let right := fun i => ρ (bif out then Γ.flip (Γ.rot (wordCorner Γ r out i))
      else wordCorner Γ r out i)
    (σ (Γ.edge r)).1 = left 0 ∧ (σ (Γ.edge (Γ.firstLeg dir r))).1 = right 0 ∧
      (σ (Γ.edge (Γ.firstLeg dir r))).2.1 = left 1 ∧
      (σ (Γ.edge (Γ.secondLeg dir r))).1 = right 1 ∧
      (σ (Γ.edge (Γ.secondLeg dir r))).2.1 = left 2 ∧ (σ (Γ.edge r)).2.1 = right 2 := by
  have h3 := L.trivalent.rot_rot_rot r
  obtain ⟨h1, h2⟩ := hr
  by_cases ho : dir (Γ.edge r) = r
  · have e1 := hdir.dir_edge_eq_flip (h1.1 ho)
    have e2 := hdir.dir_edge_eq_flip (h2.1 ho)
    simp [CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg, wordCorner, hg, hh, ho, e1,
      e2, h3, Γ.flip_flip]
  · have e0 := hdir.dir_edge_eq_flip ho
    have e1 : dir (Γ.edge (Γ.rot r)) = Γ.rot r := not_not.1 fun h => ho (h1.2 h)
    have e2 : dir (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := not_not.1 fun h => ho (h2.2 h)
    simp only [CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg, wordCorner, hg, hh,
      if_neg ho, decide_eq_false ho, cond_false]
    simp [e0, e1, e2, h3, Γ.flip_flip]

variable {m : Quot L.AreAdjacent → M} {J : Γ.SidePoint L.mid L.corner → Junction T}

/-- The junctions from those at the entries fit. -/
theorem fitsPieces_junctionOf (K : entryJunctions L T lab m) :
    FitsPieces L lab m (junctionOf K) := by
  intro x
  by_cases h : (sideFace L x).2 = true
  · rw [junctionOf, dif_pos h]
    exact ⟨rfl, rfl, rfl⟩
  · rw [junctionOf, dif_neg h]
    refine ⟨?_, ?_, ?_⟩
    · change opposite (pointLabel L lab (L.chord x)) = _
      rw [pointLabel_chord]
      simp [opposite]
    · change sheetLabel T _ (m (gapPiece L (gapBefore L (L.chord x)))) = _
      rw [L.chord_sheet, gapPiece_gapAfter]
    · change sheetLabel T _ (m (gapPiece L (gapAfter L (L.chord x)))) = _
      rw [L.chord_sheet, gapPiece_gapAfter, L.chord_chord]

variable [Fintype V] [Fintype E] [Fintype P]

/-- The junctions along a bundle lead from one rim to the other. -/
theorem isGapPath_bundleWord (hact : ∀ p, act p = true) (hL : L.IsCellulation)
    (hJ : FitsPieces L lab m J) (e : E) (top : Bool) :
    IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (bundleWord L act dir e top)
      (sheetLabel T top (m (rimPiece L (dir e))))
      (sheetLabel T top (m (rimPiece L (Γ.flip (dir e))))) := by
  rw [bundleWord, selectPoints_eq_self hact, edgeWord]
  refine (((isGapPath_sideWord L false (dir e) false top).map
    fun g => sheetLabel T top (m (gapPiece L g))).congr ?_ ?_).congr_fun
      (fun x hx => ?_) fun x hx => ?_
  · simp only [Bool.false_eq_true, if_false, gapPiece_mid_last L hL]
  · simp only [Bool.false_eq_true, if_false, gapPiece_mid_zero L hL]
  · simp [leftGap, (hJ x).2.1, (mem_sideWord.1 hx).2.2]
  · simp [rightGap, (hJ x).2.2, (mem_sideWord.1 hx).2.2]

/-- The junctions along a corner lead between the rims of its ends. -/
theorem isGapPath_cornerSheet (hact : ∀ p, act p = true) (hL : L.IsCellulation)
    (hJ : FitsPieces L lab m J) (r : D) (out : Bool) (i : Fin 3) (top : Bool) :
    IsGapPath (fun x => (slotJunction L J out x).2.1) (fun x => (slotJunction L J out x).2.2.1)
      (cornerSheet L act r out i top)
      (sheetLabel T top (m (rimPiece L (bif out then wordCorner Γ r out i
        else Γ.flip (Γ.rot (wordCorner Γ r out i))))))
      (sheetLabel T top (m (rimPiece L (bif out then Γ.flip (Γ.rot (wordCorner Γ r out i))
        else wordCorner Γ r out i)))) := by
  set d := wordCorner Γ r out i
  have hside := (((isGapPath_sideWord L out d true out).map
    fun g => sheetLabel T top (m (gapPiece L g)))).congr
      (g' := sheetLabel T top (m (rimPiece L (bif out then d else Γ.flip (Γ.rot d)))))
      (h' := sheetLabel T top (m (rimPiece L (bif out then Γ.flip (Γ.rot d) else d))))
      (by
        cases out
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_last L hL d _)
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_zero hL d _))
      (by
        cases out
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_zero hL d _)
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_last L hL d _))
  have hc : cornerWord L act r out i = sideWord L d true out out := selectPoints_eq_self hact _
  have after : ∀ (t : Bool) (x : Γ.SidePoint L.mid L.corner), x.2.1 = true →
      sheetLabel T t (m (gapPiece L (gapAfter L x))) =
        sheetLabel T t (m (gapPiece L (gapAfter L (joinPoint x)))) :=
    fun t x hx => by rw [gapPiece_gapAfter_joinPoint hx]
  have before : ∀ (t : Bool) (x : Γ.SidePoint L.mid L.corner), x.2.1 = true →
      sheetLabel T t (m (gapPiece L (gapBefore L x))) =
        sheetLabel T t (m (gapPiece L (gapBefore L (joinPoint x)))) :=
    fun t x hx => by rw [gapPiece_gapBefore_joinPoint hx]
  cases top
  · rw [cornerSheet, cond_false, hc]
    refine hside.congr_fun (fun x hx => ?_) fun x hx => ?_ <;>
      obtain ⟨-, hcx, htx⟩ := mem_sideWord.1 hx <;> cases out <;>
      obtain ⟨dx, cx, tx, ix⟩ := x <;> obtain rfl : cx = true := hcx <;> cases htx
    · exact (hJ ⟨dx, true, false, ix⟩).2.1.symm
    · exact (before false _ rfl).trans (hJ (joinPoint ⟨dx, true, true, ix⟩)).2.2.symm
    · exact (hJ ⟨dx, true, false, ix⟩).2.2.symm
    · exact (after false _ rfl).trans (hJ (joinPoint ⟨dx, true, true, ix⟩)).2.1.symm
  · rw [cornerSheet, cond_true, hc]
    refine IsGapPath.map_points _ (hside.congr_fun (fun x hx => ?_) fun x hx => ?_) <;>
      obtain ⟨-, hcx, htx⟩ := mem_sideWord.1 hx <;> cases out <;>
      obtain ⟨dx, cx, tx, ix⟩ := x <;> obtain rfl : cx = true := hcx <;> cases htx
    · exact (after true _ rfl).trans (hJ (joinPoint ⟨dx, true, false, ix⟩)).2.1.symm
    · exact (hJ ⟨dx, true, true, ix⟩).2.2.symm
    · exact (before true _ rfl).trans (hJ (joinPoint ⟨dx, true, false, ix⟩)).2.2.symm
    · exact (hJ ⟨dx, true, true, ix⟩).2.1.symm

/-- **Fitting junctions are carried** by rings and corners. -/
theorem exists_carriesJunctions (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    (hL : L.IsCellulation) (hJ : FitsPieces L lab m J) :
    ∃ X : NetStates L act dir T lab, CarriesJunctions L act dir lab X m J := by
  choose cb hcb using fun e => exists_hasJunctions J (fun x _ => (hJ x).1)
    (isGapPath_bundleWord (dir := dir) hact hL hJ e false)
  choose ct hct using fun e => exists_hasJunctions J (fun x _ => (hJ x).1)
    (isGapPath_bundleWord (dir := dir) hact hL hJ e true)
  let σ : ∀ e, NetRingIndex L act dir T lab e :=
    fun e => ⟨m (rimPiece L (dir e)), m (rimPiece L (Γ.flip (dir e))), cb e, ct e⟩
  have hS : ∀ (out : Bool) x, (slotJunction L J out x).1 = pointLabel L lab x := by
    intro out x
    unfold slotJunction
    cases x.2.1 && out
    · exact (hJ x).1
    · change opposite (J (joinPoint x)).1 = _
      rw [(hJ _).1, pointLabel_joinPoint]
      simp [opposite]
  have hcorner : ∀ r : {r // Γ.IsRoot dir r},
      ∃ χ : CornerChains L act dir lab r.1 (decide (dir (Γ.edge r.1) = r.1)) σ,
        let S := slotJunction L J (decide (dir (Γ.edge r.1) = r.1))
        HasJunctions χ.1.1 S ∧ HasJunctions χ.1.2 S ∧ HasJunctions χ.2.1.1 S ∧
          HasJunctions χ.2.1.2 S ∧ HasJunctions χ.2.2.1 S ∧ HasJunctions χ.2.2.2 S := by
    intro r
    obtain ⟨l0, r0, l1, r1, l2, r2⟩ :=
      cornerEnds (act := act) (lab := lab) (L := L) hdir r.2 (fun d => m (rimPiece L d)) σ
        (fun _ => rfl) fun _ => rfl
    have key := fun (i : Fin 3) (top : Bool) (g h : M) hg hh =>
      exists_hasJunctions _ (fun x _ => hS (decide (dir (Γ.edge r.1) = r.1)) x)
        ((isGapPath_cornerSheet hact hL hJ r.1 (decide (dir (Γ.edge r.1) = r.1)) i top).congr
          (g' := g) (h' := h) hg hh)
    obtain ⟨c0, hc0⟩ := key 0 false _ _ (congrArg T.dual l0.symm) (congrArg T.dual r0.symm)
    obtain ⟨d0, hd0⟩ := key 0 true _ _ l0.symm r0.symm
    obtain ⟨c1, hc1⟩ := key 1 false _ _ (congrArg T.dual l1.symm) (congrArg T.dual r1.symm)
    obtain ⟨d1, hd1⟩ := key 1 true _ _ l1.symm r1.symm
    obtain ⟨c2, hc2⟩ := key 2 false _ _ (congrArg T.dual l2.symm) (congrArg T.dual r2.symm)
    obtain ⟨d2, hd2⟩ := key 2 true _ _ l2.symm r2.symm
    exact ⟨((c0, d0), (c1, d1), (c2, d2)), hc0, hd0, hc1, hd1, hc2, hd2⟩
  choose χ hχ using hcorner
  exact ⟨⟨σ, χ⟩, fun e => ⟨rfl, rfl, hcb e, hct e⟩, hχ⟩

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The rings and corners that carry given labels and junctions are determined. -/
theorem CarriesJunctions.unique {X X' : NetStates L act dir T lab}
    (hX : CarriesJunctions L act dir lab X m J) (hX' : CarriesJunctions L act dir lab X' m J) :
    X = X' := by
  have key : ∀ (e : E) (s s' : NetRingIndex L act dir T lab e), s.1 = s'.1 → s.2.1 = s'.2.1 →
      HasJunctions s.2.2.1 J → HasJunctions s.2.2.2 J → HasJunctions s'.2.2.1 J →
        HasJunctions s'.2.2.2 J → s = s' := by
    rintro e ⟨g, h, cb, ct⟩ ⟨g', h', cb', ct'⟩ eg eh hb ht hb' ht'
    obtain rfl : g = g' := eg
    obtain rfl : h = h' := eh
    obtain rfl : cb = cb' := hb.unique (nodup_bundleWord e false) hb'
    obtain rfl : ct = ct' := ht.unique (nodup_bundleWord e true) ht'
    rfl
  obtain ⟨σ, χ⟩ := X
  obtain ⟨σ', χ'⟩ := X'
  obtain rfl : σ = σ' := funext fun e =>
    key e (σ e) (σ' e) ((hX.1 e).1.trans (hX'.1 e).1.symm)
      ((hX.1 e).2.1.trans (hX'.1 e).2.1.symm) (hX.1 e).2.2.1 (hX.1 e).2.2.2 (hX'.1 e).2.2.1
        (hX'.1 e).2.2.2
  obtain rfl : χ = χ' := funext fun r => by
    obtain ⟨a, b, c, d, e, f⟩ := hX.2 r
    obtain ⟨a', b', c', d', e', f'⟩ := hX'.2 r
    exact Prod.ext (Prod.ext (a.unique (nodup_cornerSheet _ _ _ _) a')
      (b.unique (nodup_cornerSheet _ _ _ _) b')) (Prod.ext (Prod.ext
        (c.unique (nodup_cornerSheet _ _ _ _) c') (d.unique (nodup_cornerSheet _ _ _ _) d'))
        (Prod.ext (e.unique (nodup_cornerSheet _ _ _ _) e')
          (f.unique (nodup_cornerSheet _ _ _ _) f')))
  rfl

omit [Fintype V] [Fintype E] [Fintype P] in
/-- **The junctions round a root.** -/
theorem CarriesJunctions.hasJunctions_wordChain (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab}
    (hX : CarriesJunctions L act dir lab X m J) (hmid : MidsFlip L J)
    (r : {r // Γ.IsRoot dir r}) :
    let S := slotJunction L J (decide (dir (Γ.edge r.1) = r.1))
    HasJunctions (bottomWordChain L act dir lab r.1 _ X.1 (X.2 r)) S ∧
      HasJunctions (topWordChain L act dir lab r.1 _ X.1 (X.2 r)) S := by
  intro S
  have hmidS : ∀ z : Γ.SidePoint L.mid L.corner, z.2.1 = false → S z = J z := fun z hz => by
    simp [S, slotJunction, hz]
  have hroot : ∀ (t : Bool) {g h : M}
      (c : Chain T (pointLabel L lab) (bundleWord L act dir (Γ.edge r.1) t) g h),
      HasJunctions c J → ∀ x ∈ bundleWord L act dir (Γ.edge r.1) t,
        (junctionAt c x).map Junction.flip = some (S (joinPoint x)) := by
    intro t g h c hc x hx
    have hm := mid_of_mem_bundleWord hx
    have hmj : (joinPoint x).2.1 = false := by
      obtain ⟨d, _ | _, t, i⟩ := x
      · rfl
      · exact absurd hm (by simp)
    rw [hc x hx, Option.map_some, hmidS _ hmj, hmid x hm]
  have hleg : ∀ {e : E} {t : Bool} {g h : M}
      (c : Chain T (pointLabel L lab) (bundleWord L act dir e t) g h),
      HasJunctions c J → HasJunctions c S := fun c hc x hx => by
    rw [hc x hx, hmidS x (mid_of_mem_bundleWord hx)]
  obtain ⟨a, b, c, d, e, f⟩ := hX.2 r
  have hj : Function.Injective (joinPoint (Γ := Γ) (mid := L.mid) (corner := L.corner)) :=
    Function.Involutive.injective joinPoint_joinPoint
  constructor
  · exact (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 false)
      _ _ _ _ _ _ S).2 ⟨hroot false _ (hX.1 _).2.2.1, a, hleg _ (hX.1 _).2.2.1, c,
        hleg _ (hX.1 _).2.2.1, e⟩
  · exact (hasJunctions_sheetChain _ hj (nodup_vertexWord (L := L) (act := act) hdir r.2 true)
      _ _ _ _ _ _ S).2 ⟨hroot true _ (hX.1 _).2.2.2, b, hleg _ (hX.1 _).2.2.2, d,
        hleg _ (hX.1 _).2.2.2, f⟩

omit [Fintype V] [Fintype E] [Fintype P] in
/-- The junction at a point of the hexagon, read at its place in the open vertex. -/
theorem slotJunction_slotPoint (hmid : MidsFlip L J) (out : Bool)
    (y : Γ.SidePoint L.mid L.corner) :
    slotJunction L J out ((bif out then joinPoint else id) y) =
      bif out then Junction.flip (J y) else J y := by
  cases out
  · simp [slotJunction]
  · obtain ⟨d, _ | _, t, i⟩ := y
    · exact hmid ⟨d, false, t, i⟩ rfl
    · simp [slotJunction, joinPoint]

end LatticeConjectures.Modular
