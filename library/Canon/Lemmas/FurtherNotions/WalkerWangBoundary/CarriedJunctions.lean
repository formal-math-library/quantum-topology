/-
The junctions of any plaquette curves as chains of the rings and of the corners.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetExtract
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.CurveJunctions

/-!
# The junctions of the rings and corners

With all curves selected, labels of the pieces and junctions at the points of any plaquette curves
are the same as rings on the edges and chains on the corners of the roots.

## Main results

* `FurtherNotions.WalkerWang.exists_carriesJunctions`: fitting junctions are carried.
* `FurtherNotions.WalkerWang.eq_of_carries`: the labels and junctions carried are determined.
* `FurtherNotions.WalkerWang.exists_entryJunctions_of_matched`: matched rings and corners carry some.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.Modular

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D}
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {lab : P → M}
  {m : Quot L.AreAdjacent → M} {J : Γ.SidePoint L.mid L.corner → Junction T}

/-- The junctions along a bundle lead from one rim to the other. -/
theorem isGapPath_bundleWord (hact : ∀ p, act p = true)
    (hJ : FitsPieces L lab m J) (e : E) (top : Bool) :
    IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (bundleWord L act dir e top)
      (sheetLabel T top (m (rimPiece L (dir e))))
      (sheetLabel T top (m (rimPiece L (Γ.flip (dir e))))) := by
  rw [bundleWord, selectPoints_eq_self hact, edgeWord]
  refine (((isGapPath_sideWord L false (dir e) false top).map
    fun g => sheetLabel T top (m (gapPiece L g))).congr ?_ ?_).congr_fun
      (fun x hx => ?_) fun x hx => ?_
  · simp only [Bool.false_eq_true, if_false, gapPiece_mid_last L]
  · simp only [Bool.false_eq_true, if_false, gapPiece_mid_zero L]
  · simp [leftGap, (hJ x).2.1, (mem_sideWord.1 hx).2.2]
  · simp [rightGap, (hJ x).2.2, (mem_sideWord.1 hx).2.2]

/-- The junctions along a corner lead between the rims of its ends. -/
theorem isGapPath_cornerSheet (hact : ∀ p, act p = true)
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
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_last L d _)
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_zero L d _))
      (by
        cases out
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_zero L d _)
        · exact congrArg (fun c => sheetLabel T top (m c)) (gapPiece_corner_last L d _))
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
    (hJ : FitsPieces L lab m J) :
    ∃ X : NetStates L act dir T lab, CarriesJunctions L act dir lab X m J := by
  choose cb hcb using fun e => exists_hasJunctions J (fun x _ => (hJ x).1)
    (isGapPath_bundleWord (dir := dir) hact hJ e false)
  choose ct hct using fun e => exists_hasJunctions J (fun x _ => (hJ x).1)
    (isGapPath_bundleWord (dir := dir) hact hJ e true)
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
        ((isGapPath_cornerSheet hact hJ r.1 (decide (dir (Γ.edge r.1) = r.1)) i top).congr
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

/-- **The labels and junctions carried are determined** by the rings and corners. -/
theorem eq_of_carries (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {X : NetStates L act dir T lab} {m m' : Quot L.AreAdjacent → M}
    {J J' : Γ.SidePoint L.mid L.corner → Junction T}
    (hX : CarriesJunctions L act dir lab X m J) (hX' : CarriesJunctions L act dir lab X m' J')
    (hfit : FitsPieces L lab m J) (hfit' : FitsPieces L lab m' J') (hmid : MidsFlip L J)
    (hmid' : MidsFlip L J') : m = m' ∧ J = J' := by
  have hJ : J = J' := by
    funext y
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := hdir.existsUnique_isRoot L.trivalent (Γ.vert y.1)
    have hmem := slotPoint_mem_vertexWord hact hdir hr hrv.symm
    have h := hX.hasJunctions_wordChain hdir hmid ⟨r, hr⟩
    have h' := hX'.hasJunctions_wordChain hdir hmid' ⟨r, hr⟩
    have e : slotJunction L J (decide (dir (Γ.edge r) = r))
          ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) =
        slotJunction L J' (decide (dir (Γ.edge r) = r))
          ((bif decide (dir (Γ.edge r) = r) then joinPoint else id) y) := by
      generalize y.2.2.1 = t at hmem
      cases t
      · exact Option.some.inj ((h.1 _ hmem).symm.trans (h'.1 _ hmem))
      · exact Option.some.inj ((h.2 _ hmem).symm.trans (h'.2 _ hmem))
    rw [slotJunction_slotPoint hmid, slotJunction_slotPoint hmid'] at e
    cases hb : decide (dir (Γ.edge r) = r)
    · simpa [hb] using e
    · simp only [hb, cond_true] at e
      simpa [Junction.flip_flip] using congrArg Junction.flip e
  refine ⟨?_, hJ⟩
  have hrim : ∀ d, m (rimPiece L d) = m' (rimPiece L d) := by
    intro d
    by_cases hd : dir (Γ.edge d) = d
    · have h := (hX.1 (Γ.edge d)).1.symm.trans (hX'.1 (Γ.edge d)).1
      rwa [hd] at h
    · have h := (hX.1 (Γ.edge d)).2.1.symm.trans (hX'.1 (Γ.edge d)).2.1
      rwa [hdir.dir_edge_eq_flip hd, Γ.flip_flip] at h
  funext c
  induction c using Quot.ind with
  | _ g =>
    change m (gapPiece L g) = m' (gapPiece L g)
    rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | h
    · have e := (hfit x).2.2.symm.trans ((congrArg (fun f => (f x).2.2.1) hJ).trans (hfit' x).2.2)
      exact sheetLabel_injective (T := T) x.2.2.1 e
    · obtain ⟨d, _ | _, t, i⟩ := g <;> rw [h]
      · rw [gapPiece_mid_last L]; exact hrim d
      · rw [gapPiece_corner_last L]; exact hrim _

open Classical in
/-- **Rings and corners that are matched and couple dual gaps carry labels of the pieces and
junctions at the entries.** -/
theorem exists_entryJunctions_of_matched (hact : ∀ p, act p = true) (hdir : Γ.IsBranching dir)
    {u : Junction T → Junction T → ℂ}
    (hzero : ∀ Jb Jt : Junction T, ¬(Jb.2.1 = T.dual Jt.2.1 ∧ Jb.2.2.1 = T.dual Jt.2.2.1) →
      u Jb Jt = 0)
    (X : NetStates L act dir T lab)
    (hmatch : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      Matched (vertexChord L out) (bottomWordChain L act dir lab r.1 out X.1 (X.2 r)) ∧
        Matched (vertexChord L out) (topWordChain L act dir lab r.1 out X.1 (X.2 r)))
    (hcoup : ∀ r : {r // Γ.IsRoot dir r},
      let out := decide (dir (Γ.edge r.1) = r.1)
      couplingProduct joinPoint u (cornerSheet L act r.1 out 0 false) (X.2 r).1.1 (X.2 r).1.2 ≠ 0 ∧
        couplingProduct joinPoint u (cornerSheet L act r.1 out 1 false) (X.2 r).2.1.1
          (X.2 r).2.1.2 ≠ 0 ∧
          couplingProduct joinPoint u (cornerSheet L act r.1 out 2 false) (X.2 r).2.2.1
            (X.2 r).2.2.2 ≠ 0) :
    ∃ (m : Quot L.AreAdjacent → M) (K : entryJunctions L T lab m),
      CarriesJunctions L act dir lab X m (junctionOf K) ∧ MidsFlip L (junctionOf K) := by
  obtain ⟨J, hmid, hpl, hring, hroot⟩ := exists_junctions hact hdir X
  -- partners have flipped junctions
  have hchord := junction_chord_eq_flip hact hdir hmid (fun r => (hroot r).2) hmatch
  -- corners couple dual gaps
  have hdual := fun y hyc hyt => junction_dual_of_couplingProduct_ne_zero hact hdir hzero hmid
    (fun r => (hroot r).1) hcoup (y := y) hyc hyt
  -- the labels at the ends of the sides
  let ρ : D → M := fun d =>
    if dir (Γ.edge d) = d then (X.1 (Γ.edge d)).1 else (X.1 (Γ.edge d)).2.1
  have hg : ∀ e, (X.1 e).1 = ρ (dir e) := fun e => by simp only [ρ]; rw [hdir.1 e, if_pos rfl]
  have hh : ∀ e, (X.1 e).2.1 = ρ (Γ.flip (dir e)) := fun e => by
    simp only [ρ]
    rw [Γ.edge_flip_apply, hdir.1 e, if_neg (Γ.flip_ne (dir e)).symm]
  have hside : ∀ (d : D) (c t : Bool),
      IsGapPath (fun x => (J x).2.1) (fun x => (J x).2.2.1) (sideWord L d c t false)
        (sheetLabel T t (ρ (bif c then Γ.flip (Γ.rot d) else d)))
        (sheetLabel T t (ρ (bif c then d else Γ.flip d))) := by
    intro d c t
    cases c
    · exact isGapPath_middle hact hdir hmid hring hg hh d t
    · exact isGapPath_corner hact hdir (fun r => (hroot r).1) hg hh d t
  choose G hG0 hGlast hG using fun d c t => exists_sideGaps (hside d c t)
  -- the label of a gap, the same on adjacent gaps
  let ℓ : L.Gap → M := fun g => G g.1 g.2.1 g.2.2.1 g.2.2.2
  have hafter : ∀ x, (J x).2.1 = sheetLabel T x.2.2.1 (ℓ (gapAfter L x)) :=
    fun ⟨d, c, t, i⟩ => (hG d c t i).1
  have hbefore : ∀ x, (J x).2.2.1 = sheetLabel T x.2.2.1 (ℓ (gapBefore L x)) :=
    fun ⟨d, c, t, i⟩ => (hG d c t i).2
  have hlast : ∀ d c t, ℓ ⟨d, c, t, Fin.last _⟩ = ρ (bif c then Γ.flip (Γ.rot d) else d) :=
    hGlast
  have hfirst : ∀ d c t, ℓ ⟨d, c, t, 0⟩ = ρ (bif c then d else Γ.flip d) := hG0
  have hjoin := gapLabel_joinGap hmid hdual hafter hbefore hlast hfirst
  have hadj : ∀ a b, L.AreAdjacent a b → ℓ a = ℓ b := by
    rintro a b (rfl | ⟨d, t, rfl, rfl⟩ | ⟨d, t, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · exact (hjoin a).symm
    · rw [hlast, hfirst]; rfl
    · rw [hlast, hfirst]; rfl
    · change ℓ (gapAfter L x) = ℓ (gapBefore L (L.chord x))
      refine sheetLabel_injective (T := T) x.2.2.1 ?_
      have h := hbefore (L.chord x)
      rw [hchord, L.chord_sheet] at h
      exact (hafter x).symm.trans h
  -- the junctions at the entries
  set m : Quot L.AreAdjacent → M := Quot.lift ℓ hadj
  choose K hK using fun x : EntryPoint L => exists_step_eq (q := pointLabel L lab x.1)
    (g := sheetLabel T x.1.2.2.1 (m (gapPiece L (gapAfter L x.1))))
    (h := sheetLabel T x.1.2.2.1 (m (gapPiece L (gapBefore L x.1))))
    (J x.1) (hpl x.1) (hafter x.1) (hbefore x.1)
  have hJK : junctionOf K = J := by
    funext x
    by_cases hx : (sideFace L x).2 = true
    · rw [junctionOf, dif_pos hx]
      exact hK ⟨x, hx⟩
    · rw [junctionOf, dif_neg hx]
      refine (congrArg Junction.flip (hK ⟨L.chord x, sideFace_chord_of_not_entry L hx⟩)).trans ?_
      rw [hchord, Junction.flip_flip]
  refine ⟨m, K, ⟨fun e => ⟨?_, ?_, ?_, ?_⟩, fun r => ?_⟩, hJK ▸ hmid⟩
  · rw [← gapPiece_mid_last L (dir e) false]
    exact (hg e).trans (hlast (dir e) false false).symm
  · rw [← gapPiece_mid_last L (Γ.flip (dir e)) false]
    exact (hh e).trans (hlast (Γ.flip (dir e)) false false).symm
  · exact hJK ▸ (hring e).1
  · exact hJK ▸ (hring e).2
  · exact hJK ▸ (hroot r).1

end FurtherNotions.WalkerWang
