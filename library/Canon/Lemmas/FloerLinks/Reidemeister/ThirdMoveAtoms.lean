/-
The steps of the local model as pieces of foam in the disc of a third move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveWebs
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FloerLinks.Reidemeister.StarPolygon
import Canon.Lemmas.FloerLinks.Reidemeister.StarStep
import Canon.Lemmas.FoamCategories.Lasagna.Insertion

/-!
# The steps of the model in space

A step of the local model goes round a polygon with standard corners in the disc.  When a computed
criterion holds the polygon is seen whole from a centre, clear of the segments of the two webs, so
the step is one piece of foam in the disc and walls outside, the same in every placed diagram.

* `FloerLinks.ThirdMove.IsAtom`: the criterion.
* `FloerLinks.ThirdMove.exists_atomTerm`: the piece of a step.
* `FloerLinks.ThirdMove.Placed.webSupport_web_sdiff`: the webs agree off the interior.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A point in quarters is inside the disc strictly. -/
def InsideQuarter (z : ℕ × ℕ) : Prop :=
  z.1 * z.1 + z.2 * z.2 + 16240 < 160 * z.1 + 224 * z.2

instance : DecidablePred InsideQuarter := fun z => by unfold InsideQuarter; infer_instance

/-- Such a point is interior. -/
theorem quarterPoint_mem_interior {z : ℕ × ℕ} (h : InsideQuarter z) :
    quarterPoint z ∈ interior disc := by
  refine lt_mem_interior ?_
  have h' : (z.1 : ℝ) * z.1 + z.2 * z.2 + 16240 < 160 * z.1 + 224 * z.2 := by exact_mod_cast h
  simp only [quarterPoint]
  nlinarith [h']

/-- The corner of a walk with the given number, in quarters. -/
def corner (w : List (ℕ × Bool)) (k : ℕ) : ℕ × ℕ :=
  quarters ((walkPoints w).getD (k % (walkPoints w).length) (0, 0))

/-- A side of the polygon of a step, which is on its left. -/
def walkSide (s : Step) (k : ℕ) : (ℕ × ℕ) × ℕ × ℕ :=
  bif s.left then (corner s.walk k, corner s.walk (k + 1))
  else (corner s.walk (k + 1), corner s.walk k)

/-- The sides of a polygon that is on their left, given its corners anticlockwise if `left`. -/
def polygonSides (left : Bool) (P : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  bif left then P.zip (P.rotate 1) else ((P.zip (P.rotate 1)).map Prod.swap).reverse

/-- The sides of the polygon of a step. -/
abbrev walkSides (s : Step) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  polygonSides s.left ((walkPoints s.walk).map quarters)

/-- Each side is listed. -/
theorem walkSide_mem (s : Step) (k : Fin (walkPoints s.walk).length) :
    walkSide s k ∈ walkSides s := by
  have key : (corner s.walk k, corner s.walk (k + 1)) ∈ ((walkPoints s.walk).map quarters).zip
      (((walkPoints s.walk).map quarters).rotate 1) := by
    refine List.mem_iff_getElem.2 ⟨k, by simp, ?_⟩
    have h := Nat.mod_lt (k + 1) k.pos
    rw [List.getElem_zip, List.getElem_rotate]
    simp [corner, Nat.mod_eq_of_lt, h]
  rw [walkSides, polygonSides, walkSide]
  cases s.left
  · exact List.mem_reverse.2 (List.mem_map_of_mem (f := Prod.swap) key)
  · exact key

/-- The segments in the disc have coordinates in quarters. -/
theorem le_inner : ∀ y, (-16, -16) ≤ innerTail y ∧ (-16, -16) ≤ innerHead y := by
  decide +kernel

/-- So have the corners of a walk. -/
theorem le_of_mem_walkPoints {w : List (ℕ × Bool)} : ∀ z ∈ walkPoints w, (-16, -16) ≤ z := by
  have key : ∀ k, ∀ z ∈ edgePoints k, (-16, -16) ≤ z := fun k => by
    by_cases hk : k < 21
    · exact (by decide +kernel : ∀ k : Fin 21, ∀ z ∈ edgePoints k, (-16, -16) ≤ z) ⟨k, hk⟩
    · rw [edgePoints, List.getD_eq_default _ _ (by simpa using hk)]
      simp
  intro z hz
  obtain ⟨⟨k, b⟩, -, hz⟩ := List.mem_flatMap.1 hz
  cases b
  · exact key k z (List.mem_reverse.1 (List.mem_of_mem_dropLast hz))
  · exact key k z (List.mem_of_mem_dropLast hz)

/-- A segment of one of two webs of the model in the disc. -/
def Used (g g' : List ℕ) (y : InnerPiece) : Prop :=
  innerThickness g y ≠ 0 ∨ innerThickness g' y ≠ 0

/-- The ends of a segment in the disc, in quarters. -/
def innerEnds (y : InnerPiece) : (ℕ × ℕ) × ℕ × ℕ :=
  (quarters (innerTail y), quarters (innerHead y))

/-- The polygon of the step is seen whole from the centre `C`, inside the disc and clear of the
segments of the two webs. -/
def IsStarCycle (s : Step) (g : List ℕ) (C : ℕ × ℕ) : Prop :=
  isFan C (walkSides s) = true ∧
  (InsideQuarter C ∧ ∀ k : Fin (walkPoints s.walk).length, InsideQuarter (corner s.walk k)) ∧
  ∀ y, ((walkSides s).all (isClear C (innerEnds y)) = true ∧ C ≠ (innerEnds y).1 ∧
    C ≠ (innerEnds y).2) ∨ ¬ Used g (s.web g) y

/-- A step from a web that is a piece of foam in the disc. -/
def IsAtom (s : Step) (g : List ℕ) : Prop :=
  isWeb g = true ∧ s.fits g = true ∧ isWeb (s.web g) = true ∧ s.GoesBothWays ∧
    ∃ C, IsStarCycle s g C

/-- The standard ambient diagram, placed. -/
noncomputable def standardPlaced : Placed where
  E := ambient
  m := 0
  uncoloured _ := rfl
  inside := ⟨rfl, rfl, fun c c' _ h => by obtain rfl : c = c' := Fin.ext (by omega); simp⟩
  fits := fitsDisc_ambient

namespace Placed

variable (P : Placed)

/-- **The corners of a walk** are standard points. -/
theorem edgeWalk_points {w : List (ℕ × Bool)} (hw : ∀ e ∈ w, e.1 < 21) :
    (P.E.edgeWalk (fun i : Fin 4 => P.split (.inr i.castSucc)) w).map P.E.stepStart =
      (walkPoints w).map intPoint := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have ih := ih fun x hx => hw x (List.mem_cons_of_mem e hx)
    obtain ⟨k, b⟩ := e
    obtain ⟨h₁, h₂⟩ := P.edgePath_points (hw (k, b) List.mem_cons_self)
    simp only [edgeWalk, walkPoints, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    congr 1
    cases b
    · show ((edgeSteps P.E _ (k, false)).map P.E.stepStart) = _
      simp only [edgeSteps, Bool.false_eq_true, if_false, cond_false, List.map_map,
        Function.comp_def, stepStart]
      rw [List.dropLast_reverse, List.map_reverse, List.map_reverse, ← h₂]
    · show ((edgeSteps P.E _ (k, true)).map P.E.stepStart) = _
      simp only [edgeSteps, if_true, cond_true, List.map_map, Function.comp_def, stepStart]
      exact h₁

/-- The segments in the disc of two webs of the model are used ones. -/
theorem exists_used (o : Fin P.m → Fin 2) {g g' : List ℕ} (hg : isWeb g = true)
    (hg' : isWeb g' = true) (x : Fin (P.web o hg).numEdges ⊕ Fin (P.web o hg').numEdges) :
    (∃ y, Used g g' y ∧ unionTail (P.web o hg) (P.web o hg') x = intPoint (innerTail y) ∧
        unionHead (P.web o hg) (P.web o hg') x = intPoint (innerHead y)) ∨
      segment ℝ (unionTail (P.web o hg) (P.web o hg') x)
        (unionHead (P.web o hg) (P.web o hg') x) ∩ interior disc = ∅ := by
  rcases x with e | e
  · refine ((P.isClearOutside_web o hg e).imp (fun h => ?_) And.left)
    obtain ⟨y, hy, hs⟩ := (Set.ext_iff.1 (P.innerSegments_web o hg) _).1 ⟨e, h.1, h.2, rfl⟩
    exact ⟨y, .inl hy, (Prod.mk.inj hs).1, (Prod.mk.inj (Prod.mk.inj hs).2).1⟩
  · refine ((P.isClearOutside_web o hg' e).imp (fun h => ?_) And.left)
    obtain ⟨y, hy, hs⟩ := (Set.ext_iff.1 (P.innerSegments_web o hg') _).1 ⟨e, h.1, h.2, rfl⟩
    exact ⟨y, .inr hy, (Prod.mk.inj hs).1, (Prod.mk.inj (Prod.mk.inj hs).2).1⟩

/-- The points of a web of the model off the interior of the disc are those of another. -/
theorem webSupport_web_subset (o : Fin P.m → Fin 2) {g g' : List ℕ} (hg : isWeb g = true)
    (hg' : isWeb g' = true) :
    webSupport (P.web o hg) \ interior disc ⊆ webSupport (P.web o hg') \ interior disc := by
  rintro x ⟨hx, hi⟩
  refine ⟨?_, hi⟩
  obtain ⟨e, he⟩ := Set.mem_iUnion.1 hx
  by_cases hin : (P.web o hg).tail e ∈ disc ∧ (P.web o hg).head e ∈ disc
  · obtain ⟨y, -, hs⟩ := (Set.ext_iff.1 (P.innerSegments_web o hg) _).1 ⟨e, hin.1, hin.2, rfl⟩
    simp only [Prod.mk.injEq] at hs
    have hend : x ∈ ({intPoint (innerTail y), intPoint (innerHead y)} : Set (ℝ × ℝ)) := by
      refine mem_of_mem_convexHull_of_notMem_interior (strictConvex_roundDisc _ _) ?_ ?_ hi
      · rintro _ (rfl | rfl) <;> exact intPoint_mem.2 (by
          first | exact (inLattice_inner y).1 | exact (inLattice_inner y).2)
      · rw [convexHull_pair, ← hs.1, ← hs.2.1]; exact he
    have rim : ∀ y : InnerPiece,
        (InsideQuarter (innerEnds y).1 ∧ InsideQuarter (innerEnds y).2) ∨
          ∃ n : Fin 13, (n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 10 ∧ n ≠ 11 ∧ n ≠ 12) ∧ y = .inr n := by
      decide +kernel
    rcases rim y with ⟨h₁, h₂⟩ | ⟨n, ⟨h₃, h₄, h₅, h₆, h₇⟩, rfl⟩
    · rcases hend with rfl | rfl
      · rw [intPoint_eq_quarterPoint (le_inner y).1] at hi
        exact absurd (quarterPoint_mem_interior h₁) hi
      · rw [intPoint_eq_quarterPoint (le_inner y).2] at hi
        exact absurd (quarterPoint_mem_interior h₂) hi
    · obtain ⟨e', -, -, hs'⟩ := (Set.ext_iff.1 (P.innerSegments_web o hg') _).2
        ⟨.inr n, by simp [innerThickness, h₃, h₄, h₅, h₆, h₇], rfl⟩
      simp only [Prod.mk.injEq] at hs'
      refine Set.mem_iUnion.2 ⟨e', ?_⟩
      rw [← hs'.1, ← hs'.2.1, ← hs.1, ← hs.2.1]
      exact he
  · have hmem : ((P.web o hg).tail e, (P.web o hg).head e) ∈ outerSegments disc (P.web o hg) :=
      ⟨e, not_and_or.1 hin, rfl⟩
    rw [P.outerSegments_web o hg, ← P.outerSegments_web o hg'] at hmem
    obtain ⟨e', -, he'⟩ := hmem
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he'
    exact Set.mem_iUnion.2 ⟨e', by rw [← h₁, ← h₂]; exact he⟩

/-- **Webs of the model over one outer choice agree off the interior of the disc.** -/
theorem webSupport_web_sdiff (o : Fin P.m → Fin 2) {g g' : List ℕ} (hg : isWeb g = true)
    (hg' : isWeb g' = true) :
    webSupport (P.web o hg) \ interior disc = webSupport (P.web o hg') \ interior disc :=
  (P.webSupport_web_subset o hg hg').antisymm (P.webSupport_web_subset o hg' hg)

/-- **The foam of an atom**: the membrane round the corners of the walk about a centre. -/
theorem exists_atomFoam (N : ℕ) (o : Fin P.m → Fin 2) {s : Step} {g : List ℕ} {C : ℕ × ℕ}
    (hg : isWeb g = true) (hs : s.fits g = true) (hg' : isWeb (s.web g) = true)
    (hb : s.GoesBothWays) (hC : IsStarCycle s g C) [NeZero (walkPoints s.walk).length]
    [NeZero (P.E.edgeWalk (fun i : Fin 4 => P.split (.inr i.castSucc)) s.walk).length] :
    ∃ W : FoamBetween (P.web o hg) (P.web o hg'),
      IsPolygonShaped W (fun j => intPoint ((walkPoints s.walk).get j)) (quarterPoint C) s.m ∧
        IsUndecorated W ∧
        StateSpace.foamMap N ℤ W = P.word.stepMap P.uncoloured (P.base o) N hg hs hg' := by
  set c := fun i : Fin 4 => P.split (.inr i.castSucc)
  set Q := fun j : Fin (walkPoints s.walk).length => intPoint ((walkPoints s.walk).get j)
  have hlt : ∀ e ∈ s.walk, e.1 < 21 := fun e he =>
    ((IsBraidWord.fits_spec hs).2.2.2.1 e he).1
  have hpts := P.edgeWalk_points hlt
  have hlen : (P.E.edgeWalk c s.walk).length = (walkPoints s.walk).length := by
    simpa using congrArg List.length hpts
  have hget : ∀ j : Fin (walkPoints s.walk).length,
      P.E.stepStart ((P.E.edgeWalk c s.walk).get (Fin.cast hlen.symm j)) = Q j := fun j => by
    have := List.getElem_of_eq hpts (i := j) (by simp [c] at hlen ⊢; omega)
    simpa [Q] using this
  obtain ⟨k, ex, hmap⟩ : ∃ (k : IsCycleStep (P.web o hg) (P.web o hg') s.m Q s.left),
      HasExits (P.web o hg) (P.web o hg') Q ∧
      (k.slab 1).map (P.word.isDualWeb_modelWeb P.uncoloured (P.base o) hg N)
          (P.word.isDualWeb_modelWeb P.uncoloured (P.base o) hg' N) =
        P.word.stepMap P.uncoloured (P.base o) N hg hs hg' := by
    have key : ∀ {n : ℕ} [NeZero n] (hn : n = (walkPoints s.walk).length)
        {R : Fin n → ℝ × ℝ}, (∀ j, R (Fin.cast hn.symm j) = Q j) →
        ∀ (k : IsCycleStep (P.web o hg) (P.web o hg') s.m R s.left),
        HasExits (P.web o hg) (P.web o hg') R →
        ∃ (k' : IsCycleStep (P.web o hg) (P.web o hg') s.m Q s.left),
          HasExits (P.web o hg) (P.web o hg') Q ∧
          ∀ i i', ((k'.slab 1).map (N := N) i i') = (k.slab 1).map i i' := by
      intro n _ hn R hR k ex
      subst hn
      obtain rfl : R = Q := funext fun j => hR j
      exact ⟨k, ex, fun _ _ => rfl⟩
    obtain ⟨k', ex', he⟩ := key hlen hget (P.word.isCycleStep P.uncoloured (P.base o) hg hs hg')
      (P.word.hasExits_edgeWalk hs hb.1 hb.2 _ _)
    exact ⟨k', ex', he _ _⟩
  obtain ⟨hfan, ⟨hCi, hPi⟩, hseg⟩ := hC
  have hmem := walkSide_mem s
  have hQ : ∀ j, Q j = quarterPoint (quarters ((walkPoints s.walk).get j)) := fun j =>
    intPoint_eq_quarterPoint (le_of_mem_walkPoints _ (List.get_mem _ _))
  have hcorner : ∀ j : Fin (walkPoints s.walk).length,
      Q j = quarterPoint (corner s.walk j) ∧
        Q (j + 1) = quarterPoint (corner s.walk ((j : ℕ) + 1)) := fun j => by
    rw [hQ, hQ]
    constructor <;> simp [corner, Nat.mod_eq_of_lt, List.getD,
      Fin.val_add, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne (walkPoints s.walk).length))]
  have hrange : ∀ j : Fin (walkPoints s.walk).length,
      Set.range ![Q j, Q (j + 1), quarterPoint C] = triangle C (walkSide s j) := fun j => by
    obtain ⟨e₁, e₂⟩ := hcorner j
    ext x
    cases hl : s.left <;> simp [e₁, e₂, triangle, walkSide, hl] <;> tauto
  have hQint : ∀ j, Q j ∈ interior disc := fun j => by
    rw [(hcorner j).1]; exact quarterPoint_mem_interior (hPi j)
  have hin : ∀ j, GlFoam.IsInner Q s.left (quarterPoint C) j := fun j => by
    have hj := isLeft_iff.1 (isLeft_of_isFan hfan _ (hmem j))
    obtain ⟨e₁, e₂⟩ := hcorner j
    cases hl : s.left <;>
      simp only [walkSide, hl, cond_true, cond_false, ← e₁, ← e₂, det2, Prod.fst_sub,
        Prod.snd_sub] at hj <;>
      simp only [GlFoam.IsInner, innerSign, det2, Prod.fst_sub, Prod.snd_sub, if_true,
        Bool.false_eq_true, if_false] <;> linarith
  have hclear : ∀ y, Used g (s.web g) y → (walkSides s).all (isClear C (innerEnds y)) = true ∧
      C ≠ (innerEnds y).1 ∧ C ≠ (innerEnds y).2 := fun y hy => (hseg y).resolve_right (absurd hy)
  have hend' : ∀ x, quarterPoint C ≠ unionTail (P.web o hg) (P.web o hg') x ∧
      quarterPoint C ≠ unionHead (P.web o hg) (P.web o hg') x := fun x => by
    rcases P.exists_used o hg hg' x with ⟨y, hy, ht, hh⟩ | hout
    · rw [ht, hh, intPoint_eq_quarterPoint (le_inner y).1, intPoint_eq_quarterPoint (le_inner y).2]
      exact ⟨quarterPoint_injective.ne (hclear y hy).2.1,
        quarterPoint_injective.ne (hclear y hy).2.2⟩
    · constructor <;> intro e <;>
        refine Set.eq_empty_iff_forall_notMem.1 hout _ ⟨?_, quarterPoint_mem_interior hCi⟩ <;>
        rw [e] <;> first | exact left_mem_segment ℝ _ _ | exact right_mem_segment ℝ _ _
  have hflow : IsFlowStep (P.web o hg) (P.web o hg') s.m Q (quarterPoint C) :=
    k.toFlowStep (fun j h0 => by
      have := hin j
      rw [GlFoam.IsInner, h0, mul_zero] at this
      exact lt_irrefl 0 this) hend'
  refine Exists.elim (StarStep.exists_starFoam k hflow hin (fun i j => ?_) (fun x j => ?_) ex)
    fun W ⟨hW, hone, hcol⟩ => ?_
  · rw [hrange, hrange]
    exact hull_inter_of_isFan hfan _ (hmem i) _ (hmem j)
  · rw [hrange]
    rcases P.exists_used o hg hg' x with ⟨y, hy, ht, hh⟩ | hout
    · rw [ht, hh, intPoint_eq_quarterPoint (le_inner y).1, intPoint_eq_quarterPoint (le_inner y).2]
      exact hull_inter_of_isClear (y := innerEnds y) (isLeft_of_isFan hfan _ (hmem j))
        (List.all_eq_true.1 (hclear y hy).1 _ (hmem j))
    · rintro z ⟨hz, hzs⟩
      refine absurd ?_ (fun hi => Set.eq_empty_iff_forall_notMem.1 hout z ⟨hzs, hi⟩)
      refine convexHull_min ?_ convex_disc.interior hz
      rw [← hrange]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [hQint j, hQint (j + 1), quarterPoint_mem_interior hCi]
  · refine ⟨W, hW, hone, ?_⟩
    rw [← hmap, ← SlabFoam.map_toSlab (P.word.isDualWeb_modelWeb P.uncoloured (P.base o) hg N)
      (P.word.isDualWeb_modelWeb P.uncoloured (P.base o) hg' N)]
    exact SlabFoam.map_congr _ _ fun γ γ' _ _ => by rw [hcol N]

end Placed

/-- **The piece of an atom**: one piece that gives the map of the step in every placed diagram. -/
theorem exists_atomTerm (N : ℕ) {s : Step} {g : List ℕ} (h : IsAtom s g) :
    ∃ T : LocalTerm N, ∀ (P : Placed) (o : Fin P.m → Fin 2) (hg : isWeb g = true)
      (hs : s.fits g = true) (hg' : isWeb (s.web g) = true)
      [NeZero (P.E.edgeWalk (fun i : Fin 4 => P.split (.inr i.castSucc)) s.walk).length],
      IsPieceSum disc [T] (P.word.stepMap P.uncoloured (P.base o) N hg hs hg') := by
  obtain ⟨hg, hs, hg', hb, C, hC⟩ := h
  have hlt : ∀ e ∈ s.walk, e.1 < 21 := fun e he =>
    ((IsBraidWord.fits_spec hs).2.2.2.1 e he).1
  let P₀ := standardPlaced
  have hne₀ := P₀.word.neZero_edgeWalk hs
  have hw : NeZero (walkPoints s.walk).length :=
    ⟨fun e => hne₀.out (by simpa [e] using congrArg List.length (P₀.edgeWalk_points hlt))⟩
  obtain ⟨W₀, hW₀, -, -⟩ := P₀.exists_atomFoam N (fun _ => 0) hg hs hg' hb hC
  refine ⟨(1, localPieces disc W₀, []), fun P o hg hs hg' => ?_⟩
  intro _
  obtain ⟨W, hW, hone, hmap⟩ := P.exists_atomFoam N o hg hs hg' hb hC
  have hP : ∀ j, intPoint ((walkPoints s.walk).get j) ∈ disc := fun j => by
    rw [intPoint_eq_quarterPoint (le_of_mem_walkPoints _ (List.get_mem _ _))]
    refine interior_subset (quarterPoint_mem_interior ?_)
    have := hC.2.1.2 j
    rwa [show corner s.walk j = quarters ((walkPoints s.walk).get j) by
      simp [corner, Nat.mod_eq_of_lt, List.getD]] at this
  have key := IsPieceSum.single (U := disc) (T := ((1, localPieces disc W₀, []) : LocalTerm N))
    (by simp [HasInnerDots, LocalTerm.dots])
    (isRealizedBy_of_localPieces _ rfl
      (hW₀.localPieces_congr hW convex_disc (P₀.isClearOutside_web _ _) (P₀.isClearOutside_web _ _)
        (P.isClearOutside_web o hg) (P.isClearOutside_web o hg')
        (by rw [P₀.innerSegments_web, P.innerSegments_web])
        (by rw [P₀.innerSegments_web, P.innerSegments_web]))
      (hW.isWallsOutside convex_disc hP (interior_subset (quarterPoint_mem_interior hC.2.1.1))
        (P.isClearOutside_web o hg) (P.isClearOutside_web o hg')
        (by rw [P.outerSegments_web, P.outerSegments_web])) hone)
  rw [← hmap]
  simpa [LocalTerm.coeff] using key

end FloerLinks.ThirdMove
