import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.WordFamily

/-!
# The visits of a curve at a vertex in their order

Every point of the hexagons of a vertex on the curve of a plaquette belongs to one visit of the
curve to the vertex, the two ends of a chord and the two sides of a corner to the same one. Each
visit is a layer of strings at the vertex, and the layers in the order of the visits, later ones
outside, make the open vertex of the curve once the points on each edge are interleaved.

## Main definitions

* `LatticeConjectures.Modular.visitOf`: the number of the visit of a point.
* `LatticeConjectures.Modular.visitWords`, `LatticeConjectures.Modular.visitBundle`: the points
  of a visit at a dart.
* `LatticeConjectures.Modular.visitLayer`: the open vertex of the points of one visit.
* `LatticeConjectures.Modular.visitShuffle`: the interleaving of the visits at a dart.

## Main results

* `LatticeConjectures.Modular.netFamily_visitShuffle`: the visits of a curve at a root in their
  order are the open vertex of the curve.
* `LatticeConjectures.Modular.visitShuffle_unitary`.
* `LatticeConjectures.Modular.visitWords_eq_nil`: away from its vertex a visit is empty.
* `LatticeConjectures.Modular.visitOf_of_mem`: the visit of a point on it or across a chord.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The number of the visit of the curve of `p` to which a point belongs, as an entered point or
as the other end of its chord; the number of visits off the curve. -/
noncomputable def visitOf (p : P) (y : Γ.SidePoint L.mid L.corner) : ℕ :=
  (List.range (L.visitCount p)).findIdx fun i =>
    decide (y ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord y ∈ L.visitPoints (L.entryPoint p i))

/-- The point at the dart `d` of a point of the bundle on its edge. -/
def dartPoint (dir : E → D) (d : D) (x : Γ.SidePoint L.mid L.corner) :
    Γ.SidePoint L.mid L.corner :=
  if dir (Γ.edge d) = d then x else joinPoint x

open Classical in
/-- The points on the edge of the dart `d` that the visit number `i` of the curve of `p` puts
there. -/
noncomputable def visitWords (p : P) (dir : E → D) (d : D) (i : ℕ) :
    Bool → List (Γ.SidePoint L.mid L.corner) :=
  layerWords (bundleWord L (fun q => decide (q = p)) dir (Γ.edge d))
    (fun x => visitOf L p (dartPoint L dir d x)) i

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M)

/-- The strings of a visit at a dart. -/
noncomputable def visitBundle (p : P) (dir : E → D) (d : D) (i : ℕ) : T.Obj :=
  wordBundle T (pointLabel L lab) (visitWords L p dir d i)

variable {L T}

/-- The points of a curve are those of its visits. -/
theorem visitOf_lt_iff {p : P} {y : Γ.SidePoint L.mid L.corner} :
    visitOf L p y < L.visitCount p ↔ pointCurve L y = p := by
  have h : visitOf L p y < L.visitCount p ↔ ∃ i < L.visitCount p,
      y ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord y ∈ L.visitPoints (L.entryPoint p i) := by
    have h := List.findIdx_lt_length (xs := List.range (L.visitCount p)) (p := fun i =>
      decide (y ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord y ∈ L.visitPoints (L.entryPoint p i)))
    rw [List.length_range] at h
    simpa [visitOf] using h
  have hvp : ∀ z, (∃ i < L.visitCount p, z ∈ L.visitPoints (L.entryPoint p i)) ↔
      EntersAt L.chord joinPoint L.start p z := fun z => by
    rw [L.entersAt_iff_mem_loop, L.loop_eq_flatMap]
    simp
  rw [h]
  constructor
  · rintro ⟨i, hi, hy | hy⟩
    · exact eq_pointCurve (Or.inl ((hvp y).1 ⟨i, hi, hy⟩))
    · exact eq_pointCurve (Or.inr ((hvp _).1 ⟨i, hi, hy⟩))
  · rintro rfl
    rcases entersAt_pointCurve y with hy | hy <;> obtain ⟨i, hi, hy⟩ := (hvp _).2 hy
    · exact ⟨i, hi, Or.inl hy⟩
    · exact ⟨i, hi, Or.inr hy⟩

/-- The two ends of a chord belong to one visit. -/
theorem visitOf_chord (p : P) (y : Γ.SidePoint L.mid L.corner) :
    visitOf L p (L.chord y) = visitOf L p y := by
  simp only [visitOf, L.chord_chord, or_comm]

/-- The two sides of a corner belong to one visit. -/
theorem visitOf_joinPoint (p : P) {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true) :
    visitOf L p (joinPoint y) = visitOf L p y := by
  have key : ∀ (i : ℕ) (z : Γ.SidePoint L.mid L.corner), z.2.1 = true →
      (z ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord z ∈ L.visitPoints (L.entryPoint p i)) →
        joinPoint z ∈ L.visitPoints (L.entryPoint p i) ∨
          L.chord (joinPoint z) ∈ L.visitPoints (L.entryPoint p i) := by
    intro i z hz h
    have hside := L.entryPoint_side p i
    generalize L.entryPoint p i = x at h hside ⊢
    rcases h with h | h <;> obtain ⟨j, hj, he⟩ := List.mem_iterate.1 h
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h0 => by
          subst h0
          rw [he] at hz
          exact Bool.false_ne_true (hside.symm.trans hz)
      refine Or.inr (List.mem_iterate.2 ⟨k, Nat.lt_of_succ_lt hj, ?_⟩)
      rw [he, Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_joinPoint,
        L.chord_chord]
    · by_cases hj' : j + 1 < L.visitLength x
      · refine Or.inl (List.mem_iterate.2 ⟨j + 1, hj', ?_⟩)
        rw [Function.iterate_succ_apply', ← he, PlaquetteCurves.next, L.chord_chord]
      · have hexit : L.exitPoint x = z := by
          rw [PlaquetteCurves.exitPoint, show L.visitLength x - 1 = j by omega, ← he, L.chord_chord]
        exact absurd hz (by rw [← hexit, L.exitPoint_side hside]; exact Bool.false_ne_true)
  refine congrArg (List.findIdx · _) (funext fun i => decide_eq_decide.2 ⟨fun h => ?_, key i y hy⟩)
  have := key i (joinPoint y) ((joinPoint_side y).trans hy) h
  rwa [joinPoint_joinPoint] at this

/-- The chords of a vertex, as seen at the vertex, keep the visit. -/
theorem visitOf_vertexChord (p : P) (out : Bool) (y : Γ.SidePoint L.mid L.corner) :
    visitOf L p ((bif out then joinPoint else _root_.id) (vertexChord L out y)) =
      visitOf L p ((bif out then joinPoint else _root_.id) y) := by
  cases out
  · exact visitOf_chord p y
  · simp only [vertexChord, cond_true, joinPoint_joinPoint, visitOf_chord]

/-- A point entered during a visit, or across a chord from one, belongs to that visit. -/
theorem visitOf_of_mem {p : P} {i : ℕ} (hi : i < L.visitCount p)
    {y : Γ.SidePoint L.mid L.corner}
    (h : y ∈ L.visitPoints (L.entryPoint p i) ∨ L.chord y ∈ L.visitPoints (L.entryPoint p i)) :
    visitOf L p y = i := by
  suffices hu : ∀ {z : Γ.SidePoint L.mid L.corner} {a c : ℕ}, a < L.visitCount p →
      c < L.visitCount p → z ∈ L.visitPoints (L.entryPoint p a) →
      z ∈ L.visitPoints (L.entryPoint p c) ∨ L.chord z ∈ L.visitPoints (L.entryPoint p c) →
      a = c by
    rw [visitOf, List.findIdx_eq (by simpa using hi)]
    simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨h, fun j hj hj' => hj.ne' ?_⟩
    rcases h with h | h
    · exact hu hi (hj.trans hi) h hj'
    · exact hu hi (hj.trans hi) h (by rw [L.chord_chord]; exact hj'.symm)
  intro z a c ha hc hz h
  have hloop : ∀ {w : Γ.SidePoint L.mid L.corner} {a : ℕ}, a < L.visitCount p →
      w ∈ L.visitPoints (L.entryPoint p a) → w ∈ L.loop p := fun {w a} ha hw => by
    rw [L.loop_eq_flatMap]
    simpa using ⟨a, ha, hw⟩
  rcases h with h | h
  · by_contra hne
    have hnd := L.loop_eq_flatMap p ▸ L.nodup_loop p
    have hdis := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 hnd).2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hdis a c (by simpa using ha) (by simpa using hc) hlt) (by simpa using hz)
        (by simpa using h)
    · exact (hdis c a (by simpa using hc) (by simpa using ha) hlt) (by simpa using h)
        (by simpa using hz)
  · exact absurd (L.entersAt_iff_mem_loop.2 (hloop hc h))
      (L.isCurveFamily.not_entersAt_chord (L.entersAt_iff_mem_loop.2 (hloop ha hz)))

/-- A point of the bundle of a curve belongs at each dart to one of its visits. -/
theorem visitOf_dartPoint_lt {p : P} (dir : E → D) (d : D) {x : Γ.SidePoint L.mid L.corner}
    (h : pointCurve L x = p) : visitOf L p (dartPoint L dir d x) < L.visitCount p := by
  refine visitOf_lt_iff.2 ?_
  unfold dartPoint
  split_ifs
  · exact h
  · rw [pointCurve_joinPoint, h]

/-- A point of a visit lies at the vertex of the visit. -/
theorem vert_of_visitOf_eq {p : P} {i : ℕ} (hi : i < L.visitCount p)
    {y : Γ.SidePoint L.mid L.corner} (h : visitOf L p y = i) :
    Γ.vert y.1 = Γ.vert (L.entryPoint p i).1 := by
  rw [visitOf, List.findIdx_eq (by simpa using hi)] at h
  simp only [List.getElem_range, decide_eq_true_eq] at h
  rcases h.1 with h | h
  · exact L.vert_of_mem_visitPoints h
  · rw [← L.chord_vert y]
    exact L.vert_of_mem_visitPoints h

/-- The point at a dart of a point of the bundle on its edge is at that dart. -/
theorem dartPoint_fst {dir : E → D} (hdir : Γ.IsBranching dir) {d : D} {top : Bool}
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ edgeWord L dir (Γ.edge d) top) :
    (dartPoint L dir d x).1 = d := by
  obtain ⟨h1, h2, -⟩ := mem_sideWord.1 hx
  unfold dartPoint
  split_ifs with h
  · rw [h1, h]
  · rw [joinPoint_dart_of_mid h2, h1, hdir.dir_edge_eq_flip h, Γ.flip_flip]

open Classical in
/-- Away from its vertex a visit puts no point on an edge. -/
theorem visitWords_eq_nil {p : P} {dir : E → D} (hdir : Γ.IsBranching dir) {d : D} {i : ℕ}
    (hi : i < L.visitCount p) (h : Γ.vert d ≠ Γ.vert (L.entryPoint p i).1) (top : Bool) :
    visitWords L p dir d i top = [] :=
  List.filter_eq_nil_iff.2 fun _ hx hxi => h
    ((congrArg Γ.vert (dartPoint_fst hdir (List.mem_filter.1 hx).1)).symm.trans
      (vert_of_visitOf_eq hi (of_decide_eq_true hxi)))

/-- At a root the points at the darts of the vertex are those of the word round it, seen at the
vertex. -/
theorem dartPoint_eq_of_isRoot {dir : E → D} {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) (x : Γ.SidePoint L.mid L.corner) :
    dartPoint L dir r x = (bif out then joinPoint else _root_.id) (joinPoint x) ∧
      dartPoint L dir (Γ.firstLeg dir r) x = (bif out then joinPoint else _root_.id) x ∧
      dartPoint L dir (Γ.secondLeg dir r) x = (bif out then joinPoint else _root_.id) x := by
  have hleg : ∀ l, (dir (Γ.edge r) = r ↔ ¬dir (Γ.edge l) = l) →
      dartPoint L dir l x = (bif out then joinPoint else _root_.id) x := fun l h => by
    cases out
    · exact if_pos (by_contra fun hl => Bool.noConfusion (hout.1 (h.2 hl)))
    · exact if_neg (h.1 (hout.2 rfl))
  refine ⟨?_, ?_⟩
  · cases out
    · exact if_neg fun h => Bool.noConfusion (hout.1 h)
    · simp only [cond_true, joinPoint_joinPoint]
      exact if_pos (hout.2 rfl)
  · unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
    split_ifs
    · exact ⟨hleg _ hr.1, hleg _ hr.2⟩
    · exact ⟨hleg _ hr.2, hleg _ hr.1⟩

variable (L) (T) (B : T.Braiding)

open Classical in
/-- The words of the visit number `i` round the vertex of the root `r`. -/
noncomputable def visitVertex (p : P) (dir : E → D) (r : D) (out : Bool) (i : ℕ) :
    VertexWords (Γ.SidePoint L.mid L.corner) where
  root := visitWords L p dir r i
  fst := visitWords L p dir (Γ.firstLeg dir r) i
  snd := visitWords L p dir (Γ.secondLeg dir r) i
  corner j := (cornerWord L (fun q => decide (q = p)) r out j).filter fun x =>
    decide (visitOf L p x = i)

/-- The open vertex of one visit at a root. -/
noncomputable def visitLayer (p : P) (dir : E → D) (r : D) (out : Bool) (i : ℕ) :
    SplitFamily (visitBundle L T lab p dir r i) (visitBundle L T lab p dir (Γ.firstLeg dir r) i)
      (visitBundle L T lab p dir (Γ.secondLeg dir r) i) :=
  wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
    (visitVertex L p dir r out i)

open Classical in
/-- The strings of the visits at a dart, the later ones outside, interleaved to those of the
curve on its edge. -/
noncomputable def visitShuffle (p : P) (dir : E → D) (d : D) :
    towerObj (fun i : Fin (L.visitCount p) => visitBundle L T lab p dir d i) ⟶
      netBundle L (fun q => decide (q = p)) dir T lab (Γ.edge d) :=
  towerShuffle B (pointLabel L lab) _ (fun x => visitOf L p (dartPoint L dir d x))
      (L.visitCount p) ≫
    eqToHom (congrArg (wordBundle T (pointLabel L lab)) (funext fun _ =>
      List.filter_eq_self.2 fun _ hx => decide_eq_true
        (visitOf_dartPoint_lt dir d (of_decide_eq_true (List.mem_filter.1 hx).2))))

variable {L T}

open Classical in
/-- The interleaving of the visits is unitary. -/
theorem visitShuffle_unitary (p : P) (dir : E → D) (d : D) :
    visitShuffle L T lab B p dir d ≫ adjointHom (visitShuffle L T lab B p dir d) = 𝟙 _ ∧
      adjointHom (visitShuffle L T lab B p dir d) ≫ visitShuffle L T lab B p dir d = 𝟙 _ := by
  have key : ∀ {X Y Z : T.Obj} {g : X ⟶ Y} (h : Y = Z),
      (g ≫ adjointHom g = 𝟙 X ∧ adjointHom g ≫ g = 𝟙 Y) →
      (g ≫ eqToHom h) ≫ adjointHom (g ≫ eqToHom h) = 𝟙 X ∧
        adjointHom (g ≫ eqToHom h) ≫ g ≫ eqToHom h = 𝟙 Z := by
    rintro X Y _ g rfl hg
    simpa using hg
  exact key _ (towerShuffle_unitary B _ _ _ _)

open Classical in
/-- The words of a curve round a vertex below the number of its visits are all of them. -/
theorem below_visitCount (p : P) (dir : E → D) (r : D) (out : Bool) :
    (VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
        (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
        (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
        (cornerWord L (fun q => decide (q = p)) r out)).below
      (fun x => visitOf L p (dartPoint L dir r x))
      (fun x => visitOf L p (dartPoint L dir (Γ.firstLeg dir r) x))
      (fun x => visitOf L p (dartPoint L dir (Γ.secondLeg dir r) x)) (visitOf L p)
      (L.visitCount p) =
    VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
      (cornerWord L (fun q => decide (q = p)) r out) := by
  simp only [VertexWords.below, VertexWords.select, VertexWords.mk.injEq]
  refine ⟨funext fun _ => ?_, funext fun _ => ?_, funext fun _ => ?_, funext fun _ => ?_⟩ <;>
    refine List.filter_eq_self.2 fun x hx => decide_eq_true ?_ <;>
    have hc : pointCurve L x = p := of_decide_eq_true (List.mem_filter.1 hx).2
  · exact visitOf_dartPoint_lt dir _ hc
  · exact visitOf_dartPoint_lt dir _ hc
  · exact visitOf_dartPoint_lt dir _ hc
  · exact visitOf_lt_iff.2 hc

open Classical in
/-- The open vertex of the selected curves is that of their words. -/
theorem netFamily_eq_wordFamily (act : P → Bool) (dir : E → D) (r : D) (out : Bool)
    {W : VertexWords (Γ.SidePoint L.mid L.corner)}
    (hW : W = ⟨bundleWord L act dir (Γ.edge r), bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)),
      bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)), cornerWord L act r out⟩)
    (eR : wordBundle T (pointLabel L lab) W.root = netBundle L act dir T lab (Γ.edge r))
    (e₁ : wordBundle T (pointLabel L lab) W.fst =
      netBundle L act dir T lab (Γ.edge (Γ.firstLeg dir r)))
    (e₂ : wordBundle T (pointLabel L lab) W.snd =
      netBundle L act dir T lab (Γ.edge (Γ.secondLeg dir r))) (A A' : T.Obj) :
    eqToHom eR ▷ (A ⊗ A') ≫ (netFamily L act dir lab B r out).app A A' =
      (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab out) B
        W).app A A' ≫ ((eqToHom e₁ ▷ A) ⊗ₘ (eqToHom e₂ ▷ A')) := by
  subst hW
  have h₁ : ∀ {X Z : T.Obj} (e : X = X) (Y : T.Obj) (f : X ⊗ Y ⟶ Z), eqToHom e ▷ Y ≫ f = f :=
    fun e Y f => by simp
  refine (h₁ rfl (A ⊗ A') _).trans ?_
  have h₂ : ∀ {X Y Z : T.Obj} (e : X = X) (e' : Y = Y) (f : Z ⟶ (X ⊗ A) ⊗ (Y ⊗ A')),
      f ≫ ((eqToHom e ▷ A) ⊗ₘ (eqToHom e' ▷ A')) = f := fun e e' f => by simp
  exact (h₂ rfl rfl _).symm

open Classical in
/-- **The visits at a vertex in their order.** The open vertices of the visits of a curve at a
root, the later ones outside, are the open vertex of the curve, up to the interleavings of the
visits at the darts. -/
theorem netFamily_visitShuffle (p : P) {dir : E → D} (hdir : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) {out : Bool} (hout : dir (Γ.edge r) = r ↔ out = true) (A A' : T.Obj) :
    visitShuffle L T lab B p dir r ▷ (A ⊗ A') ≫
        (netFamily L (fun q => decide (q = p)) dir lab B r out).app A A' =
      (towerFamily fun i : Fin (L.visitCount p) =>
          visitLayer L T lab B p dir r out i).app A A' ≫
        ((visitShuffle L T lab B p dir (Γ.firstLeg dir r) ▷ A) ⊗ₘ
          (visitShuffle L T lab B p dir (Γ.secondLeg dir r) ▷ A')) := by
  have hd := fun x => dartPoint_eq_of_isRoot (L := L) hr hout x
  have hW : (VertexWords.mk (bundleWord L (fun q => decide (q = p)) dir (Γ.edge r))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.firstLeg dir r)))
      (bundleWord L (fun q => decide (q = p)) dir (Γ.edge (Γ.secondLeg dir r)))
      (cornerWord L (fun q => decide (q = p)) r out)).HasCups T joinPoint
        (pointLabel_vertexChord lab out) := fun top =>
    have h := isCups_vertexCups (T := T) (lab := lab) (act := fun q => decide (q = p)) hdir hr
      hout top
    ⟨h.1, _, h.2⟩
  have hc : ∀ j, ∀ x ∈ cornerWord L (fun q => decide (q = p)) r out j,
      visitOf L p x = visitOf L p ((bif out then joinPoint else _root_.id) x) ∧
        visitOf L p x = visitOf L p ((bif out then joinPoint else _root_.id) (joinPoint x)) := by
    intro j x hx
    have hc : x.2.1 = true := (mem_sideWord.1 (List.mem_filter.1 hx).1).2.1
    cases out <;> simp [joinPoint_joinPoint, visitOf_joinPoint p hc]
  have step := wordFamily_tower (pointLabel_joinPoint (L := L) lab)
    (pointLabel_vertexChord lab out) (involutive_vertexChord out) B hW
    (fun y => visitOf L p ((bif out then joinPoint else _root_.id) y))
    (fun _ x _ => congrArg (visitOf L p) (hd x).1)
    (fun _ x _ => congrArg (visitOf L p) (hd x).2.1)
    (fun _ x _ => congrArg (visitOf L p) (hd x).2.2) hc
    (fun y => visitOf_vertexChord p out y) (L.visitCount p) A A'
  exact SplitFamily.app_intertwines_trans step
    (netFamily_eq_wordFamily lab B _ dir r out (below_visitCount p dir r out) _ _ _ A A')

end LatticeConjectures.Modular
