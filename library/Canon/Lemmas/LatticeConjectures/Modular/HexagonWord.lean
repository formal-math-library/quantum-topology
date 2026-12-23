/-
The points of the hexagons of plaquette curves as nested words.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.LocalPotential
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight
import Mathlib.Data.Fin.VecNotation

/-!
# The words of the hexagons of plaquette curves

A hexagon is read as a word of its points from left to right, with the root of the vertex below
when the root comes in (`out = false`) and above when it goes out (`out = true`): the middle of the
root, the corner next to it, the first leg, the corner between the legs, the second leg, the last
corner. For an incoming root this is against the sense of rotation, for an outgoing one along it.
Both sheets are read alike. The chords are nested in this word.

A point carries the label of its curve and whether the curve leaves the hexagon there; the other
end of a chord and the other side of a point have the opposite direction.

## Main definitions and results

* `LatticeConjectures.Modular.hexagonWord`: the word of a hexagon.
* `LatticeConjectures.Modular.chord_mem_of_between`: its chords are nested.
* `LatticeConjectures.Modular.edgeWord`: the word of the bundle on an edge in one sheet.
* `LatticeConjectures.Modular.pointCurve`: the curve through a point.
* `LatticeConjectures.Modular.pointLabel`: the label and direction of a point.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB Function

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The points of one side in a sheet, by increasing (`up`) or decreasing number. -/
def sideWord (d : D) (c top up : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  let l := (List.finRange (Γ.sidePoints L.mid L.corner d c top)).map
    fun i => (⟨d, c, top, i⟩ : Γ.SidePoint L.mid L.corner)
  bif up then l else l.reverse

variable (Γ) in
/-- The first leg of the vertex of the root `r`: the dart after it when the root goes out, before
it when it comes in. -/
def wordFirst (r : D) (out : Bool) : D :=
  bif out then Γ.rot r else Γ.rot (Γ.rot r)

variable (Γ) in
/-- The second leg of the vertex of the root `r`. -/
def wordSecond (r : D) (out : Bool) : D :=
  bif out then Γ.rot (Γ.rot r) else Γ.rot r

variable (Γ) in
/-- The darts after which come the three corners of the word, from left to right. -/
def wordCorner (r : D) (out : Bool) : Fin 3 → D :=
  bif out then ![r, Γ.rot r, Γ.rot (Γ.rot r)] else ![Γ.rot (Γ.rot r), Γ.rot r, r]

/-- The word of the hexagon in the sheet `top` at the vertex of the root `r`. -/
def hexagonWord (r : D) (out top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  sideWord L r false top out ++ (sideWord L (wordCorner Γ r out 0) true top out ++
    (sideWord L (wordFirst Γ r out) false top out ++
      (sideWord L (wordCorner Γ r out 1) true top out ++
        (sideWord L (wordSecond Γ r out) false top out ++
          sideWord L (wordCorner Γ r out 2) true top out))))

/-- The number of a side round the hexagon of the root `r`; the middle of the root is last when
the root comes in, first when it goes out. -/
def sideNumber (r : D) (out : Bool) (d : D) (c : Bool) : ℕ :=
  if d = r then (bif c then 1 else bif out then 0 else 6)
  else if Γ.rot r = d then (bif c then 3 else 2) else (bif c then 5 else 4)

/-- The rank of a point in the word of its hexagon. -/
def wordKey (r : D) (out : Bool) (x : Γ.SidePoint L.mid L.corner) : ℕ ×ₗ ℕ :=
  toLex (sideNumber (Γ := Γ) r out x.1 x.2.1, (x.2.2.2 : ℕ))

variable {L}

/-- The points of a side. -/
theorem mem_sideWord {d : D} {c top up : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ sideWord L d c top up ↔ x.1 = d ∧ x.2.1 = c ∧ x.2.2.1 = top := by
  obtain ⟨dx, cx, tx, ix⟩ := x
  constructor
  · intro h
    cases up <;> simp only [sideWord, cond_true, cond_false, List.mem_reverse,
        List.mem_map] at h <;>
    · obtain ⟨i, -, hi⟩ := h
      cases hi
      exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    cases up <;> simp [sideWord]

/-- The word of a side has no point twice. -/
theorem nodup_sideWord (d : D) (c top up : Bool) : (sideWord L d c top up).Nodup := by
  have h : ((List.finRange (Γ.sidePoints L.mid L.corner d c top)).map
      fun i => (⟨d, c, top, i⟩ : Γ.SidePoint L.mid L.corner)).Nodup :=
    (List.nodup_finRange _).map fun i j e => by simpa using e
  cases up
  · exact List.nodup_reverse.2 h
  · exact h

/-- The word of a hexagon has exactly the points of that hexagon. -/
theorem mem_hexagonWord {r : D} {out top : Bool} {x : Γ.SidePoint L.mid L.corner} :
    x ∈ hexagonWord L r out top ↔ Γ.vert x.1 = Γ.vert r ∧ x.2.2.1 = top := by
  simp only [hexagonWord, List.mem_append, mem_sideWord]
  constructor
  · intro h
    have hv : x.1 = r ∨ x.1 = Γ.rot r ∨ x.1 = Γ.rot (Γ.rot r) := by
      cases out <;> simp [wordFirst, wordSecond, wordCorner] at h <;> tauto
    refine ⟨?_, by tauto⟩
    rcases hv with e | e | e <;> simp [e, Γ.vert_rot_apply]
  · rintro ⟨hv, ht⟩
    obtain ⟨d, c, t, i⟩ := x
    obtain rfl : t = top := ht
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl <;>
      cases c <;> cases out <;> simp [wordFirst, wordSecond, wordCorner]

/-- The chord of a point of the word is a point of the word. -/
theorem chord_mem_hexagonWord {r : D} {out top : Bool} {x : Γ.SidePoint L.mid L.corner}
    (h : x ∈ hexagonWord L r out top) : L.chord x ∈ hexagonWord L r out top := by
  rw [mem_hexagonWord] at h ⊢
  exact ⟨(L.chord_vert x).trans h.1, (L.chord_sheet x).trans h.2⟩

/-- The ranks of one side, as the numbers of its points. -/
theorem pairwise_sideWord (r d : D) (c top out : Bool) :
    (sideWord L d c top out).Pairwise fun x y =>
      bif out then wordKey L r out x < wordKey L r out y
      else wordKey L r out y < wordKey L r out x := by
  cases out <;> simp only [sideWord, cond_true, cond_false, List.pairwise_reverse] <;>
  · refine List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp ?_)
    intro i j hij
    simpa [wordKey, Prod.Lex.toLex_lt_toLex] using hij

/-- The word of a hexagon is ordered by the rank: increasing for an outgoing root, decreasing
for an incoming one. -/
theorem pairwise_hexagonWord (r : D) (out top : Bool) :
    (hexagonWord L r out top).Pairwise fun x y =>
      bif out then wordKey L r out x < wordKey L r out y
      else wordKey L r out y < wordKey L r out x := by
  have h1 := L.trivalent.rot_ne r
  have h2 := L.trivalent.rot_rot_ne r
  have h3 := L.trivalent.rot_rot_ne_rot r
  simp only [hexagonWord, List.pairwise_append, pairwise_sideWord, true_and, List.mem_append,
    mem_sideWord]
  cases out <;> refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro x hx y hy <;>
    obtain ⟨dx, cx, tx, ix⟩ := x <;> obtain ⟨dy, cy, ty, iy⟩ := y <;>
    simp only [wordSecond, cond_false, wordCorner, Fin.isValue, Matrix.cons_val,
      Matrix.cons_val_one, Matrix.cons_val_zero, wordFirst, cond_true] at hx hy <;>
    (try casesm* _ ∨ _) <;> (casesm* _ ∧ _) <;> subst_vars <;>
    simp [wordKey, Prod.Lex.toLex_lt_toLex, sideNumber, h1, h2, h3.symm]

/-- A point lies strictly between two others in rank exactly when it comes before the second one
round the hexagon from the first. -/
theorem wordKey_between_iff {r : D} (out : Bool) {x y z : Γ.SidePoint L.mid L.corner}
    (hx : Γ.vert x.1 = Γ.vert r) (hy : Γ.vert y.1 = Γ.vert r) (hz : Γ.vert z.1 = Γ.vert r)
    (hxy : wordKey L r out x < wordKey L r out y) :
    (wordKey L r out x < wordKey L r out z ∧ wordKey L r out z < wordKey L r out y) ↔
      arcPosition x z < arcPosition x y ∧ wordKey L r out z ≠ wordKey L r out x := by
  have h1 := L.trivalent.rot_ne r
  have h2 := L.trivalent.rot_rot_ne r
  have h3 := L.trivalent.rot_rot_ne_rot r
  have h4 := L.trivalent.rot_rot_rot r
  rw [arcPosition_lt_iff]
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  obtain ⟨dz, cz, tz, iz⟩ := z
  simp only at hx hy hz
  simp only [sideKey, wordKey, ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    Prod.Lex.toLex_lt_toLex, Bool.lt_iff] at hxy ⊢
  generalize (ix : ℕ) = i, (iy : ℕ) = j, (iz : ℕ) = k at hxy ⊢
  rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl <;>
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hy with rfl | rfl | rfl <;>
      rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq hz with rfl | rfl | rfl <;>
        simp only [sideNumber, h4, h1, h2, h3, h1.symm, h2.symm, h3.symm, if_true, if_false,
          true_and] at hxy ⊢ <;>
        cases cx <;> cases cy <;> cases cz <;> cases out <;> simp at hxy ⊢ <;>
        (try split_ifs) <;> omega

/-- **The chords of a hexagon are nested in its word**: if a point lies between the ends of a
chord then so does the other end of its chord. -/
theorem chord_mem_of_between {r : D} {out top : Bool} {x : Γ.SidePoint L.mid L.corner}
    {l₁ l₂ l₃ : List (Γ.SidePoint L.mid L.corner)}
    (h : hexagonWord L r out top = l₁ ++ x :: (l₂ ++ L.chord x :: l₃))
    {z : Γ.SidePoint L.mid L.corner} (hz : z ∈ l₂) : L.chord z ∈ l₂ := by
  have mem : ∀ w, w ∈ l₁ ++ x :: (l₂ ++ L.chord x :: l₃) → Γ.vert w.1 = Γ.vert r ∧
      w.2.2.1 = top := fun w hw => mem_hexagonWord.1 (h ▸ hw)
  obtain ⟨hxv, hxt⟩ := mem x (by simp)
  obtain ⟨hzv, hzt⟩ := mem z (by simp [hz])
  have hw := mem_hexagonWord.1 (chord_mem_hexagonWord (mem_hexagonWord.2 ⟨hzv, hzt⟩ :
    z ∈ hexagonWord L r out top))
  have hp := h ▸ pairwise_hexagonWord (L := L) r out top
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append] at hp
  obtain ⟨-, ⟨hpx, -, ⟨hp3, -⟩, hp2⟩, hp1⟩ := hp
  -- one strict inequality between the ends, in one of the two senses
  obtain ⟨a, c, hac, hca, haz, hzc⟩ : ∃ a c, c = L.chord a ∧ a = L.chord c ∧
      wordKey L r out a < wordKey L r out z ∧ wordKey L r out z < wordKey L r out c ∧
      (a = x ∧ c = L.chord x ∨ a = L.chord x ∧ c = x) := by
    have e₁ := hpx z (Or.inl hz)
    have e₂ := hp2 z hz (L.chord x) (Or.inl rfl)
    cases out
    · exact ⟨L.chord x, x, (L.chord_chord x).symm, rfl, e₂, e₁, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨x, L.chord x, rfl, (L.chord_chord x).symm, e₁, e₂, Or.inl ⟨rfl, rfl⟩⟩
  have hav : Γ.vert a.1 = Γ.vert r ∧ a.2.2.1 = top := by
    rcases hzc.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨hxv, hxt⟩
    · exact ⟨(L.chord_vert x).trans hxv, (L.chord_sheet x).trans hxt⟩
  have hcv : Γ.vert c.1 = Γ.vert r := by rw [hac, L.chord_vert, hav.1]
  have hlt := lt_trans haz hzc.1
  have hza : z ≠ a := fun e => absurd haz (e ▸ lt_irrefl _)
  obtain ⟨harc, -⟩ := (wordKey_between_iff out hav.1 hcv hzv hlt).1 ⟨haz, hzc.1⟩
  have hwa : arcPosition a (L.chord z) < arcPosition a c := by
    subst hac
    exact L.noncrossing a z (hzv.trans hav.1.symm) (hzt.trans hav.2.symm) hza harc
  have hne : L.chord z ≠ a := fun e => by
    rw [← e, L.chord_chord] at hac
    exact absurd hzc.1 (hac ▸ lt_irrefl _)
  have hkne : wordKey L r out (L.chord z) ≠ wordKey L r out a := by
    have : Std.Symm fun u v : Γ.SidePoint L.mid L.corner =>
        wordKey L r out u ≠ wordKey L r out v := ⟨fun _ _ h => h.symm⟩
    refine List.Pairwise.forall (R := fun u v => wordKey L r out u ≠ wordKey L r out v) ?_
      ((mem_hexagonWord (out := out)).2 hw) ((mem_hexagonWord (out := out)).2 hav) hne
    refine (pairwise_hexagonWord (L := L) r out top).imp ?_
    intro u v huv
    cases out
    · exact huv.ne'
    · exact huv.ne
  obtain ⟨k₁, k₂⟩ := (wordKey_between_iff out hav.1 hcv hw.1 hlt).2 ⟨hwa, hkne⟩
  have hin : L.chord z ∈ l₁ ++ x :: (l₂ ++ L.chord x :: l₃) := h ▸ mem_hexagonWord.2 hw
  simp only [List.mem_append, List.mem_cons] at hin
  rcases hin with h₁ | h₁ | h₂ | h₁ | h₃
  · exfalso
    have e₁ := hp1 _ h₁ x (Or.inl rfl)
    have e₂ := hp1 _ h₁ (L.chord x) (Or.inr (Or.inr (Or.inl rfl)))
    rcases hzc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases out <;> simp at e₁ e₂ <;>
      first
      | exact absurd k₁ e₁.not_gt
      | exact absurd k₂ e₁.not_gt
      | exact absurd k₁ e₂.not_gt
      | exact absurd k₂ e₂.not_gt
  · rw [h₁] at k₁ k₂
    rcases hzc.2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd k₁ (lt_irrefl _)
    · exact absurd k₂ (lt_irrefl _)
  · exact h₂
  · rw [h₁] at k₁ k₂
    rcases hzc.2 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact absurd k₂ (lt_irrefl _)
    · exact absurd k₁ (lt_irrefl _)
  · exfalso
    have e₁ := hp3 _ h₃
    have e₀ := hpx z (Or.inl hz)
    rcases hzc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases out <;>
      simp only [cond_true, cond_false] at e₀ e₁ <;>
      first
      | exact absurd k₁ e₁.not_gt
      | exact absurd k₂ e₁.not_gt
      | exact absurd haz e₀.not_gt
      | exact absurd hzc.1 e₀.not_gt

/-! ### Labels and directions -/

variable (L) {S : Type*}

/-- The curve through a point. -/
noncomputable def pointCurve (x : Γ.SidePoint L.mid L.corner) : P :=
  (L.cover x).choose

open Classical in
/-- Whether the curve leaves the hexagon at the point. -/
noncomputable def isExit (x : Γ.SidePoint L.mid L.corner) : Bool :=
  decide (EntersAt L.chord joinPoint L.start (pointCurve L x) (L.chord x))

/-- The label and the direction of a point, for labels of the curves. -/
noncomputable def pointLabel (σ : P → S) (x : Γ.SidePoint L.mid L.corner) : S × Bool :=
  (σ (pointCurve L x), isExit L x)

variable {L}

/-- A curve through a point is the curve through that point. -/
theorem eq_pointCurve {p : P} {x : Γ.SidePoint L.mid L.corner}
    (h : EntersAt L.chord joinPoint L.start p x ∨
      EntersAt L.chord joinPoint L.start p (L.chord x)) : pointCurve L x = p := by
  refine (L.cover x).unique (L.cover x).choose_spec.1 ?_
  rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨n, Or.inl hn⟩
  · exact ⟨n, Or.inr hn⟩

/-- The curve through a point enters there or leaves there. -/
theorem entersAt_pointCurve (x : Γ.SidePoint L.mid L.corner) :
    EntersAt L.chord joinPoint L.start (pointCurve L x) x ∨
      EntersAt L.chord joinPoint L.start (pointCurve L x) (L.chord x) := by
  obtain ⟨n, hn | hn⟩ := (L.cover x).choose_spec.1
  · exact Or.inl ⟨n, hn⟩
  · exact Or.inr ⟨n, hn⟩

/-- The two ends of a chord are on one curve. -/
theorem pointCurve_chord (x : Γ.SidePoint L.mid L.corner) :
    pointCurve L (L.chord x) = pointCurve L x :=
  eq_pointCurve (by rw [L.chord_chord]; exact (entersAt_pointCurve x).symm)

/-- The two ends of a chord have opposite directions. -/
theorem pointLabel_chord (σ : P → S) (x : Γ.SidePoint L.mid L.corner) :
    pointLabel L σ (L.chord x) = ((pointLabel L σ x).1, !(pointLabel L σ x).2) := by
  classical
  refine Prod.ext (congrArg σ (pointCurve_chord x)) ?_
  simp only [pointLabel, isExit, pointCurve_chord, L.chord_chord, ← decide_not, decide_eq_decide]
  refine ⟨fun h => L.isCurveFamily.not_entersAt_chord h, fun h => ?_⟩
  exact (entersAt_pointCurve x).resolve_right h

/-- A point and the point on the other side are on one curve. -/
theorem pointCurve_joinPoint (x : Γ.SidePoint L.mid L.corner) :
    pointCurve L (joinPoint x) = pointCurve L x := by
  have hf := L.isCurveFamily
  refine eq_pointCurve ?_
  rcases entersAt_pointCurve x with h | h
  · refine Or.inr ?_
    rw [← hf.entersAt_join_iff, hf.involutive_join x]
    exact h
  · exact Or.inl ((hf.entersAt_join_iff _ x).2 h)

/-- The two sides of a point have opposite directions. -/
theorem pointLabel_joinPoint (σ : P → S) (x : Γ.SidePoint L.mid L.corner) :
    pointLabel L σ (joinPoint x) = ((pointLabel L σ x).1, !(pointLabel L σ x).2) := by
  classical
  have hf := L.isCurveFamily
  refine Prod.ext (congrArg σ (pointCurve_joinPoint x)) ?_
  simp only [pointLabel, isExit, pointCurve_joinPoint, ← decide_not, decide_eq_decide]
  rw [← hf.entersAt_join_iff, hf.involutive_join x]
  refine ⟨fun h => hf.not_entersAt_chord h, fun h => ?_⟩
  exact (entersAt_pointCurve x).resolve_right h

/-! ### The bundle of an edge -/

variable (L)

/-- The word of the bundle on an edge in one sheet, left to right seen along the edge. -/
def edgeWord (dir : E → D) (e : E) (top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  sideWord L (dir e) false top false

variable {L}

/-- Seen from the head of an edge its word is read by increasing numbers. -/
theorem map_joinPoint_edgeWord (dir : E → D) (e : E) (top : Bool) :
    (edgeWord L dir e top).map joinPoint = sideWord L (Γ.flip (dir e)) false top true := by
  simp only [edgeWord, sideWord, cond_false, cond_true]
  rw [List.map_reverse, List.map_map]
  apply List.ext_getElem
  · simp only [List.length_reverse, List.length_map, List.length_finRange]
    exact congrArg (fun e => L.mid e top) ((Γ.edge_eq_iff _ _).2 (Or.inr rfl))
  · intro i h₁ h₂
    simp only [List.length_reverse, List.length_map, List.length_finRange] at h₁
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_finRange, comp_apply,
      joinPoint, List.length_map, List.length_finRange]
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))))
    ext
    simp only [Fin.val_cast, Fin.val_rev]
    omega

end LatticeConjectures.Modular
