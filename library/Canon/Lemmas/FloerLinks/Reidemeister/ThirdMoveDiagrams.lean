/-
The braid-like third move in a standard position in a round disc.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.Reidemeister.QuickPicture
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc
import Canon.Lemmas.Logic.QuickDecide

/-!
# A braid-like third move in standard position

In a round disc three strands run upwards through five squares with the word `1 2 1 2`, positive,
and the inverse of its last letter beyond.  The two sides of the move are the first three
crossings and the second to the fourth, the squares of the other two holding the segments of
their oriented ladders instead.  So every resolution of either side has the segments of a
resolution of the five crossings.  The strands are closed outside the disc.

* `FloerLinks.ThirdMove.disc`: the disc.
* `FloerLinks.ThirdMove.ambient`, `FloerLinks.ThirdMove.side`: the three diagrams.
* `FloerLinks.ThirdMove.crossingsApart_side`: their crossings are drawn apart.
* `FloerLinks.ThirdMove.agreeOutside_side`: the two sides agree outside the disc.
* `FloerLinks.ThirdMove.isMoveShape_side`: they are three arcs with three crossings.
-/

open GlFoam GlFoam.Witness FoamCat

namespace FloerLinks.ThirdMove

/-- The disc of the move. -/
def disc : Set (ℝ × ℝ) := roundDisc (4, 12) 13

/-- The lower left corners of the five squares. -/
def origin : Fin 5 → ℤ × ℤ := ![(0, 0), (4, 5), (0, 10), (4, 15), (4, 20)]

/-- The segments of the oriented ladder in a square. -/
def smoothed (o : ℤ × ℤ) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [(o, (o.1 + 1, o.2 + 1)), ((o.1 + 1, o.2 + 1), (o.1 + 1, o.2 + 3)),
    ((o.1 + 1, o.2 + 3), (o.1, o.2 + 4)), ((o.1 + 4, o.2), (o.1 + 3, o.2 + 1)),
    ((o.1 + 3, o.2 + 1), (o.1 + 3, o.2 + 3)), ((o.1 + 3, o.2 + 3), (o.1 + 4, o.2 + 4))]

/-- The segments outside the squares: three entries, seven arcs and three exits (the short arcs
last), then the returns outside the disc.  So no two squares have a corner in common. -/
def links : List ((ℤ × ℤ) × ℤ × ℤ) :=
  [((-1, 0), (0, 0)), ((4, -1), (4, 0)), ((9, 0), (8, 5)), ((0, 4), (0, 10)), ((8, 9), (8, 15)),
    ((4, 19), (4, 20)), ((8, 19), (8, 20)), ((0, 14), (-1, 24)), ((4, 24), (4, 25)),
    ((8, 24), (9, 24)), ((4, 4), (4, 5)), ((4, 9), (4, 10)), ((4, 14), (4, 15)),
    ((9, 24), (19, 24)), ((19, 24), (19, 0)), ((19, 0), (9, 0)),
    ((4, 25), (4, 29)), ((4, 29), (24, 29)), ((24, 29), (24, -5)), ((24, -5), (4, -5)),
    ((4, -5), (4, -1)),
    ((-1, 24), (-1, 33)), ((-1, 33), (28, 33)), ((28, 33), (28, -9)), ((28, -9), (-1, -9)),
    ((-1, -9), (-1, 0))]

/-- The places of crossings of the ambient diagram. -/
def allPlaces : List (ℤ × ℤ) := List.ofFn origin

/-- The three places of crossings of a side of the move: the lowest three if `l`, else the second
to the fourth. -/
def places (l : Bool) : List (ℤ × ℤ) :=
  bif l then [origin 0, origin 1, origin 2] else [origin 1, origin 2, origin 3]

/-- The segments of a side that are no diagonals. -/
def others (l : Bool) : List ((ℤ × ℤ) × ℤ × ℤ) :=
  (bif l then smoothed (origin 3) ++ smoothed (origin 4)
    else smoothed (origin 0) ++ smoothed (origin 4)) ++ links

instance (l : Bool) : NeZero (Lattice.segments (places l) (others l)).length :=
  ⟨by cases l <;> decide⟩

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- The ambient picture is one. -/
theorem isPicture_ambient : Lattice.IsPicture allPlaces links :=
  Lattice.isPicture_of_quickPicture (by decide +kernel)

/-- The pictures of the sides are pictures. -/
theorem isPicture_side (l : Bool) : Lattice.IsPicture (places l) (others l) :=
  Lattice.isPicture_of_quickPicture (by revert l; decide +kernel)

/-- The ambient diagram: five crossings, all but the last positive. -/
noncomputable abbrev ambient : DrawnDiagram :=
  Lattice.diagram allPlaces links (fun c => decide ((c : ℕ) < 4)) isPicture_ambient

/-- A side of the move: three positive crossings. -/
noncomputable abbrev side (l : Bool) : DrawnDiagram :=
  Lattice.diagram (places l) (others l) (fun _ => true) (isPicture_side l)

/-- The ambient diagram's first four crossings are positive, the last is not. -/
theorem isPositive_ambient (c : Fin allPlaces.length) :
    ambient.IsPositive c ↔ (c : ℕ) < 4 := by
  rw [Lattice.isPositive_diagram, decide_eq_true_iff]

/-- The crossings of a side are positive. -/
theorem isPositive_side (l : Bool) (c : Fin (places l).length) : (side l).IsPositive c := by
  rw [Lattice.isPositive_diagram]

/-- A lattice point is in the disc. -/
def InLattice (z : ℤ × ℤ) : Prop := (z.1 - 4) ^ 2 + (z.2 - 12) ^ 2 ≤ 169

instance : DecidablePred InLattice := fun z => by unfold InLattice; infer_instance

/-- The lattice points in the disc. -/
theorem intPoint_mem {z : ℤ × ℤ} : intPoint z ∈ disc ↔ InLattice z := by
  simp only [disc, roundDisc, Set.mem_ofPred_eq, intPoint, InLattice]
  norm_num
  exact_mod_cast Iff.rfl

/-- Both ends of a lattice segment are in the disc. -/
def Inside (s : (ℤ × ℤ) × ℤ × ℤ) : Prop := InLattice s.1 ∧ InLattice s.2

instance : DecidablePred Inside := fun s => by unfold Inside; infer_instance

/-- A segment of a picture is in the disc exactly if both its ends are. -/
theorem inDisc_iff {B : List (ℤ × ℤ)} {L : List ((ℤ × ℤ) × ℤ × ℤ)} {pos : Fin B.length → Bool}
    {h : Lattice.IsPicture B L} (e : Fin (Lattice.segments B L).length) :
    InDisc (Lattice.diagram B L pos h) disc e ↔ Inside (Lattice.seg B L e) :=
  and_congr intPoint_mem intPoint_mem

/-- Lattice segments beyond a tangent line. -/
def Beyond (s : (ℤ × ℤ) × ℤ × ℤ) : Prop :=
  ∃ t ∈ ([(13, 0), (0, 13), (0, -13), (5, 12), (5, -12), (-5, 12), (-5, -12)] : List (ℤ × ℤ)),
    169 ≤ t.1 * (s.1.1 - 4) + t.2 * (s.1.2 - 12) ∧
      169 ≤ t.1 * (s.2.1 - 4) + t.2 * (s.2.2 - 12) ∧ t.1 ^ 2 + t.2 ^ 2 = 169

instance : DecidablePred Beyond := fun s => by unfold Beyond; infer_instance

/-- A segment beyond a tangent line stays out of the interior. -/
theorem segment_beyond {s : (ℤ × ℤ) × ℤ × ℤ} (h : Beyond s) :
    segment ℝ (intPoint s.1) (intPoint s.2) ∩ interior disc = ∅ := by
  obtain ⟨t, -, h₁, h₂, ht⟩ := h
  set a : ℝ := (t.1 : ℝ)
  set b : ℝ := (t.2 : ℝ)
  have ht' : a ^ 2 + b ^ 2 = 169 := by simp only [a, b]; exact_mod_cast ht
  have e₁ : (169 : ℝ) ≤ a * (s.1.1 - 4) + b * (s.1.2 - 12) := by
    simp only [a, b]; exact_mod_cast h₁
  have e₂ : (169 : ℝ) ≤ a * (s.2.1 - 4) + b * (s.2.2 - 12) := by
    simp only [a, b]; exact_mod_cast h₂
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hi⟩ => ?_
  have hge : 169 ≤ a * (x.1 - 4) + b * (x.2 - 12) := by
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
    obtain rfl : v = 1 - u := by linarith
    simp only [intPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left e₁ hu, mul_le_mul_of_nonneg_left e₂ hv]
  have hlim : Filter.Tendsto (fun r : ℝ => (x.1 + r * a, x.2 + r * b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    have : Continuous fun r : ℝ => (x.1 + r * a, x.2 + r * b) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (this.tendsto 0)
  obtain ⟨r, hr, hr₀⟩ := ((hlim.eventually (isOpen_interior.eventually_mem hi)).and
    self_mem_nhdsWithin).exists
  have hq := interior_subset hr
  simp only [disc, roundDisc, Set.mem_ofPred_eq] at hq
  nlinarith [sq_nonneg (x.1 + r * a - 4 - a), sq_nonneg (x.2 + r * b - 12 - b),
    mul_pos (show (0 : ℝ) < r from hr₀) (show (0 : ℝ) < 169 by norm_num)]

/-- A lattice point of the disc is inside it strictly. -/
theorem intPoint_mem_interior {z : ℤ × ℤ} (h : (z.1 - 4) ^ 2 + (z.2 - 12) ^ 2 < 169) :
    intPoint z ∈ interior disc := by
  refine lt_mem_interior ?_
  simp only [intPoint]
  norm_num
  exact_mod_cast h

/-- A picture with the diagonals in the disc and every other segment inside or beyond a tangent
line fits the disc. -/
theorem fitsDisc {B : List (ℤ × ℤ)} {L : List ((ℤ × ℤ) × ℤ × ℤ)} {pos : Fin B.length → Bool}
    {h : Lattice.IsPicture B L}
    (hseg : ∀ e, Inside (Lattice.seg B L e) ∨ Beyond (Lattice.seg B L e))
    (hbox : ∀ x, Inside (Lattice.seg B L (Lattice.strandIndex B L x))) :
    FitsDisc (Lattice.diagram B L pos h) disc 0 :=
  ⟨Nat.zero_le _, fun e => (hseg e).imp (inDisc_iff e).2 segment_beyond,
    fun _ hc => absurd hc (Nat.not_lt_zero _),
    fun _ _ => ⟨(inDisc_iff _).2 (hbox _), (inDisc_iff _).2 (hbox _)⟩⟩

/-- The ambient diagram fits the disc. -/
theorem fitsDisc_ambient : FitsDisc ambient disc 0 :=
  fitsDisc (by decide +kernel) (by decide +kernel)

/-- The sides fit the disc. -/
theorem fitsDisc_side (l : Bool) : FitsDisc (side l) disc 0 := by
  cases l <;> exact fitsDisc (by decide +kernel) (by decide +kernel)

/-- The segments of the ambient diagram in the disc reach its rim only where outer ones go on. -/
theorem touchesRimAtEnds_ambient : TouchesRimAtEnds ambient disc := by
  have key : ∀ e : Fin (Lattice.segments allPlaces links).length,
      Inside (Lattice.seg allPlaces links e) →
      (((Lattice.seg allPlaces links e).1.1 - 4) ^ 2 +
          ((Lattice.seg allPlaces links e).1.2 - 12) ^ 2 < 169 ∨
        ∃ f, ¬Inside (Lattice.seg allPlaces links f) ∧
          (Lattice.seg allPlaces links f).2 = (Lattice.seg allPlaces links e).1) ∧
      (((Lattice.seg allPlaces links e).2.1 - 4) ^ 2 +
          ((Lattice.seg allPlaces links e).2.2 - 12) ^ 2 < 169 ∨
        ∃ f, ¬Inside (Lattice.seg allPlaces links f) ∧
          (Lattice.seg allPlaces links f).1 = (Lattice.seg allPlaces links e).2) := by
    decide +kernel
  intro e he
  obtain ⟨h₁, h₂⟩ := key e ((inDisc_iff e).1 he)
  exact ⟨h₁.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_iff f).1 hd), congrArg intPoint e₁⟩,
    h₂.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_iff f).1 hd), congrArg intPoint e₁⟩⟩

/-- **The crossings of a side are drawn apart.** -/
theorem crossingsApart_side (l : Bool) : CrossingsApart (side l) := by
  have key : ∀ (l : Bool) (x y : Fin (places l).length × Bool),
      (Lattice.seg _ (others l) (Lattice.strandIndex _ _ y)).1 ≠
        (Lattice.seg _ (others l) (Lattice.strandIndex _ _ x)).2 := by
    decide +kernel
  intro e e' h
  by_contra hne
  simp only [DrawnDiagram.IsPlain, not_or, not_forall, not_and_or, not_not] at hne
  obtain ⟨⟨c, rfl | rfl⟩, c', rfl | rfl⟩ := hne <;>
    exact key l (c, _) (c', _) (intPoint_injective h)

/-- **The two sides agree outside the disc.** -/
theorem agreeOutside_side : AgreeOutside (side true) (side false) disc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _,
    ⟨(4, 12), lt_mem_interior (by norm_num)⟩, fun _ => rfl, fun _ => rfl, fitsDisc_side _,
    fitsDisc_side _, ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have key : ∀ (a b : Bool) (e : Fin (Lattice.segments (places a) (others a)).length),
      ¬Inside (Lattice.seg (places a) (others a) e) →
      ∃ f, ¬Inside (Lattice.seg (places b) (others b) f) ∧
        Lattice.seg (places b) (others b) f = Lattice.seg (places a) (others a) e := by
    decide +kernel
  ext x
  constructor <;> rintro ⟨e, he, rfl⟩ <;>
    obtain ⟨f, hf, hfe⟩ := key _ _ e fun h => he ((inDisc_iff e).2 h)
  · exact ⟨f, fun h => hf ((inDisc_iff f).1 h),
      (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
  · exact ⟨f, fun h => hf ((inDisc_iff f).1 h),
      (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩

/-- The arc of a segment of a side, counted from the left at the bottom; outside the disc the
number is three. -/
def arcNumber (l : Bool) : List ℕ :=
  bif l then [0, 1, 0, 2, 1, 2, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 2, 1,
    0, 0, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
  else [1, 2, 0, 2, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 2, 1,
    0, 1, 2, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

/-- The number of a segment's arc. -/
def arcOf (l : Bool) (e : Fin (Lattice.segments (places l) (others l)).length) : ℕ :=
  (arcNumber l).getD e 3

/-- Segments of a side on one arc in the disc have one number. -/
theorem arcOf_eq_of_sameArc {l : Bool} {e f : Fin (Lattice.segments (places l) (others l)).length}
    (h : SameArc (side l) disc e f) : arcOf l e = arcOf l f := by
  have hnext : ∀ (l : Bool) (e f : Fin (Lattice.segments (places l) (others l)).length),
      Inside (Lattice.seg _ _ e) → Inside (Lattice.seg _ _ f) →
        (Lattice.seg _ _ f).1 = (Lattice.seg _ _ e).2 → arcOf l f = arcOf l e := by
    decide +kernel
  induction h with
  | refl => rfl
  | @tail x y _ hxy ih =>
    obtain ⟨hx, hy, hh⟩ := hxy
    rcases hh with hh | hh
    · exact ih.trans
        (hnext l x y ((inDisc_iff x).1 hx) ((inDisc_iff y).1 hy) (intPoint_injective hh)).symm
    · exact ih.trans
        (hnext l y x ((inDisc_iff y).1 hy) ((inDisc_iff x).1 hx) (intPoint_injective hh))

/-- **A side of the move is three arcs with three crossings, no two of the same arcs.** -/
theorem isMoveShape_side (l : Bool) : IsMoveShape (side l) disc 0 3 3 := by
  set n := (Lattice.segments (places l) (others l)).length
  set g := Lattice.seg (places l) (others l)
  have hin : ∀ e : Fin n, InDisc (side l) disc e ↔ Inside (g e) := fun e => inDisc_iff e
  have facts : (∀ e : Fin n, Inside (g e) → (∀ f, (g f).2 = (g e).1 → ¬Inside (g f)) →
        (e : ℕ) = 18 ∨ (e : ℕ) = 19 ∨ (e : ℕ) = 20) ∧
      (∀ i : Fin 3, 18 + (i : ℕ) < n ∧ ∀ e : Fin n, (e : ℕ) = 18 + i →
        Inside (g e) ∧ ∀ f, (g f).2 = (g e).1 → ¬Inside (g f)) ∧
      (∀ e : Fin n, Inside (g e) → (e : ℕ) = 18 ∨ (e : ℕ) = 19 ∨ (e : ℕ) = 20 ∨
        ∃ f, Inside (g f) ∧ (g f).2 = (g e).1 ∧
          (8 * (g f).1.2 + (g f).1.1 + 100).toNat < (8 * (g e).1.2 + (g e).1.1 + 100).toNat) ∧
      (∀ c : Fin (places l).length,
        arcOf l (Lattice.strandIndex _ _ (c, true)) ≠
          arcOf l (Lattice.strandIndex _ _ (c, false))) ∧
      ∀ c c' : Fin (places l).length,
        (arcOf l (Lattice.strandIndex _ _ (c, true)) =
            arcOf l (Lattice.strandIndex _ _ (c', true)) ∧
          arcOf l (Lattice.strandIndex _ _ (c, false)) =
            arcOf l (Lattice.strandIndex _ _ (c', false)) ∨
        arcOf l (Lattice.strandIndex _ _ (c, true)) =
            arcOf l (Lattice.strandIndex _ _ (c', false)) ∧
          arcOf l (Lattice.strandIndex _ _ (c, false)) =
            arcOf l (Lattice.strandIndex _ _ (c', true))) → c = c' := by
    subst n g
    cases l <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hent, hentry, hback, hcross, hpair⟩ := facts
  refine ⟨(by cases l <;> rfl), ?_, ?_, fun _ c _ h => hcross c (arcOf_eq_of_sameArc h),
    fun _ c c' _ _ h => hpair c c' (h.imp
      (fun h => ⟨arcOf_eq_of_sameArc h.1, arcOf_eq_of_sameArc h.2⟩)
      fun h => ⟨arcOf_eq_of_sameArc h.1, arcOf_eq_of_sameArc h.2⟩)⟩
  · obtain ⟨h₀, k₀⟩ := hentry 0
    obtain ⟨h₁, k₁⟩ := hentry 1
    obtain ⟨h₂, k₂⟩ := hentry 2
    obtain ⟨a₀, b₀⟩ := k₀ ⟨18, h₀⟩ rfl
    obtain ⟨a₁, b₁⟩ := k₁ ⟨19, h₁⟩ rfl
    obtain ⟨a₂, b₂⟩ := k₂ ⟨20, h₂⟩ rfl
    refine Set.ncard_eq_three.2 ⟨⟨18, h₀⟩, ⟨19, h₁⟩, ⟨20, h₂⟩, by simp, by simp, by simp, ?_⟩
    ext e
    refine ⟨fun ⟨he, hp⟩ => ?_, ?_⟩
    · have := hent e ((hin e).1 he) fun f hf hI => hp f (congrArg intPoint hf) ((hin f).2 hI)
      simpa [Fin.ext_iff] using this
    · rintro (rfl | rfl | rfl)
      · exact ⟨(hin _).2 a₀, fun f hf => mt (hin f).1 (b₀ f (intPoint_injective hf))⟩
      · exact ⟨(hin _).2 a₁, fun f hf => mt (hin f).1 (b₁ f (intPoint_injective hf))⟩
      · exact ⟨(hin _).2 a₂, fun f hf => mt (hin f).1 (b₂ f (intPoint_injective hf))⟩
  · intro e he
    replace he := (hin e).1 he
    induction hk : (8 * (g e).1.2 + (g e).1.1 + 100).toNat using Nat.strong_induction_on
      generalizing e with
    | _ k ih =>
      obtain h | h | h | ⟨f, hf, hfe, hlt⟩ := hback e he
      iterate 3
        refine ⟨e, ⟨(hin e).2 he, fun f hf => mt (hin f).1 ?_⟩, .refl⟩
        obtain ⟨-, b⟩ := (hentry ⟨(e : ℕ) - 18, by omega⟩).2 e (by simp; omega)
        exact b f (intPoint_injective hf)
      obtain ⟨x, hx, hxf⟩ := ih _ (hk ▸ hlt) f hf rfl
      exact ⟨x, hx, hxf.tail ⟨(hin f).2 hf, (hin e).2 he, .inl (congrArg intPoint hfe.symm)⟩⟩

end FloerLinks.ThirdMove
