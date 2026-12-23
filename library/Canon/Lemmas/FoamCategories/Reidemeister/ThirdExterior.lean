/-
A third move closed up outside its disc through three more crossings.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.GluedColours
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedCopies

/-!
# The mirrored third move

The five crossings of a third move in its disc are closed up outside through three more crossings,
which mirror the first three.  Every coloured corner of the first side of the move, in whatever
diagram, has a copy in this one: its pigments run through the disc and back through the mirror.

* `FloerLinks.ThirdMove.crossedPlaced`: the diagram.
* `FloerLinks.ThirdMove.wayBack_eq`: pigments are the same along a way through a picture.
* `FloerLinks.ThirdMove.fitsJoints_inside`: pigments in the disc of a diagram with the move.
* `FloerLinks.ThirdMove.exists_crossed_copy`: **copies of all coloured corners.**
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram FoamCat FloerLinks.Sweep FloerLinks.Locality
open KhovanovStudies.LasagnaBraid GlFoam.BraidModel

noncomputable section

namespace FloerLinks.Lattice

variable {B : List (ℤ × ℤ)} {L : List ((ℤ × ℤ) × ℤ × ℤ)} {pos : Fin B.length → Bool}
  {h : IsPicture B L} {N : ℕ}

/-- A segment beyond the diagonals is one of the others. -/
theorem seg_eq_getElem {i : ℕ} (hi : i < L.length) (e : Fin (segments B L).length)
    (he : (e : ℕ) = 2 * B.length + i) : seg B L e = L[i] := by
  show (segments B L)[(e : ℕ)] = L[i]
  unfold segments
  rw [List.getElem_append_right (by rw [length_flatMap_diagonals]; omega)]
  simp only [length_flatMap_diagonals, he, Nat.add_sub_cancel_left]

/-- The segments in no crossing are those that are no diagonals. -/
theorem forall_isPlain_diagram {P : (ℤ × ℤ) × ℤ × ℤ → Prop} :
    (∀ e, (diagram B L pos h).IsPlain e → P (seg B L e)) ↔ ∀ s ∈ L, P s := by
  have hlen : (segments B L).length = 2 * B.length + L.length := by
    rw [segments, List.length_append, length_flatMap_diagonals]
  constructor
  · intro hP s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    let e : Fin (segments B L).length := ⟨2 * B.length + i, by omega⟩
    rw [← seg_eq_getElem hi e rfl]
    refine hP e fun c => ?_
    have key : ∀ b, strandIndex B L (c, b) ≠ e := fun b q => by
      have q := congrArg Fin.val q
      have hc : (c : ℕ) < B.length := c.isLt
      cases b <;> simp only [strandIndex, cond_true, cond_false, e] at q <;> omega
    exact ⟨key _, key _⟩
  · intro hP e he
    by_cases hge : 2 * B.length ≤ (e : ℕ)
    · have hlt : (e : ℕ) < (segments B L).length := e.isLt
      have hi : (e : ℕ) - 2 * B.length < L.length := by omega
      rw [seg_eq_getElem hi e (by omega)]
      exact hP _ (List.getElem_mem _)
    · exfalso
      have hc : (e : ℕ) / 2 < B.length := by omega
      obtain ⟨h₁, h₂⟩ := he ⟨(e : ℕ) / 2, hc⟩
      obtain ⟨b, hb⟩ : ∃ b, strandIndex B L (⟨(e : ℕ) / 2, hc⟩, b) = e := by
        rcases Nat.mod_two_eq_zero_or_one e with q | q
        exacts [⟨true, Fin.ext (by simp only [strandIndex, cond_true]; omega)⟩,
          ⟨false, Fin.ext (by simp only [strandIndex, cond_false]; omega)⟩]
      rcases Bool.eq_or_eq_not b (pos ⟨(e : ℕ) / 2, hc⟩) with rfl | rfl
      exacts [h₁ hb, h₂ hb]

/-- **Pigments that fit a resolution of a picture**, given at lattice points. -/
theorem fitsJoints_diagram {r : (diagram B L pos h).State} {v : ℝ × ℝ → Fin N}
    {u : ℤ × ℤ → Fin N} (hu : ∀ z, v (intPoint z) = u z) : FitsJoints r v ↔
      (∀ s ∈ L, u s.2 = u s.1) ∧ ∀ c : Fin B.length, let a := fun k => u (innerNode (B.get c) k)
        ((r c : ℕ) = 1 → a 0 ≠ a 1) ∧
          (a 2 = a 1 ∧ a 3 = a 0 ∨ (r c : ℕ) = 1 ∧ a 2 = a 0 ∧ a 3 = a 1) := by
  have node : ∀ c k, v ((diagram B L pos h).node c k) = u (innerNode (B.get c) k) := fun c k => by
    rw [node_diagram, hu]
  rw [← forall_isPlain_diagram (pos := pos) (h := h) (P := fun s => u s.2 = u s.1)]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun e he => ?_, fun c => ⟨fun hc => ?_, ?_⟩⟩
    · rw [← hu, ← hu]
      exact h₁ e he
    · have := h₂ c hc
      rwa [node, node] at this
    · have := h₃ c
      rwa [node, node, node, node] at this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun e he => ?_, fun c hc => ?_, fun c => ?_⟩
    · have := h₁ e he
      rwa [← hu, ← hu] at this
    · rw [node, node]
      exact (h₂ c).1 hc
    · rw [node, node, node, node]
      exact (h₂ c).2

end FloerLinks.Lattice

namespace FloerLinks.ThirdMove

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

set_option maxSynthPendingDepth 3

/-- The squares: three outside the disc, then the five inside. -/
def crossedPlaces : List (ℤ × ℤ) := (0, 30) :: (4, 35) :: (0, 40) :: allPlaces

/-- The segments that are no diagonals: those of the ambient diagram in the disc, then those
outside. -/
def crossedLinks : List ((ℤ × ℤ) × ℤ × ℤ) :=
  links.take 13 ++
    [((-1, 24), (0, 30)), ((4, 25), (4, 30)), ((9, 24), (8, 35)), ((4, 34), (4, 35)),
      ((0, 34), (0, 40)), ((4, 39), (4, 40)), ((8, 39), (20, 39)), ((20, 39), (20, 0)),
      ((20, 0), (9, 0)), ((4, 44), (4, 47)), ((4, 47), (24, 47)), ((24, 47), (24, -5)),
      ((24, -5), (4, -5)), ((4, -5), (4, -1)), ((0, 44), (0, 50)), ((0, 50), (28, 50)),
      ((28, 50), (28, -9)), ((28, -9), (-1, -9)), ((-1, -9), (-1, 0))]

/-- The picture is one. -/
theorem isPicture_crossed : Lattice.IsPicture crossedPlaces crossedLinks :=
  Lattice.isPicture_of_quickPicture (by decide +kernel)

/-- The five crossings in the disc, closed up outside through three more. -/
abbrev crossed : DrawnDiagram :=
  Lattice.diagram crossedPlaces crossedLinks (fun c => decide ((c : ℕ) < 7)) isPicture_crossed

/-- It fits the disc, with three crossings outside. -/
theorem fitsDisc_crossed : FitsDisc crossed disc 3 := by
  have key : (∀ e, Inside (Lattice.seg crossedPlaces crossedLinks e) ∨
        Beyond (Lattice.seg crossedPlaces crossedLinks e)) ∧
      (∀ c : Fin crossedPlaces.length, (c : ℕ) < 3 →
        ∀ z ∈ Lattice.square (crossedPlaces.get c), 30 ≤ z.2) ∧
      ∀ x : Fin crossedPlaces.length × Bool, 3 ≤ (x.1 : ℕ) →
        Inside (Lattice.seg _ crossedLinks (Lattice.strandIndex _ _ x)) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hseg, hout, hin⟩ := key
  refine ⟨by decide, fun e => (hseg e).imp (inDisc_iff e).2 segment_beyond, fun c hc => ?_,
    fun c hc => ⟨(inDisc_iff _).2 (hin _ hc), (inDisc_iff _).2 (hin _ hc)⟩⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hi⟩ => ?_
  have hq := interior_subset hi
  have hy : (30 : ℝ) ≤ x.2 := by
    refine convexHull_min (t := {z : ℝ × ℝ | 30 ≤ z.2}) ?_
      (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 30) hx
    refine (Lattice.ends_eq isPicture_crossed c _).trans_subset ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (Int.cast_le (R := ℝ)).2 (hout c hc z hz)
  simp only [disc, roundDisc, Set.mem_ofPred_eq] at hq
  nlinarith [sq_nonneg (x.1 - 4)]

/-- It is the ambient diagram in the disc. -/
theorem sameInside_crossed : SameInside ambient crossed disc 0 3 := by
  have key : (∀ e, Inside (Lattice.seg allPlaces links e) →
        ∃ f, Inside (Lattice.seg crossedPlaces crossedLinks f) ∧
          Lattice.seg crossedPlaces crossedLinks f = Lattice.seg allPlaces links e) ∧
      (∀ e, Inside (Lattice.seg crossedPlaces crossedLinks e) →
        ∃ f, Inside (Lattice.seg allPlaces links f) ∧
          Lattice.seg allPlaces links f = Lattice.seg crossedPlaces crossedLinks e) ∧
      ∀ (c : Fin allPlaces.length) (c' : Fin crossedPlaces.length) (b : Bool),
        (c : ℕ) + 3 = c' → Lattice.seg allPlaces links (Lattice.strandIndex _ _ (c, b)) =
          Lattice.seg crossedPlaces crossedLinks (Lattice.strandIndex _ _ (c', b)) := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := key
  refine ⟨?_, rfl, fun c c' _ hc => ?_⟩
  · ext x
    constructor <;> rintro ⟨e, he, rfl⟩
    · obtain ⟨f, hf, hfe⟩ := h₁ e ((inDisc_iff e).1 he)
      exact ⟨f, (inDisc_iff f).2 hf,
        (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
    · obtain ⟨f, hf, hfe⟩ := h₂ e ((inDisc_iff e).1 he)
      exact ⟨f, (inDisc_iff f).2 hf,
        (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
  · have hd : decide ((c : ℕ) < 4) = decide ((c' : ℕ) < 7) := decide_eq_decide.2 (by omega)
    have o : Lattice.seg _ _ (ambient.overEdge c) = Lattice.seg _ _ (crossed.overEdge c') :=
      (h₃ c c' _ hc).trans (congrArg (fun b => Lattice.seg crossedPlaces crossedLinks
        (Lattice.strandIndex _ _ (c', b))) hd)
    have u : Lattice.seg _ _ (ambient.underEdge c) = Lattice.seg _ _ (crossed.underEdge c') :=
      (h₃ c c' _ hc).trans (congrArg (fun b => Lattice.seg crossedPlaces crossedLinks
        (Lattice.strandIndex _ _ (c', !b))) hd)
    exact ⟨congrArg (fun s => intPoint s.1) o, congrArg (fun s => intPoint s.2) o,
      congrArg (fun s => intPoint s.1) u, congrArg (fun s => intPoint s.2) u⟩

/-- **The five crossings in the disc, with three outside.** -/
def crossedPlaced : Placed where
  E := crossed
  m := 3
  uncoloured _ := rfl
  inside := sameInside_crossed
  fits := fitsDisc_crossed

/-- The passages in a resolution of a picture: along the segments in no crossing, and through the
smoothed crossings. -/
def passages {n : ℕ} (B : Fin n → ℤ × ℤ) (L : List ((ℤ × ℤ) × ℤ × ℤ)) (f : Fin n → ℕ) :
    List ((ℤ × ℤ) × ℤ × ℤ) :=
  L ++ (List.finRange n).flatMap fun c =>
    let a := Lattice.innerNode (B c)
    if f c = 0 then [(a 1, a 2), (a 0, a 3)] else []

/-- Pigments are the same along the passages if they are along the segments and at the smoothed
crossings. -/
theorem eq_of_passage {α : Type*} {u : ℤ × ℤ → α} {n : ℕ} {B : Fin n → ℤ × ℤ}
    {L : List ((ℤ × ℤ) × ℤ × ℤ)} {f : Fin n → ℕ} (h₁ : ∀ t ∈ L, u t.2 = u t.1)
    (h₂ : ∀ c, f c = 0 → let a := fun k => u (Lattice.innerNode (B c) k)
      a 2 = a 1 ∧ a 3 = a 0) : ∀ t ∈ passages B L f, u t.2 = u t.1 := by
  intro t ht
  obtain ht | ht := List.mem_append.1 ht
  · exact h₁ t ht
  · obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 ht
    split_ifs at hc with h₀
    · obtain rfl | rfl := by simpa using hc
      exacts [(h₂ c h₀).1, (h₂ c h₀).2]
    · exact absurd hc List.not_mem_nil

/-- The way back along some passages, until one of some points. -/
def wayBack (S : List ((ℤ × ℤ) × ℤ × ℤ)) (A : List (ℤ × ℤ)) : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, z => z
  | n + 1, z => if z ∈ A then z else
    match S.find? fun t => decide (t.2 = z) with
    | some t => wayBack S A n t.1
    | none => z

/-- Pigments that are the same along some passages are the same along the way back. -/
theorem wayBack_eq {α : Type*} {u : ℤ × ℤ → α} {S : List ((ℤ × ℤ) × ℤ × ℤ)}
    (h : ∀ t ∈ S, u t.2 = u t.1) (A : List (ℤ × ℤ)) (n : ℕ) (z : ℤ × ℤ) :
    u (wayBack S A n z) = u z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    unfold wayBack
    split_ifs
    · rfl
    · cases e : S.find? fun t => decide (t.2 = z) with
      | none => rfl
      | some t =>
        have := List.find?_some e
        rw [ih, ← of_decide_eq_true this, h t (List.mem_of_find?_eq_some e)]

variable {N : ℕ} {P : Placed} {r : P.E.State} {v : ℝ × ℝ → Fin N}

/-- Pigments that fit, at the segments and the crossings in the disc. -/
theorem fitsJoints_inside (h : FitsJoints r v) :
    (∀ t ∈ links.take 13, v (intPoint t.2) = v (intPoint t.1)) ∧
      ∀ c, let a := fun k => v (intPoint (Lattice.innerNode (origin c) k))
        ((r (P.split (.inr c)) : ℕ) = 1 → a 0 ≠ a 1) ∧
          (a 2 = a 1 ∧ a 3 = a 0 ∨ (r (P.split (.inr c)) : ℕ) = 1 ∧ a 2 = a 0 ∧ a 3 = a 1) := by
  constructor
  · intro t ht
    obtain ⟨n, rfl⟩ := (show ∀ t ∈ links.take 13, ∃ n : Fin 13, links.getD n (0, 0) = t by
      decide +kernel) t ht
    obtain ⟨e, he, -, h₁, h₂⟩ := exists_link P.inside P.fits n
    rw [← h₁, ← h₂]
    exact h.plain e he
  · intro c
    simp only [← (node_inside P.inside c).1]
    exact ⟨h.ne _, h.cross _⟩

/-- The strand of a joint of the crossed diagram, from the left. -/
def strandOf (z : ℤ × ℤ) : Fin 3 :=
  if z.1 ∈ [4, 24] then 1 else if z.1 ∈ [8, 9, 20] then 2 else 0

/-- The joint in the disc that mirrors one outside. -/
def mirror (z : ℤ × ℤ) : ℤ × ℤ :=
  if InLattice z then z else if z.1 ≤ 8 ∧ 30 ≤ z.2 ∧ z.2 ≤ 44 then (z.1, 44 - z.2)
  else ![(-1, 0), (4, -1), (9, 0)] (strandOf z)

/-- The choices outside that mirror those at a corner. -/
def mirrorChoice (x : BraidCorner) : Fin crossedPlaced.m → Fin 2 :=
  fun i : Fin 3 => x.mask i.rev

/-- The pigments in the disc, mirrored outside. -/
def mirrored (v : ℝ × ℝ → Fin N) : ℝ × ℝ → Fin N :=
  Function.extend intPoint (fun z => v (intPoint (mirror z))) v

/-- The choices at the five crossings in the disc. -/
theorem val_inner (o : Fin P.m → Fin 2) (x : BraidCorner) (c : Fin 5) :
    (placedState P true o x (P.split (.inr c)) : ℕ) =
      (![x.mask 0, x.mask 1, x.mask 2, 0, 0] : Fin 5 → Fin 2) c := by
  rw [(val_placedState P true o x).2, ← x.choice_lowerThree]
  rfl

/-- Crossings can be read from above. -/
theorem cross_symm {α : Type*} {a b c d : α} {p : Prop} (h₁ : p → d ≠ c)
    (h₂ : b = c ∧ a = d ∨ p ∧ b = d ∧ a = c) :
    (p → a ≠ b) ∧ (c = b ∧ d = a ∨ p ∧ c = a ∧ d = b) := by
  obtain ⟨rfl, rfl⟩ | ⟨hp, rfl, rfl⟩ := h₂
  exacts [⟨h₁, .inl ⟨rfl, rfl⟩⟩, ⟨fun q => (h₁ q).symm, .inr ⟨hp, rfl, rfl⟩⟩]

/-- **The mirrored pigments fit** the corner with the mirrored choices. -/
theorem fitsJoints_mirrored {x : BraidCorner} {o : Fin P.m → Fin 2}
    (h : FitsJoints (placedState P true o x) v) :
    FitsJoints (placedState crossedPlaced true (mirrorChoice x) x) (mirrored v) := by
  have table : (∀ t ∈ crossedLinks,
      wayBack (passages origin (links.take 13) ![1, 1, 1, 0, 0]) [] 20 (mirror t.2) =
        wayBack (passages origin (links.take 13) ![1, 1, 1, 0, 0]) [] 20 (mirror t.1)) ∧
      (∀ i : Fin 3, let a := Lattice.innerNode (crossedPlaces.getD i 0)
        let b := Lattice.innerNode (origin (lowerThree i.rev))
        mirror (a 0) = b 3 ∧ mirror (a 1) = b 2 ∧ mirror (a 2) = b 1 ∧ mirror (a 3) = b 0) ∧
      ∀ i : Fin 5, let a := Lattice.innerNode (crossedPlaces.getD (3 + i) 0)
        let b := Lattice.innerNode (origin i)
        mirror (a 0) = b 0 ∧ mirror (a 1) = b 1 ∧ mirror (a 2) = b 2 ∧ mirror (a 3) = b 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hl, ho, hi⟩ := table
  obtain ⟨h₁, h₂⟩ := fitsJoints_inside h
  have key := Lattice.fitsJoints_diagram (h := isPicture_crossed) (v := mirrored v)
    (r := placedState crossedPlaced true (mirrorChoice x) x)
    (u := fun z => v (intPoint (mirror z))) fun z => intPoint_injective.extend_apply _ _ _
  refine key.2 ⟨fun t ht => ?_, fun c => ?_⟩
  · have smooth := eq_of_passage (u := v ∘ intPoint) (B := origin) (f := ![1, 1, 1, 0, 0]) h₁
      fun c hc => (h₂ c).2.resolve_right fun q => ?_
    · exact (wayBack_eq smooth [] 20 _).symm.trans
        ((congrArg (v ∘ intPoint) (hl t ht)).trans (wayBack_eq smooth [] 20 _))
    · have := q.1.symm.trans (val_inner o x c)
      fin_cases c <;> simp at hc this
  · have hget : ∀ i : Fin crossedPlaces.length, crossedPlaces.get i = crossedPlaces.getD i 0 :=
      fun i => (List.getD_eq_getElem _ _ i.2).symm
    dsimp only
    rw [hget]
    obtain ⟨c | c, rfl⟩ := crossedPlaced.split.surjective c
    · obtain ⟨e₀, e₁, e₂, e₃⟩ := ho c
      have hc : (placedState crossedPlaced true (mirrorChoice x) x
          (crossedPlaced.split (.inl c)) : ℕ) =
            placedState P true o x (P.split (.inr (lowerThree (Fin.rev (n := 3) c)))) :=
        ((val_placedState crossedPlaced true _ x).1 c).trans
          (((val_placedState P true o x).2 _).trans
            (congrArg Fin.val (x.choice_apply lowerThree _))).symm
      have := h₂ (lowerThree (Fin.rev (n := 3) c))
      rw [← hc] at this
      dsimp only at this
      rw [← e₀, ← e₁, ← e₂, ← e₃] at this
      exact cross_symm this.1 this.2
    · obtain ⟨e₀, e₁, e₂, e₃⟩ := hi c
      have hc : (placedState crossedPlaced true (mirrorChoice x) x
          (crossedPlaced.split (.inr c)) : ℕ) = placedState P true o x (P.split (.inr c)) := by
        rw [val_inner, val_inner]
      have := h₂ c
      rw [← hc] at this
      dsimp only at this
      rw [← e₀, ← e₁, ← e₂, ← e₃] at this
      exact this

/-- **Every coloured corner has a copy in the crossed diagram**, over the mirrored choices. -/
theorem exists_crossed_copy (hN : 0 < N) {x : BraidCorner} {o : Fin P.m → Fin 2}
    (γ : {γ // γ ∈ (P.E.resolution (placedState P true o x)).colourings N}) :
    ∃ γ' : {γ // γ ∈ (crossedPlaced.E.resolution
      (placedState crossedPlaced true (mirrorChoice x) x)).colourings N},
      SameInnerColours disc γ.1 γ'.1 := by
  obtain ⟨v, hv, e⟩ := exists_jointPigments hN P.uncoloured ⟨_, γ⟩
  obtain ⟨⟨_, γ'⟩, rfl, h'⟩ := (fitsJoints_mirrored hv).exists_coloured crossedPlaced.uncoloured
  refine ⟨γ', (isInnerCopy_of_joints convex_disc nonempty_interior_disc P.uncoloured
    crossedPlaced.uncoloured (sameInside_placed P crossedPlaced) P.fits crossedPlaced.fits e h'
    (innerState_placedState P crossedPlaced true o _ x) fun e he => ?_).2⟩
  obtain ⟨f, hf, ht, hh⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside) he
  have inner : ∀ {z}, InLattice z → v (intPoint z) = mirrored v (intPoint z) := fun hz => by
    rw [mirrored, intPoint_injective.extend_apply, mirror, if_pos hz]
  obtain ⟨h₁, h₂⟩ := (inDisc_iff f).1 hf
  rw [ht, hh]
  exact ⟨inner h₁, inner h₂⟩

end FloerLinks.ThirdMove

end
