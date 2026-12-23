/-
Movies of plane diagrams and movies of codes, read backwards.
-/
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Published2.ReversedMovie

/-!
# Movies read backwards

A movie is a sequence of plane diagrams in the proofs, and officially a sequence of codes, shown by
frames, which are plane diagrams with the codes placed on them.  A step of the one and a step of the
other describe the same change when they are of one kind and agree on the components that belong
together.  Then the two steps read backwards describe the same change too, and so do two movies read
backwards.

## Main definitions

* `Published2.Links.PlaneMovie.IsStepOf F G st s`: a step of plane diagrams and an official step
  describe the same change between two frames.
* `Published2.Links.PlaneMovie.IsMovieOf M m`: a movie of plane diagrams and an official movie
  describe the same changes.

## Main results

* `Published2.Links.PlaneMovie.isStepOf_reverse_iff`: the steps read backwards.
* `Published2.Links.PlaneMovie.isMovieOf_reverse_iff`: the movies read backwards.
-/

open Diagram Knot

namespace Published2.Links.PlaneMovie

variable {X Y Z : Σ P : PD, P.Orientation}

/-! ### Steps -/

/-- The kinds that an official step may have when it describes the same change as a step of plane
diagrams: a chain of moves is described by an isotopy of the plane or by a Reidemeister move. -/
def kinds : {U V : PlaneLevel} → PlaneStep U V → Set MoveKind
  | _, _, .chain _ => {.isotopy, .reidemeister}
  | _, _, .birth .. => {.birth}
  | _, _, .death .. => {.death}
  | _, _, .saddle .. => {.saddle}

/-- An official step joins a component of its first frame to a component of its second frame if it
relates a dart or a free loop on the first component to one on the second. -/
def Joins (F : Frame X) (G : Frame Y) (s : MovieStep X Y) (i : Fin F.n) (j : Fin G.n) : Prop :=
  (∃ d d', s.dart d d' ∧ F.comp d = i ∧ G.comp d' = j) ∨
    (∃ l l', s.loop l l' ∧ (F.loop l : Fin F.n) = i ∧ (G.loop l' : Fin G.n) = j) ∨
    (∃ l d', s.loopDart l d' ∧ (F.loop l : Fin F.n) = i ∧ G.comp d' = j) ∨
    ∃ d l', s.dartLoop d l' ∧ F.comp d = i ∧ (G.loop l' : Fin G.n) = j

/-- A step between the plane diagrams of two frames and an official step between the codes of the
frames **describe the same change**: they are of one kind, and every dart and free loop stays on
components that belong together in the step of plane diagrams. -/
def IsStepOf (F : Frame X) (G : Frame Y)
    (st : PlaneStep ⟨F.n, F.diagram⟩ ⟨G.n, G.diagram⟩) (s : MovieStep X Y) : Prop :=
  s.kind ∈ kinds st ∧ ∀ i j, Joins F G s i j → st.Rel i j

/-- An official step read backwards joins the components that the step joins. -/
theorem joins_step {F : Frame X} {G : Frame Y} {s : MovieStep X Y} {i : Fin F.n} {j : Fin G.n} :
    Joins G F (ReversedMovie.step s) j i ↔ Joins F G s i j := by
  unfold Joins
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ (or_comm.trans (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩))) <;>
    exact fun ⟨a, b, h, h₁, h₂⟩ => ⟨b, a, h, h₂, h₁⟩

/-- A step of plane diagrams read backwards has the kind of the official step read backwards. -/
theorem kind_step_mem_kinds {U V : PlaneLevel} {st : PlaneStep U V} {s : MovieStep X Y} :
    (ReversedMovie.step s).kind ∈ kinds st.reverse ↔ s.kind ∈ kinds st := by
  obtain ⟨k, r⟩ := s
  cases st <;> cases k <;>
    simp [kinds, PlaneStep.reverse, ReversedMovie.step, MovieStep.kind]

/-- **Steps read backwards.**  A step of plane diagrams and an official step describe the same
change exactly when the two steps read backwards do. -/
theorem isStepOf_reverse_iff {F : Frame X} {G : Frame Y}
    {st : PlaneStep ⟨F.n, F.diagram⟩ ⟨G.n, G.diagram⟩} {s : MovieStep X Y} :
    IsStepOf G F st.reverse (ReversedMovie.step s) ↔ IsStepOf F G st s :=
  and_congr kind_step_mem_kinds (forall_comm.trans (forall_congr' fun i => forall_congr'
    fun j => imp_congr joins_step (st.rel_reverse j i)))

/-! ### Movies -/

/-- The steps of a movie of plane diagrams, in their order. -/
def stepList (M : PlaneMovie) : List (Σ U V : PlaneLevel, PlaneStep U V) :=
  List.ofFn fun i => ⟨M.level i.castSucc, M.level i.succ, M.step i⟩

/-- The steps `l` of plane diagrams and the steps of the official movie `m` describe the same
changes, one after the other, for a sequence of frames from `F` to `G`. -/
inductive Shows : {X Y : Σ P : PD, P.Orientation} → Frame X →
    List (Σ U V : PlaneLevel, PlaneStep U V) → Movie X Y → Frame Y → Prop
  /-- A movie without steps has one frame. -/
  | nil {X : Σ P : PD, P.Orientation} (F : Frame X) : Shows F [] (Movie.nil X) F
  /-- The last steps describe the same change, and so do the steps before them. -/
  | snoc {X Y Z : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y} {H : Frame Z}
      {l : List (Σ U V : PlaneLevel, PlaneStep U V)} {m : Movie X Y}
      {st : PlaneStep ⟨G.n, G.diagram⟩ ⟨H.n, H.diagram⟩} {s : MovieStep Y Z}
      (h : Shows F l m G) (hs : IsStepOf G H st s) : Shows F (l ++ [⟨_, _, st⟩]) (m.snoc s) H

/-- A movie of plane diagrams and an official movie **describe the same changes**: there are frames
of the codes of the official movie whose diagrams are the levels of the other movie, and every step
describes the same change as the step in its place. -/
def IsMovieOf (M : PlaneMovie) (m : Movie X Y) : Prop :=
  ∃ (F : Frame X) (G : Frame Y), M.level 0 = ⟨F.n, F.diagram⟩ ∧
    M.level (Fin.last M.length) = ⟨G.n, G.diagram⟩ ∧ Shows F (stepList M) m G

/-- A step of plane diagrams, with its two levels, read backwards. -/
def reversed (x : Σ U V : PlaneLevel, PlaneStep U V) : Σ U V : PlaneLevel, PlaneStep U V :=
  ⟨x.2.1, x.1, x.2.2.reverse⟩

/-- The steps of a movie of plane diagrams read backwards are its steps read backwards, in the
opposite order. -/
theorem stepList_reverse (M : PlaneMovie) :
    stepList M.reverse = ((stepList M).map reversed).reverse := by
  have hc : ∀ {a a' b b' : Fin (M.length + 1)} (ha : a = a') (hb : b = b')
      (st : PlaneStep (M.level a) (M.level b)),
      (⟨M.level a', M.level b', M.stepCast ha hb st⟩ : Σ U V : PlaneLevel, PlaneStep U V) =
        ⟨M.level a, M.level b, st⟩ := by
    rintro a _ b _ rfl rfl st
    rfl
  refine List.ext_getElem (by simp [stepList]) fun k h₁ h₂ => ?_
  simp only [stepList, List.getElem_reverse, List.getElem_map, List.getElem_ofFn]
  refine (hc _ _ _).trans (congrArg (fun i : Fin M.length =>
    reversed ⟨M.level i.castSucc, M.level i.succ, M.step i⟩) (Fin.ext ?_))
  have e : ((stepList M).map reversed).length = M.length := by simp [stepList]
  change M.length - (k + 1) = ((stepList M).map reversed).length - 1 - k
  rw [e, Nat.sub_sub, Nat.add_comm]

/-- A step that comes before all others. -/
theorem Shows.cons {F : Frame X} {G : Frame Y} {H : Frame Z}
    {l : List (Σ U V : PlaneLevel, PlaneStep U V)} {m : Movie Y Z}
    {st : PlaneStep ⟨F.n, F.diagram⟩ ⟨G.n, G.diagram⟩} {s : MovieStep X Y}
    (hs : IsStepOf F G st s) (h : Shows G l m H) :
    Shows F (⟨_, _, st⟩ :: l) (@Quiver.Path.comp _ movieQuiver _ _ _ ((Movie.nil X).snoc s) m)
      H := by
  induction h with
  | nil G => exact .snoc (.nil F) hs
  | snoc h hs' ih => exact .snoc (ih hs) hs'

/-- The steps of two movies that describe the same changes do so when they are read backwards. -/
theorem Shows.reverse {F : Frame X} {G : Frame Y} {l : List (Σ U V : PlaneLevel, PlaneStep U V)}
    {m : Movie X Y} (h : Shows F l m G) :
    Shows G (l.map reversed).reverse (ReversedMovie.movie m) F := by
  induction h with
  | nil F => exact .nil F
  | snoc h hs ih =>
    rw [List.map_append, List.reverse_append]
    exact .cons (isStepOf_reverse_iff.2 hs) ih

/-- **Movies read backwards.**  A movie of plane diagrams and an official movie describe the same
changes exactly when the two movies read backwards do. -/
theorem isMovieOf_reverse_iff {M : PlaneMovie} {m : Movie X Y} :
    IsMovieOf M.reverse (ReversedMovie.movie m) ↔ IsMovieOf M m := by
  have key : ∀ {X Y} {M : PlaneMovie} {m : Movie X Y}, IsMovieOf M m →
      IsMovieOf M.reverse (ReversedMovie.movie m) := fun {X Y M m} ⟨F, G, h₀, h₁, h⟩ =>
    ⟨G, F, M.level_reverse_zero.trans h₁, M.level_reverse_last.trans h₀,
      stepList_reverse M ▸ h.reverse⟩
  refine ⟨fun h => ?_, key⟩
  obtain ⟨F, G, h₀, h₁, h⟩ := key h
  have hs : stepList M.reverse.reverse = stepList M := by
    have e : reversed ∘ reversed = id := funext fun ⟨U, V, st⟩ => by cases st <;> rfl
    rw [stepList_reverse, stepList_reverse, List.map_reverse, List.reverse_reverse, List.map_map, e,
      List.map_id]
  have hm : ReversedMovie.movie (ReversedMovie.movie m) = m :=
    @Quiver.Path.reverse_reverse _ movieQuiver (@Quiver.HasInvolutiveReverse.mk _ movieQuiver
      (@Quiver.HasReverse.mk _ movieQuiver ReversedMovie.step) fun ⟨k, r⟩ => by cases k <;> rfl)
      X Y m
  rw [hs, hm] at h
  refine ⟨F, G, ?_, ?_, h⟩
  · rw [← h₀]
    exact congrArg M.level (Fin.rev_rev 0).symm
  · rw [← h₁]
    exact congrArg M.level (Fin.rev_rev _).symm

end Published2.Links.PlaneMovie
