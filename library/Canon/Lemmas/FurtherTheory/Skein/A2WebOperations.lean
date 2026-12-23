/-
Join, rotation and stitch of A2 webs from the empty word.
-/
import Canon.Lemmas.Skein.Spider.A2.LeadingState

/-!
# Join, rotation and stitch of non-elliptic A2 webs

Two non-elliptic webs side by side are non-elliptic, and so is a non-elliptic web whose first end
is bent over to the last place.  Two joined tripods with one stitch are the non-elliptic web `H`;
with a second stitch they are an arc with a bigon on it.

## Main definitions

* `FurtherTheory.A2Web.joinWeb`, `FurtherTheory.A2Web.rotateWeb`: join and rotation of webs.

## Main results

* `FurtherTheory.A2Web.isNonElliptic_join`, `FurtherTheory.A2Web.isNonElliptic_rotate`.
* `FurtherTheory.A2Web.iso_stitched_twice`: two stitches between two tripods make a bigon.
-/

namespace FurtherTheory.A2Web

open Skein Skein.A2 Skein.A2Layers PresentedBicategory

/-- Two webs from the empty word side by side, the left one below. -/
def joinWeb {s s' : List A2.signature.Colour} (d : A2.signature.Web [] s)
    (d' : A2.signature.Web [] s') : A2.signature.Web [] (s ++ s') :=
  ⟨d.1 ++ PlanarWebSignature.whiskLayers s [] d'.1, d.2.append (by
    have h : A2.signature.IsWeb (s ++ [] ++ []) (s ++ s' ++ [])
        (PlanarWebSignature.whiskLayers s [] d'.1) := IsDiag.whisk _ _ d'.2
    simpa using h)⟩

/-- A web with its first end bent over to the last place. -/
def rotateWeb {x : ℤˣ} {t : List A2.signature.Colour} (d : A2.signature.Web [] (x :: t)) :
    A2.signature.Web [] (t ++ [x]) :=
  ⟨([], .cup (-x), []) :: (PlanarWebSignature.whiskLayers [-x] [x] d.1 ++
      [([], .cap (-x), t ++ [x])]), by
    have h : A2.signature.IsWeb ([-x] ++ [] ++ [x]) ([-x] ++ (x :: t) ++ [x])
        (PlanarWebSignature.whiskLayers [-x] [x] d.1) := IsDiag.whisk _ _ d.2
    refine isDiag_cons_iff.2 ⟨rfl, rfl, rfl, ?_⟩
    refine IsDiag.append (y := [-x] ++ (x :: t) ++ [x]) ?_ ?_
    · simpa [PlanarWebSignature.Piece.cod] using h
    · simp [isDiag_cons_iff, isDiag_nil_iff, PlanarWebSignature.Piece.dom,
        PlanarWebSignature.Piece.cod]⟩

/-- Grown webs side by side are grown. -/
theorem exists_grow_append {π π' : List End} {g g' : List A2Layers.Layer} (h : Grow π g)
    (h' : Grow π' g') : Grow (π ++ π') (g ++ shift π.length g') := by
  induction h' with
  | nil => simpa [shift] using h
  | @step ρ σ l q _ hs hf ih =>
    have hs' := hs.context π []
    rw [List.append_nil, List.append_nil] at hs'
    have := ih.step hs' (fits_append.2 ⟨0, h.fits, hf⟩)
    rwa [List.append_assoc, ← shift_append] at this

/-- The join of non-elliptic webs is non-elliptic. -/
theorem isNonElliptic_join {s s' : List A2.signature.Colour} {d : A2.signature.Web [] s}
    {d' : A2.signature.Web [] s'} (h : IsNonElliptic (Quot.mk _ d))
    (h' : IsNonElliptic (Quot.mk _ d')) : IsNonElliptic (Quot.mk _ (joinWeb d d')) := by
  obtain ⟨π, g, hg, hi⟩ := (isNonElliptic_iff d).1 h
  obtain ⟨π', g', hg', hi'⟩ := (isNonElliptic_iff d').1 h'
  refine (isNonElliptic_iff _).2 ⟨_, _, exists_grow_append hg hg', ?_⟩
  have hd : exec [] (strip d.1) = some (ups s) := exec_strip d.2
  have hl : ups s = letters π :=
    Option.some.inj (hd.symm.trans (hi.exec_eq.trans hg.exec_eq))
  have hlen : (ups s).length = π.length := by simp [hl]
  have hs := hi'.shift (ups s) []
  simp only [List.append_nil] at hs
  show Iso [] (strip (d.1 ++ PlanarWebSignature.whiskLayers s [] d'.1)) _
  rw [strip_append, strip_whiskLayers, ← hlen]
  exact hi.append hd hs

/-- Bending the first end over and then back changes nothing. -/
theorem iso_unrotate {x : Bool} {w : List Bool} {l : List A2Layers.Layer}
    (h : exec [] l = some (x :: w)) :
    Iso [] ((0, .cup x) :: (shift 1 ((0, .cup (!x)) :: (shift 1 l ++ [(0, .cap (!x))])) ++
      [(w.length + 1, .cap x)])) l := by
  have hshift : exec [x, !x, x, !x] (shift 2 l) = some ([x, !x, x] ++ w ++ [x, !x]) := by
    simpa using exec_shift h [x, !x] [x, !x]
  have hp : exec [] ([(0, .cup x), (1, .cup (!x))] ++ shift 2 l) =
      some ([x] ++ (Kind.cap (!x)).dom ++ w ++ (Kind.cap x).dom ++ []) := by
    rw [exec_append]
    simpa [exec_cons, act, Kind.dom, Kind.cod] using hshift
  have e₁ : Iso [] ([(0, .cup x), (1, .cup (!x))] ++ shift 2 l ++
        [(1, .cap (!x)), (w.length + 1, .cap x)])
      ([(0, .cup x), (1, .cup (!x))] ++ shift 2 l ++
        [(w.length + 3, .cap x), (1, .cap (!x))]) := by
    refine Iso.append_left hp ?_
    simpa [Kind.dom, Kind.cod, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Move.exchange [x] w [] (.cap (!x)) (.cap x)).iso
  have e₂ : Iso [x, !x, x, !x] (shift 2 l ++ [(w.length + 3, .cap x)])
      ((2, .cap x) :: shift 2 l) := by
    have hc : exec [x, !x] [(0, .cap x)] = some [] := by cases x <;> rfl
    have := (Iso.exchange_list h hc).shift [x, !x] []
    simpa [shift, Function.comp_def, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  have e₃ : Iso [x, !x] [(1, .cup (!x)), (2, .cap x)] [] := by
    simpa using (Move.zigRight [x] [] (!x)).iso
  have e₄ : Iso [] ((0, .cup x) :: shift 2 l) (l ++ [(0, .cup x)]) := by
    have hc : exec [] [((0, .cup x) : A2Layers.Layer)] = some [x, !x] := rfl
    simpa [shift] using Iso.exchange_list hc h
  have e₅ : Iso (x :: w) [(0, .cup x), (1, .cap (!x))] [] := by
    simpa using (Move.zigRight [] w x).iso
  have hcup : exec [] [((0, .cup x) : A2Layers.Layer), (1, .cup (!x))] =
      some [x, !x, x, !x] := by cases x <;> rfl
  have f₂ := (e₂.append_left hcup).append_right [(1, .cap (!x))]
  have f₃ := (e₃.append_left (w := []) (p := [(0, .cup x)]) rfl).append_right
    (shift 2 l ++ [(1, .cap (!x))])
  have f₄ := e₄.append_right [(1, .cap (!x))]
  have f₅ := e₅.append_left h
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    at e₁ f₂ f₃ f₄ f₅
  simp only [shift, List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append,
    List.nil_append, List.append_assoc, Function.comp_def, Nat.add_zero, ← Nat.add_assoc]
    at e₁ f₂ f₃ f₄ ⊢
  exact e₁.trans (f₂.trans (f₃.trans (f₄.trans f₅)))

/-- A picture inside a rotated web is inside the web. -/
theorem contains_of_rotate {x : ℤˣ} {t s' t' : List A2.signature.Colour}
    {d : A2.signature.Web [] (x :: t)} {d' : A2.signature.Web [] (t ++ [x])}
    {b : A2.signature.Web s' t'} (hd : PlanarWebSignature.Isotopic d' (rotateWeb d))
    (h : PlanarWebSignature.Contains d' b) : PlanarWebSignature.Contains d b := by
  obtain ⟨u, v, p, q, hp, hi⟩ := exists_iso_of_contains h
  have hr : strip (rotateWeb d).1 =
      (0, .cup (!upOf x)) :: (shift 1 (strip d.1) ++ [(0, .cap (!upOf x))]) := by
    simp [rotateWeb, strip, stripPiece, PlanarWebSignature.whiskLayers, shift, Nat.add_comm]
  have h₀ := (iso_of_isotopic hd).symm.trans hi
  rw [hr] at h₀
  have h₁ := ((h₀.shift [upOf x] [!upOf x]).append_left (w := []) (p := [(0, .cup (upOf x))])
    rfl).append_right [((ups t).length + 1, .cap (upOf x))]
  have hd' : exec [] (strip d.1) = some (upOf x :: ups t) := exec_strip d.2
  have h₂ := (iso_unrotate hd').symm.trans (by
    simpa only [List.cons_append, List.nil_append, List.length_singleton] using h₁)
  refine contains_of_iso (u := upOf x :: u) (v := v ++ [!upOf x])
    (p := (0, .cup (upOf x)) :: shift 1 p)
    (q := shift 1 q ++ [((ups t).length + 1, .cap (upOf x))]) ?_ ?_
  · have := exec_shift hp [upOf x] [!upOf x]
    rw [exec_cons]
    simpa [act, Kind.cod, Kind.dom] using this
  · simpa [shift_append, shift_shift, Nat.add_comm, List.append_assoc] using h₂

/-- The rotation of a non-elliptic web is non-elliptic. -/
theorem isNonElliptic_rotate {x : ℤˣ} {t : List A2.signature.Colour}
    {d : A2.signature.Web [] (x :: t)} (h : IsNonElliptic (Quot.mk _ d)) :
    IsNonElliptic (Quot.mk _ (rotateWeb d)) := fun d' hd' e => by
  have hi : PlanarWebSignature.Isotopic d' (rotateWeb d) := Quot.eqvGen_exact hd'
  exact ⟨fun hc => (h d rfl e).1 (contains_of_rotate hi hc),
    fun hc => (h d rfl e).2.1 (contains_of_rotate hi hc),
    fun hc => (h d rfl e).2.2 (contains_of_rotate hi hc)⟩

/-- A tripod with all three ends `e`. -/
def tripod (e : ℤˣ) : A2.signature.Web [] [e, e, e] :=
  ⟨[([], .vertex e, [])], by repeat' constructor⟩

/-- An arc with ends `e`, `-e`. -/
def arc (e : ℤˣ) : A2.signature.Web [] [e, -e] :=
  ⟨[([], .cup e, [])], by repeat' constructor⟩

/-- The joined tripods `e` and `-e` with their middle ends stitched. -/
def stitchedOnce (e : ℤˣ) : A2.signature.Web [] [e, e, -e, -e] :=
  ⟨[([], .vertex e, []), ([e, e, e], .vertex (-e), []), ([e, e], .cap e, [-e, -e])], by
    rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)⟩

/-- The joined tripods `e` and `-e` with two stitches. -/
def stitchedTwice (e : ℤˣ) : A2.signature.Web [] [e, -e] :=
  ⟨[([], .vertex e, []), ([e, e, e], .vertex (-e), []), ([e, e], .cap e, [-e, -e]),
      ([e], .cap e, [-e])], by
    rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)⟩

/-- An arc is non-elliptic. -/
theorem isNonElliptic_arc (e : ℤˣ) : IsNonElliptic (Quot.mk _ (arc e)) := by
  have hs : Step [] [(upOf e, 0), (!upOf e, 2)] [(0, .cup (upOf e))] := by
    simpa [shift] using Step.mk [] [] (Rule.cup (upOf e))
  have hf : Fits 0 [(upOf e, (0 : Fin 3)), (!upOf e, 2)] 0 := by
    cases upOf e <;> simp [Fits, A2Layers.weight, Prod.le_def, Prod.ext_iff]
  refine (isNonElliptic_iff _).2 ⟨_, _, Grow.nil.step hs hf, ?_⟩
  simpa [arc, strip, stripPiece] using Iso.refl [] [((0, .cup (upOf e)) : A2Layers.Layer)]

/-- A tripod is grown. -/
theorem exists_grow_tripod (x : Bool) :
    Grow [(x, 0), (x, 1), (x, 2)] ((0, .cup (!x)) :: fork 0 x) := by
  have hs₁ : Step [] [(!x, 0), (x, 2)] [(0, .cup (!x))] := by
    simpa [shift] using Step.mk [] [] (Rule.cup (!x))
  have hf₁ : Fits 0 [(!x, (0 : Fin 3)), (x, 2)] 0 := by
    cases x <;> simp [Fits, A2Layers.weight, Prod.le_def, Prod.ext_iff]
  have hs₂ : Step [(!x, 0), (x, 2)] [(x, 0), (x, 1), (x, 2)] (fork 0 x) := by
    simpa using Step.mk [] [(x, 2)] (Rule.fork x 0 1 0 (by decide) rfl)
  have hf₂ : Fits 0 [(x, (0 : Fin 3)), (x, 1), (x, 2)] 0 := by
    cases x <;> simp [Fits, A2Layers.weight, Prod.le_def, Prod.ext_iff]
  simpa using (Grow.nil.step hs₁ hf₁).step hs₂ hf₂

/-- A tripod is non-elliptic. -/
theorem isNonElliptic_tripod (e : ℤˣ) : IsNonElliptic (Quot.mk _ (tripod e)) :=
  (isNonElliptic_iff _).2 ⟨_, _, exists_grow_tripod (upOf e), (cup_fork_left (upOf e)).symm⟩

/-- The web `H` is a tripod with a fork on its first end. -/
theorem iso_stitched_once (x : Bool) :
    Iso [] [(0, .vert x), (3, .vert (!x)), (2, .cap x)] ((0, .vert (!x)) :: fork 0 x) := by
  simpa [fork, Kind.cod, Kind.dom] using
    (Move.exchange [] [] [] (.vert x) (.vert (!x))).iso.append_right [(2, .cap x)]

/-- Two stitched tripods are the non-elliptic web `H`. -/
theorem isNonElliptic_stitchedOnce (e : ℤˣ) :
    IsNonElliptic (Quot.mk _ (stitchedOnce e)) := by
  obtain ⟨x, rfl⟩ : ∃ x, e = signOf x := ⟨upOf e, (signOf_upOf e).symm⟩
  have hs : Step [(!x, 0), (!x, 1), (!x, 2)] [(x, 0), (x, 1), (!x, 1), (!x, 2)] (fork 0 x) := by
    simpa using Step.mk [] [(!x, 1), (!x, 2)] (Rule.fork x 0 1 0 (by decide) rfl)
  have hf : Fits 0 [(x, (0 : Fin 3)), (x, 1), (!x, 1), (!x, 2)] 0 := by
    cases x <;> simp [Fits, A2Layers.weight, Prod.le_def, Prod.ext_iff]
  refine (isNonElliptic_iff _).2 ⟨_, _, (exists_grow_tripod (!x)).step hs hf, ?_⟩
  have h := ((cup_fork_left (!x)).append_right (fork 0 x)).symm
  refine Iso.trans ?_ h
  simpa [stitchedOnce, strip, stripPiece] using iso_stitched_once x

/-- Two stitches between two tripods make a bigon on an arc. -/
theorem iso_stitched_twice (x : Bool) :
    Iso [] [(0, .vert x), (3, .vert (!x)), (2, .cap x), (1, .cap x)]
      ((0, .cup x) :: bigonTop (!x)) := by
  have hi : Iso [!x, !x, !x] (fork 0 x) [(1, .vert x), (0, .cap (!x))] := by
    simpa using (fork_iso x).shift [] [!x, !x]
  have hj : Iso [!x, !x, !x] (join 0 (!x)) [(1, .vert x), (0, .cap (!x)), (1, .cap x)] := by
    simpa using (join_iso (!x)).shift [] [!x]
  have h₁ := (iso_stitched_once x).append_right [(1, .cap x)]
  have h₂ := (hi.append_right [(1, .cap x)]).trans hj.symm
  have h₃ := h₂.append_left (w := []) (p := [(0, .vert (!x))]) rfl
  have h₄ := ((cup_fork_left (!x)).symm.append_right (join 0 (!x)))
  have h₅ : Iso [x, !x] (fork 0 (!x) ++ join 0 (!x)) (bigonTop (!x)) := by
    simpa using (bigonTop_iso (!x)).shift [] [!x]
  have h₆ := h₅.append_left (w := []) (p := [(0, .cup x)]) rfl
  simp only [List.cons_append, List.nil_append, Bool.not_not] at h₁ h₃ h₄ h₆
  exact h₁.trans (h₃.trans (h₄.trans h₆))

/-- The twice stitched tripods contain a bigon. -/
theorem contains_bigon_stitchedTwice (e : ℤˣ) :
    PlanarWebSignature.Contains (stitchedTwice e) (A2.bigon e) := by
  refine contains_of_iso (u := []) (v := [!upOf e]) (p := [(0, .cup (upOf e))]) (q := []) rfl ?_
  rw [show (A2.bigon e).1 = A2.bigonLayers e from rfl, strip_bigonLayers]
  simpa [stitchedTwice, strip, stripPiece] using iso_stitched_twice (upOf e)

end FurtherTheory.A2Web
