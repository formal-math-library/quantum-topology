/-
Stacked glued codes.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Count
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Flip

/-!
# Stacked glued codes

The heights of the passages of a glued code are given by keys on the two sides, compared
lexicographically: the circle comes first, then the strands through the circle, by the numbers of
the exits of their arcs inside and by their places in the block of such an arc, then the closed
strands inside and those outside.  The block of an arc consists of its entry, the passages inside,
its exit and the passages of the strand outside that follows; `s` says at which of these four
parts it begins.  If the crossings agree with the keys and the keys are unimodal, the value is
that of a trivial link.

## Main definitions

* `LinkPoly.Mutation.stackKey`: lexicographic keys.
* `LinkPoly.Mutation.MarkedCode.innerKey`, `LinkPoly.Mutation.MarkedCode.outerKey`: the keys on
  the two sides.
* `LinkPoly.Mutation.MarkedCode.IsStacked`: keys that make a glued code stacked.

## Main statements

* `LinkPoly.Mutation.MarkedCode.IsStacked.value_eq_pow`: the value of a stacked glued code.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking target arrival)

/-- Keys of passages, compared lexicographically. -/
abbrev StackKey : Type :=
  ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- The key with the four given places. -/
def stackKey (a b c e : ℕ) : StackKey :=
  toLex (a, toLex (b, toLex (c, e)))

/-- The order of keys. -/
theorem stackKey_lt_iff {a b c e a' b' c' e' : ℕ} : stackKey a b c e < stackKey a' b' c' e' ↔
    a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ e < e')) := by
  simp [stackKey, Prod.Lex.toLex_lt_toLex]

/-- Equal keys have equal places. -/
theorem stackKey_inj {a b c e a' b' c' e' : ℕ} :
    stackKey a b c e = stackKey a' b' c' e' ↔ a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by
  simp [stackKey]

/-- The order of keys, not strict. -/
theorem stackKey_le_iff {a b c e a' b' c' e' : ℕ} : stackKey a b c e ≤ stackKey a' b' c' e' ↔
    a < a' ∨ a = a' ∧ (b < b' ∨ b = b' ∧ (c < c' ∨ c = c' ∧ e ≤ e')) := by
  rw [le_iff_lt_or_eq, stackKey_lt_iff, stackKey_inj]
  omega

/-- Keys on a finite type can be replaced by natural numbers in the same order. -/
theorem exists_nat_of_key {α β : Type*} [Fintype α] [LinearOrder β] (k : α → β) :
    ∃ h : α → ℕ, ∀ x y, h x < h y ↔ k x < k y := by
  classical
  refine ⟨fun x => (Finset.univ.filter fun y => k y < k x).card, fun x y => ⟨fun hlt => ?_,
    fun hlt => Finset.card_lt_card ?_⟩⟩
  · by_contra hle
    rw [not_lt] at hle
    exact absurd hlt (not_lt.2 (Finset.card_le_card fun z hz => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans_le hle))
  · refine (Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, by simp [hlt], by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans hlt

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T U : MarkedCode N)

/-- The number of the marked crossing of a dart, and any number off the circle. -/
noncomputable def markIndex (d : T.code.Dart) : ZMod N :=
  Function.invFun T.mark d.1

/-- The number of a marked crossing. -/
theorem markIndex_mark (p : ZMod N) (i : ZMod 4) : T.markIndex (T.mark p, i) = p :=
  Function.leftInverse_invFun T.mark_injective p

/-- The part of the block of an arc to which an inside dart belongs. -/
def innerPart (d : T.code.Dart) : ZMod 4 :=
  if T.IsMarked d.1 then (if T.ori.out d then 0 else 2) else 1

/-- The keys of the darts that are not outside. -/
noncomputable def innerKey (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (d : T.code.Dart) : StackKey :=
  if T.region d = none then stackKey 0 0 0 (T.markIndex d).val
  else if T.OnArc d then
    stackKey 1 (κ (T.exitPoint d)) (T.innerPart d - s (T.exitPoint d)).val
      (if T.IsMarked d.1 then 0 else g d)
  else stackKey 2 0 0 (f d)

/-- The keys of the darts outside, on the darts of the reflected code. -/
noncomputable def outerKey (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (f : U.flip.code.Dart → ℕ)
    (x : U.flip.code.Dart) : StackKey :=
  if U.flip.OnArc x then
    stackKey 1 (κ (U.flip.exitPoint x)) (3 - s (U.flip.exitPoint x)).val (U.flip.toExit x)
  else stackKey 3 0 0 (f x)

variable {T U}

/-- The key at a marked crossing of a strand. -/
theorem innerKey_mark (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (p : ZMod N) : T.innerKey κ s g f (T.mark p, 0) =
      stackKey 1 (κ (T.exitPoint (T.mark p, 0)))
        ((if T.dir p then 0 else 2) - s (T.exitPoint (T.mark p, 0))).val 0 := by
  unfold innerKey innerPart
  rw [if_neg (by rw [region_mark_zero]; simp), if_pos (onArc_mark p), if_pos (T.isMarked_mark p),
    if_pos (T.isMarked_mark p)]
  rfl

/-- The key of an arc at a crossing inside. -/
theorem innerKey_onSide {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
    {d : T.code.Dart} (hd : T.OnSide true d.1) (ha : T.OnArc d) : T.innerKey κ s g f d =
      stackKey 1 (κ (T.exitPoint d)) ((1 : ZMod 4) - s (T.exitPoint d)).val (g d) := by
  unfold innerKey innerPart
  rw [if_neg (by rw [T.region_of_onSide hd]; simp), if_pos ha, if_neg hd.1, if_neg hd.1]

/-- The key of a closed strand inside. -/
theorem innerKey_free {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
    {d : T.code.Dart} (hd : T.region d ≠ none) (ha : ¬ T.OnArc d) :
    T.innerKey κ s g f d = stackKey 2 0 0 (f d) := by
  unfold innerKey
  rw [if_neg hd, if_neg ha]

/-- The key of the circle. -/
theorem innerKey_circle {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
    (p : ZMod N) (i : ZMod 4) (hi : i = 1 ∨ i = 3) :
    T.innerKey κ s g f (T.mark p, i) = stackKey 0 0 0 p.val := by
  unfold innerKey
  rw [if_pos (T.region_eq_none_iff.2 ⟨p, hi.imp (fun e => by rw [e]) fun e => by rw [e]⟩),
    markIndex_mark]

/-- The reflection takes the two darts of a passage to the two darts of a passage. -/
theorem reflectDart_opp (d : T.code.Dart) :
    T.reflectDart (T.code.opp d) = T.code.opp (T.reflectDart d) := by
  obtain ⟨c, i⟩ := d
  refine Prod.ext rfl ?_
  show (if T.IsMarked c then (2 : ZMod 4) else 0) - (i + 2) =
    (if T.IsMarked c then (2 : ZMod 4) else 0) - i + 2
  rw [sub_eq_add_neg, neg_add, show (-2 : ZMod 4) = 2 from rfl]
  abel

/-- The darts outside become darts inside the reflected code, with the opposite directions. -/
theorem flip_of_region_false {d : U.code.Dart} (hd : U.region d = some false) :
    U.flip.region (U.reflectDart d) = some true ∧
      U.flip.ori.out (U.reflectDart d) = !U.ori.out d ∧
      U.flip.code.edge (U.reflectDart d) = U.reflectDart (U.code.edge d) := by
  refine ⟨by rw [U.region_flip, U.reflectDart_reflectDart, hd]; rfl, ?_, ?_⟩
  · show (U.ori.out (U.reflectDart (U.reflectDart d)) ==
      decide (U.region (U.reflectDart (U.reflectDart d)) = none)) = _
    simp [hd]
  · show U.flipEdge _ = _
    simp [flipEdge]

/-- The reflection of an outward mark dart. -/
theorem reflectDart_mark_two (p : ZMod N) : U.reflectDart (U.mark p, 2) = (U.mark p, 0) := by
  simp [reflectDart, U.isMarked_mark p]

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}
variable (h : T.Matches U)

/-- Two inside darts of one arc at one distance from the exit are the darts of one passage. -/
theorem eq_or_eq_opp_of_toExit {d e : T.code.Dart} (hd : T.region d = some true) (ha : T.OnArc d)
    (he : T.region e = some true) (ha' : T.OnArc e) (hq : T.exitPoint d = T.exitPoint e)
    (hn : T.toExit d = T.toExit e) : e = d ∨ e = T.code.opp d := by
  have h1 := (exitPoint_spec hd ha).2
  rw [hq, hn, ← (exitPoint_spec he ha').2] at h1
  have h2 : arrival T.ori d = arrival T.ori e := (nextPass T.code).injective.iterate _ h1
  rcases KauffmanDescent.arrival_eq_or T.ori d with e1 | e1 <;>
    rcases KauffmanDescent.arrival_eq_or T.ori e with e2 | e2 <;> rw [e1, e2] at h2
  · exact Or.inl h2.symm
  · exact Or.inr (by rw [h2, T.code.opp_opp])
  · exact Or.inr h2.symm
  · exact Or.inl (Function.Involutive.injective T.code.opp_opp h2.symm)

/-- The component in the glued code of a strand outside through the circle. -/
theorem componentOf_glueOuter {d : U.code.Dart} (hd : U.region d = some false)
    (ha : U.flip.OnArc (U.reflectDart d)) :
    (T.glue U h).code.componentOf (glueOuter T U d hd) =
      (T.glue U h).code.componentOf
        (glueOuter T U (U.mark (U.flip.exitPoint (U.reflectDart d)), 2) (region_mark_two _)) := by
  classical
  let f : U.flip.code.Dart → Option (T.glue U h).code.Component := fun x =>
    if hx : U.region (U.reflectDart x) = some false then
      some ((T.glue U h).code.componentOf (glueOuter T U _ hx)) else none
  have hf : U.flip.IsStrandFun f := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : U.region (U.reflectDart x) = some false := by
        rw [U.region_flip] at hx
        rcases e : U.region (U.reflectDart x) with _ | (_ | _) <;> simp_all
      have e1 : U.reflectDart (U.flip.code.edge x) = U.code.edge (U.reflectDart x) := by
        show U.reflectDart (U.flipEdge x) = _
        simp [flipEdge]
      have h2 : U.region (U.reflectDart (U.flip.code.edge x)) = some false := by
        rw [e1, U.region_edge, h1]
      simp only [f, dif_pos h1, dif_pos h2, Option.some.injEq]
      simp only [e1, ← glueEdge_outer T U _ h1]
      exact (T.glue U h).code.componentOf_edge _
    · have hs : U.OnSide false (U.reflectDart x).1 :=
        ⟨hx.1, show U.inner x.1 = false by simpa using hx.2⟩
      have e1 : U.reflectDart (U.flip.code.opp x) = U.code.opp (U.reflectDart x) :=
        reflectDart_opp x
      have h1 : U.region (U.reflectDart x) = some false := U.region_of_onSide hs
      have h2 : U.region (U.reflectDart (U.flip.code.opp x)) = some false :=
        U.region_of_onSide (d := U.reflectDart (U.flip.code.opp x)) hs
      simp only [f, dif_pos h1, dif_pos h2, Option.some.injEq]
      simp only [e1, glueOuter_of_onSide T U hs,
        glueOuter_of_onSide T U (d := U.code.opp (U.reflectDart x)) hs]
      exact (T.glue U h).code.componentOf_opp ((glueNumber T U).symm (.inr (.inr ⟨_, hs⟩)), _)
  have e := hf.apply_exitPoint (flip_of_region_false hd).1 ha
  have h1 : U.region (U.reflectDart (U.reflectDart d)) = some false := by simp [hd]
  have h2 : U.region (U.reflectDart (U.flip.mark (U.flip.exitPoint (U.reflectDart d)), 0)) =
      some false := by
    show U.region (U.reflectDart (U.mark _, 0)) = _
    simp [reflectDart, U.isMarked_mark, U.region_mark, show (2 : ZMod 4) ≠ 0 by decide]
  simp only [f, dif_pos h1, dif_pos h2, Option.some.injEq, U.reflectDart_reflectDart] at e
  rw [← e]
  congr 1
  simp only [glueOuter]
  congr 3
  simp [reflectDart, U.isMarked_mark]

variable (T U) in
/-- The keys of the darts of a glued code, from the two sides. -/
noncomputable def glueKey (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (f' : U.flip.code.Dart → ℕ) : GlueDart T U → StackKey :=
  Sum.elim (fun d => T.innerKey κ s g f d.1) fun d =>
    if U.IsMarked d.1.1 then T.innerKey κ s g f (T.mark (U.markIndex d.1), 0)
    else U.outerKey κ s f' (U.reflectDart d.1)

/-- The key of an outside dart, read on the reflected code. -/
theorem glueKey_inr (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (f' : U.flip.code.Dart → ℕ) (d : {d : U.code.Dart // U.region d = some false}) :
    (∃ r, U.reflectDart d.1 = (U.flip.mark r, 0) ∧
        glueKey T U κ s g f f' (.inr d) = T.innerKey κ s g f (T.mark r, 0)) ∨
      (U.OnSide false d.1.1 ∧ U.flip.OnSide true (U.reflectDart d.1).1 ∧
        glueKey T U κ s g f f' (.inr d) = U.outerKey κ s f' (U.reflectDart d.1)) := by
  obtain ⟨d, hd⟩ := d
  rcases U.outer_cases hd with hs | ⟨r, rfl⟩
  · exact Or.inr ⟨hs, ⟨hs.1, by show (!U.inner d.1) = true; rw [hs.2]; rfl⟩, if_neg hs.1⟩
  · refine Or.inl ⟨r, reflectDart_mark_two r, (if_pos (U.isMarked_mark r)).trans ?_⟩
    rw [markIndex_mark]

/-- Two darts of closed strands outside that lie on one strand of the reflected code lie on one
component of the glued code. -/
theorem componentOf_glueOuter_free {x y : U.code.Dart} (hx : U.region x = some false)
    (hy : U.region y = some false) (hfx : ¬ U.flip.OnArc (U.reflectDart x))
    (hfy : ¬ U.flip.OnArc (U.reflectDart y))
    (e : U.flip.code.componentOf (U.reflectDart x) =
      U.flip.code.componentOf (U.reflectDart y)) :
    (T.glue U h).code.componentOf (glueOuter T U x hx) =
      (T.glue U h).code.componentOf (glueOuter T U y hy) := by
  classical
  let f : U.flip.code.Dart → Option (T.glue U h).code.Component := fun z =>
    if hz : U.region (U.reflectDart z) = some false ∧ ¬ U.flip.OnArc z then
      some ((T.glue U h).code.componentOf (glueOuter T U _ hz.1)) else none
  have hedge : ∀ z, U.reflectDart (U.flip.code.edge z) =
      U.code.edge (U.reflectDart z) := fun z => by
    show U.reflectDart (U.flipEdge z) = _
    simp [flipEdge]
  have hside : ∀ z, U.region (U.reflectDart z) = some false → ¬ U.flip.OnArc z →
      U.OnSide false (U.reflectDart z).1 := fun z hz hfz => by
    rcases U.outer_cases hz with hs | ⟨r, hr⟩
    · exact hs
    · refine absurd ?_ hfz
      rw [← U.reflectDart_reflectDart z, hr, reflectDart_mark_two]
      exact onArc_mark (T := U.flip) r
  have hf := U.flip.code.eq_of_componentOf_eq f (fun z => ?_) (fun z => ?_) e
  · simp only [f, dif_pos (And.intro ((congrArg U.region (U.reflectDart_reflectDart x)).trans hx)
      hfx), dif_pos (And.intro ((congrArg U.region (U.reflectDart_reflectDart y)).trans hy) hfy),
      Option.some.injEq, U.reflectDart_reflectDart] at hf
    exact hf
  · by_cases hz : U.region (U.reflectDart z) = some false ∧ ¬ U.flip.OnArc z
    · have hz' : U.region (U.reflectDart (U.flip.code.edge z)) = some false ∧
          ¬ U.flip.OnArc (U.flip.code.edge z) :=
        ⟨by rw [hedge, U.region_edge]; exact hz.1, fun ha => hz.2 ((onArc_edge z).1 ha)⟩
      simp only [f, dif_pos hz, dif_pos hz', Option.some.injEq, hedge,
        ← glueEdge_outer T U _ hz.1]
      exact (T.glue U h).code.componentOf_edge _
    · have hz' : ¬ (U.region (U.reflectDart (U.flip.code.edge z)) = some false ∧
          ¬ U.flip.OnArc (U.flip.code.edge z)) := fun h' => hz
        ⟨by rw [← U.region_edge, ← hedge]; exact h'.1, fun ha => h'.2 ((onArc_edge z).2 ha)⟩
      simp only [f, dif_neg hz, dif_neg hz']
  · have e1 : U.reflectDart (U.flip.code.opp z) = U.code.opp (U.reflectDart z) := reflectDart_opp z
    by_cases hz : U.region (U.reflectDart z) = some false ∧ ¬ U.flip.OnArc z
    · have hs := hside z hz.1 hz.2
      have hz' : U.region (U.reflectDart (U.flip.code.opp z)) = some false ∧
          ¬ U.flip.OnArc (U.flip.code.opp z) :=
        ⟨U.region_of_onSide (d := U.reflectDart (U.flip.code.opp z)) hs,
          fun ha => hz.2 ((onArc_opp z).1 ha)⟩
      simp only [f, dif_pos hz, dif_pos hz', Option.some.injEq, e1,
        glueOuter_of_onSide T U hs, glueOuter_of_onSide T U (d := U.code.opp (U.reflectDart z)) hs]
      exact (T.glue U h).code.componentOf_opp ((glueNumber T U).symm (.inr (.inr ⟨_, hs⟩)), _)
    · have hz' : ¬ (U.region (U.reflectDart (U.flip.code.opp z)) = some false ∧
          ¬ U.flip.OnArc (U.flip.code.opp z)) := by
        rintro ⟨h1, h2⟩
        have hs : U.OnSide false (U.reflectDart z).1 := hside (U.flip.code.opp z) h1 h2
        exact hz ⟨U.region_of_onSide hs, fun ha => h2 ((onArc_opp z).2 ha)⟩
      simp only [f, dif_neg hz, dif_neg hz']

variable (T U) in
/-- The key of a dart of the glued code. -/
noncomputable def gluedKey (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (f' : U.flip.code.Dart → ℕ) (x : (T.glue U h).code.Dart) : StackKey :=
  glueKey T U κ s g f f' (glueEquiv T U x)

variable (T U) in
/-- The class of a dart of the two codes: the circle, the strands through the circle, and the
closed strands by their components. -/
noncomputable def glueLabel :
    GlueDart T U → Option (Option (T.code.Component ⊕ U.flip.code.Component)) :=
  Sum.elim (fun d => if T.region d.1 = none then none
      else if T.OnArc d.1 then some none else some (some (.inl (T.code.componentOf d.1))))
    fun d => if U.flip.OnArc (U.reflectDart d.1) then some none
      else some (some (.inr (U.flip.code.componentOf (U.reflectDart d.1))))

/-- The component in the glued code of the strand outside from an exit. -/
noncomputable def exitComponent (q : ZMod N) : (T.glue U h).code.Component :=
  (T.glue U h).code.componentOf (glueOuter T U (U.mark q, 2) (region_mark_two q))

/-- Keys of a glued code that make it stacked: numbers `κ` of the exits that respect the
components, beginnings `s` of the blocks, places `g` along the arcs inside with a lower neighbour,
stackings `f`, `f'` for the closed strands, and over strands that agree with the keys. -/
structure IsStacked (κ : ZMod N → ℕ) (s : ZMod N → ZMod 4) (g f : T.code.Dart → ℕ)
    (f' : U.flip.code.Dart → ℕ) : Prop where
  /-- Different exits have different numbers. -/
  injOn_rank : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q'
  /-- The heights of the closed strands inside. -/
  stacking_inner : IsStacking T.code f
  /-- The heights of the closed strands outside. -/
  stacking_outer : IsStacking U.flip.code f'
  /-- The two darts of a passage have one place. -/
  place_opp : ∀ d, T.OnSide true d.1 → g (T.code.opp d) = g d
  /-- Different passages of an arc have different places. -/
  place_inj : ∀ d d', T.OnSide true d.1 → T.OnSide true d'.1 → T.OnArc d → T.OnArc d' →
    T.exitPoint d = T.exitPoint d' → g d = g d' → d' = d ∨ d' = T.code.opp d
  /-- A block does not begin with the strand outside. -/
  ne_three : ∀ q, s q ≠ 3
  /-- A block that does not begin at the entry is a component. -/
  single : ∀ q, T.dir q = false → s q ≠ 0 → ∃ p, T.dir p = true ∧
    T.exitPoint (T.mark p, 0) = q ∧ U.flip.exitPoint (U.mark p, 0) = q
  /-- A block that begins inside has passages inside. -/
  nonempty : ∀ q, T.dir q = false → s q = 1 → ¬ T.IsMarked (T.code.edge (T.mark q, 0)).1
  /-- A passage inside has a lower neighbour or is the lowest of its block. -/
  shape : ∀ d, T.OnSide true d.1 → T.OnArc d →
    T.innerKey κ s g f (T.code.edge d) < T.innerKey κ s g f d ∨
    T.innerKey κ s g f (T.code.edge (T.code.opp d)) < T.innerKey κ s g f d ∨
    (s (T.exitPoint d) = 1 ∧ ∀ d', T.OnSide true d'.1 → T.OnArc d' →
      T.exitPoint d' = T.exitPoint d → g d ≤ g d')
  /-- The numbers rise along a component, except at its first arc. -/
  succ : ∀ p, T.dir p = true →
    T.exitPoint (T.mark p, 0) = U.flip.exitPoint (U.mark p, 0) ∨
    κ (U.flip.exitPoint (U.mark p, 0)) < κ (T.exitPoint (T.mark p, 0)) ∨
    ∀ q, T.dir q = false → exitComponent h q = exitComponent h (T.exitPoint (T.mark p, 0)) →
      κ (T.exitPoint (T.mark p, 0)) ≤ κ q
  /-- The numbers of the exits of one component are all smaller or all larger than those of
  another one. -/
  contiguous : ∀ q₁ q₂ q', T.dir q₁ = false → T.dir q₂ = false → T.dir q' = false →
    exitComponent h q₂ = exitComponent h q₁ → exitComponent h q' ≠ exitComponent h q₁ →
    κ q₁ < κ q' → κ q₂ < κ q'
  /-- The over strands inside agree with the keys. -/
  over_inner : ∀ c, T.OnSide true c → T.code.oddOver c =
    decide (T.innerKey κ s g f (c, 1) < T.innerKey κ s g f (c, 0))
  /-- The over strands outside agree with the keys. -/
  over_outer : ∀ c, U.OnSide false c → U.code.oddOver c =
    decide (U.outerKey κ s f' (U.reflectDart (c, 1)) < U.outerKey κ s f' (U.reflectDart (c, 0)))

section Keys

variable {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
  {f' : U.flip.code.Dart → ℕ}

include h in
/-- The directions of the reflected code at the marked crossings. -/
theorem dir_flip_eq (p : ZMod N) : U.flip.dir p = T.dir p :=
  (U.dir_flip p).trans (h p).symm

include h in
/-- The reflected code at an exit of the inside. -/
theorem toExit_flip_mark {q : ZMod N} (hq : T.dir q = false) :
    U.flip.toExit (U.mark q, 0) = 0 ∧ U.flip.exitPoint (U.mark q, 0) = q :=
  toExit_mark (T := U.flip) ((dir_flip_eq h q).trans hq)

/-- The key of a dart that is not outside. -/
theorem gluedKey_inner (d : T.code.Dart) (hd) :
    gluedKey T U h κ s g f f' (glueInner T U d hd) = T.innerKey κ s g f d :=
  (congrArg (glueKey T U κ s g f f') ((glueEquiv T U).apply_symm_apply (.inl ⟨d, hd⟩))).trans rfl

/-- The key of an outside dart. -/
theorem gluedKey_outer (d : U.code.Dart) (hd) :
    gluedKey T U h κ s g f f' (glueOuter T U d hd) = glueKey T U κ s g f f' (.inr ⟨d, hd⟩) :=
  congrArg (glueKey T U κ s g f f') ((glueEquiv T U).apply_symm_apply (.inr ⟨d, hd⟩))

/-- The passage through an inside dart. -/
theorem opp_glueInner {d : T.code.Dart} (hd : T.OnSide true d.1) (hr hr') :
    (T.glue U h).code.opp (glueInner T U d hr) = glueInner T U (T.code.opp d) hr' := by
  rw [glueInner_of_onSide T U hd, glueInner_of_onSide T U (d := T.code.opp d) hd]
  rfl

/-- The passage through an outside dart. -/
theorem opp_glueOuter {d : U.code.Dart} (hd : U.OnSide false d.1) (hr hr') :
    (T.glue U h).code.opp (glueOuter T U d hr) = glueOuter T U (U.code.opp d) hr' := by
  rw [glueOuter_of_onSide T U hd, glueOuter_of_onSide T U (d := U.code.opp d) hd]
  rfl

/-- The passages of the glued code. -/
theorem exists_passage (x : (T.glue U h).code.Dart) :
    ∃ y, (x = y ∨ x = (T.glue U h).code.opp y) ∧
      ((∃ d hd, T.OnSide true d.1 ∧ y = glueInner T U d hd) ∨
        (∃ p i, ∃ hd, (i = 0 ∨ i = 1) ∧ y = glueInner T U (T.mark p, i) hd) ∨
        ∃ d hd, U.OnSide false d.1 ∧ y = glueOuter T U d hd) := by
  obtain ⟨w, i⟩ := x
  obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
  rcases w with c | p | c
  · exact ⟨_, Or.inl rfl, Or.inl ⟨(c.1, i), by rw [T.region_of_onSide (d := (c.1, i)) c.2]; simp,
      c.2, (glueInner_of_onSide T U (d := (c.1, i)) c.2 _).symm⟩⟩
  · have key : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
    have h0 : T.region (T.mark p, 0) ≠ some false := by rw [region_mark_zero]; simp
    have h1 : T.region (T.mark p, 1) ≠ some false := by rw [T.region_mark]; decide
    rcases key i with rfl | rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, Or.inr (Or.inl ⟨p, 0, h0, Or.inl rfl, (glueInner_mark T U h0).symm⟩)⟩
    · exact ⟨_, Or.inl rfl, Or.inr (Or.inl ⟨p, 1, h1, Or.inr rfl, (glueInner_mark T U h1).symm⟩)⟩
    · exact ⟨((glueNumber T U).symm (.inr (.inl p)), 0), Or.inr rfl,
        Or.inr (Or.inl ⟨p, 0, h0, Or.inl rfl, (glueInner_mark T U h0).symm⟩)⟩
    · exact ⟨((glueNumber T U).symm (.inr (.inl p)), 1), Or.inr rfl,
        Or.inr (Or.inl ⟨p, 1, h1, Or.inr rfl, (glueInner_mark T U h1).symm⟩)⟩
  · exact ⟨_, Or.inl rfl, Or.inr (Or.inr ⟨(c.1, i), U.region_of_onSide (d := (c.1, i)) c.2,
      c.2, (glueOuter_of_onSide T U (d := (c.1, i)) c.2 _).symm⟩)⟩

include h in
/-- The key of an arc outside. -/
theorem glueKey_step {d : U.code.Dart} (hd : U.region d = some false)
    (ha : U.flip.OnArc (U.reflectDart d)) (hout : U.ori.out d = false) :
    ∃ (b : ZMod 4) (e : ℕ), (b = 2 ∧ e = 0 ∨ b = 3 ∧ e < U.flip.toExit (U.reflectDart d)) ∧
      glueKey T U κ s g f f' (.inr ⟨U.code.edge d, by rw [U.region_edge]; exact hd⟩) =
        stackKey 1 (κ (U.flip.exitPoint (U.reflectDart d)))
          (b - s (U.flip.exitPoint (U.reflectDart d))).val e := by
  obtain ⟨hr, ho, he⟩ := flip_of_region_false hd
  have hout' : U.flip.ori.out (U.reflectDart d) = true := by rw [ho, hout]; rfl
  obtain ⟨t1, t2⟩ := toExit_edge (T := U.flip) hr ha hout'
  rw [he] at t1 t2
  have ha' : U.flip.OnArc (U.reflectDart (U.code.edge d)) :=
    he ▸ (onArc_edge (T := U.flip) _).2 ha
  rcases glueKey_inr (T := T) κ s g f f' ⟨U.code.edge d, by rw [U.region_edge]; exact hd⟩ with
    ⟨r, hr', hkr⟩ | ⟨-, -, hkr⟩
  · have hr0 : T.dir r = false := by
      rw [← dir_flip_eq h]
      show U.flip.ori.out (U.mark r, 0) = false
      rw [show (U.mark r, (0 : ZMod 4)) = U.flip.code.edge (U.reflectDart d) from
        hr'.symm.trans he.symm, U.flip.ori.out_edge, hout']
      rfl
    have er : U.flip.exitPoint (U.reflectDart d) = r := by
      rw [← t2, hr']
      exact (toExit_flip_mark h hr0).2
    refine ⟨2, 0, Or.inl ⟨rfl, rfl⟩, hkr.trans ?_⟩
    rw [innerKey_mark, (toExit_mark hr0).2, hr0, if_neg (by simp), er]
  · refine ⟨3, _, Or.inr ⟨rfl, (by omega : U.flip.toExit (U.reflectDart (U.code.edge d)) <
      U.flip.toExit (U.reflectDart d))⟩, hkr.trans ((if_pos ha').trans ?_)⟩
    rw [t2]

/-- The classes are constant along the components. -/
theorem glueLabel_eq {x y : (T.glue U h).code.Dart}
    (e : (T.glue U h).code.componentOf x = (T.glue U h).code.componentOf y) :
    glueLabel T U (glueEquiv T U x) = glueLabel T U (glueEquiv T U y) := by
  classical
  refine (T.glue U h).code.eq_of_componentOf_eq (fun d => glueLabel T U (glueEquiv T U d))
    (fun d => ?_) (fun d => ?_) e
  · refine (congrArg (glueLabel T U) (glueEquiv_glueEdge (T := T) (U := U) d)).trans ?_
    dsimp only
    generalize glueEquiv T U d = v
    rcases v with ⟨w, hw⟩ | ⟨w, hw⟩
    · simp only [glueLabel, glueArc, Sum.elim_inl, T.region_edge, onArc_edge,
        T.code.componentOf_edge]
    · obtain ⟨hr, -, he⟩ := flip_of_region_false hw
      simp only [glueLabel, glueArc, Sum.elim_inr]
      exact if_congr (he ▸ onArc_edge (T := U.flip) _) rfl
        (congrArg (fun u => some (some (Sum.inr u)))
          (he ▸ U.flip.code.componentOf_edge (U.reflectDart w)))
  · obtain ⟨w, i⟩ := d
    obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
    have hsplit : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
      fun j => by simp [glueEquiv]
    refine (congrArg (glueLabel T U) (hsplit (i + 2))).trans
      (Eq.trans ?_ (congrArg (glueLabel T U) (hsplit i)).symm)
    rcases w with c | p | c
    · simp only [glueLabel, glueSplit, Sum.elim_inl,
        T.region_of_onSide (d := (c.1, i + 2)) c.2, T.region_of_onSide (d := (c.1, i)) c.2,
        reduceCtorEq, if_false]
      exact if_congr (onArc_opp (c.1, i)) rfl
        (congrArg (fun u => some (some (Sum.inl u))) (T.code.componentOf_opp (c.1, i)))
    · have h0 : T.OnArc (T.mark p, 0) := onArc_mark p
      have h2 : U.flip.OnArc (U.reflectDart (U.mark p, 2)) := by
        rw [reflectDart_mark_two]; exact onArc_mark (T := U.flip) p
      have key : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl <;>
        simp +decide [glueLabel, glueSplit, T.region_mark, h0, h2,
          show (2 : ZMod 4) + 2 = 0 from rfl]
    · simp only [glueLabel, glueSplit, Sum.elim_inr]
      have e1 : U.reflectDart (c.1, i + 2) = U.flip.code.opp (U.reflectDart (c.1, i)) :=
        reflectDart_opp (T := U) (c.1, i)
      exact if_congr (e1 ▸ onArc_opp (T := U.flip) _) rfl
        (congrArg (fun u => some (some (Sum.inr u)))
          (e1 ▸ U.flip.code.componentOf_opp (U.reflectDart (c.1, i))))

variable (κ s g f f') in
/-- The four classes of darts with their keys and their components. -/
theorem gluedKey_class (x : (T.glue U h).code.Dart) :
    (glueLabel T U (glueEquiv T U x) = none ∧
        (∃ p : ZMod N, gluedKey T U h κ s g f f' x = stackKey 0 0 0 p.val) ∧
        (T.glue U h).code.componentOf x =
          (T.glue U h).code.componentOf ((T.glue U h).mark 0, 3)) ∨
    (glueLabel T U (glueEquiv T U x) = some none ∧ ∃ q b e, T.dir q = false ∧
        gluedKey T U h κ s g f f' x = stackKey 1 (κ q) (b - s q : ZMod 4).val e ∧
        (T.glue U h).code.componentOf x = exitComponent h q ∧
        (b = 1 → ∃ d, T.OnSide true d.1 ∧ T.OnArc d ∧ T.exitPoint d = q ∧ e = g d)) ∨
    (∃ d, ∃ hd : d ∈ T.freeDarts,
        glueLabel T U (glueEquiv T U x) = some (some (.inl (T.code.componentOf d))) ∧
        gluedKey T U h κ s g f f' x = stackKey 2 0 0 (f d) ∧ (T.glue U h).code.componentOf x =
          (T.glue U h).code.componentOf
            (glueInner T U d (by rw [(Finset.mem_filter.1 hd).2.1]; simp))) ∨
    ∃ d, ∃ hd : U.region d = some false, ¬ U.flip.OnArc (U.reflectDart d) ∧
      glueLabel T U (glueEquiv T U x) =
        some (some (.inr (U.flip.code.componentOf (U.reflectDart d)))) ∧
      gluedKey T U h κ s g f f' x = stackKey 3 0 0 (f' (U.reflectDart d)) ∧
      (T.glue U h).code.componentOf x = (T.glue U h).code.componentOf (glueOuter T U d hd) := by
  classical
  rcases glue_cases T U x with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have hl : glueLabel T U (glueEquiv T U (glueInner T U d hd)) =
        glueLabel T U (.inl ⟨d, hd⟩) :=
      congrArg _ ((glueEquiv T U).apply_symm_apply _)
    rw [gluedKey_inner h d hd]
    by_cases hn : T.region d = none
    · refine Or.inl ⟨hl.trans (if_pos hn), ⟨T.markIndex d, ?_⟩, componentOf_glue_circle h hn⟩
      simp [innerKey, hn]
    · have ht : T.region d = some true := by
        rcases e : T.region d with _ | (_ | _) <;> simp_all
      by_cases ha : T.OnArc d
      · refine Or.inr (Or.inl ⟨hl.trans ((if_neg hn).trans (if_pos ha)), T.exitPoint d,
          T.innerPart d, if T.IsMarked d.1 then 0 else g d, (exitPoint_spec ht ha).1,
          by simp [innerKey, hn, ha], componentOf_glueInner h ht ha, fun hb => ?_⟩)
        rcases eq_mark_or_onSide ht with hside | ⟨r, rfl⟩
        · exact ⟨d, hside, ha, rfl, if_neg hside.1⟩
        · simp only [innerPart, if_pos (T.isMarked_mark r)] at hb
          split_ifs at hb <;> exact absurd hb (by decide)
      · exact Or.inr (Or.inr (Or.inl ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, ha⟩,
          hl.trans ((if_neg hn).trans (if_neg ha)), innerKey_free hn ha, rfl⟩))
  · have hl : glueLabel T U (glueEquiv T U (glueOuter T U d hd)) =
        glueLabel T U (.inr ⟨d, hd⟩) :=
      congrArg _ ((glueEquiv T U).apply_symm_apply _)
    rw [gluedKey_outer h d hd]
    rcases glueKey_inr (T := T) κ s g f f' ⟨d, hd⟩ with ⟨r, hr, hk⟩ | ⟨-, -, hk⟩
    · refine Or.inr (Or.inl ⟨hl.trans (if_pos (hr ▸ onArc_mark (T := U.flip) r)),
        T.exitPoint (T.mark r, 0), _, 0, (exitPoint_spec (region_mark_zero r) (onArc_mark r)).1,
        hk.trans (innerKey_mark κ s g f r), ?_, fun hb => absurd hb (by cases T.dir r <;> decide)⟩)
      obtain rfl : d = (U.mark r, 2) := by
        rw [← U.reflectDart_reflectDart d, hr]
        simp [reflectDart, U.isMarked_mark]
      rw [← componentOf_glue_mark h]
      exact componentOf_glueInner h (region_mark_zero r) (onArc_mark r)
    · by_cases ha : U.flip.OnArc (U.reflectDart d)
      · refine Or.inr (Or.inl ⟨hl.trans (if_pos ha), U.flip.exitPoint (U.reflectDart d), 3, _, ?_,
          hk.trans (if_pos ha), componentOf_glueOuter h hd ha, fun hb => absurd hb (by decide)⟩)
        rw [← dir_flip_eq h]
        exact (exitPoint_spec (flip_of_region_false hd).1 ha).1
      · exact Or.inr (Or.inr (Or.inr ⟨d, hd, ha, hl.trans (if_neg ha), hk.trans (if_neg ha), rfl⟩))

/-- A component with one arc. -/
theorem eq_of_exitComponent_eq {p q q' : ZMod N} (hp : T.dir p = true)
    (hTp : T.exitPoint (T.mark p, 0) = q) (hUp : U.flip.exitPoint (U.mark p, 0) = q)
    (hq' : T.dir q' = false) (he : exitComponent h q' = exitComponent h q) : q' = q := by
  classical
  have hq : T.dir q = false := hTp ▸ (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
  have hiff : ∀ r, T.exitPoint (T.mark r, 0) = q ↔ U.flip.exitPoint (U.mark r, 0) = q := by
    intro r
    cases hr : T.dir r
    · rw [(toExit_mark hr).2, (toExit_flip_mark h hr).2]
    · constructor
      · intro e'
        rw [exitPoint_injOn hr hp (e'.trans hTp.symm), hUp]
      · intro e'
        rw [exitPoint_injOn (T := U.flip) ((dir_flip_eq h r).trans hr) ((dir_flip_eq h p).trans hp)
          (e'.trans hUp.symm), hTp]
  let I : GlueDart T U → Prop := Sum.elim
    (fun d => T.region d.1 = some true ∧ T.OnArc d.1 ∧ T.exitPoint d.1 = q)
    fun d => U.flip.OnArc (U.reflectDart d.1) ∧ U.flip.exitPoint (U.reflectDart d.1) = q
  have hI := (T.glue U h).code.eq_of_componentOf_eq (fun d => I (glueEquiv T U d)) (fun d => ?_)
    (fun d => ?_) he
  · have eq2 : ∀ r, glueEquiv T U (glueOuter T U (U.mark r, 2) (region_mark_two r)) =
        .inr ⟨(U.mark r, 2), region_mark_two r⟩ := fun r => (glueEquiv T U).apply_symm_apply _
    simp only [eq2, I, Sum.elim_inr, reflectDart_mark_two, (toExit_flip_mark h hq).2,
      (toExit_flip_mark h hq').2] at hI
    exact (hI.mpr ⟨onArc_mark (T := U.flip) q, trivial⟩).2
  · refine (congrArg I (glueEquiv_glueEdge (T := T) (U := U) d)).trans ?_
    show I (glueArc T U (glueEquiv T U d)) = I (glueEquiv T U d)
    generalize glueEquiv T U d = v
    rcases v with ⟨w, hw⟩ | ⟨w, hw⟩
    · simp only [I, glueArc, Sum.elim_inl, T.region_edge, onArc_edge, eq_iff_iff]
      exact and_congr_right fun h1 => and_congr_right fun h2 => by rw [exitPoint_edge h1 h2]
    · obtain ⟨hr, -, he'⟩ := flip_of_region_false hw
      have hae : U.flip.OnArc (U.reflectDart (U.code.edge w)) ↔ U.flip.OnArc (U.reflectDart w) :=
        he' ▸ onArc_edge (T := U.flip) _
      simp only [I, glueArc, Sum.elim_inr, hae, eq_iff_iff]
      exact and_congr_right fun h2 => by rw [← he', exitPoint_edge (T := U.flip) hr h2]
  · obtain ⟨w, i⟩ := d
    obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective w
    have hsplit : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
      fun j => by simp [glueEquiv]
    refine (congrArg I (hsplit (i + 2))).trans (Eq.trans ?_ (congrArg I (hsplit i)).symm)
    rcases w with c | r | c
    · simp only [I, glueSplit, Sum.elim_inl, T.region_of_onSide (d := (c.1, i + 2)) c.2,
        T.region_of_onSide (d := (c.1, i)) c.2, true_and, eq_iff_iff]
      rw [show (c.1, i + 2) = T.code.opp (c.1, i) from rfl, onArc_opp, (toExit_opp _).2]
    · have key : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
      have h0 : T.OnArc (T.mark r, 0) := onArc_mark r
      have h2 : U.flip.OnArc (U.mark r, 0) := onArc_mark (T := U.flip) r
      rcases key i with rfl | rfl | rfl | rfl <;>
        simp +decide [I, glueSplit, T.region_mark, h0, h2, hiff r, reflectDart_mark_two,
          show (2 : ZMod 4) + 2 = 0 from rfl]
    · have e1 : U.reflectDart (c.1, i + 2) = U.flip.code.opp (U.reflectDart (c.1, i)) :=
        reflectDart_opp (T := U) (c.1, i)
      simp only [I, glueSplit, Sum.elim_inr, eq_iff_iff]
      exact and_congr (e1 ▸ onArc_opp (T := U.flip) _)
        (by rw [e1, (toExit_opp (T := U.flip) _).2])

namespace IsStacked

variable {h} (S : IsStacked h κ s g f f')
include S

/-- The two darts of a passage have one key. -/
theorem key_opp (x : (T.glue U h).code.Dart) :
    gluedKey T U h κ s g f f' ((T.glue U h).code.opp x) = gluedKey T U h κ s g f f' x := by
  obtain ⟨y, hxy, hy⟩ := exists_passage h x
  suffices e : gluedKey T U h κ s g f f' ((T.glue U h).code.opp y) = gluedKey T U h κ s g f f' y by
    rcases hxy with rfl | rfl
    · exact e
    · rw [(T.glue U h).code.opp_opp, e]
  rcases hy with ⟨d, hd, hs, rfl⟩ | ⟨p, i, hd, hi, rfl⟩ | ⟨d, hd, hs, rfl⟩
  · have hd' : T.region (T.code.opp d) ≠ some false := by
      rw [T.region_of_onSide (d := T.code.opp d) hs]; simp
    rw [opp_glueInner h hs hd hd', gluedKey_inner, gluedKey_inner]
    by_cases ha : T.OnArc d
    · rw [innerKey_onSide (d := T.code.opp d) hs ((onArc_opp _).2 ha), innerKey_onSide hs ha,
        (toExit_opp _).2, S.place_opp _ hs]
    · rw [innerKey_free (by rw [T.region_of_onSide (d := T.code.opp d) hs]; simp)
          (fun h' => ha ((onArc_opp _).1 h')),
        innerKey_free (by rw [T.region_of_onSide hs]; simp) ha, S.stacking_inner.opp]
  · rw [gluedKey_inner]
    rcases hi with rfl | rfl
    · have e : (T.glue U h).code.opp (glueInner T U (T.mark p, 0) hd) =
          glueOuter T U (U.mark p, 2) (region_mark_two p) := by
        rw [glueInner_mark, glueOuter_mark]; rfl
      rw [e, gluedKey_outer]
      exact (if_pos (U.isMarked_mark p)).trans (by rw [markIndex_mark])
    · have h3 : T.region (T.mark p, 3) ≠ some false := by rw [T.region_mark]; decide
      have e : (T.glue U h).code.opp (glueInner T U (T.mark p, 1) hd) =
          glueInner T U (T.mark p, 3) h3 := by
        rw [glueInner_mark, glueInner_mark]; rfl
      rw [e, gluedKey_inner, innerKey_circle _ _ (Or.inr rfl), innerKey_circle _ _ (Or.inl rfl)]
  · have hd' : U.region (U.code.opp d) = some false := U.region_of_onSide (d := U.code.opp d) hs
    rw [opp_glueOuter h hs hd hd', gluedKey_outer, gluedKey_outer]
    show (if U.IsMarked d.1 then _ else _) = if U.IsMarked d.1 then _ else _
    rw [if_neg hs.1, if_neg hs.1]
    unfold outerKey
    rw [show U.reflectDart (U.code.opp d) =
        U.flip.code.opp (U.reflectDart d) from reflectDart_opp d,
      (toExit_opp (T := U.flip) _).1, (toExit_opp (T := U.flip) _).2, S.stacking_outer.opp]
    exact if_congr (onArc_opp (T := U.flip) _) rfl rfl

omit S in
/-- The class of an inside or outside passage. -/
theorem key_passage {y : (T.glue U h).code.Dart}
    (hy : (∃ d hd, T.OnSide true d.1 ∧ y = glueInner T U d hd) ∨
        (∃ p i, ∃ hd, (i = 0 ∨ i = 1) ∧ y = glueInner T U (T.mark p, i) hd) ∨
        ∃ d hd, U.OnSide false d.1 ∧ y = glueOuter T U d hd) :
    (∃ d hd, T.OnSide true d.1 ∧ y = glueInner T U d hd ∧
        (T.OnArc d ∧ T.dir (T.exitPoint d) = false ∧
          gluedKey T U h κ s g f f' y = stackKey 1 (κ (T.exitPoint d))
            ((1 : ZMod 4) - s (T.exitPoint d)).val (g d) ∨
          ¬ T.OnArc d ∧ gluedKey T U h κ s g f f' y = stackKey 2 0 0 (f d))) ∨
      (∃ p hd, y = glueInner T U (T.mark p, 0) hd ∧ T.dir (T.exitPoint (T.mark p, 0)) = false ∧
        gluedKey T U h κ s g f f' y = stackKey 1 (κ (T.exitPoint (T.mark p, 0)))
          ((if T.dir p then 0 else 2) - s (T.exitPoint (T.mark p, 0))).val 0) ∨
      (∃ p hd, y = glueInner T U (T.mark p, 1) hd ∧ gluedKey T U h κ s g f f' y =
          stackKey 0 0 0 p.val) ∨
      ∃ d hd, U.OnSide false d.1 ∧ y = glueOuter T U d hd ∧
        (U.flip.OnArc (U.reflectDart d) ∧ T.dir (U.flip.exitPoint (U.reflectDart d)) = false ∧
          gluedKey T U h κ s g f f' y = stackKey 1 (κ (U.flip.exitPoint (U.reflectDart d)))
            ((3 : ZMod 4) - s (U.flip.exitPoint (U.reflectDart d))).val
            (U.flip.toExit (U.reflectDart d)) ∨
        ¬ U.flip.OnArc (U.reflectDart d) ∧ gluedKey T U h κ s g f f' y =
            stackKey 3 0 0 (f' (U.reflectDart d))) := by
  rcases hy with ⟨d, hd, hs, rfl⟩ | ⟨p, i, hd, hi, rfl⟩ | ⟨d, hd, hs, rfl⟩
  · refine Or.inl ⟨d, hd, hs, rfl, ?_⟩
    rw [gluedKey_inner]
    by_cases ha : T.OnArc d
    · exact Or.inl ⟨ha, (exitPoint_spec (T.region_of_onSide hs) ha).1, innerKey_onSide hs ha⟩
    · exact Or.inr ⟨ha, innerKey_free (by rw [T.region_of_onSide hs]; simp) ha⟩
  · rcases hi with rfl | rfl
    · refine Or.inr (Or.inl ⟨p, hd, rfl, (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1,
        ?_⟩)
      rw [gluedKey_inner, innerKey_mark]
    · refine Or.inr (Or.inr (Or.inl ⟨p, hd, rfl, ?_⟩))
      rw [gluedKey_inner, innerKey_circle _ _ (Or.inl rfl)]
  · refine Or.inr (Or.inr (Or.inr ⟨d, hd, hs, rfl, ?_⟩))
    rw [gluedKey_outer, show glueKey T U κ s g f f' (.inr ⟨d, hd⟩) =
      U.outerKey κ s f' (U.reflectDart d) from if_neg hs.1]
    by_cases ha : U.flip.OnArc (U.reflectDart d)
    · refine Or.inl ⟨ha, ?_, if_pos ha⟩
      rw [← dir_flip_eq h]
      exact (exitPoint_spec (flip_of_region_false hd).1 ha).1
    · exact Or.inr ⟨ha, if_neg ha⟩

/-- Different passages have different keys. -/
theorem key_injective (x₁ x₂ : (T.glue U h).code.Dart)
    (e : gluedKey T U h κ s g f f' x₁ = gluedKey T U h κ s g f f' x₂) :
    x₂ = x₁ ∨ x₂ = (T.glue U h).code.opp x₁ := by
  obtain ⟨y₁, hxy₁, hy₁⟩ := exists_passage h x₁
  obtain ⟨y₂, hxy₂, hy₂⟩ := exists_passage h x₂
  have e' : gluedKey T U h κ s g f f' y₁ = gluedKey T U h κ s g f f' y₂ := by
    rcases hxy₁ with rfl | rfl <;> rcases hxy₂ with rfl | rfl <;>
      simpa only [S.key_opp] using e
  suffices hy : y₂ = y₁ ∨ y₂ = (T.glue U h).code.opp y₁ by
    rcases hxy₁ with rfl | rfl <;> rcases hxy₂ with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [PD.opp_opp]
  have hstage : ∀ u v t : ZMod 4, (u - t).val = (v - t).val → u = v := fun u v t hv =>
    sub_left_injective (ZMod.val_injective 4 hv)
  have hne : ∀ {u v : ZMod 4} {q q' : ZMod N}, T.dir q = false → T.dir q' = false → u ≠ v →
      κ q = κ q' → (u - s q).val = (v - s q').val → False := by
    intro u v q q' hq hq' huv ek ev
    rw [← S.injOn_rank _ _ hq hq' ek] at ev
    exact huv (hstage _ _ _ ev)
  rcases key_passage hy₁ with ⟨d, hd, hs, rfl, k₁⟩ | ⟨p, hd, rfl, hq, k₁⟩ | ⟨p, hd, rfl, k₁⟩ |
      ⟨d, hd, hs, rfl, k₁⟩ <;>
    rcases key_passage hy₂ with ⟨d', hd', hs', rfl, k₂⟩ | ⟨p', hd', rfl, hq', k₂⟩ |
      ⟨p', hd', rfl, k₂⟩ | ⟨d', hd', hs', rfl, k₂⟩
  · have same : d' = d ∨ d' = T.code.opp d := by
      rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;>
        rw [k, k', stackKey_inj] at e' <;> try omega
      · exact S.place_inj d d' hs hs' ha ha' (S.injOn_rank _ _ hq hq' e'.2.1) e'.2.2.2
      · exact S.stacking_inner.injective _ _ e'.2.2.2
    rcases same with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (opp_glueInner h hs hd hd').symm
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rw [k, k₂, stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by cases T.dir p' <;> decide) e'.2.1 e'.2.2.1
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rw [k, k₂, stackKey_inj] at e' <;> omega
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;>
      rw [k, k', stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by decide) e'.2.1 e'.2.2.1
  · exfalso
    rcases k₂ with ⟨ha, hq', k⟩ | ⟨ha, k⟩ <;> rw [k₁, k, stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by cases T.dir p <;> decide) e'.2.1 e'.2.2.1
  · rw [k₁, k₂, stackKey_inj] at e'
    have hq2 := S.injOn_rank _ _ hq hq' e'.2.1
    have hv := e'.2.2.1
    rw [← hq2] at hv
    have hp2 := hstage _ _ _ hv
    obtain rfl : p' = p := by
      cases hp : T.dir p <;> cases hp' : T.dir p' <;> rw [hp, hp'] at hp2
      · rw [(toExit_mark hp).2, (toExit_mark hp').2] at hq2
        exact hq2.symm
      · exact absurd hp2 (by decide)
      · exact absurd hp2 (by decide)
      · exact (exitPoint_injOn hp hp' hq2).symm
    exact Or.inl rfl
  · rw [k₁, k₂, stackKey_inj] at e'
    omega
  · exfalso
    rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;> rw [k₁, k', stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by cases T.dir p <;> decide) e'.2.1 e'.2.2.1
  · exfalso
    rcases k₂ with ⟨ha, hq', k⟩ | ⟨ha, k⟩ <;> rw [k₁, k, stackKey_inj] at e' <;> omega
  · rw [k₁, k₂, stackKey_inj] at e'
    omega
  · rw [k₁, k₂, stackKey_inj] at e'
    obtain rfl : p' = p := (ZMod.val_injective N e'.2.2.2).symm
    exact Or.inl rfl
  · exfalso
    rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;> rw [k₁, k', stackKey_inj] at e' <;> omega
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;>
      rw [k, k', stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by decide) e'.2.1 e'.2.2.1
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rw [k, k₂, stackKey_inj] at e' <;> try omega
    exact hne hq hq' (by cases T.dir p' <;> decide) e'.2.1 e'.2.2.1
  · exfalso
    rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rw [k, k₂, stackKey_inj] at e' <;> omega
  · have same : d' = d ∨ d' = U.code.opp d := by
      have hR : U.reflectDart d' = U.reflectDart d ∨
          U.reflectDart d' = U.flip.code.opp (U.reflectDart d) := by
        rcases k₁ with ⟨ha, hq, k⟩ | ⟨ha, k⟩ <;> rcases k₂ with ⟨ha', hq', k'⟩ | ⟨ha', k'⟩ <;>
          rw [k, k', stackKey_inj] at e' <;> try omega
        · exact eq_or_eq_opp_of_toExit (T := U.flip) (flip_of_region_false hd).1 ha
            (flip_of_region_false hd').1 ha' (S.injOn_rank _ _ hq hq' e'.2.1) e'.2.2.2
        · exact S.stacking_outer.injective _ _ e'.2.2.2
      rcases hR with e1 | e1
      · exact Or.inl (by rw [← U.reflectDart_reflectDart d', e1, U.reflectDart_reflectDart])
      · refine Or.inr ?_
        rw [← U.reflectDart_reflectDart d', e1]
        exact (reflectDart_opp _).trans (congrArg U.code.opp (U.reflectDart_reflectDart d))
    rcases same with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (opp_glueOuter h hs hd hd').symm

omit S in
/-- A passage with the first key of a component is its lowest one. -/
theorem key_le_of_first {x : (T.glue U h).code.Dart} {q : ZMod N}
    (hl : glueLabel T U (glueEquiv T U x) = some none)
    (hx : (T.glue U h).code.componentOf x = exitComponent h q)
    (hk : gluedKey T U h κ s g f f' x = stackKey 1 (κ q) 0 0)
    (hle : ∀ q', T.dir q' = false → exitComponent h q' = exitComponent h q → κ q ≤ κ q')
    (y : (T.glue U h).code.Dart)
    (hy : (T.glue U h).code.componentOf y = (T.glue U h).code.componentOf x) :
    gluedKey T U h κ s g f f' x ≤ gluedKey T U h κ s g f f' y := by
  rcases gluedKey_class h κ s g f f' y with ⟨l, -, -⟩ | ⟨-, q', b, e, hq', k, c, -⟩ |
    ⟨d, hd, l, -, -⟩ | ⟨d, hd, ha, l, -, -⟩
  · rw [glueLabel_eq h hy, hl] at l; cases l
  · rw [hk, k, stackKey_le_iff]
    have := hle q' hq' (c.symm.trans (hy.trans hx))
    omega
  all_goals (rw [glueLabel_eq h hy, hl] at l; simp at l)

/-- The exits on the component of a block that does not begin at the entry. -/
theorem eq_of_single {q q' : ZMod N} (hq : T.dir q = false) (hs : s q ≠ 0) (hq' : T.dir q' = false)
    (he : exitComponent h q' = exitComponent h q) : q' = q := by
  obtain ⟨p, hp, hTp, hUp⟩ := S.single q hq hs
  exact eq_of_exitComponent_eq h hp hTp hUp hq' he

/-- The condition of a stacking at a passage inside. -/
theorem unimodal_inner {d : T.code.Dart} (hs : T.OnSide true d.1) (hd) :
    gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U d hd)) <
        gluedKey T U h κ s g f f' (glueInner T U d hd) ∨
      gluedKey T U h κ s g f f'
          ((T.glue U h).code.edge ((T.glue U h).code.opp (glueInner T U d hd))) <
        gluedKey T U h κ s g f f' (glueInner T U d hd) ∨
      ∀ y, (T.glue U h).code.componentOf y = (T.glue U h).code.componentOf (glueInner T U d hd) →
        gluedKey T U h κ s g f f' (glueInner T U d hd) ≤ gluedKey T U h κ s g f f' y := by
  have hr : T.region d = some true := T.region_of_onSide hs
  have hd2 : T.region (T.code.opp d) ≠ some false := by rw [region_opp hs]; simp
  have e1 : ∀ z hz, gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U z hz)) =
      T.innerKey κ s g f (T.code.edge z) := fun z hz =>
    (congrArg (gluedKey T U h κ s g f f') (glueEdge_inner T U z hz)).trans (gluedKey_inner h _ _)
  rw [opp_glueInner h hs hd hd2, e1, e1, gluedKey_inner]
  have hl : glueLabel T U (glueEquiv T U (glueInner T U d hd)) =
      if T.OnArc d then some none else some (some (.inl (T.code.componentOf d))) :=
    (congrArg _ ((glueEquiv T U).apply_symm_apply _)).trans (if_neg (by rw [hr]; simp))
  by_cases ha : T.OnArc d
  · rw [if_pos ha] at hl
    rcases S.shape d hs ha with l | l | ⟨hs1, hg⟩
    · exact Or.inl l
    · exact Or.inr (Or.inl l)
    · refine Or.inr (Or.inr fun y hy => ?_)
      rw [innerKey_onSide hs ha, hs1, sub_self, ZMod.val_zero]
      rcases gluedKey_class h κ s g f f' y with ⟨l, -, -⟩ | ⟨-, q', b, e, hq', k, hc, hb⟩ |
        ⟨z, hz, l, -, -⟩ | ⟨z, hz, ha', l, -, -⟩
      · rw [glueLabel_eq h hy, hl] at l; cases l
      · obtain rfl : q' = T.exitPoint d := S.eq_of_single (exitPoint_spec hr ha).1
          (by rw [hs1]; decide) hq'
          (hc.symm.trans (hy.trans (componentOf_glueInner h hr ha)))
        rw [k, stackKey_le_iff, hs1]
        rcases Nat.eq_zero_or_pos (b - 1 : ZMod 4).val with h0 | h0
        · obtain ⟨z, hz1, hz2, hz3, rfl⟩ := hb (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
          have := hg z hz1 hz2 hz3
          omega
        · omega
      all_goals (rw [glueLabel_eq h hy, hl] at l; simp at l)
  · rw [if_neg ha] at hl
    have k1 : ∀ z, T.region z = some true → ¬ T.OnArc z →
        T.innerKey κ s g f (T.code.edge z) = stackKey 2 0 0 (f (T.code.edge z)) :=
      fun z hz hz' => innerKey_free (by rw [T.region_edge, hz]; simp)
        fun h' => hz' ((onArc_edge _).1 h')
    rw [innerKey_free (by rw [hr]; simp) ha, k1 d hr ha,
      k1 _ (region_opp hs) fun h' => ha ((onArc_opp _).1 h')]
    rcases S.stacking_inner.unimodal d with l | l | l
    · exact Or.inl (by rw [stackKey_lt_iff]; omega)
    · exact Or.inr (Or.inl (by rw [stackKey_lt_iff]; omega))
    · refine Or.inr (Or.inr fun y hy => ?_)
      rcases gluedKey_class h κ s g f f' y with ⟨l', -, -⟩ | ⟨l', -⟩ | ⟨z, hz, l', k, -⟩ |
        ⟨z, hz, ha', l', -, -⟩
      · rw [glueLabel_eq h hy, hl] at l'; cases l'
      · rw [glueLabel_eq h hy, hl] at l'; simp at l'
      · rw [glueLabel_eq h hy, hl] at l'
        simp only [Option.some.injEq, Sum.inl.injEq] at l'
        rw [k, stackKey_le_iff]
        have := l z l'.symm
        omega
      · rw [glueLabel_eq h hy, hl] at l'; simp at l'

/-- The condition of a stacking at a passage outside. -/
theorem unimodal_outer {d : U.code.Dart} (hs : U.OnSide false d.1) (hd) :
    gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueOuter T U d hd)) <
        gluedKey T U h κ s g f f' (glueOuter T U d hd) ∨
      gluedKey T U h κ s g f f'
          ((T.glue U h).code.edge ((T.glue U h).code.opp (glueOuter T U d hd))) <
        gluedKey T U h κ s g f f' (glueOuter T U d hd) ∨
      ∀ y, (T.glue U h).code.componentOf y = (T.glue U h).code.componentOf (glueOuter T U d hd) →
        gluedKey T U h κ s g f f' (glueOuter T U d hd) ≤ gluedKey T U h κ s g f f' y := by
  obtain ⟨hr, ho, he⟩ := flip_of_region_false hd
  have hd2 : U.region (U.code.opp d) = some false := U.region_of_onSide (d := U.code.opp d) hs
  have e1 : ∀ z hz, gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueOuter T U z hz)) =
      glueKey T U κ s g f f' (.inr ⟨U.code.edge z, by rw [U.region_edge]; exact hz⟩) := fun z hz =>
    (congrArg (gluedKey T U h κ s g f f') (glueEdge_outer T U z hz)).trans (gluedKey_outer h _ _)
  have hro : U.reflectDart (U.code.opp d) = U.flip.code.opp (U.reflectDart d) := reflectDart_opp d
  have hl : glueLabel T U (glueEquiv T U (glueOuter T U d hd)) =
      if U.flip.OnArc (U.reflectDart d) then some none
      else some (some (.inr (U.flip.code.componentOf (U.reflectDart d)))) :=
    congrArg _ ((glueEquiv T U).apply_symm_apply _)
  rw [opp_glueOuter h hs hd hd2, e1, e1, gluedKey_outer, show glueKey T U κ s g f f' (.inr ⟨d, hd⟩)
    = U.outerKey κ s f' (U.reflectDart d) from if_neg hs.1]
  by_cases ha : U.flip.OnArc (U.reflectDart d)
  · have hstep : ∀ z hz, U.flip.OnArc (U.reflectDart z) →
        U.flip.exitPoint (U.reflectDart z) = U.flip.exitPoint (U.reflectDart d) →
        U.flip.toExit (U.reflectDart z) = U.flip.toExit (U.reflectDart d) → U.ori.out z = false →
        glueKey T U κ s g f f' (.inr ⟨U.code.edge z, by rw [U.region_edge]; exact hz⟩) <
          U.outerKey κ s f' (U.reflectDart d) := by
      intro z hz haz eq et hout
      obtain ⟨b, e, hb, hk⟩ := glueKey_step h (κ := κ) (s := s) (g := g) (f := f) (f' := f')
        hz haz hout
      rw [hk, eq, show U.outerKey κ s f' (U.reflectDart d) = _ from if_pos ha, stackKey_lt_iff]
      rw [et] at hb
      refine Or.inr ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, hlt⟩
      · have key : ∀ u : ZMod 4, u ≠ 3 → ((2 : ZMod 4) - u).val < (3 - u).val := by decide
        exact Or.inl (key _ (S.ne_three _))
      · exact Or.inr ⟨rfl, hlt⟩
    cases hout : U.ori.out d
    · exact Or.inl (hstep d hd ha rfl rfl hout)
    · refine Or.inr (Or.inl (hstep _ hd2 ?_ ?_ ?_ (by rw [U.ori.out_opp, hout]; rfl)))
      · rw [hro]; exact (onArc_opp (T := U.flip) _).2 ha
      · rw [hro]; exact (toExit_opp (T := U.flip) _).2
      · rw [hro]; exact (toExit_opp (T := U.flip) _).1
  · rw [if_neg ha] at hl
    have kfree : ∀ z hz, ¬ U.flip.OnArc (U.reflectDart z) →
        glueKey T U κ s g f f' (.inr ⟨U.code.edge z, by rw [U.region_edge]; exact hz⟩) =
          stackKey 3 0 0 (f' (U.flip.code.edge (U.reflectDart z))) := fun z hz hz' => by
      obtain ⟨-, -, he'⟩ := flip_of_region_false (d := z) hz
      have hz'' : ¬ U.flip.OnArc (U.reflectDart (U.code.edge z)) :=
        he' ▸ fun h' => hz' ((onArc_edge (T := U.flip) _).1 h')
      rcases glueKey_inr (T := T) κ s g f f' ⟨U.code.edge z, by rw [U.region_edge]; exact hz⟩ with
        ⟨r, hr', -⟩ | ⟨-, -, hkr⟩
      · exact absurd (hr' ▸ onArc_mark (T := U.flip) r) hz''
      · rw [he']
        exact hkr.trans (if_neg hz'')
    rw [kfree d hd ha, kfree _ hd2 (hro ▸ fun h' => ha ((onArc_opp (T := U.flip) _).1 h')),
      show U.outerKey κ s f' (U.reflectDart d) = _ from if_neg ha, hro]
    rcases S.stacking_outer.unimodal (U.reflectDart d) with l | l | l
    · exact Or.inl (by rw [stackKey_lt_iff]; omega)
    · exact Or.inr (Or.inl (by rw [stackKey_lt_iff]; omega))
    · refine Or.inr (Or.inr fun y hy => ?_)
      rcases gluedKey_class h κ s g f f' y with ⟨l', -, -⟩ | ⟨l', -⟩ | ⟨z, hz, l', -, -⟩ |
        ⟨z, hz, ha', l', k, -⟩
      · rw [glueLabel_eq h hy, hl] at l'; cases l'
      · rw [glueLabel_eq h hy, hl] at l'; simp at l'
      · rw [glueLabel_eq h hy, hl] at l'; simp at l'
      · rw [glueLabel_eq h hy, hl] at l'
        simp only [Option.some.injEq, Sum.inr.injEq] at l'
        rw [k, stackKey_le_iff]
        have := l (U.reflectDart z) l'.symm
        omega

omit S in
/-- The condition of a stacking at a passage of the circle. -/
theorem unimodal_circle (p : ZMod N) (hd) :
    gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U (T.mark p, 1) hd)) <
        gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 1) hd) ∨
      ∀ y, (T.glue U h).code.componentOf y =
          (T.glue U h).code.componentOf (glueInner T U (T.mark p, 1) hd) →
        gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 1) hd) ≤
            gluedKey T U h κ s g f f' y := by
  rw [show gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U (T.mark p, 1) hd)) =
    T.innerKey κ s g f (T.code.edge (T.mark p, 1)) from
      (congrArg (gluedKey T U h κ s g f f') (glueEdge_inner T U _ hd)).trans (gluedKey_inner h _ _),
    gluedKey_inner, T.edge_circle', innerKey_circle _ _ (Or.inr rfl),
    innerKey_circle _ _ (Or.inl rfl)]
  by_cases h0 : p.val = 0
  · refine Or.inr fun y hy => ?_
    have hl : glueLabel T U (glueEquiv T U (glueInner T U (T.mark p, 1) hd)) = none :=
      (congrArg _ ((glueEquiv T U).apply_symm_apply _)).trans (if_pos (by rw [T.region_mark]; rfl))
    rcases gluedKey_class h κ s g f f' y with ⟨-, ⟨p', k⟩, -⟩ | ⟨l, -⟩ | ⟨z, hz, l, -, -⟩ |
      ⟨z, hz, ha, l, -, -⟩
    · rw [k, stackKey_le_iff]; omega
    all_goals (rw [glueLabel_eq h hy, hl] at l; cases l)
  · refine Or.inl ?_
    rw [stackKey_lt_iff]
    have h1 : 1 ≤ p.val := Nat.one_le_iff_ne_zero.2 h0
    have hN : 1 < N := lt_of_le_of_lt h1 p.val_lt
    have : Fact (1 < N) := ⟨hN⟩
    rw [ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
    omega

/-- The condition of a stacking at the passage of a marked crossing. -/
theorem unimodal_mark (p : ZMod N) (hd) :
    gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U (T.mark p, 0) hd)) <
        gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 0) hd) ∨
      gluedKey T U h κ s g f f' ((T.glue U h).code.edge ((T.glue U h).code.opp (glueInner T U
          (T.mark p, 0) hd))) <
        gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 0) hd) ∨
      ∀ y, (T.glue U h).code.componentOf y =
          (T.glue U h).code.componentOf (glueInner T U (T.mark p, 0) hd) →
        gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 0) hd) ≤
            gluedKey T U h κ s g f f' y := by
  have e : (T.glue U h).code.opp (glueInner T U (T.mark p, 0) hd) =
      glueOuter T U (U.mark p, 2) (region_mark_two p) := by
    rw [glueInner_mark, glueOuter_mark]; rfl
  have hl : glueLabel T U (glueEquiv T U (glueInner T U (T.mark p, 0) hd)) = some none :=
    (congrArg _ ((glueEquiv T U).apply_symm_apply _)).trans
      ((if_neg (by rw [region_mark_zero]; simp)).trans (if_pos (onArc_mark p)))
  have hc : (T.glue U h).code.componentOf (glueInner T U (T.mark p, 0) hd) =
      exitComponent h (T.exitPoint (T.mark p, 0)) :=
    componentOf_glueInner h (region_mark_zero p) (onArc_mark p)
  have hk : gluedKey T U h κ s g f f' (glueInner T U (T.mark p, 0) hd) =
      stackKey 1 (κ (T.exitPoint (T.mark p, 0)))
      ((if T.dir p then 0 else 2) - s (T.exitPoint (T.mark p, 0))).val 0 := by
    rw [gluedKey_inner, innerKey_mark]
  have e1 : gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueInner T U (T.mark p, 0) hd)) =
      T.innerKey κ s g f (T.code.edge (T.mark p, 0)) :=
    (congrArg (gluedKey T U h κ s g f f') (glueEdge_inner T U _ hd)).trans (gluedKey_inner h _ _)
  have e2 : gluedKey T U h κ s g f f' ((T.glue U h).code.edge (glueOuter T U (U.mark p, 2)
      (region_mark_two p))) =
      glueKey T U κ s g f f' (.inr ⟨U.code.edge (U.mark p, 2),
        by rw [U.region_edge]; exact region_mark_two p⟩) :=
    (congrArg (gluedKey T U h κ s g f f') (glueEdge_outer T U _ _)).trans (gluedKey_outer h _ _)
  have key : ∀ u : ZMod 4, u ≠ 3 → u = 0 ∨ u = 1 ∨ u = 2 := by decide
  rw [e, e2, e1]
  cases hdir : T.dir p
  · -- an exit
    have ep : T.exitPoint (T.mark p, 0) = p := (toExit_mark hdir).2
    rw [ep, hdir, if_neg (by simp)] at hk
    rw [ep] at hc
    by_cases h2 : s p = 2
    · refine Or.inr (Or.inr fun y hy => key_le_of_first hl hc (by rw [hk, h2]; rfl)
        (fun q' hq' he => ?_) y hy)
      rw [S.eq_of_single hdir (by rw [h2]; decide) hq' he]
    · refine Or.inl ?_
      rw [hk]
      have hy : T.region (T.code.edge (T.mark p, 0)) = some true := by
        rw [T.region_edge, region_mark_zero]
      have hay : T.OnArc (T.code.edge (T.mark p, 0)) := (onArc_edge _).2 (onArc_mark p)
      have eq : T.exitPoint (T.code.edge (T.mark p, 0)) = p :=
        (exitPoint_edge (region_mark_zero p) (onArc_mark p)).trans ep
      have hout : T.ori.out (T.code.edge (T.mark p, 0)) = true := by
        rw [T.ori.out_edge, show T.ori.out (T.mark p, 0) = false from hdir]; rfl
      rcases eq_mark_or_onSide hy with hside | ⟨r, hr⟩
      · rw [innerKey_onSide hside hay, eq, stackKey_lt_iff]
        refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        rcases key _ (S.ne_three p) with e' | e' | e'
        · rw [e']; decide
        · rw [e']; decide
        · exact absurd e' h2
      · have h1 : s p ≠ 1 := fun e' =>
          S.nonempty p hdir e' (by rw [hr]; exact T.isMarked_mark r)
        rw [hr] at hout eq ⊢
        rw [innerKey_mark, eq, show T.dir r = true from hout, if_pos rfl, stackKey_lt_iff]
        refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        rcases key _ (S.ne_three p) with e' | e' | e'
        · rw [e']; decide
        · exact absurd e' h1
        · exact absurd e' h2
  · -- an entry
    rw [hdir, if_pos rfl] at hk
    have hq := (exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)).1
    have hout : U.ori.out (U.mark p, 2) = false := by
      rw [U.out_mark, if_neg (by decide), if_pos rfl, ← h p, hdir]; rfl
    obtain ⟨b, e', hb, hpred⟩ := glueKey_step h (κ := κ) (s := s) (g := g) (f := f) (f' := f')
      (region_mark_two p) (by rw [reflectDart_mark_two]; exact onArc_mark (T := U.flip) p) hout
    rw [reflectDart_mark_two] at hpred hb
    have hb' : b = 2 ∨ b = 3 := hb.imp And.left And.left
    by_cases hqq : T.exitPoint (T.mark p, 0) = U.flip.exitPoint (U.mark p, 0)
    · by_cases h0 : s (T.exitPoint (T.mark p, 0)) = 0
      · refine Or.inr (Or.inr fun y hy => key_le_of_first hl hc (by rw [hk, h0]; rfl)
          (fun q' hq' he => ?_) y hy)
        rw [eq_of_exitComponent_eq h hdir rfl hqq.symm hq' he]
      · refine Or.inr (Or.inl ?_)
        rw [hpred, hk, ← hqq, stackKey_lt_iff]
        refine Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
        rcases key _ (S.ne_three (T.exitPoint (T.mark p, 0))) with e1 | e1 | e1
        · exact absurd e1 h0
        all_goals (rcases hb' with rfl | rfl <;> rw [e1] <;> decide)
    · have h0 : s (T.exitPoint (T.mark p, 0)) = 0 := by
        by_contra hne
        obtain ⟨p', hp', hTp, hUp⟩ := S.single _ hq hne
        obtain rfl := exitPoint_injOn hp' hdir hTp
        exact hqq hUp.symm
      rcases S.succ p hdir with e1 | e1 | e1
      · exact absurd e1 hqq
      · refine Or.inr (Or.inl ?_)
        rw [hpred, hk, stackKey_lt_iff]
        exact Or.inr ⟨rfl, Or.inl e1⟩
      · exact Or.inr (Or.inr fun y hy =>
          key_le_of_first hl hc (by rw [hk, h0]; rfl) e1 y hy)

/-- The components occupy disjoint intervals of keys. -/
theorem separated (d₁ d₂ d' : (T.glue U h).code.Dart)
    (h12 : (T.glue U h).code.componentOf d₂ = (T.glue U h).code.componentOf d₁)
    (h' : (T.glue U h).code.componentOf d' ≠ (T.glue U h).code.componentOf d₁)
    (hlt : gluedKey T U h κ s g f f' d₁ <
        gluedKey T U h κ s g f f' d') : gluedKey T U h κ s g f f' d₂ <
            gluedKey T U h κ s g f f' d' := by
  have hl := glueLabel_eq h h12
  rcases gluedKey_class h κ s g f f' d₁ with ⟨l₁, ⟨p₁, k₁⟩, c₁⟩ |
      ⟨l₁, q₁, u₁, e₁, hq₁, k₁, c₁, -⟩ | ⟨a₁, ha₁, l₁, k₁, c₁⟩ | ⟨a₁, hb₁, ha₁, l₁, k₁, c₁⟩ <;>
    rcases gluedKey_class h κ s g f f' d₂ with ⟨l₂, ⟨p₂, k₂⟩, c₂⟩ |
      ⟨l₂, q₂, u₂, e₂, hq₂, k₂, c₂, -⟩ | ⟨a₂, ha₂, l₂, k₂, c₂⟩ | ⟨a₂, hb₂, ha₂, l₂, k₂, c₂⟩ <;>
    rw [l₁, l₂] at hl <;>
    simp only [reduceCtorEq, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at hl <;>
    rcases gluedKey_class h κ s g f f' d' with ⟨-, ⟨p₃, k₃⟩, c₃⟩ |
      ⟨-, q₃, u₃, e₃, hq₃, k₃, c₃, -⟩ | ⟨a₃, ha₃, -, k₃, c₃⟩ | ⟨a₃, hb₃, ha₃, -, k₃, c₃⟩ <;>
    rw [k₁, k₃, stackKey_lt_iff] at hlt <;> rw [k₂, k₃, stackKey_lt_iff] <;> try omega
  · exact absurd (c₃.trans c₁.symm) h'
  · have hne : κ q₁ ≠ κ q₃ := fun e => h' (c₃.trans
      ((congrArg (exitComponent h) (S.injOn_rank _ _ hq₁ hq₃ e).symm).trans c₁.symm))
    exact Or.inr ⟨rfl, Or.inl (S.contiguous q₁ q₂ q₃ hq₁ hq₂ hq₃
      (c₂.symm.trans (h12.trans c₁)) (fun e => h' (c₃.trans (e.trans c₁.symm))) (by omega))⟩
  · have hne : T.code.componentOf a₃ ≠ T.code.componentOf a₁ := fun e =>
      h' (c₃.trans (((componentOf_glue_free_iff h ha₃ ha₁).2 e).trans c₁.symm))
    have := S.stacking_inner.separated a₁ a₂ a₃ hl hne (by omega)
    omega
  · have hne : U.flip.code.componentOf (U.reflectDart a₃) ≠
        U.flip.code.componentOf (U.reflectDart a₁) := fun e =>
      h' (c₃.trans ((componentOf_glueOuter_free h hb₃ hb₁ ha₃ ha₁ e).trans c₁.symm))
    have := S.stacking_outer.separated (U.reflectDart a₁) (U.reflectDart a₂) (U.reflectDart a₃)
      hl hne (by omega)
    omega

/-- **The value of a stacked glued code.** -/
theorem value_eq_pow (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) :
    value a z δ T U = δ ^ ((T.glue U h).code.numComponentsB - 1) := by
  obtain ⟨H, hH⟩ := exists_nat_of_key (gluedKey T U h κ s g f f')
  have hle : ∀ x y, H x ≤ H y ↔ gluedKey T U h κ s g f f' x ≤
      gluedKey T U h κ s g f f' y := fun x y => by rw [← not_lt, ← not_lt, hH]
  have heq : ∀ x y, H x = H y ↔ gluedKey T U h κ s g f f' x =
      gluedKey T U h κ s g f f' y := fun x y => by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have hstack : IsStacking (T.glue U h).code H := by
    refine ⟨fun x => (heq _ _).2 (S.key_opp x), fun x y e => S.key_injective x y ((heq _ _).1 e),
      fun x => ?_, fun d₁ d₂ d' h12 h' hlt =>
        (hH _ _).2 (S.separated d₁ d₂ d' h12 h' ((hH _ _).1 hlt))⟩
    obtain ⟨y, hxy, hy⟩ := exists_passage h x
    have hy' : gluedKey T U h κ s g f f' ((T.glue U h).code.edge y) < gluedKey T U h κ s g f f' y ∨
        gluedKey T U h κ s g f f' ((T.glue U h).code.edge ((T.glue U h).code.opp y)) <
            gluedKey T U h κ s g f f' y ∨
        ∀ w, (T.glue U h).code.componentOf w =
            (T.glue U h).code.componentOf y → gluedKey T U h κ s g f f' y ≤
                gluedKey T U h κ s g f f' w := by
      rcases hy with ⟨d, hd, hs, rfl⟩ | ⟨p, i, hd, rfl | rfl, rfl⟩ | ⟨d, hd, hs, rfl⟩
      · exact S.unimodal_inner hs hd
      · exact S.unimodal_mark p hd
      · exact (unimodal_circle p hd).imp id Or.inr
      · exact S.unimodal_outer hs hd
    simp only [hH, hle]
    rcases hxy with rfl | rfl
    · exact hy'
    · rw [(T.glue U h).code.opp_opp, S.key_opp, (T.glue U h).code.componentOf_opp]
      exact or_left_comm.1 hy'
  have htarget : ∀ x, (T.glue U h).code.oddOver x = target (T.glue U h).code H x := by
    intro x
    obtain ⟨w, rfl⟩ := (glueNumber T U).symm.surjective x
    have hsplit : ∀ j, glueEquiv T U ((glueNumber T U).symm w, j) = glueSplit T U (w, j) :=
      fun j => by simp [glueEquiv]
    have ht : target (T.glue U h).code H ((glueNumber T U).symm w) =
        decide (glueKey T U κ s g f f' (glueSplit T U (w, 1)) <
          glueKey T U κ s g f f' (glueSplit T U (w, 0))) := by
      unfold target
      rw [← hsplit 1, ← hsplit 0]
      exact decide_eq_decide.2 (hH _ _)
    rw [ht]
    refine (congrArg (glueOver T U) (hsplit 1)).trans ?_
    rcases w with c | p | c
    · exact S.over_inner c.1 c.2
    · have h0 : T.dir p = true ∨ T.dir p = false := by cases T.dir p <;> simp
      simp +decide [glueSplit, glueOver, glueKey, innerKey_mark, innerKey_circle,
        stackKey_lt_iff, show T.code.isOver (T.mark p, 1) = true from T.circle_over p]
    · refine (S.over_outer c.1 c.2).trans ?_
      simp only [glueSplit, glueKey, Sum.elim_inr, if_neg c.2.1]
  rw [value_eq h]
  exact homflyValue_of_isStacking hδ (T.glue U h).diagram (T.glue U h).code.isPlanar hstack htarget

end IsStacked

end Keys

end MarkedCode

end Mutation

end LinkPoly
