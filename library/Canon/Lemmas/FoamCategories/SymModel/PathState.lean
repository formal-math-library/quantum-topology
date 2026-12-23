/-
Path models of 2-categories given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel

/-!
# Path models of presented 2-categories

In a state model of a presented 2-category a state of a word is any allowed list of labels.  In
a colouring model of foams the labels of two neighbouring regions are tied by the letter between
them: the colouring on one side of a vertex determines or restricts that on the other side.  A
path model has such a relation `step l c c'` for every letter `l`, from the label `c` on its
right to `c'` on its left, and its states are the paths.  A generator acts by sending a path of
its source to a combination of paths of its target with the same two ends, so generators in
different places commute.  These are the path models of
`Canon.Lemmas.Bicategory.PresentedPathModel` read from the right, with both ends of a path named,
and soundness is theirs.

* `FoamCat.SymModel.IsPath`, `FoamCat.SymModel.IsPathState`: paths and states.
* `FoamCat.SymModel.isPathState_iff`: the states are the paths of that model.
* `FoamCat.SymModel.pathOp_eq_zero_of_mem_ideal`: if the given relations vanish on the paths,
  every relation between two words does.
-/

namespace FoamCat.SymModel

open PresentedBicategory

universe u₁ u₂ u₃ u₄ u₅

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]

section Paths

variable (step : L → Λ → Λ → Prop)

/-- `IsPath step w c c' s`: the list `s` of labels, from left to right, is a path of the word
`w` from the label `c` on its right to the label `c'` on its left. -/
def IsPath : List L → Λ → Λ → List Λ → Prop
  | [], c, c', s => c' = c ∧ s = [c]
  | l :: w, c, c'', s => ∃ c' s', IsPath w c c' s' ∧ step l c' c'' ∧ s = c'' :: s'

variable {step}

/-- A path begins with its left end. -/
theorem IsPath.exists_cons {w : List L} {c c' : Λ} {s : List Λ} (h : IsPath step w c c' s) :
    ∃ t, s = c' :: t := by
  cases w with
  | nil => exact ⟨[], by simp [h.2, h.1]⟩
  | cons l w =>
    obtain ⟨_, s', -, -, rfl⟩ := h
    exact ⟨s', rfl⟩

/-- A path ends with its right end. -/
theorem IsPath.exists_concat {w : List L} {c c' : Λ} {s : List Λ} (h : IsPath step w c c' s) :
    ∃ t, s = t ++ [c] := by
  induction w generalizing c' s with
  | nil => exact ⟨[], h.2⟩
  | cons l w ih =>
    obtain ⟨_, s', h', -, rfl⟩ := h
    obtain ⟨t, rfl⟩ := ih h'
    exact ⟨c' :: t, rfl⟩

/-- A path has one label more than its word has letters. -/
theorem IsPath.length_eq {w : List L} {c c' : Λ} {s : List Λ} (h : IsPath step w c c' s) :
    s.length = w.length + 1 := by
  induction w generalizing c' s with
  | nil => simp [h.2]
  | cons l w ih =>
    obtain ⟨_, s', h', -, rfl⟩ := h
    simp [ih h']

/-- A path of a concatenation is a path of each part, meeting in one label. -/
theorem isPath_append {u v : List L} {c c'' : Λ} {s : List Λ} :
    IsPath step (u ++ v) c c'' s ↔ ∃ c' pre t, IsPath step u c' c'' (pre ++ [c']) ∧
      IsPath step v c c' t ∧ s = pre ++ t := by
  induction u generalizing c'' s with
  | nil =>
    refine ⟨fun h => ⟨c'', [], s, ⟨rfl, rfl⟩, h, rfl⟩, ?_⟩
    rintro ⟨c', pre, t, ⟨rfl, h⟩, ht, rfl⟩
    obtain rfl : pre = [] := by simpa using h
    exact ht
  | cons l u ih =>
    constructor
    · rintro ⟨d, s', h, hs, rfl⟩
      obtain ⟨c', pre, t, hu, hv, rfl⟩ := ih.1 h
      exact ⟨c', c'' :: pre, t, ⟨d, pre ++ [c'], hu, hs, rfl⟩, hv, rfl⟩
    · rintro ⟨c', pre, t, ⟨d, s', hu, hs, e⟩, hv, rfl⟩
      obtain ⟨pre', rfl⟩ := hu.exists_concat
      rw [← List.cons_append] at e
      obtain ⟨rfl, -⟩ := List.append_inj' e rfl
      exact ⟨d, pre' ++ t, ih.2 ⟨c', pre', t, hu, hv, rfl⟩, hs, rfl⟩

end Paths

section Model

variable (step : L → Λ → Λ → Prop) (ok : X → Λ → Prop)

/-- A state of the word `w` over the object `a`: a path that starts at a label allowed at `a`. -/
def IsPathState (a : X) (w : List L) (s : List Λ) : Prop :=
  ∃ c c', ok a c ∧ IsPath step w c c' s

/-- A local operator sends every path of the source of its generator to a combination of paths of
the target with the same two ends. -/
def KeepsEnds (reg : G → X) (dom cod : G → List L) (loc : G → List Λ → (List Λ →₀ k)) : Prop :=
  ∀ g t c c', ok (reg g) c → IsPath step (dom g) c c' t →
    loc g t ∈ Finsupp.supported k k {t' | IsPath step (cod g) c c' t'}

/-- The letters carry allowed labels to allowed labels. -/
def StepsAllowed (act : L → X → X) : Prop :=
  ∀ l a c c', ok a c → step l c c' → ok (act l a) c'

variable {step ok} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {loc : G → List Λ → (List Λ →₀ k)}

/-- The left end of a path is allowed at the target of its word. -/
theorem StepsAllowed.ok_of_isPath (hok : StepsAllowed step ok act) {a : X} {w : List L}
    {c c' : Λ} {s : List Λ} (hc : ok a c) (h : IsPath step w c c' s) :
    ok (wordAct act w a) c' := by
  induction w generalizing c' s with
  | nil => exact h.1 ▸ hc
  | cons l w ih =>
    obtain ⟨d, s', h', hs, -⟩ := h
    exact hok _ _ _ _ (ih h') hs

/-- A state of `u ++ x ++ v` is made of the other labels of a path of `u`, a state of `x`, and
the other labels of a path of `v`. -/
theorem IsPathState.exists_context (hok : StepsAllowed step ok act) {a : X} {u x v : List L}
    {s : List Λ} (h : IsPathState step ok a (u ++ x ++ v) s) :
    ∃ c c₁ c₂ c₃ pre t post, s = pre ++ t ++ post ∧ pre.length = u.length ∧
      post.length = v.length ∧ ok a c ∧ ok (wordAct act v a) c₁ ∧
      IsPath step u c₂ c₃ (pre ++ [c₂]) ∧ IsPath step x c₁ c₂ t ∧
      IsPath step v c c₁ (c₁ :: post) := by
  obtain ⟨c, c₃, hc, h⟩ := h
  rw [List.append_assoc] at h
  obtain ⟨c₂, pre, r, hu, hr, rfl⟩ := isPath_append.1 h
  obtain ⟨c₁, pre', r', hx, hv, rfl⟩ := isPath_append.1 hr
  obtain ⟨post, rfl⟩ := hv.exists_cons
  refine ⟨c, c₁, c₂, c₃, pre, pre' ++ [c₁], post, by simp, ?_, ?_, hc,
    hok.ok_of_isPath hc hv, hu, hx, hv⟩
  · simpa using hu.length_eq
  · simpa using hv.length_eq

omit [CommRing k] in
/-- A path of a word is a chain of it, read from the right, with these two ends. -/
theorem isPath_iff_isChain {w : List L} {c c' : Λ} {s : List Λ} :
    IsPath step w c c' s ↔
      IsChain (fun l d d' => step l d' d) w s ∧ s.head? = some c' ∧ s.getLast? = some c := by
  induction w generalizing c' s with
  | nil =>
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨c', rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨d, rfl⟩, h, h'⟩
      simp_all [IsPath]
  | cons l w ih =>
    constructor
    · rintro ⟨d, s', h, hs, rfl⟩
      obtain ⟨t, rfl⟩ := h.exists_cons
      obtain ⟨h₁, -, h₃⟩ := ih.1 h
      exact ⟨⟨c', d, t, rfl, hs, h₁⟩, rfl, by simpa using h₃⟩
    · rintro ⟨⟨d, d', t, rfl, hs, h⟩, h₁, h₂⟩
      obtain rfl : d = c' := by simpa using h₁
      exact ⟨d', _, ih.2 ⟨h, rfl, by simpa using h₂⟩, hs, rfl⟩

omit [CommRing k] in
/-- The states are the paths with these allowed labels. -/
theorem isPathState_iff {a : X} {w : List L} {s : List Λ} :
    IsPathState step ok a w s ↔
      PresentedBicategory.IsPath ok (fun l d d' => step l d' d) a w s := by
  constructor
  · rintro ⟨c, c', hc, h⟩
    obtain ⟨h₁, -, h₃⟩ := isPath_iff_isChain.1 h
    exact ⟨h₁, c, h₃, hc⟩
  · rintro ⟨h, c, hc, hok⟩
    obtain ⟨c', t, rfl⟩ := h.exists_cons
    exact ⟨c, c', hok, isPath_iff_isChain.2 ⟨h, rfl, hc⟩⟩

omit [CommRing k] in
/-- Letters that carry allowed labels do so for paths read from the right. -/
theorem StepsAllowed.flip (hok : StepsAllowed step ok act) (l : L) (a : X) (c d : Λ)
    (h : step l d c) (hd : ok a d) : ok (act l a) c :=
  hok l a d c hd h

/-- Operators that keep the ends send paths to chains with the same two ends. -/
theorem KeepsEnds.mem_supported (hloc : KeepsEnds step ok reg dom cod loc) (g : G) (t : List Λ)
    (ht : PresentedBicategory.IsPath ok (fun l d d' => step l d' d) (reg g) (dom g) t) :
    loc g t ∈ Finsupp.supported k k {t' | IsChain (fun l d d' => step l d' d) (cod g) t' ∧
      t'.head? = t.head? ∧ t'.getLast? = t.getLast?} := by
  obtain ⟨c, c', hc, h⟩ := isPathState_iff.2 ht
  obtain ⟨-, h₂, h₃⟩ := isPath_iff_isChain.1 h
  refine Finsupp.supported_mono (fun t' ht' => ?_) (hloc g t c c' hc h)
  obtain ⟨h₁', h₂', h₃'⟩ := isPath_iff_isChain.1 ht'
  exact ⟨h₁', h₂'.trans h₂.symm, h₃'.trans h₃.symm⟩

variable (hok : StepsAllowed step ok act) (hloc : KeepsEnds step ok reg dom cod loc)
include hok hloc

/-- The operator of a layer sends states of its source to combinations of states of its target. -/
theorem labelOp_mem_pathStates {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    {s : List Λ} (hs : IsPathState step ok a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1) ∈
      Finsupp.supported k k {t | IsPathState step ok a (l.1 ++ cod l.2.1 ++ l.2.2) t} :=
  Finsupp.supported_mono (fun _ => isPathState_iff.2)
    (labelOp_mem_paths hok.flip hloc.mem_supported h1 (isPathState_iff.1 hs))

variable {R : X → List L → List L → Set (PreCell k L G)}

/-- **Soundness of a path model**: if the given relations act by zero on the states of their
sources, so does every relation between two words. -/
theorem pathOp_eq_zero_of_mem_ideal
    (hR : ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
      ∀ c c' s, ok b c → IsPath step x c c' s → stateOp loc ρ (Finsupp.single s 1) = 0)
    {a : X} {x y : List L} {m : PreCell k L G} (hm : m ∈ ideal k act reg dom cod R a x y)
    {v : List Λ →₀ k} (hv : v ∈ Finsupp.supported k k {s | IsPathState step ok a x s}) :
    stateOp loc m v = 0 :=
  PresentedBicategory.pathOp_eq_zero_of_mem_ideal hok.flip hloc.mem_supported
    (fun b x y ρ hρ hρc s hs => by
      obtain ⟨c, c', hc, h⟩ := isPathState_iff.2 hs
      exact hR b x y ρ hρ hρc c c' s hc h)
    hm (Finsupp.supported_mono (fun _ => isPathState_iff.1) hv)

end Model

end FoamCat.SymModel
