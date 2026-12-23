import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.SquareFaces

/-!
# Traces of paths

A path of vertices is traced by the walks of its steps; homotopic paths have homotopic traces.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.Trace.homotopic_of_isHomotopic`
-/

noncomputable section

open Set Function Surface SimpleGraph

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

/-- A walk made of the walks of the steps of a list of vertices. -/
inductive Trace (o : ManifoldOrientation (𝓡 2) F) :
    List (CutVertex n F) → ∀ {S T : CutSystem F n}, (CutSystem.moveGraph F n).Walk S T → Prop
  /-- One vertex is traced by the empty walk. -/
  | single (x : CutVertex n F) :
      Trace o [x] (.nil : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (x.toCutSystem o))
  /-- A step in front puts its walk in front. -/
  | cons {x y : CutVertex n F} {l : List (CutVertex n F)} {T : CutSystem F n}
      {p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o)}
      {q : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) T} :
      StepWalk o p → Trace o (y :: l) q → Trace o (x :: y :: l) (p.append q)

variable {o : ManifoldOrientation (𝓡 2) F} {S T : CutSystem F n} {l s t : List (CutVertex n F)}
  {p q : (CutSystem.moveGraph F n).Walk S T}

/-- A trace runs between the systems of the ends. -/
theorem Trace.ends (h : Trace o l p) :
    l.head?.map (·.toCutSystem o) = some S ∧ l.getLast?.map (·.toCutSystem o) = some T := by
  induction h with
  | single x => simp
  | cons _ _ ih => exact ⟨rfl, by rw [List.getLast?_cons_cons]; exact ih.2⟩

/-- Two traces of one list are homotopic. -/
theorem Trace.unique (h : Trace o l p) (h' : Trace o l q) :
    WalkHomotopic (CutSystem.cells F n) p q := by
  induction h with
  | single x => cases h' with | single => exact .refl _
  | cons hp _ ih => cases h' with | cons hp' hq' => exact (hp.unique o hp').append (ih hq')

/-- Every path has a trace to the system of its last vertex. -/
theorem exists_trace (o : ManifoldOrientation (𝓡 2) F) :
    ∀ {l : List (CutVertex n F)} {x y : CutVertex n F}, IsPath l → l.head? = some x →
      l.getLast? = some y →
      ∃ p : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o), Trace o l p := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x y hl hx hy
    obtain rfl : a = x := by simpa using hx
    cases l with
    | nil =>
      obtain rfl : a = y := by simpa using hy
      exact ⟨_, .single a⟩
    | cons b l =>
      obtain ⟨hab, hl'⟩ := List.isChain_cons_cons.1 hl
      obtain ⟨q, hq⟩ := ih hl' rfl (by simpa using hy)
      obtain ⟨p, hp⟩ := exists_stepWalk o hab
      exact ⟨_, .cons hp hq⟩

/-- Lists with the same ends all whose traces are homotopic. -/
def SameTrace (o : ManifoldOrientation (𝓡 2) F) (s t : List (CutVertex n F)) : Prop :=
  ∀ {S T : CutSystem F n} (p q : (CutSystem.moveGraph F n).Walk S T), Trace o s p → Trace o t q →
    WalkHomotopic (CutSystem.cells F n) p q

/-- A trace of a joined list is a joint of traces. -/
theorem Trace.split : ∀ {l : List (CutVertex n F)} {z : CutVertex n F} {v : List (CutVertex n F)}
    {S T : CutSystem F n} {p : (CutSystem.moveGraph F n).Walk S T}, Trace o (l ++ z :: v) p →
    ∃ (p₁ : (CutSystem.moveGraph F n).Walk S (z.toCutSystem o))
      (p₂ : (CutSystem.moveGraph F n).Walk (z.toCutSystem o) T),
      Trace o (l ++ [z]) p₁ ∧ Trace o (z :: v) p₂ ∧
        WalkHomotopic (CutSystem.cells F n) p (p₁.append p₂) := by
  intro l
  induction l with
  | nil =>
    intro z v S T p h
    obtain rfl : z.toCutSystem o = S := Option.some.inj h.ends.1
    exact ⟨.nil, p, .single z, h, .refl _⟩
  | cons a l ih =>
    intro z v S T p h
    cases l with
    | nil =>
      cases h with
      | @cons _ _ _ _ p q hp hq =>
        exact ⟨p.append .nil, q, .cons hp (.single z), hq, .of_eq (by rw [Walk.append_nil])⟩
    | cons b l =>
      cases h with
      | @cons _ _ _ _ p q hp hq =>
        obtain ⟨q₁, q₂, h₁, h₂, he⟩ := ih hq
        exact ⟨p.append q₁, q₂, .cons hp h₁, h₂,
          (he.append_left p).trans (.of_eq (Walk.append_assoc _ _ _))⟩

/-- Lists with homotopic traces stay so with more vertices in front. -/
theorem SameTrace.prepend (h : SameTrace o s t) (hhead : s.head? = t.head?) :
    ∀ u : List (CutVertex n F), SameTrace o (u ++ s) (u ++ t) := by
  intro u
  induction u with
  | nil => exact h
  | cons w u ih =>
    intro S T p q hp hq
    have hh : (u ++ s).head? = (u ++ t).head? := by
      simp only [List.head?_append, hhead]
    rw [List.cons_append] at hp hq
    cases hs : u ++ s with
    | nil =>
      cases ht : u ++ t with
      | nil =>
        rw [hs] at hp
        rw [ht] at hq
        exact hp.unique hq
      | cons b t' => simp [hs, ht] at hh
    | cons a s' =>
      cases ht : u ++ t with
      | nil => simp [hs, ht] at hh
      | cons b t' =>
        obtain rfl : a = b := by simpa [hs, ht] using hh
        rw [hs, ht] at ih
        rw [hs] at hp
        rw [ht] at hq
        cases hp with
        | cons h₁ h₂ =>
          cases hq with
          | cons h₁' h₂' => exact (h₁.unique o h₁').append (ih _ _ h₂ h₂')

/-- Lists with the same last vertex and homotopic traces stay so with more vertices behind. -/
theorem SameTrace.extend (h : SameTrace o s t) {z : CutVertex n F}
    (hs : s.getLast? = some z) (ht : t.getLast? = some z) (v : List (CutVertex n F)) :
    SameTrace o (s ++ v) (t ++ v) := by
  intro S T p q hp hq
  obtain ⟨s₀, rfl⟩ : ∃ s₀, s = s₀ ++ [z] := List.getLast?_eq_some_iff.1 hs
  obtain ⟨t₀, rfl⟩ : ∃ t₀, t = t₀ ++ [z] := List.getLast?_eq_some_iff.1 ht
  rw [List.append_assoc, List.singleton_append] at hp hq
  obtain ⟨p₁, p₂, hp₁, hp₂, hpe⟩ := hp.split
  obtain ⟨q₁, q₂, hq₁, hq₂, hqe⟩ := hq.split
  exact hpe.trans (((h p₁ q₁ hp₁ hq₁).append (hp₂.unique hq₂)).trans hqe.symm)

/-- Two steps with walks homotopic to that of one give lists with homotopic traces. -/
private theorem sameTrace_two_one {x y z : CutVertex n F}
    (h : ∀ (a : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (y.toCutSystem o))
      (b : (CutSystem.moveGraph F n).Walk (y.toCutSystem o) (z.toCutSystem o))
      (c : (CutSystem.moveGraph F n).Walk (x.toCutSystem o) (z.toCutSystem o)),
      StepWalk o a → StepWalk o b → StepWalk o c →
      WalkHomotopic (CutSystem.cells F n) (a.append b) c) :
    SameTrace o [x, y, z] [x, z] := by
  intro S T p q hp hq
  cases hp with
  | cons ha hb =>
    cases hb with
    | cons hb hn =>
      cases hn
      cases hq with
      | cons hc hm =>
        cases hm
        simpa using h _ _ _ ha hb hc

/-- An isotopy at both ends of an edge commutes with it. -/
private theorem transport_homotopic {S S' T T' : CutSystem F n} (hS : S = S') (hT : T = T')
    {a : (CutSystem.moveGraph F n).Walk S S'} {b : (CutSystem.moveGraph F n).Walk S' T'}
    {a' : (CutSystem.moveGraph F n).Walk S T} {b' : (CutSystem.moveGraph F n).Walk T T'}
    (ha : StepWalk o a) (hb : StepWalk o b) (ha' : StepWalk o a') (hb' : StepWalk o b') :
    WalkHomotopic (CutSystem.cells F n) (a.append b) (a'.append b') := by
  subst hS hT
  exact ((ha.unique o (.same _)).append (hb.unique o ha')).trans
    ((WalkHomotopic.of_eq a'.append_nil.symm).trans
      ((hb'.unique o (.same _)).symm.append_left a'))

/-- The two sides of a face have homotopic traces. -/
theorem Face.sameTrace (o : ManifoldOrientation (𝓡 2) F) (h : Face s t) : SameTrace o s t := by
  cases h with
  | @backtrack x y _ _ =>
    intro S T p q hp hq
    cases hp with
    | cons ha hb =>
      cases hb with
      | cons hb hn =>
        cases hn
        cases hq
        rw [Walk.append_nil]
        exact ((hb.unique o (ha.reverse o)).append_left _).trans
          (WalkHomotopic.append_reverse_nil _)
  | @trivial x =>
    intro S T p q hp hq
    cases hp with
    | cons ha hn =>
      cases hn
      cases hq
      simpa using ha.unique o (.same _)
  | neutral h₁ h₂ h₃ =>
    exact sameTrace_two_one fun _ _ _ ha hb hc => neutral_homotopic o h₁ h₂ h₃ ha hb hc
  | transport g σ hg hx hy _ _ =>
    intro S T p q hp hq
    cases hp with
    | cons ha hb =>
      cases hb with
      | cons hb hn =>
        cases hn
        cases hq with
        | cons ha' hb' =>
          cases hb' with
          | cons hb' hm =>
            cases hm
            simpa using transport_homotopic (toCutSystem_eq_of_isIsotopyStep o ⟨g, σ, hg, hx⟩)
              (toCutSystem_eq_of_isIsotopyStep o ⟨g, σ, hg, hy⟩) ha hb ha' hb'
  | triangle i ε h₁ h₂ h₃ _ _ _ _ =>
    exact sameTrace_two_one fun _ _ _ ha hb hc => triangle_homotopic_of_steps o h₁ h₂ h₃ ha hb hc
  | slide i h₁ h₂ h₃ =>
    exact sameTrace_two_one fun _ _ _ ha hb hc => slide_homotopic o h₁ h₂ h₃ ha hb hc
  | square i j hij h₁ h₂ h₃ h₄ =>
    intro S T p q hp hq
    cases hp with
    | cons ha hb =>
      cases hb with
      | cons hb hn =>
        cases hn
        cases hq with
        | cons ha' hb' =>
          cases hb' with
          | cons hb' hm =>
            cases hm
            simpa using square_homotopic_of_steps o hij h₁ h₂ h₃ h₄ ha hb ha' hb'

/-- An elementary change keeps the homotopy class of the trace. -/
theorem IsMove.sameTrace (o : ManifoldOrientation (𝓡 2) F) (h : IsMove s t) : SameTrace o s t := by
  obtain ⟨u, v, a, b, hab, rfl, rfl, -, -⟩ := h
  obtain ⟨hhead, hlast, ha, -⟩ := hab.ends
  obtain ⟨z, hz⟩ : ∃ z, a.getLast? = some z := ⟨_, List.getLast?_eq_some_getLast ha⟩
  refine SameTrace.extend (z := z) (SameTrace.prepend (hab.sameTrace o) hhead u) ?_ ?_ v
  · rw [List.getLast?_append, hz]; rfl
  · rw [List.getLast?_append, ← hlast, hz]; rfl

/-- Homotopic paths have homotopic traces. -/
theorem Trace.homotopic_of_isHomotopic (h : IsHomotopic s t) (hs : IsPath s) (hp : Trace o s p)
    (hq : Trace o t q) : WalkHomotopic (CutSystem.cells F n) p q := by
  suffices key : ∀ {s t : List (CutVertex n F)}, IsHomotopic s t → IsPath s → SameTrace o s t from
    key h hs p q hp hq
  intro s t h
  induction h with
  | rel a b hab => exact fun _ => hab.sameTrace o
  | refl a => exact fun _ S T p q hp hq => hp.unique hq
  | symm a b hab ih =>
    intro hb S T p q hp hq
    exact (ih ((IsHomotopic.isPath_iff hab).2 hb) q p hq hp).symm
  | trans a b c hab _ ih ih' =>
    intro ha S T p q hp hq
    have hb : IsPath b := (IsHomotopic.isPath_iff hab).1 ha
    obtain ⟨h₁, h₂⟩ := IsHomotopic.ends hab
    obtain ⟨hS, hT⟩ := hp.ends
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hS
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hT
    obtain ⟨r, hr⟩ := exists_trace o hb (h₁ ▸ hx) (h₂ ▸ hy)
    exact (ih ha p r hp hr).trans (ih' hb r q hr hq)

end FurtherProofs.DInvariant.Canon.CutVertex
