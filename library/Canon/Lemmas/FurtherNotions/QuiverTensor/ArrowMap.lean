/-
Some of the arrows of a quiver, and the algebras of quantum differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom

/-!
# The algebra of some of the arrows of a quiver

An increasing map `f` to the arrows of a quiver gives a map of the algebras of quantum differential
operators, which sends the generators at an arrow `j` to those at `f j`.

* `FurtherNotions.QuiverTensor.pullQuiver`: the quiver with the arrows `f j`.
* `FurtherNotions.QuiverTensor.pullQuiverMap`: the map of the algebras.
-/

noncomputable section

universe u v w

open Matrix SourceTargetQuiver QuantumGroup QuantumGroup.QuiverFrobenius

namespace FurtherNotions.QuiverTensor

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}
  {J : Type w} {B : Type*}

/-- The quiver with the same vertices and an arrow for every element of `J`, that of `f j`. -/
abbrev pullQuiver (Q : SourceTargetQuiver.{u, v}) (f : J → Q.I₁) : SourceTargetQuiver.{u, w} :=
  ⟨Q.I₀, J, fun j => Q.s (f j), fun j => Q.t (f j)⟩

/-- The matrices at the arrows `f j`. -/
def pullFamily (f : J → Q.I₁) (G : Q.MatrixFamily d B) : (pullQuiver Q f).MatrixFamily d B
  | .inl j => G (.inl (f j))
  | .inr j => G (.inr (f j))

variable [Ring B] [Algebra k B] [DecidableEq Q.I₀] [LinearOrder Q.I₁] [LinearOrder J]

/-- The matrices at some arrows satisfy the relations of the quiver with these arrows. -/
theorem isQuiverFamily_pullFamily {G : Q.MatrixFamily d B} (h : IsQuiverFamily q G) {f : J → Q.I₁}
    (hf : StrictMono f) : IsQuiverFamily q (Q := pullQuiver Q f) (pullFamily f G) where
  loop j := h.loop (f j)
  edge j := h.edge (f j)
  braid x y hxy := by
    rcases x with i | i <;> rcases y with j | j
    exacts [h.braid (.inl (f i)) (.inl (f j)) (hf hxy), h.braid (.inl (f i)) (.inr (f j)) (hf hxy),
      h.braid (.inr (f i)) (.inl (f j)) (hf hxy), h.braid (.inr (f i)) (.inr (f j)) (hf hxy)]

variable (q d) in
/-- The algebra of some of the arrows maps to that of the quiver. -/
def pullQuiverMap {f : J → Q.I₁} (hf : StrictMono f) :
    QuantumQuiverAlgebra q (pullQuiver Q f) d →ₐ[k] QuantumQuiverAlgebra q Q d :=
  quiverLift _ (isQuiverFamily_pullFamily isQuiverFamily_gen hf)

@[simp]
theorem pullQuiverMap_gen {f : J → Q.I₁} (hf : StrictMono f) (x i j) :
    pullQuiverMap q d hf (QuantumQuiverAlgebra.gen q (pullQuiver Q f) d x i j) =
      pullFamily f (QuantumQuiverAlgebra.gen q Q d) x i j :=
  quiverLift_gen _ _ x i j

section Split

variable {K : Type*} [LinearOrder K] {f : J → Q.I₁} {g : K → Q.I₁}

omit [LinearOrder J] [LinearOrder K] in
/-- The matrices at smaller and at larger arrows exchange. -/
theorem isBraidPair_pullFamily {G : Q.MatrixFamily d B} (h : IsQuiverFamily q G)
    (hfg : ∀ i j, f i < g j) (x y) : IsBraidPair q d (pullFamily f G x) (pullFamily g G y) := by
  rcases x with i | i <;> rcases y with j | j
  exacts [h.braid (.inl (f i)) (.inl (g j)) (hfg i j), h.braid (.inl (f i)) (.inr (g j)) (hfg i j),
    h.braid (.inr (f i)) (.inl (g j)) (hfg i j), h.braid (.inr (f i)) (.inr (g j)) (hfg i j)]

variable (hs : ∀ a, (∃ i, f i = a) ∨ ∃ j, g j = a)

include hs

/-- The relations of a quiver are those of its smaller arrows, those of its larger arrows and the
exchanges between the two. -/
theorem isQuiverFamily_of_pullFamily (hf : StrictMono f) (hg : StrictMono g)
    (hfg : ∀ i j, f i < g j) {G : Q.MatrixFamily d B}
    (h₁ : IsQuiverFamily q (Q := pullQuiver Q f) (pullFamily f G))
    (h₂ : IsQuiverFamily q (Q := pullQuiver Q g) (pullFamily g G))
    (h : ∀ x y, IsBraidPair q d (pullFamily f G x) (pullFamily g G y)) : IsQuiverFamily q G where
  loop a ha := by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hs a
    exacts [h₁.loop i ha, h₂.loop j ha]
  edge a ha := by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hs a
    exacts [h₁.edge i ha, h₂.edge j ha]
  braid x y hxy := by
    rcases x with a | a <;> rcases y with a' | a' <;>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hs a <;> obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hs a'
    exacts [h₁.braid (.inl i) (.inl j) (hf.lt_iff_lt.1 hxy), h (.inl i) (.inl j),
      absurd hxy (hfg j i).not_gt, h₂.braid (.inl i) (.inl j) (hg.lt_iff_lt.1 hxy),
      h₁.braid (.inl i) (.inr j) (hf.lt_iff_lt.1 hxy), h (.inl i) (.inr j),
      absurd hxy (hfg j i).not_gt, h₂.braid (.inl i) (.inr j) (hg.lt_iff_lt.1 hxy),
      h₁.braid (.inr i) (.inl j) (hf.lt_iff_lt.1 hxy), h (.inr i) (.inl j),
      absurd hxy (hfg j i).not_gt, h₂.braid (.inr i) (.inl j) (hg.lt_iff_lt.1 hxy),
      h₁.braid (.inr i) (.inr j) (hf.lt_iff_lt.1 hxy), h (.inr i) (.inr j),
      absurd hxy (hfg j i).not_gt, h₂.braid (.inr i) (.inr j) (hg.lt_iff_lt.1 hxy)]

omit [Ring B] [DecidableEq Q.I₀] [LinearOrder Q.I₁] [LinearOrder J] [LinearOrder K] in
/-- Matrices at the smaller and at the larger arrows are a family for the quiver. -/
theorem exists_pullFamily (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j) (G₁ : (pullQuiver Q f).MatrixFamily d B)
    (G₂ : (pullQuiver Q g).MatrixFamily d B) :
    ∃ G : Q.MatrixFamily d B, pullFamily f G = G₁ ∧ pullFamily g G = G₂ := by
  let σ : J ⊕ K ≃ Q.I₁ := Equiv.ofBijective (Sum.elim f g) ⟨hf.sumElim hg hfg, fun a => by
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hs a
    exacts [⟨.inl i, rfl⟩, ⟨.inr j, rfl⟩]⟩
  let P (a : Q.I₁) := Matrix (Fin (d (Q.s a))) (Fin (d (Q.t a))) B
  let P' (a : Q.I₁) := Matrix (Fin (d (Q.t a))) (Fin (d (Q.s a))) B
  let u (x : J ⊕ K) : P (σ x) := Sum.rec (fun i => G₁ (.inl i)) (fun j => G₂ (.inl j)) x
  let u' (x : J ⊕ K) : P' (σ x) := Sum.rec (fun i => G₁ (.inr i)) (fun j => G₂ (.inr j)) x
  let G : Q.MatrixFamily d B := fun x => match x with
    | .inl a => Equiv.piCongrLeft P σ u a
    | .inr a => Equiv.piCongrLeft P' σ u' a
  refine ⟨G, funext fun x => ?_, funext fun x => ?_⟩
  · rcases x with i | i
    exacts [Equiv.piCongrLeft_apply_apply P σ u (.inl i),
      Equiv.piCongrLeft_apply_apply P' σ u' (.inl i)]
  · rcases x with j | j
    exacts [Equiv.piCongrLeft_apply_apply P σ u (.inr j),
      Equiv.piCongrLeft_apply_apply P' σ u' (.inr j)]

end Split

end FurtherNotions.QuiverTensor
