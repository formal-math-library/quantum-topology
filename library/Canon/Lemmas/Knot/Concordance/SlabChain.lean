/-
Chains of slab maps and their movies.
-/
import Canon.Lemmas.Knot.Concordance.Movie
import Canon.Lemmas.Knot.Concordance.LevelTransfer

/-!
# Chains of slab maps

A surface in `ℝ³ × ℝ` of positive genus is not the image of a concordance, but it is cut by
levels of the height into slabs each of which is the image of a slab map.  A chain of slab maps
records these maps, one for each slab, and the changes of parameters between consecutive maps
at their common level.  The movie of a concordance generalises to chains: each slab gives a
step of a movie of plane diagrams, and the level link at the top of a slab is a level link of
the next map.

## Main definitions

* `Knot.IsSlabChain G S t c`: the maps `G j`, slab maps over the sets `S j` of heights, form a
  chain with the levels `t j` and the critical points `c i`.
* `Knot.IsSlabChain.IsJoined G t c`: the circles of the levels are joined through the slabs.
* `Knot.IsSlabChain.euler G c`: the signed count of the critical points.

## Main results

* `Knot.IsSlabChain.exists_planeMovie`: the movie of a chain of slab maps.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A **chain of slab maps**: maps `G 0, …, G N` and levels `t 0 < ⋯ < t N`.  The map `G j` is
a slab map over a set `S j` of heights that contains the level `t j` and, for `j < N`, the slab
`[t j, t (j + 1)]`; its height has in this slab exactly one critical point `c j` up to deck
translations, which is nondegenerate, or no critical point, and then `c j` is not critical.  At
the level `t (j + 1)` the maps `G j` and `G (j + 1)` have the same image, and the change of
parameters from `G j` to `G (j + 1)` preserves the orientation of the plane. -/
structure IsSlabChain {N : ℕ} (G : Fin (N + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (S : Fin
    (N + 1) → Set ℝ)
    (t : Fin (N + 1) → ℝ) (c : Fin N → ℝ × ℝ) : Prop where
  /-- The levels increase. -/
  strictMono : StrictMono t
  /-- Each map is a slab map over its set of heights. -/
  isSlabMap : ∀ j, IsSlabMap (G j) (S j)
  /-- Each level lies in the set of heights of its map. -/
  mem : ∀ j, t j ∈ S j
  /-- Each slab lies in the set of heights of its map. -/
  Icc_subset : ∀ i : Fin N, Icc (t i.castSucc) (t i.succ) ⊆ S i.castSucc
  /-- Each slab contains one nondegenerate critical point up to deck translations, or none (and
  then the point `c i` is not critical). -/
  critical : ∀ i : Fin N,
    (fderiv ℝ (fun p => (G i.castSucc p).2) (c i) = 0 ∧
      Function.Injective (fderiv ℝ (fderiv ℝ fun p => (G i.castSucc p).2) (c i)) ∧
      (G i.castSucc (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ (fun p => (G i.castSucc p).2) p = 0 →
        (G i.castSucc p).2 ∈ Icc (t i.castSucc) (t i.succ) → ∃ k : ℤ, p = c i + deck k) ∨
    (fderiv ℝ (fun p => (G i.castSucc p).2) (c i) ≠ 0 ∧
      ∀ p, (G i.castSucc p).2 ∈ Icc (t i.castSucc) (t i.succ) →
        fderiv ℝ (fun p => (G i.castSucc p).2) p ≠ 0)
  /-- The change of parameters at the common level of two consecutive maps. -/
  transition : ∀ (i : Fin N) (p : ℝ × ℝ), (G i.castSucc p).2 = t i.succ →
    ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ τ p ∧ (∀ᶠ x in 𝓝 p, G i.succ (τ x) = G i.castSucc x) ∧
      0 < (fderiv ℝ τ p).det
  /-- Two consecutive maps have the same image at their common level. -/
  transition_surj : ∀ (i : Fin N) (q : ℝ × ℝ), (G i.succ q).2 = t i.succ →
    ∃ p, G i.castSucc p = G i.succ q

/-- The circles of the levels of a chain of slab maps are joined through the slabs: for all
level links `L j` at the levels, with lifts `γ j` to the map `G j` and lifts `γ' i` of the upper
level of the slab `i` to the map `G i`, and all relations `R i` between the components of
consecutive levels that hold only between components joined inside the slab and have a partner
for every component except one joined to a maximum (lower level) or a minimum (upper level),
every choice of components of all levels that is respected by the relations is constant. -/
def IsSlabChain.IsJoined {N : ℕ} (G : Fin (N + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (t : Fin
    (N + 1) → ℝ)
    (c : Fin N → ℝ × ℝ) : Prop :=
  ∀ (n : Fin (N + 1) → ℕ) (L : ∀ j, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (n j))
    (γ : ∀ j, Fin (n j) → ℝ → ℝ × ℝ) (γ' : ∀ i : Fin N, Fin (n i.succ) → ℝ → ℝ × ℝ),
    (∀ j, IsLevelLink (G j) (t j) (L j) (γ j)) →
    (∀ i : Fin N, IsLevelLink (G i.castSucc) (t i.succ) (L i.succ) (γ' i)) →
    ∀ R : ∀ i : Fin N, Fin (n i.castSucc) → Fin (n i.succ) → Prop,
      (∀ i a b, R i a b → SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ)
        (γ i.castSucc a 0) (γ' i b 0)) →
      (∀ i a, (∃ b, R i a b) ∨ (IsMaxAt (fun p => (G i.castSucc p).2) (c i) ∧
        SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ) (c i)
          (γ i.castSucc a 0))) →
      (∀ i b, (∃ a, R i a b) ∨ (IsMinAt (fun p => (G i.castSucc p).2) (c i) ∧
        SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ) (c i) (γ' i b 0))) →
      ∀ S : ∀ j, Fin (n j) → Bool,
        (∀ (i : Fin N) a b, R i a b → S i.castSucc a = S i.succ b) →
        ∀ j a j' a', S j a = S j' a'

open Classical in
/-- The signed count of the critical points of a chain of slab maps: minima and maxima count
`1`, saddles `-1`. -/
def IsSlabChain.euler {N : ℕ} (G : Fin (N + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ) (c : Fin N →
    ℝ × ℝ) : ℤ :=
  ∑ i : Fin N, (if IsSaddleAt (fun p => (G i.castSucc p).2) (c i) then (-1 : ℤ)
    else if IsMinAt (fun p => (G i.castSucc p).2) (c i) ∨
      IsMaxAt (fun p => (G i.castSucc p).2) (c i) then 1 else 0)

/-- **The movie of a chain of slab maps.**  A level link with a diagram at the first level
of a chain of slab maps is the first level of a movie of plane diagrams, with one step for each
slab, whose last level is a level link with a diagram at the last level.  The Euler
characteristic of the movie is the signed count of the critical points, and if the circles of
the levels are joined through the slabs, every choice of components of the levels of the movie
that is respected by the steps is constant.  The steps at which a component has no successor are
at most as many as the maxima. -/
theorem IsSlabChain.exists_planeMovie {N : ℕ} {G : Fin (N + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) ×
    ℝ}
    {S : Fin (N + 1) → Set ℝ} {t : Fin (N + 1) → ℝ} {c : Fin N → ℝ × ℝ}
    (h : IsSlabChain G S t c) (X₀ : LevelDiagram (G 0) (t 0))
    (hG : IsSlabChain.IsJoined G t c) :
    ∃ (M : Diagram.PlaneMovie) (Y : LevelDiagram (G (Fin.last N)) (t (Fin.last N))),
      M.level 0 = ⟨X₀.n, X₀.diagram⟩ ∧ M.level (Fin.last M.length) = ⟨Y.n, Y.diagram⟩ ∧
      M.euler = IsSlabChain.euler G c ∧
      Nat.card {i // ∃ a, ∀ b, ¬ (M.step i).Rel a b} ≤
        Nat.card {i : Fin N // IsMaxAt (fun p => (G i.castSucc p).2) (c i)} ∧
      ∀ T : ∀ i, Fin (M.level i).1 → Bool,
        (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b := by
  classical
  -- the step of every slab
  have hstep : ∀ (i : Fin N) (X : LevelDiagram (G i.castSucc) (t i.castSucc)),
      ∃ (Y : LevelDiagram (G i.castSucc) (t i.succ))
        (st : Diagram.PlaneStep ⟨X.n, X.diagram⟩ ⟨Y.n, Y.diagram⟩),
        st.euler = (if IsSaddleAt (fun p => (G i.castSucc p).2) (c i) then -1
          else if IsMinAt (fun p => (G i.castSucc p).2) (c i) ∨
            IsMaxAt (fun p => (G i.castSucc p).2) (c i) then 1 else 0) ∧
        (∀ a b, st.Rel a b → SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ)
          (X.lift a 0) (Y.lift b 0)) ∧
        (∀ a, (∃ b, st.Rel a b) ∨ (IsMaxAt (fun p => (G i.castSucc p).2) (c i) ∧
          SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ) (c i)
            (X.lift a 0))) ∧
        ∀ b, (∃ a, st.Rel a b) ∨ (IsMinAt (fun p => (G i.castSucc p).2) (c i) ∧
          SlabJoined (fun p => (G i.castSucc p).2) (t i.castSucc) (t i.succ) (c i)
            (Y.lift b 0)) :=
    fun i X => (h.isSlabMap i.castSucc).exists_planeStep
      (h.strictMono (Fin.castSucc_lt_succ (i := i))) (h.Icc_subset i) (c i) (h.critical i) X
  choose upper stp hstp using hstep
  -- the upper level link of a slab is a level link of the next map
  have htrans : ∀ (i : Fin N) (Y : LevelDiagram (G i.castSucc) (t i.succ)),
      ∃ γ' : Fin Y.n → ℝ → ℝ × ℝ, IsLevelLink (G i.succ) (t i.succ) Y.link γ' :=
    fun i Y => IsLevelLink.transfer (h.isSlabMap i.castSucc) (h.isSlabMap i.succ) (h.mem i.succ)
      Y.isLevelLink (h.transition i) (h.transition_surj i)
  choose lift' hlift' using htrans
  -- the levels, by recursion
  let next : ∀ i : Fin N, LevelDiagram (G i.castSucc) (t i.castSucc) →
      LevelDiagram (G i.succ) (t i.succ) := fun i X =>
    ⟨(upper i X).n, (upper i X).link, lift' i (upper i X), (upper i X).diagram,
      hlift' i (upper i X), (upper i X).isDiagramOf⟩
  let seq : ∀ i : Fin (N + 1), LevelDiagram (G i) (t i) :=
    Fin.induction (motive := fun i => LevelDiagram (G i) (t i)) X₀ next
  let M : Diagram.PlaneMovie :=
    ⟨N, fun i => ⟨(seq i).n, (seq i).diagram⟩, fun i => stp i (seq i.castSucc)⟩
  refine ⟨M, seq (Fin.last N), rfl, rfl, ?_, ?_, ?_⟩
  · -- the Euler characteristic
    rw [Diagram.PlaneMovie.euler, IsSlabChain.euler]
    exact Finset.sum_congr rfl fun i _ => (hstp i (seq i.castSucc)).1
  · -- the components without successor
    refine Nat.card_le_card_of_injective (fun i => ⟨i.1, ?_⟩) fun i j hij =>
      Subtype.ext (congrArg Subtype.val hij :)
    obtain ⟨a, ha⟩ := i.2
    rcases (hstp i.1 (seq i.1.castSucc)).2.2.1 a with ⟨b, hb⟩ | ⟨hmax, -⟩
    · exact absurd hb (ha b)
    · exact hmax
  · -- the choices respected by the steps
    intro T hT
    exact hG (fun j => (seq j).n) (fun j => (seq j).link) (fun j => (seq j).lift)
      (fun i => (upper i (seq i.castSucc)).lift) (fun j => (seq j).isLevelLink)
      (fun i => (upper i (seq i.castSucc)).isLevelLink) (fun i => (M.step i).Rel)
      (fun i a b hab => (hstp i (seq i.castSucc)).2.1 a b hab)
      (fun i a => (hstp i (seq i.castSucc)).2.2.1 a)
      (fun i b => (hstp i (seq i.castSucc)).2.2.2 b) T hT

end Knot
