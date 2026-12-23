/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Power
import Canon.Lemmas.KTheory.FHT.SplitClass
import Canon.Lemmas.KTheory.UnitalRestriction

/-!
# Exterior powers of a twisting of a group acting on itself by conjugation

The stack of flat connections on `k` circles is `(G/G)^k`, a space with an action of `G^k`.  The
exterior powers of a twisting `τ` of `G` are twistings of these spaces, suspended by `ℝ^{kd}`,
each a pairing of the one before with `τ`; they give the products `x₁ ⊠ ⋯ ⊠ x_k` of classes of
degree `d` of `G`.

## Main definitions

* `KTheory.ConjugationTwisting.PowerSystem`: the exterior powers of a twisting.
* `KTheory.ConjugationTwisting.PowerSystem.IsPowerClass`: exterior products of `k` classes.
-/

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type*} [Group G] [TopologicalSpace G]

variable [IsTopologicalGroup G] {d : ℕ}

variable (G d) in
/-- The space of **flat connections on `k` circles**, suspended by `ℝ^{kd}`: the `k`-th power of
`G × ℝ^d`, on which `G^k` acts factorwise by conjugation. -/
abbrev CirclePower (k : ℕ) : Type _ :=
  Fin k → Suspended G (Conjugation G) d

instance {k : ℕ} : ContinuousSMul (Fin k → G) (CirclePower G d k) :=
  ⟨continuous_pi fun i => ((continuous_apply i).comp continuous_fst).smul
    ((continuous_apply i).comp continuous_snd)⟩

/-- The points of `(G × ℝ^d)^(k+1)` as pairs of one of `(G × ℝ^d)^k` and one of `G × ℝ^d`. -/
def snocMap (k : ℕ) : EquivariantMap (Fin (k + 1) → G)
    (Along (powerHom G (Fin.castSucc (n := k))) (CirclePower G d k) ×
      Along (factorHom G (Fin.last k)) (Suspended G (Conjugation G) d)) (CirclePower G d (k + 1)) :=
  ⟨⟨fun q => Fin.snoc q.1.out q.2.out, Continuous.finSnoc continuous_fst continuous_snd⟩,
    fun g q => funext fun i => by
      change Fin.snoc (α := fun _ => Suspended G (Conjugation G) d) (g • q).1.out (g • q).2.out i =
        g i • Fin.snoc (α := fun _ => Suspended G (Conjugation G) d) q.1.out q.2.out i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last]; rfl
      | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl⟩

namespace ConjugationTwisting

variable {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- The **exterior powers** of a twisting `τ` of `G`, suspended by `ℝ^d`: a twisting of
`(G × ℝ^d)^k` for the group `G^k` for each `k`, with a pairing of the `k`-th and of `τ` with the
`(k+1)`-st, the first `k` factors of the group acting on the one and the last on the other. -/
structure PowerSystem (d : ℕ) where
  /-- The frames of the powers. -/
  Frames : ℕ → Type
  /-- The topology of the frames. -/
  [topologicalSpace : ∀ k, TopologicalSpace (Frames k)]
  /-- The actions on the frames. -/
  [mulAction : ∀ k, MulAction (Fin k → G) (Frames k)]
  /-- The twisting of `(G × ℝ^d)^k`. -/
  twisting : ∀ k, CompactOperatorBundle (Fin k → G) (CirclePower G d k) H (Frames k)
  /-- The pairing with `τ`. -/
  pairing : ∀ k, CompactOperatorBundle.Pairing
    ((twisting k).along (powerHom G (Fin.castSucc (n := k))))
    ((τ.suspension d).along (factorHom G (Fin.last k))) (twisting (k + 1)) (snocMap k)

namespace PowerSystem

variable {τ} {d : ℕ} (T : PowerSystem τ d)

instance (k : ℕ) : TopologicalSpace (T.Frames k) :=
  T.topologicalSpace k

instance (k : ℕ) : MulAction (Fin k → G) (T.Frames k) :=
  T.mulAction k

variable [CompactSpace G]

/-- The **twisted `K`-theory of the flat connections on `k` circles**, in degree `d` on each: the
group `K^τ_{G^k}((G × ℝ^d)^k)`. -/
def CirclesK (k : ℕ) : Type _ :=
  (T.twisting k).twistedK

instance (k : ℕ) : AddCommGroup (T.CirclesK k) :=
  AddSubgroup.toAddCommGroup _

/-- The class in `K_0` of the sections with a unit adjoined. -/
def CirclesK.val {T : PowerSystem τ d} {k : ℕ} (z : T.CirclesK k) :
    equivariantK0 (T.twisting k).action :=
  Subtype.val z

/-- The class `z` on `(G × ℝ^d)^k` is an **exterior product** `x₀ ⊠ ⋯ ⊠ x_{k-1}` of classes of
degree `d` on `G`: for `k = 0` the class of the trivial representation of the trivial group at
the point, and otherwise the product of one of the first `k - 1` classes with the last one, both
restricted to `G^k`. -/
def IsPowerClass : (k : ℕ) → (Fin k → τ.TwistedKDegree d) → T.CirclesK k → Prop
  | 0, _, z =>
    (T.twisting 0).IsSplitRepresentationClass (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) z.val
  | k + 1, x, z => ∃ w, IsPowerClass k (Fin.init x) w ∧
      (T.pairing k).IsProduct ((T.twisting k).alongK0 _ w.val)
        ((τ.suspension d).alongK0 _ (x (Fin.last k)).val) z.val

end PowerSystem

end ConjugationTwisting

end KTheory
