/-
The resolutions of a composite of ladders and crossings by ladder webs.
-/
import Canon.FoamCategories.Sl2.CrossingComplex
import Canon.FoamCategories.Sl2.LinkDiagram

/-!
# Resolutions of ladders with crossings

A factor of a composite that is not a crossing of two uprights labelled `1` becomes a ladder with
at most one rung at its node. Such a crossing becomes the identity web or the `I`-shaped web; the
latter is its 1-smoothing for `T_i` and its 0-smoothing for `T_i⁻¹`. So every choice of smoothings
of the crossings resolves the composite into a ladder web.

## Main definitions

* `FoamCat.Sl2.Block`, `FoamCat.Sl2.resolve`: the two kinds of factors, and their resolutions.
* `FoamCat.Sl2.Resolves`: the blocks of a composite.

## Main results

* `FoamCat.Sl2.Resolves.wordAct_resolve`: every resolution has the labels of the composite.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A factor of a composite: a fixed ladder, or a crossing of two uprights labelled `1`. -/
inductive Block (m : ℕ) : Type
  | ladder (v : List (Rung m))
  | crossing (a : Step m)

/-- Whether a block is a crossing. -/
def Block.isCrossing : Block m → Bool
  | .ladder _ => false
  | .crossing _ => true

/-- The web of a block with the smoothing `t`. -/
def Block.web : Block m → Bool → List (Rung m)
  | .ladder v, _ => v
  | .crossing a, t => if t = decide (a.1 = 1) then iWord a else []

/-- The number of crossings among blocks. -/
def crossingCount (B : List (Block m)) : ℕ :=
  B.countP Block.isCrossing

/-- The resolution by the smoothings `σ`, the crossings counted from the top. -/
def resolve : List (Block m) → (ℕ → Bool) → List (Rung m)
  | [], _ => []
  | b :: B, σ => b.web (σ 0) ++ resolve B fun n => σ (crossingCount [b] + n)

/-- The resolution of blocks above blocks. -/
theorem resolve_append : ∀ (B₁ B₂ : List (Block m)) (σ : ℕ → Bool),
    resolve (B₁ ++ B₂) σ =
      resolve B₁ σ ++ resolve B₂ fun n => σ (crossingCount B₁ + n)
  | [], _, _ => by simp [resolve, crossingCount]
  | b :: B₁, B₂, σ => by
    simp only [List.cons_append, resolve, resolve_append B₁ B₂, List.append_assoc]
    congr 3
    funext n
    congr 1
    simp [crossingCount, List.countP_cons]
    omega

/-- A resolution depends only on the smoothings of its crossings. -/
theorem resolve_congr : ∀ {B : List (Block m)} {σ σ' : ℕ → Bool},
    (∀ n < crossingCount B, σ n = σ' n) → resolve B σ = resolve B σ'
  | [], _, _, _ => rfl
  | b :: B, σ, σ', h => by
    simp only [resolve]
    congr 1
    · cases b with
      | ladder v => rfl
      | crossing a => rw [h 0 (by simp [crossingCount, Block.isCrossing])]
    · exact resolve_congr fun n hn => h _ (by
        simp only [crossingCount, List.countP_cons, List.countP_nil] at hn ⊢
        omega)

/-- The blocks of a composite over `ℓ`: a crossing of two uprights labelled `1` stays one, and
another factor gives a ladder with at most one rung at its node. -/
inductive Resolves (ℓ : Labels m) : List (Letter m) → List (Block m) → Prop
  | nil : Resolves ℓ [] []
  | ladder {L : Letter m} {w : List (Letter m)} {B : List (Block m)} {v : List (Rung m)}
      {μ ν : Labels m} (h : Resolves ℓ w B) (hμ : wordAct Letter.act w (some ℓ) = some μ)
      (hν : L.act (some μ) = some ν)
      (hL : ∀ a, L = .crossing a → ¬(μ a.left = 1 ∧ μ a.right = 1)) (hlen : v.length ≤ 1)
      (hnode : ∀ l ∈ v, l.step.2 = L.step.2) (hv : wordAct Rung.act v (some μ) = some ν) :
      Resolves ℓ (L :: w) (.ladder v :: B)
  | crossing {a : Step m} {w : List (Letter m)} {B : List (Block m)} {μ : Labels m}
      (h : Resolves ℓ w B) (hμ : wordAct Letter.act w (some ℓ) = some μ) (hl : μ a.left = 1)
      (hr : μ a.right = 1) : Resolves ℓ (.crossing a :: w) (.crossing a :: B)

/-- A crossing of two uprights labelled `1` keeps the labels. -/
theorem crossing_act_eq_self {a : Step m} {μ : Labels m} (hl : μ a.left = 1)
    (hr : μ a.right = 1) : (Letter.crossing a).act (some μ) = some μ := by
  refine congrArg some (funext fun j => ?_)
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [hr, h₁, hl]
  · rw [hl, h₂, hr]
  · rfl

/-- Either web of a crossing keeps the labels. -/
theorem wordAct_crossing_web {a : Step m} {μ : Labels m} (hl : μ a.left = 1)
    (hr : μ a.right = 1) (t : Bool) :
    wordAct Rung.act ((Block.crossing a).web t) (some μ) = some μ := by
  simp only [Block.web]
  split_ifs with h
  · exact wordAct_iWord a hl hr
  · rfl

/-- The blocks have as many entries as the composite. -/
theorem Resolves.length_eq {ℓ : Labels m} {w : List (Letter m)} {B : List (Block m)}
    (h : Resolves ℓ w B) : B.length = w.length := by
  induction h <;> simp [*]

/-- The blocks below a position resolve the factors below it. -/
theorem Resolves.drop {ℓ : Labels m} {w : List (Letter m)} {B : List (Block m)}
    (h : Resolves ℓ w B) (k : ℕ) : Resolves ℓ (w.drop k) (B.drop k) := by
  induction h generalizing k with
  | nil => simpa using Resolves.nil
  | ladder h' hμ hν hL hlen hnode hv ih =>
    cases k with
    | zero => exact .ladder h' hμ hν hL hlen hnode hv
    | succ k => exact ih k
  | crossing h' hμ hl hr ih =>
    cases k with
    | zero => exact .crossing h' hμ hl hr
    | succ k => exact ih k

/-- **Every resolution has the labels of the composite.** -/
theorem Resolves.wordAct_resolve {ℓ : Labels m} {w : List (Letter m)} {B : List (Block m)}
    (h : Resolves ℓ w B) (σ : ℕ → Bool) :
    wordAct Rung.act (resolve B σ) (some ℓ) = wordAct Letter.act w (some ℓ) := by
  induction h generalizing σ with
  | nil => rfl
  | ladder h' hμ hν hL hlen hnode hv ih =>
    rw [resolve, wordAct_append, ih, wordAct_cons, hμ, hν]
    exact hv
  | crossing h' hμ hl hr ih =>
    rw [resolve, wordAct_append, ih, wordAct_cons, hμ, crossing_act_eq_self hl hr]
    exact wordAct_crossing_web hl hr _

end FoamCat.Sl2
