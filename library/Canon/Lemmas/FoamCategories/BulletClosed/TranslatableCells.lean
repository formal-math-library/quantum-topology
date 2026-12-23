/-
Translatable foams with their webs and sequences.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Translatable

/-!
# Translatable cells

A translatable cell is a translatable foam between two webs with the same end, out of labels that
fit.  These are closed under composites, powers and placements without further side conditions.

* `FoamCat.TranslatableCell`: the notion.
* `FoamCat.TranslatableCell.mul`, `FoamCat.TranslatableCell.whisk`: composites and placements.
* `FoamCat.FitLabels.vertex`: a vertex on labels that fit.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

variable (k n m) in
/-- A translatable foam `ρ` between the webs `x`, `y` from `s`, which fits, to `t`. -/
structure TranslatableCell (s t : List ℕ) (x y : List WebStep) (ρ : FoamCell k) : Prop where
  /-- The labels fit. -/
  fit : FitLabels n m s
  /-- The end of the lower web. -/
  act_dom : wordAct (webAct n) x (some s) = some t
  /-- The end of the upper web. -/
  act_cod : wordAct (webAct n) y (some s) = some t
  /-- A foam between the webs. -/
  mem : ρ ∈ foamCells k n (some s) x y
  /-- It is translatable. -/
  trans : Translatable k n m s x y ρ

namespace TranslatableCell

variable {s t r u : List ℕ} {x y z p q : List WebStep} {ρ σ : FoamCell k}

/-- The identity. -/
theorem one (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t) :
    TranslatableCell k n m s t x x 1 :=
  ⟨h, hx, hx, one_mem_cells _ _, Translatable.one h hx⟩

/-- Composites. -/
theorem mul (e : TranslatableCell k n m s t x y ρ) (e' : TranslatableCell k n m s t y z σ) :
    TranslatableCell k n m s t x z (ρ * σ) :=
  ⟨e.fit, e.act_dom, e'.act_cod, mul_mem_cells e.mem e'.mem,
    e.trans.mul e.fit e.act_dom e.act_cod e'.act_cod e.mem e'.mem e'.trans⟩

/-- Powers. -/
theorem pow (e : TranslatableCell k n m s t x x ρ) :
    ∀ j : ℕ, TranslatableCell k n m s t x x (ρ ^ j)
  | 0 => by rw [pow_zero]; exact one e.fit e.act_dom
  | j + 1 => by rw [pow_succ]; exact (e.pow j).mul e

/-- Sums. -/
theorem add (e : TranslatableCell k n m s t x y ρ) (e' : TranslatableCell k n m s t x y σ) :
    TranslatableCell k n m s t x y (ρ + σ) :=
  ⟨e.fit, e.act_dom, e.act_cod, add_mem e.mem e'.mem, e.trans.add e'.trans⟩

/-- Multiples. -/
theorem smul (c : k) (e : TranslatableCell k n m s t x y ρ) :
    TranslatableCell k n m s t x y (c • ρ) :=
  ⟨e.fit, e.act_dom, e.act_cod, Submodule.smul_mem _ c e.mem, e.trans.smul c⟩

/-- Congruent foams. -/
theorem congr (e : TranslatableCell k n m s t x y ρ) (he : FoamEq k n (some s) x y σ ρ) :
    TranslatableCell k n m s t x y σ :=
  ⟨e.fit, e.act_dom, e.act_cod, he.symm.mem_cells e.mem,
    e.trans.congr e.fit e.act_dom e.act_cod he⟩

/-- Webs on both sides. -/
theorem whisk (e : TranslatableCell k n m r t x y ρ) (h : FitLabels n m s)
    (hq : wordAct (webAct n) q (some s) = some r) (hp : wordAct (webAct n) p (some t) = some u) :
    TranslatableCell k n m s u (p ++ (x ++ q)) (p ++ (y ++ q))
      (PresentedBicategory.whisk k p q ρ) :=
  ⟨h, by rw [wordAct_append, wordAct_append, hq, e.act_dom, hp],
    by rw [wordAct_append, wordAct_append, hq, e.act_cod, hp],
    whisk_mem _ _ e.mem hq (by simp) (by simp),
    e.trans.whisk h hq e.act_dom e.act_cod hp e.mem⟩

end TranslatableCell

/-- **A vertex on labels that fit**: the labels after it fit and are those it says. -/
theorem FitLabels.vertex {v : Vertex} {A B : List ℕ} (h : FitLabels n m (A ++ v.input ++ B))
    (h₀ : 0 ∉ v.labels) (hv : v.input.sum ≤ n) :
    FitLabels n m (A ++ v.output ++ B) ∧
      wordAct (webAct n) (v.word A) (some (A ++ v.input ++ B)) = some (A ++ v.output ++ B) := by
  have hf : FitLabels n m (A ++ v.output ++ B) := by
    cases v with
    | merge a b => exact h.merge (by simpa [Vertex.input] using hv)
    | split a b =>
      simp only [Vertex.labels, List.mem_cons, List.not_mem_nil, or_false, not_or] at h₀
      exact h.of_split (by omega) (by omega)
  refine ⟨hf, ?_⟩
  have e := v.wordAct_word (n := n) A B hv
  rwa [h.eraseZeros_eq, hf.eraseZeros_eq] at e

end FoamCat
