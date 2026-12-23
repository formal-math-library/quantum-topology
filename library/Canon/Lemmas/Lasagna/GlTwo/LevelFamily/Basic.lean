/-
Families of level sets in space, cut out by pairs of equations, and their paths of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Frame

/-!
# Families of level links

A family over a space `Q` of parameters is a subset of `Q × ℝ³`, proper over an open set of
parameters, which near each of its points is the zero set of a pair of smooth equations with
surjective differential, two pairs differing along it by maps of positive determinant.  Over a
regular parameter it is an oriented link of `ℝ³`, and along a transversal path of parameters an
oriented link cobordism.  A surface of `ℝ³ × ℝ` is a family over `ℝ`, a moving surface one over
`ℝ × ℝ`.

## Main definitions

* `Lasagna.GlTwo.LevelFamily Q`: the families.
* `LevelFamily.IsRegular`, `LevelFamily.IsLevelLink`: regular parameters and their links.
* `LevelFamily.IsTransversal`, `LevelFamily.IsPathCobordism`: paths and their cobordisms.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- A family over `Q` of co-oriented level sets in space. -/
structure LevelFamily (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  /-- The parameters over which the family is considered. -/
  dom : Set Q
  /-- The parameters form an open set. -/
  isOpen_dom' : IsOpen dom
  /-- The total set. -/
  carrier : Set (Q × R3)
  /-- It is proper over the parameters. -/
  proper' : ∀ K ⊆ dom, IsCompact K → IsCompact (carrier ∩ K ×ˢ univ)
  /-- The pairs of equations that give the co-orientation, with their domains. -/
  IsEquation : Set (Q × R3) → (Q × R3 → ℝ × ℝ) → Prop
  /-- A pair of equations is smooth, cuts out the family and has surjective differential there. -/
  isEquation' : ∀ U g, IsEquation U g → IsOpen U ∧ ContDiffOn ℝ ∞ g U ∧
    (∀ p ∈ U, p ∈ carrier ↔ g p = 0) ∧ ∀ p ∈ U ∩ carrier, Function.Surjective (fderiv ℝ g p)
  /-- Every point over the parameters lies in the domain of a pair. -/
  exists_equation' : ∀ p ∈ carrier, p.1 ∈ dom → ∃ U g, IsEquation U g ∧ p ∈ U
  /-- Two pairs give one co-orientation. -/
  compatible' : ∀ U g U' g', IsEquation U g → IsEquation U' g' → ∀ p ∈ carrier, p ∈ U → p ∈ U' →
    ∀ a b, fderiv ℝ g p a = (1, 0) → fderiv ℝ g p b = (0, 1) →
      0 < pairDet (fderiv ℝ g' p a) (fderiv ℝ g' p b)

/-- The point of the family over the parameter `γ t` at the point `x` of space, for `(x, t)`. -/
def pathPoint {Q : Type*} (γ : ℝ → Q) (z : R3 × ℝ) : Q × R3 := (γ z.2, z.1)

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- At the parameter `q` the differentials in space of the equations are surjective. -/
def IsRegular (W : LevelFamily Q) (q : Q) : Prop :=
  q ∈ W.dom ∧ ∀ U g, W.IsEquation U g → ∀ x, (q, x) ∈ U ∩ W.carrier →
    Function.Surjective fun v : R3 => fderiv ℝ g (q, x) (0, v)

/-- The link `L` parametrises the level over `q` in the direction of the co-orientation. -/
def IsLevelLink (W : LevelFamily Q) (q : Q) (L : SpaceLink) : Prop :=
  L.2.carrier = {x | (q, x) ∈ W.carrier} ∧
    ∀ U g, W.IsEquation U g → ∀ i s, (q, L.2 i s) ∈ U → ∀ a b : R3,
      fderiv ℝ g (q, L.2 i s) (0, a) = (1, 0) → fderiv ℝ g (q, L.2 i s) (0, b) = (0, 1) →
        0 < planeDet (deriv (L.2 i) s) a b

/-- The path rests near its ends and over it the family is cut out transversally. -/
def IsTransversal (W : LevelFamily Q) (γ : ℝ → Q) : Prop :=
  ContDiff ℝ ∞ γ ∧ (∃ ε > 0, (∀ t < ε, γ t = γ 0) ∧ ∀ t > 1 - ε, γ t = γ 1) ∧
    (∀ t, γ t ∈ W.dom) ∧ ∀ U g, W.IsEquation U g → ∀ z, pathPoint γ z ∈ U ∩ W.carrier →
      Function.Surjective (fderiv ℝ (g ∘ pathPoint γ) z)

/-- The cobordism consists of the levels along the path, with the co-orientation. -/
def IsPathCobordism (W : LevelFamily Q) (γ : ℝ → Q) {L M : SpaceLink}
    (S : Knot.LinkCobordism L.2 M.2) : Prop :=
  S.carrier = {z | pathPoint γ z ∈ W.carrier} ∧
    ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ → ∀ r ∈ V, ∀ U g, W.IsEquation U g →
      pathPoint γ (φ r) ∈ U → ∀ a b, fderiv ℝ (g ∘ pathPoint γ) (φ r) a = (1, 0) →
        fderiv ℝ (g ∘ pathPoint γ) (φ r) b = (0, 1) →
          0 < frameDet (fderiv ℝ φ r (1, 0)) (fderiv ℝ φ r (0, 1)) a b

variable {W : LevelFamily Q}

theorem contDiff_pathPoint {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (pathPoint γ) :=
  (hγ.comp contDiff_snd).prodMk contDiff_fst

theorem fderiv_pathPoint {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ) (z v : R3 × ℝ) :
    fderiv ℝ (pathPoint γ) z v = (v.2 • deriv γ z.2, v.1) := by
  have h1 : HasFDerivAt (fun y : R3 × ℝ => γ y.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ z.2)).comp (ContinuousLinearMap.snd ℝ R3 ℝ)) z :=
    ((hγ.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt).comp z hasFDerivAt_snd
  have h2 := h1.prodMk (hasFDerivAt_fst (p := z) (𝕜 := ℝ) (E := R3) (F := ℝ))
  show fderiv ℝ (fun y : R3 × ℝ => (γ y.2, y.1)) z v = _
  rw [h2.fderiv]
  rfl

theorem fderiv_comp_pathPoint {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ) {U : Set (Q × R3)}
    {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) {z : R3 × ℝ} (hz : pathPoint γ z ∈ U)
    (v : R3 × ℝ) :
    fderiv ℝ (g ∘ pathPoint γ) z v = fderiv ℝ g (pathPoint γ z) (v.2 • deriv γ z.2, v.1) := by
  obtain ⟨hU, hgs, -, -⟩ := W.isEquation' U g hg
  rw [fderiv_comp z ((hgs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
    ((contDiff_pathPoint hγ).differentiable (by simp) z), ContinuousLinearMap.comp_apply,
    fderiv_pathPoint hγ]

/-- Every parameter at which a path rests is a regular one. -/
theorem IsTransversal.isRegular {γ : ℝ → Q} (h : W.IsTransversal γ) {t : ℝ}
    (ht : deriv γ t = 0) : W.IsRegular (γ t) := by
  refine ⟨h.2.2.1 t, fun U g hg x hx y => ?_⟩
  obtain ⟨v, hv⟩ := h.2.2.2 U g hg (x, t) hx y
  refine ⟨v.1, ?_⟩
  rw [fderiv_comp_pathPoint h.1 hg (z := (x, t)) hx.1] at hv
  simpa [pathPoint, ht] using hv

end LevelFamily

end Lasagna.GlTwo

end
