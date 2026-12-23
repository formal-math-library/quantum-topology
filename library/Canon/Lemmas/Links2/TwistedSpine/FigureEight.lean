/-
Coefficients of rank one on the dual spine of the figure-eight triangulation.
-/
import Canon.Lemmas.Links2.TwistedSpine.Boundary
import Canon.Lemmas.Links2.TwistedSpine.Discs
import Canon.Lemmas.TuraevViro.IdealExamples
import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The figure-eight knot

The complement of the figure-eight knot is glued from two ideal tetrahedra.  Its first homology
group is infinite cyclic, so a unit `u` of a commutative ring gives coefficients of rank one.

* `Published2.TwistedSpine.figureEightCoefficients u`: these coefficients.
* `Published2.TwistedSpine.eq_figureEightChain`: the chains on the two discs in coordinates.
-/

open TuraevViro TuraevViro.IdealExamples

namespace Published2.TwistedSpine

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The transports: the faces `1` and `3` multiply by `u`. -/
def figureEightTransport (f : Fin 4) : R ≃ₗ[R] R :=
  LinearEquiv.smulOfUnit (![1, u, 1, u] f)

/-- The coefficients of a chain at the sheets, with the value `x` at the sheet `(0, 1)` and `y` at
the sheet `(0, 3)` of the first tetrahedron. -/
def figureEightChain (x y : R) (t : Bool) (b d : Fin 4) : R :=
  if t then ![![0, -x, -y, u * x], ![x, 0, -(u * x), y], ![y, u * x, 0, -(u * y)],
    ![-(u * x), -y, u * y, 0]] b d
  else ![![0, x, -(u * x), y], ![-x, 0, y, -(↑u⁻¹ * y)], ![u * x, -y, 0, -x],
    ![-y, ↑u⁻¹ * y, x, 0]] b d

theorem figureEightChain_mem (x y : R) :
    (figureEightChain u x y : figureEight.Tet → Fin 4 → Fin 4 → R) ∈
      edgeChains (T := figureEight) (V := fun _ => R) (figureEightTransport u) := by
  refine ⟨fun t b => ?_, fun t b d => ?_, fun f b hb => ?_⟩
  · cases t <;> fin_cases b <;> rfl
  · cases t <;> fin_cases b <;> fin_cases d <;>
      first | rfl | exact neg_zero.symm | exact (neg_neg _).symm
  · have h (a b : R) : (u : R) * -(↑u⁻¹ * b) = -b := by rw [mul_neg, Units.mul_inv_cancel_left]
    fin_cases f <;> fin_cases b <;>
      first
      | exact absurd rfl hb
      | exact (one_smul Rˣ _).symm
      | rfl
      | exact (mul_neg (u : R) _).symm
      | exact (Units.mul_inv_cancel_left u _).symm
      | exact (h x y).symm

/-- The coefficients of rank one on the figure-eight triangulation with the monodromy `u`. -/
def figureEightCoefficients : Coefficients figureEight R fun _ => R where
  transport := figureEightTransport u
  exists_edgeChain t b d hbd v := by
    suffices ∃ x y, figureEightChain u x y t b d = v by
      obtain ⟨x, y, h⟩ := this
      exact ⟨_, figureEightChain_mem u x y, h⟩
    have h1 (a : R) : -((u : R) * -(↑u⁻¹ * a)) = a := by
      rw [mul_neg, neg_neg, Units.mul_inv_cancel_left]
    have h2 (a : R) : -((↑u⁻¹ : R) * -(u * a)) = a := by
      rw [mul_neg, neg_neg, Units.inv_mul_cancel_left]
    cases t <;> fin_cases b <;> fin_cases d <;>
      first
      | exact absurd rfl hbd
      | exact ⟨v, 0, rfl⟩
      | exact ⟨0, v, rfl⟩
      | exact ⟨-v, 0, neg_neg v⟩
      | exact ⟨0, -v, neg_neg v⟩
      | exact ⟨(↑u⁻¹ : R) * v, 0, Units.mul_inv_cancel_left u v⟩
      | exact ⟨-((↑u⁻¹ : R) * v), 0, h1 v⟩
      | exact ⟨0, (↑u⁻¹ : R) * v, Units.mul_inv_cancel_left u v⟩
      | exact ⟨0, -((↑u⁻¹ : R) * v), h1 v⟩
      | exact ⟨0, (u : R) * v, Units.inv_mul_cancel_left u v⟩
      | exact ⟨0, -((u : R) * v), h2 v⟩

/-- Every chain on the discs is one of these. -/
theorem eq_figureEightChain
    (Y : edgeChains (T := figureEight) (V := fun _ => R) (figureEightCoefficients u).transport)
    (t : Bool) (b d : Fin 4) :
    Y.1 t b d = figureEightChain u (Y.1 false 0 1) (Y.1 false 0 3) t b d := by
  set Z := Y - ⟨_, figureEightChain_mem u (Y.1 false 0 1) (Y.1 false 0 3)⟩ with hZ
  have h1 : Z.1 false 0 1 = 0 := sub_self _
  have h3 : Z.1 false 0 3 = 0 := sub_self _
  have key (s : Sheet figureEight) : Z.1 s.1.1 s.1.2.1 s.1.2.2 = 0 := by
    cases hs : onFirstEdge (s.1.1, s.tetEdge)
    · refine edgeChain_eq_zero_of_edge_eq Z.2 (s := ⟨(false, 0, 3), by decide⟩) ?_ h3
      exact (edge_figureEight_eq_iff _ _ _ _).2 (Eq.trans (by decide) hs.symm)
    · refine edgeChain_eq_zero_of_edge_eq Z.2 (s := ⟨(false, 0, 1), by decide⟩) ?_ h1
      exact (edge_figureEight_eq_iff _ _ _ _).2 (Eq.trans (by decide) hs.symm)
  have hZ0 : Z = 0 := by
    refine Subtype.ext (funext fun t => funext fun b => funext fun d => ?_)
    by_cases h : b = d
    · rw [h, Z.2.1]
      rfl
    · exact key ⟨(t, b, d), h⟩
  exact congrFun (congrFun (congrFun (congrArg Subtype.val (sub_eq_zero.1 hZ0)) t) b) d

/-- The boundary of a chain on the discs. -/
theorem edgeBoundary_figureEight (x y : R) (f : Fin 4) :
    edgeBoundary (figureEightCoefficients u) ⟨_, figureEightChain_mem u x y⟩ f =
      ![u * x - x - y, x - y + ↑u⁻¹ * y, x + y - u * x, y - x - ↑u⁻¹ * y] f := by
  refine (edgeBoundary_apply _ _ _).trans ((Fin.sum_univ_four _).trans ?_)
  fin_cases f
  · show 0 + -x + u * x + -y = u * x - x - y
    ring
  · show x + 0 + -y + ↑u⁻¹ * y = x - y + ↑u⁻¹ * y
    ring
  · show -(u * x) + y + 0 + x = x + y - u * x
    ring
  · show y + -(↑u⁻¹ * y) + -x + 0 = y - x - ↑u⁻¹ * y
    ring

/-- The boundary of a chain on the edges. -/
theorem faceBoundary_figureEight (X : Fin 4 → R) :
    faceBoundary (figureEightCoefficients u) X false = -(X 0 + X 1 + X 2 + X 3) ∧
      faceBoundary (figureEightCoefficients u) X true = X 0 + u * X 1 + X 2 + u * X 3 := by
  have h (f : Fin 4) (t : Bool) :
      (Pi.single true (![1, u, 1, u] f • X f) - Pi.single false (X f) : Bool → R) t =
        if t then ![1, u, 1, u] f • X f else -X f := by
    cases t <;> simp
  have key (t : Bool) : faceBoundary (figureEightCoefficients u) X t =
      ∑ f : Fin 4, if t then ![1, u, 1, u] f • X f else -X f := by
    rw [faceBoundary_eq_sum]
    exact (Finset.sum_apply t _ _).trans (Finset.sum_congr rfl fun f _ => h f t)
  refine ⟨(key false).trans ?_, (key true).trans ?_⟩ <;> rw [Fin.sum_univ_four]
  · show -X 0 + -X 1 + -X 2 + -X 3 = _
    ring
  · show (1 : Rˣ) • X 0 + u * X 1 + (1 : Rˣ) • X 2 + u * X 3 = _
    rw [one_smul, one_smul]

/-- The boundary map from the discs is injective exactly if the monodromy is no root of the
Alexander polynomial. -/
theorem injective_edgeBoundary_figureEight_iff {K : Type*} [Field K] (u : Kˣ) :
    Function.Injective (edgeBoundary (figureEightCoefficients u)) ↔
      (u : K) ^ 2 - 3 * u + 1 ≠ 0 := by
  have hu : (↑u⁻¹ : K) * u = 1 := u.inv_mul
  constructor
  · intro h h0
    have hY :
        edgeBoundary (figureEightCoefficients u) ⟨_, figureEightChain_mem u 1 (u - 1)⟩ = 0 := by
      refine funext fun f => (edgeBoundary_figureEight u 1 (u - 1) f).trans ?_
      fin_cases f
      · show (u : K) * 1 - 1 - (u - 1) = 0
        ring
      · show 1 - ((u : K) - 1) + ↑u⁻¹ * (u - 1) = 0
        linear_combination -(↑u⁻¹ : K) * h0 + (u - 2 : K) * hu
      · show 1 + ((u : K) - 1) - u * 1 = 0
        ring
      · show (u : K) - 1 - 1 - ↑u⁻¹ * (u - 1) = 0
        linear_combination (↑u⁻¹ : K) * h0 - (u - 2 : K) * hu
    have h1 := congrArg (fun Y => Y.1 false 0 1) (h (hY.trans (map_zero _).symm))
    exact one_ne_zero (α := K) h1
  · intro h0
    refine (injective_iff_map_eq_zero _).2 fun Y hY => ?_
    have hv : Y = ⟨_, figureEightChain_mem u (Y.1 false 0 1) (Y.1 false 0 3)⟩ :=
      Subtype.ext (funext fun t => funext fun b => funext fun d => eq_figureEightChain u Y t b d)
    generalize Y.1 false 0 1 = x at hv
    generalize Y.1 false 0 3 = y at hv
    subst hv
    have e0 : u * x - x - y = 0 := (edgeBoundary_figureEight u x y 0).symm.trans (congrFun hY 0)
    have e1 : x - y + ↑u⁻¹ * y = 0 := (edgeBoundary_figureEight u x y 1).symm.trans (congrFun hY 1)
    have hm : ((u : K) ^ 2 - 3 * u + 1) * x = 0 := by
      linear_combination (u - 1 : K) * e0 - (u : K) * e1 + y * hu
    have hx : x = 0 := (mul_eq_zero.1 hm).resolve_left h0
    have hy : y = 0 := by linear_combination -e0 + (u - 1 : K) * hx
    subst hx hy
    refine Subtype.ext (funext fun t => funext fun b => funext fun d => ?_)
    cases t <;> fin_cases b <;> fin_cases d <;>
      first
      | rfl
      | exact neg_zero
      | exact mul_zero _
      | exact (congrArg Neg.neg (mul_zero _)).trans neg_zero

/-- The boundary map to the vertices is surjective exactly if the monodromy is not trivial. -/
theorem surjective_faceBoundary_figureEight_iff {K : Type*} [Field K] (u : Kˣ) :
    Function.Surjective (faceBoundary (figureEightCoefficients u)) ↔ (u : K) ≠ 1 := by
  constructor
  · intro h hu
    obtain ⟨X, hX⟩ := h fun t : Bool => if t then 0 else 1
    obtain ⟨h0, h1⟩ := faceBoundary_figureEight u X
    rw [hX] at h0 h1
    rw [hu, one_mul, one_mul] at h1
    have e0 : (1 : K) = -(X (0 : Fin 4) + X (1 : Fin 4) + X (2 : Fin 4) + X (3 : Fin 4)) := h0
    have e1 : (0 : K) = X (0 : Fin 4) + X (1 : Fin 4) + X (2 : Fin 4) + X (3 : Fin 4) := h1
    rw [← e1, neg_zero] at e0
    exact one_ne_zero e0
  · intro hu Z
    have hu' : (u : K) - 1 ≠ 0 := sub_ne_zero.2 hu
    let a : K := (Z true + Z false) / (u - 1)
    refine ⟨![-Z false - a, a, 0, 0], funext fun t => ?_⟩
    obtain ⟨h0, h1⟩ := faceBoundary_figureEight u ![-Z false - a, a, 0, 0]
    cases t
    · refine h0.trans ?_
      show -(-Z false - a + a + 0 + 0) = Z false
      ring
    · refine h1.trans ?_
      show -Z false - a + u * a + 0 + u * 0 = Z true
      have : a * (u - 1) = Z true + Z false := div_mul_cancel₀ _ hu'
      linear_combination this

/-- The complex is exact in the middle if the monodromy is not trivial and no root of the Alexander
polynomial. -/
theorem exact_figureEight {K : Type*} [Field K] (u : Kˣ) (hu : (u : K) ≠ 1)
    (h : (u : K) ^ 2 - 3 * u + 1 ≠ 0) :
    Function.Exact (edgeBoundary (figureEightCoefficients u))
      (faceBoundary (figureEightCoefficients u)) := by
  refine fun X => ⟨fun hX => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := faceBoundary_figureEight u X
    have h0 : (0 : K) = -(X (0 : Fin 4) + X (1 : Fin 4) + X (2 : Fin 4) + X (3 : Fin 4)) := by
      rw [← h0, hX]; rfl
    have h1 : (0 : K) = X (0 : Fin 4) + u * X (1 : Fin 4) + X (2 : Fin 4) + u * X (3 : Fin 4) := by
      rw [← h1, hX]; rfl
    have h3 : X (3 : Fin 4) = -X (1 : Fin 4) := by
      have : ((u : K) - 1) * (X (3 : Fin 4) + X (1 : Fin 4)) = 0 := by linear_combination -h1 - h0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hu))
    have h2 : X (2 : Fin 4) = -X (0 : Fin 4) := by linear_combination h0 - h3
    let x : K := -(u * X (1 : Fin 4) + (1 - u) * X (0 : Fin 4)) / (u ^ 2 - 3 * u + 1)
    have hx : x * (u ^ 2 - 3 * u + 1) = -(u * X (1 : Fin 4) + (1 - u) * X (0 : Fin 4)) :=
      div_mul_cancel₀ _ h
    have hi : (↑u⁻¹ : K) * u = 1 := u.inv_mul
    have e1 : x - ((u - 1) * x - X (0 : Fin 4)) + ↑u⁻¹ * ((u - 1) * x - X (0 : Fin 4)) =
        X (1 : Fin 4) := by
      linear_combination -(↑u⁻¹ : K) * hx + (x * (u - 2) - X (0 : Fin 4) + X (1 : Fin 4)) * hi
    refine ⟨⟨_, figureEightChain_mem u x ((u - 1) * x - X (0 : Fin 4))⟩, funext fun f => ?_⟩
    refine (edgeBoundary_figureEight u _ _ f).trans ?_
    fin_cases f
    · show u * x - x - ((u - 1) * x - X (0 : Fin 4)) = X (0 : Fin 4)
      ring
    · exact e1
    · show x + ((u - 1) * x - X (0 : Fin 4)) - u * x = X (2 : Fin 4)
      rw [h2]
      ring
    · show (u - 1) * x - X (0 : Fin 4) - x - ↑u⁻¹ * ((u - 1) * x - X (0 : Fin 4)) = X (3 : Fin 4)
      rw [h3]
      linear_combination -e1
  · rintro ⟨Y, rfl⟩
    exact faceBoundary_edgeBoundary _ Y

end Published2.TwistedSpine
