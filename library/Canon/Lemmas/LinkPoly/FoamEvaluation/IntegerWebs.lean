/-
Colourings and rotation numbers of webs with half integer vertices, in a form to be computed.
-/
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Webs with half integer vertices

For a web whose points have half integer coordinates, being a colouring and the degree of a
colouring are decided over the integers.
-/

namespace GlFoam

namespace IntegerWebs

/-- The point with half integer coordinates given by two integers. -/
noncomputable abbrev halfPoint (z : ℤ × ℤ) : ℝ × ℝ :=
  ((z.1 : ℝ) / 2, (z.2 : ℝ) / 2)

/-- A point with half integer coordinates has one pair of integers. -/
theorem halfPoint_injective : Function.Injective halfPoint := by
  intro z w h
  simp only [Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext ?_ ?_
  · have : (z.1 : ℝ) = w.1 := by linarith
    exact_mod_cast this
  · have : (z.2 : ℝ) = w.2 := by linarith
    exact_mod_cast this

/-- The passage count for integer vectors, to be computed. -/
def intPassage (u v : ℤ × ℤ) : ℤ :=
  if (u.2 < 0 ∨ (u.2 = 0 ∧ u.1 < 0)) ∧ ¬ (v.2 < 0 ∨ (v.2 = 0 ∧ v.1 < 0)) ∧
      0 < u.1 * v.2 - u.2 * v.1 then 1
  else if ¬ (u.2 < 0 ∨ (u.2 = 0 ∧ u.1 < 0)) ∧ (v.2 < 0 ∨ (v.2 = 0 ∧ v.1 < 0)) ∧
      u.1 * v.2 - u.2 * v.1 < 0 then -1
  else 0

/-- The passage of half integer segments is computed over the integers. -/
theorem passage_halfPoint (a b c d : ℤ × ℤ) :
    passage (halfPoint b - halfPoint a) (halfPoint d - halfPoint c) =
      intPassage (b - a) (d - c) := by
  have key : ∀ u v : ℤ × ℤ, passage ((u.1 : ℝ) / 2, (u.2 : ℝ) / 2) ((v.1 : ℝ) / 2, (v.2 : ℝ) / 2) =
      intPassage u v := by
    intro u v
    have neg : ∀ k : ℤ, ((k : ℝ) / 2 < 0 ↔ k < 0) := fun k => by
      rw [div_lt_iff₀ two_pos, zero_mul, Int.cast_lt_zero]
    have zero : ∀ k : ℤ, ((k : ℝ) / 2 = 0 ↔ k = 0) := fun k => by simp
    have hx : planeCross ((u.1 : ℝ) / 2, (u.2 : ℝ) / 2) ((v.1 : ℝ) / 2, (v.2 : ℝ) / 2) =
        ((u.1 * v.2 - u.2 * v.1 : ℤ) : ℝ) / 4 := by
      simp [planeCross]; ring
    simp only [passage, PointsDown, hx, intPassage, neg, zero]
    congr 1
    · simp
      norm_cast
      simp
    · congr 1
      simp [div_neg_iff]
      norm_cast
      simp
  rw [← key]
  congr 1 <;> simp [Prod.ext_iff] <;> constructor <;> ring

/-- The degree of a colouring of segments between integer points, to be computed. -/
def intDegree {n N : ℕ} (tz hz : Fin n → ℤ × ℤ) (c : Fin n → Finset (Fin N)) : ℤ :=
  ∑ i, ∑ j, if i < j then ∑ e, ∑ e',
    if e ≠ e' ∧ ¬ (i ∈ c e ↔ j ∈ c e) ∧ ¬ (i ∈ c e' ↔ j ∈ c e') ∧
        (if i ∈ c e then hz e else tz e) = (if i ∈ c e' then tz e' else hz e')
    then intPassage ((if i ∈ c e then hz e else tz e) - (if i ∈ c e then tz e else hz e))
      ((if i ∈ c e' then hz e' else tz e') - (if i ∈ c e' then tz e' else hz e'))
    else 0
  else 0

/-- The conditions on a colouring of segments between integer points, to be computed. -/
def IntIsColouring {n : ℕ} (tz hz : Fin n → ℤ × ℤ) (w : Fin n → ℕ)
    {N : ℕ} (c : Fin n → Finset (Fin N)) : Prop :=
  (∀ a, (c a).card = w a) ∧ (∀ a b, a ≠ b → hz a = hz b → Disjoint (c a) (c b)) ∧
    (∀ a b, a ≠ b → tz a = tz b → Disjoint (c a) (c b)) ∧
    (∀ a i, (∃ b, hz b = tz a ∧ i ∈ c b) ↔ ∃ b, tz b = tz a ∧ i ∈ c b) ∧
    ∀ a i, (∃ b, hz b = hz a ∧ i ∈ c b) ↔ ∃ b, tz b = hz a ∧ i ∈ c b

instance {n : ℕ} (tz hz : Fin n → ℤ × ℤ) (w : Fin n → ℕ) {N : ℕ} (c : Fin n → Finset (Fin N)) :
    Decidable (IntIsColouring tz hz w c) := by
  unfold IntIsColouring
  infer_instance

/-- The degree of a colouring of such a web is computed over the integers. -/
theorem colouringDegree_int {N : ℕ} (Γ : PlaneWeb) (tz hz : Fin Γ.numEdges → ℤ × ℤ)
    (ht : ∀ i, Γ.tail i = halfPoint (tz i)) (hh : ∀ i, Γ.head i = halfPoint (hz i))
    (c : Fin Γ.numEdges → Finset (Fin N)) :
    Γ.colouringDegree c = intDegree tz hz c := by
  unfold PlaneWeb.colouringDegree intDegree
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold PlaneWeb.bichromeRotation
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget, ht, hh,
    ← apply_ite halfPoint, halfPoint_injective.eq_iff, passage_halfPoint]

/-- Being a colouring of such a web is decided over the integers. -/
theorem isColouring_int {N : ℕ} (Γ : PlaneWeb) (tz hz : Fin Γ.numEdges → ℤ × ℤ)
    (ht : ∀ i, Γ.tail i = halfPoint (tz i)) (hh : ∀ i, Γ.head i = halfPoint (hz i))
    (c : Fin Γ.numEdges → Finset (Fin N)) :
    Γ.IsColouring c ↔ IntIsColouring tz hz Γ.thickness c := by
  simp only [PlaneWeb.IsColouring, IntIsColouring, ht, hh, halfPoint_injective.eq_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    exact ⟨fun a i => by simpa [halfPoint_injective.eq_iff] using h (halfPoint (tz a)) i,
      fun a i => by simpa [halfPoint_injective.eq_iff] using h (halfPoint (hz a)) i⟩
  · rintro ⟨h1, h2⟩ q i
    constructor
    · rintro ⟨a, rfl, ha⟩
      obtain ⟨b, hb, hb'⟩ := (h2 a i).1 ⟨a, rfl, ha⟩
      exact ⟨b, congrArg halfPoint hb, hb'⟩
    · rintro ⟨a, rfl, ha⟩
      obtain ⟨b, hb, hb'⟩ := (h1 a i).2 ⟨a, rfl, ha⟩
      exact ⟨b, congrArg halfPoint hb, hb'⟩

end IntegerWebs

end GlFoam
