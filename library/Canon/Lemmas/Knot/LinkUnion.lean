/-
The union of two links of a normed space with disjoint images, and links moved into a ball.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCap.Ambient
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Unions of links and links inside a ball

* `Knot.Link.append L₁ L₂ h`: the link whose components are those of `L₁` followed by those of
  `L₂`, for two links of a normed space whose images are disjoint.
* `Knot.Link.exists_isotopic_forall_mem_closedBall`: every link of a normed space is isotopic to
  a link inside any given ball of positive radius.
* `Knot.Link.exists_forall_dist_lt_of_disjoint_closedBall`: two disjoint closed balls are separated
  by a sphere about the centre of the first.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- The union of two links of a normed space with disjoint images: the components of `L₁`,
numbered first, followed by the components of `L₂`. -/
def append (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) : Link 𝓘(ℝ, F) F (m + n) :=
  ofContDiff (fun k => Fin.addCases (fun i => L₁ i) (fun j => L₂ j) k)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.contDiff i
      · simpa using L₂.contDiff j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.periodic i
      · simpa using L₂.periodic j)
    (fun k t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simpa using L₁.deriv_ne_zero i t
      · simpa using L₂.deriv_ne_zero j t)
    (fun k l s t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
        refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l
      · intro e
        simp only [Fin.addCases_left] at e
        obtain ⟨rfl, hk⟩ := L₁.injective e
        exact ⟨rfl, hk⟩
      · intro e
        simp only [Fin.addCases_left, Fin.addCases_right] at e
        exact absurd e (h i j' s t)
      · intro e
        simp only [Fin.addCases_left, Fin.addCases_right] at e
        exact absurd e.symm (h i' j t s)
      · intro e
        simp only [Fin.addCases_right] at e
        obtain ⟨rfl, hk⟩ := L₂.injective e
        exact ⟨rfl, hk⟩)

/-- The first `m` components of the link `L₁.append L₂ h` are the components of `L₁`. -/
@[simp] theorem append_castAdd (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (i : Fin m) (t : ℝ) :
    L₁.append L₂ h (Fin.castAdd n i) t = L₁ i t := by
  simp [append]

/-- The last `n` components of the link `L₁.append L₂ h` are the components of `L₂`. -/
@[simp] theorem append_natAdd (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (j : Fin n) (t : ℝ) :
    L₁.append L₂ h (Fin.natAdd m j) t = L₂ j t := by
  simp [append]

/-- The image of a union of two links is the union of their images. -/
theorem carrier_append (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) : (L₁.append L₂ h).carrier = L₁.carrier ∪ L₂.carrier := by
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, t, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Or.inl ⟨i, t, (append_castAdd L₁ L₂ h i t).symm⟩
    · exact Or.inr ⟨j, t, (append_natAdd L₁ L₂ h j t).symm⟩
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨Fin.castAdd n i, t, append_castAdd L₁ L₂ h i t⟩
    · exact ⟨Fin.natAdd m j, t, append_natAdd L₁ L₂ h j t⟩

/-- The first components of a union form the first link. -/
theorem sublink_castAddEmb_append (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) : (L₁.append L₂ h).sublink (Fin.castAddEmb n) = L₁ :=
  Link.ext fun i t => append_castAdd L₁ L₂ h i t

/-- The last components of a union form the second link. -/
theorem sublink_natAddEmb_append (L₁ : Link 𝓘(ℝ, F) F m) (L₂ : Link 𝓘(ℝ, F) F n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) : (L₁.append L₂ h).sublink (Fin.natAddEmb m) = L₂ :=
  Link.ext fun j t => append_natAdd L₁ L₂ h j t

/-- A link of a normed space is bounded. -/
theorem exists_forall_norm_le (L : Link 𝓘(ℝ, F) F n) : ∃ R : ℝ, 0 < R ∧ ∀ i t, ‖L i t‖ ≤ R := by
  have hb : ∀ i, ∃ R : ℝ, ∀ t, ‖L i t‖ ≤ R := fun i => by
    obtain ⟨R, hR⟩ := (L.isCompact_range_component i).isBounded.exists_norm_le
    exact ⟨R, fun t => hR _ ⟨t, rfl⟩⟩
  choose R hR using hb
  refine ⟨1 + ∑ i, |R i|, ?_, fun i t => ?_⟩
  · have : 0 ≤ ∑ i, |R i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  · have h1 : |R i| ≤ ∑ j, |R j| :=
      Finset.single_le_sum (f := fun j => |R j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (R i)
    linarith [hR i t]

/-- Every link of a normed space is isotopic to a link that lies in a given ball of positive
radius: shrink the link by a homothety and translate it. -/
theorem exists_isotopic_forall_mem_closedBall (L : Link 𝓘(ℝ, F) F n) (p : F) {r : ℝ}
    (hr : 0 < r) :
    ∃ L' : Link 𝓘(ℝ, F) F n, L.IsotopicB L' ∧ ∀ i t, L' i t ∈ Metric.closedBall p r := by
  obtain ⟨R, hR0, hR⟩ := L.exists_forall_norm_le
  obtain ⟨L₁, h₁, e₁⟩ := L.exists_isotopic_smul (c := r / R) (div_pos hr hR0)
  obtain ⟨L₂, h₂, e₂⟩ := L₁.exists_isotopic_translate (-p)
  refine ⟨L₂, h₁.trans h₂, fun i t => ?_⟩
  rw [Metric.mem_closedBall, e₂, e₁, dist_eq_norm, sub_neg_eq_add, add_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg (div_pos hr hR0).le]
  calc r / R * ‖L i t‖ ≤ r / R * R := mul_le_mul_of_nonneg_left (hR i t) (div_pos hr hR0).le
    _ = r := div_mul_cancel₀ r hR0.ne'

/-- Two disjoint closed balls of non-negative radii in a real normed space are separated by a
sphere about the centre of the first: some radius is greater than the distance from that centre
to every point of the first ball and smaller than its distance to every point of the second. -/
theorem exists_forall_dist_lt_of_disjoint_closedBall {p₁ p₂ : F} {r₁ r₂ : ℝ}
    (h : Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂)) (h₁ : 0 ≤ r₁)
    (h₂ : 0 ≤ r₂) :
    ∃ r : ℝ, (∀ x ∈ Metric.closedBall p₁ r₁, dist x p₁ < r) ∧
      ∀ y ∈ Metric.closedBall p₂ r₂, r < dist y p₁ := by
  have hd : r₁ + r₂ < dist p₁ p₂ := (disjoint_closedBall_closedBall_iff h₁ h₂).1 h
  refine ⟨(r₁ + dist p₁ p₂ - r₂) / 2, fun x hx => ?_, fun y hy => ?_⟩
  · rw [Metric.mem_closedBall] at hx
    linarith
  · rw [Metric.mem_closedBall] at hy
    have ht := dist_triangle p₁ y p₂
    rw [dist_comm p₁ y] at ht
    linarith

end Link

end Knot
