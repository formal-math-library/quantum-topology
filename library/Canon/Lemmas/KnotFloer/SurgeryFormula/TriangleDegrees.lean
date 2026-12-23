/-
The degrees of the classes of triangles of a surgery on a knot.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedModules

/-!
# Degrees of classes of triangles

A class of triangles of index `μ` and multiplicity `n` at the basepoint from a generator to `y`
has, after the degree of the generator, the degree `gr y + μ - 2 n`.  Classes from one generator
with equal jumps across the middle family have one degree.  As two graded isomorphisms of modules
bounded below shift by the same amount, the degree as a function of the copy falls by twice the
label from one copy to the next, and so cancels the shift of the mapping cone: the leading parts
of the comparison with the cone then have one degree.

## Main results

* `KnotFloer.SurgeryFormula.degree_eq_of_hasJump`: the degree depends only on the jumps.
* `KnotFloer.SurgeryFormula.shift_unique`: the shift of a graded isomorphism is unique.
* `KnotFloer.SurgeryFormula.add_coneShift_eq`: the degree and the shift of the cone cancel.
* `KnotFloer.SurgeryFormula.lead_degree_eq`: the degree of the leading parts.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis
open scoped Polynomial Manifold

namespace KnotFloer.SurgeryFormula

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x x' y' θ : SymmetricProductSpace S d}

/-- **The degree of a class of triangles depends only on its jumps.**  For a grading of the third
diagram relative at `w`, two classes from one generator with equal jumps across the middle family
have one degree. -/
theorem degree_eq_of_hasJump (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hc : CurveFamily.IsCurveFamily c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b))
    (hθb : θ ∈ torus (range ∘ b)) (hθc : θ ∈ torus (range ∘ c))
    (hxa' : x' ∈ torus (range ∘ a)) (hxc' : x' ∈ torus (range ∘ c))
    (hya' : y' ∈ torus (range ∘ a)) (hyc' : y' ∈ torus (range ∘ c))
    {w : S} (hwa : ∀ k, w ∉ range (a k)) (hwb : ∀ k, w ∉ range (b k)) (hwc : ∀ k, w ∉ range (c k))
    {g₀ g : ℤ} (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x' y') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) w φ n → g₀ - g = μ - 2 * n)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ x'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y'}
    {μ₀ μ : ℤ} (hμ₀ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f₀ f : S → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities a b c ψ₀ f₀) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f (b k) t j ∧
      HasJump f₀ (b k) t j) :
    g + μ - 2 * f w = g₀ + μ₀ - 2 * f₀ w := by
  obtain ⟨φ, hφ, hn⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac hxa hxb hθb hθc
    hxa' hxc' hya' hyc' hμ₀ hμ hf₀ hf hjump
  have := hgr φ _ _ hφ (hn w hwa hwb hwc)
  omega

end Classes

section Shift

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W]
  [Module (ZMod 2)[X] W] {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W}

/-- **The shift is unique.**  Two isomorphisms that shift the pieces of a module bounded below
and not zero by `c` and `c'` have `c = c'`. -/
theorem shift_unique (hlow : ∃ m, ∀ k < m, P k = ⊥) (hne : ∃ k, P k ≠ ⊥)
    {φ ψ : V ≃ₗ[(ZMod 2)[X]] W} {c c' : ℤ} (hφ : ∀ k a, a ∈ P k ↔ φ a ∈ Q (k + c))
    (hψ : ∀ k a, a ∈ P k ↔ ψ a ∈ Q (k + c')) : c = c' := by
  obtain ⟨m, hm⟩ := hlow
  obtain ⟨k₀, hk₀, hleast⟩ := Int.exists_least_of_bdd (P := fun k => P k ≠ ⊥)
    ⟨m, fun k hk => not_lt.1 fun h => hk (hm k h)⟩ hne
  have key : ∀ {φ ψ : V ≃ₗ[(ZMod 2)[X]] W} {c c' : ℤ}, (∀ k a, a ∈ P k ↔ φ a ∈ Q (k + c)) →
      (∀ k a, a ∈ P k ↔ ψ a ∈ Q (k + c')) → c' ≤ c := by
    intro φ ψ c c' hφ hψ
    obtain ⟨a, ha, ha0⟩ := (P k₀).bot_or_exists_ne_zero.resolve_left hk₀
    have h : ψ.symm (φ a) ∈ P (k₀ + c - c') := by
      rw [hψ, LinearEquiv.apply_symm_apply, sub_add_cancel]
      exact (hφ k₀ a).1 ha
    have := hleast (k₀ + c - c') fun hbot => ha0 <| by
      rw [hbot, AddSubgroup.mem_bot, LinearEquiv.map_eq_zero_iff,
        LinearEquiv.map_eq_zero_iff] at h
      exact h
    omega
  exact le_antisymm (key hψ hφ) (key hφ hψ)

end Shift

section Cone

variable {s G : ℤ → ℤ}

/-- **The degree and the shift of the cone cancel.**  If the degree falls by twice the label from
each copy to the next, its sum with the shift of the cone is constant. -/
theorem add_coneShift_eq (hG : ∀ k, G (k + 1) = G k - 2 * s k) (k : ℤ) :
    G k + coneShift s 1 k = G 0 := by
  induction k using Int.induction_on with
  | zero => simp [coneShift]
  | succ i hi => rw [coneShift_succ, hG]; omega
  | pred i hi =>
    have h := coneShift_succ (s := s) (n := -(i : ℤ) - 1)
    have h' := hG (-(i : ℤ) - 1)
    rw [show (-(i : ℤ) - 1) + 1 = -i by ring] at h h'
    omega

/-- **The recursion of the degree.**  Let the degree `G` read at a far point differ by one
constant `c` from those at the two basepoints, at the second one with the copy moved by one, and
let these two differ by twice the label.  Then `G` falls by twice the label. -/
theorem degree_succ {Gw Gz : ℤ → ℤ} {c : ℤ} (hw : ∀ k, Gw k = G k + c)
    (hz : ∀ k, Gz k = G (k + 1) + c) (hA : ∀ k, Gz k = Gw k - 2 * s k) (k : ℤ) :
    G (k + 1) = G k - 2 * s k := by
  have h1 := hw k
  have h2 := hz k
  have h3 := hA k
  omega

/-- **The leading parts have one degree.**  If the generator `x` goes to a generator of the copy
`k x` whose degree there is `G (k x)` more, its degree in the cone is its own up to one shift. -/
theorem lead_degree_eq {X : Type*} {gr a k : X → ℤ} (hG : ∀ i, G (i + 1) = G i - 2 * s i)
    (ha : ∀ x, a x = gr x + G (k x)) (x : X) : a x + coneShift s 1 (k x) = gr x + G 0 := by
  rw [ha, add_assoc, add_coneShift_eq hG]

end Cone

end KnotFloer.SurgeryFormula

end
