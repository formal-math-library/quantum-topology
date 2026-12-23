/-
The de Rham classes of field theories of dimension 0|1, of their sums and of their products.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Operations
import Canon.Lemmas.Supergeometry.Concordance
import Canon.FurtherTheorems.DeRhamCup

/-!
# Field theories of dimension `0|1` as de Rham classes

A field theory of dimension `0|1` has a class in every sum of cohomology groups, the class of the
parts of its form in those degrees.  If the forms of two theories have parts in these degrees only,
they have the same class if and only if they are concordant, through a theory of the same kind.  The
class of a sum is the sum of the classes and the class of a product is their cup product.

## Main definitions

* `FurtherTheorems.StolzTeichner.closedClass`: the class of a closed form.
* `FurtherTheorems.StolzTeichner.classIn`: the same in a sum of cohomology groups.
* `FurtherTheorems.StolzTeichner.theoryClass`: the class of a field theory.

## Main results

* `FurtherTheorems.StolzTeichner.exists_theoryClass_eq`: every class is the class of a theory.
* `FurtherTheorems.StolzTeichner.exists_concordance_iff`: concordance is equality of classes.
* `FurtherTheorems.StolzTeichner.theoryClass_eq_add`: the class of a sum.
* `FurtherTheorems.StolzTeichner.theoryClass_eq_cup`: the class of a product.
-/

open CategoryTheory DirectSum Manifold Supermanifold
open Supermanifold.EuclideanFieldTheory
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {P Q R : ℕ → Prop}

set_option backward.inferInstanceAs.wrap false in
variable (I X) in
/-- The de Rham class of a closed form. -/
def closedClass (q : ℕ) : LinearMap.ker (extDerivLinear I X q) →ₗ[ℝ] deRhamCohomology I X q :=
  Submodule.mkQ _

set_option backward.inferInstanceAs.wrap false in
theorem closedClass_surjective (q : ℕ) : Function.Surjective (closedClass I X q) :=
  Submodule.mkQ_surjective _

set_option backward.inferInstanceAs.wrap false in
theorem closedClass_eq_iff {q : ℕ} {α β : LinearMap.ker (extDerivLinear I X q)} :
    closedClass I X q α = closedClass I X q β ↔ β.1.1 - α.1.1 ∈ exactForms I X q := by
  refine eq_comm.trans ((Submodule.Quotient.eq _).trans ?_)
  rfl

open Classical in
/-- The class of a closed form in the sum of the cohomology groups in the degrees in `P`; zero if
the degree of the form is not one of them. -/
def classIn (P : ℕ → Prop) (q : ℕ) : LinearMap.ker (extDerivLinear I X q) →ₗ[ℝ]
    ⨁ q : {q // P q}, deRhamCohomology I X q :=
  if h : P q then
    DirectSum.lof ℝ {q // P q} (fun q => deRhamCohomology I X q) ⟨q, h⟩ ∘ₗ closedClass I X q
  else 0

theorem classIn_of_mem {q : ℕ} (h : P q) (α : LinearMap.ker (extDerivLinear I X q)) :
    classIn P q α = DirectSum.lof ℝ {q // P q} (fun q => deRhamCohomology I X q) ⟨q, h⟩
      (closedClass I X q α) := by
  rw [classIn, dif_pos h]
  rfl

theorem classIn_apply_self (q : {q // P q}) (α : LinearMap.ker (extDerivLinear I X q)) :
    classIn P q.1 α q = closedClass I X q α := by
  rw [classIn_of_mem q.2]
  exact DirectSum.lof_apply ℝ q _

theorem classIn_apply_of_ne (q : {q // P q}) {r : ℕ} (h : r ≠ q)
    (α : LinearMap.ker (extDerivLinear I X r)) : classIn P r α q = 0 := by
  rw [classIn]
  split
  · exact DirectSum.of_eq_of_ne _ _ _ fun e => h (congrArg Subtype.val e).symm
  · rfl

/-- A closed form whose degree is written in two ways has one class. -/
theorem classIn_cast {q r : ℕ} (h : q = r) (α : LinearMap.ker (extDerivLinear I X q))
    (β : LinearMap.ker (extDerivLinear I X r))
    (e : ∀ x (v : Fin r → TangentSpace I x), β.1.1 x v = α.1.1 x (v ∘ Fin.cast h)) :
    classIn P r β = classIn P q α := by
  subst h
  exact congrArg _ (Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext (e x))))

/-- A closed form may be read in a degree that is written differently. -/
theorem exists_closed_cast {q r : ℕ} (h : q = r) (α : LinearMap.ker (extDerivLinear I X q)) :
    ∃ β : LinearMap.ker (extDerivLinear I X r),
      ∀ x (v : Fin r → TangentSpace I x), β.1.1 x v = α.1.1 x (v ∘ Fin.cast h) := by
  subst h
  exact ⟨α, fun _ _ => rfl⟩

/-- **The cup product of the classes of two closed forms is the class of their wedge product.** -/
theorem cup_classIn (h : ∀ p q, P p → Q q → R (p + q)) {p q : ℕ} (hp : P p) (hq : Q q)
    (α : LinearMap.ker (extDerivLinear I X p)) (β : LinearMap.ker (extDerivLinear I X q)) :
    DeRhamCup.cup I X h (classIn P p α) (classIn Q q β) =
      classIn R (p + q) (DeRhamCup.wedgeClosed I X p q α β) := by
  rw [classIn_of_mem hp, classIn_of_mem hq, classIn_of_mem (h p q hp hq), DeRhamCup.cup,
    DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

end Forms

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {m n : ℤ} {P Q R : ℕ → Prop}

/-- The form of a theory vanishes in the degrees above the dimension. -/
theorem closedPart_eq_zero (Φ : EuclideanFieldTheory n I X) {q : ℕ}
    (hq : Module.finrank ℝ E < q) : Φ.closedPart q = 0 :=
  Subtype.ext (Subtype.ext (eq_zero_of_finrank_lt hq _))

/-- The form of a theory vanishes in the degrees of the other parity. -/
theorem closedPart_eq_zero_of_not_even (Φ : EuclideanFieldTheory n I X) {q : ℕ}
    (hq : ¬Even ((q : ℤ) - n)) : Φ.closedPart q = 0 :=
  Subtype.ext (Subtype.ext ((Φ.closedForm.2.2 q).2 hq))

/-- Closed forms of the degrees of the parity of `n` are the parts of the form of a theory. -/
theorem exists_closedPart_eq (α : ∀ q, LinearMap.ker (extDerivLinear I X q))
    (hα : ∀ q : ℕ, ¬Even ((q : ℤ) - n) → α q = 0) :
    ∃ Φ : EuclideanFieldTheory n I X, ∀ q, Φ.closedPart q = α q := by
  obtain ⟨Φ, hΦ⟩ := closedForm_surjective (⟨fun q => (α q).1.1, fun q => (α q).1.2, fun q =>
    ⟨LinearMap.mem_ker.1 (α q).2, fun h => congrArg (fun β => β.1.1) (hα q h)⟩⟩ :
      closedFormsOfParity I X n)
  exact ⟨Φ, fun q => Subtype.ext (Subtype.ext (congrFun (congrArg Subtype.val hΦ) q))⟩

/-- The class of a theory in the sum of the cohomology groups in the degrees in `P`. -/
def theoryClass (P : ℕ → Prop) (Φ : EuclideanFieldTheory n I X) :
    ⨁ q : {q // P q}, deRhamCohomology I X q :=
  ∑ q ∈ Finset.range (Module.finrank ℝ E + 1), classIn P q (Φ.closedPart q)

theorem theoryClass_apply (Φ : EuclideanFieldTheory n I X) (q : {q // P q}) :
    theoryClass P Φ q = closedClass I X q (Φ.closedPart q) := by
  rw [theoryClass, DirectSum.sum_apply, Finset.sum_eq_single q.1
    (fun r _ h => classIn_apply_of_ne q h _), classIn_apply_self]
  intro h
  rw [closedPart_eq_zero Φ (by rw [Finset.mem_range] at h; omega), map_zero]
  rfl

theorem theoryClass_eq_sum (Φ : EuclideanFieldTheory n I X) {N : ℕ}
    (hN : Module.finrank ℝ E < N) :
    theoryClass P Φ = ∑ q ∈ Finset.range N, classIn P q (Φ.closedPart q) :=
  Finset.sum_subset (Finset.range_subset_range.2 hN) fun q _ hq => by
    rw [closedPart_eq_zero Φ (by rw [Finset.mem_range] at hq; omega), map_zero]

/-- **Every class in the degrees in `P` is the class of a theory** whose form has these degrees. -/
theorem exists_theoryClass_eq (hP : ∀ q : ℕ, P q → Even ((q : ℤ) - n))
    (c : ⨁ q : {q // P q}, deRhamCohomology I X q) :
    ∃ Φ : EuclideanFieldTheory n I X, (∀ q, ¬P q → Φ.closedPart q = 0) ∧ theoryClass P Φ = c := by
  classical
  choose r hr using fun q : {q // P q} => closedClass_surjective q.1 (c q)
  obtain ⟨Φ, hΦ⟩ := exists_closedPart_eq (n := n) (fun q => if h : P q then r ⟨q, h⟩ else 0)
    fun q hq => dif_neg fun h => hq (hP q h)
  refine ⟨Φ, fun q hq => (hΦ q).trans (dif_neg hq), DFinsupp.ext fun q => ?_⟩
  rw [theoryClass_apply, hΦ, dif_pos q.2]
  exact hr q

/-- **Concordance is equality of classes**: two theories whose forms have parts in the degrees in
`P` only are concordant through such a theory if and only if they have the same class. -/
theorem exists_concordance_iff (hP : ∀ q : ℕ, P q → Even ((q : ℤ) - n))
    {Φ Ψ : EuclideanFieldTheory n I X} (hΦ : ∀ q, ¬P q → Φ.closedPart q = 0)
    (hΨ : ∀ q, ¬P q → Ψ.closedPart q = 0) :
    (∃ Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ), (∀ q, ¬P q → Θ.closedPart q = 0) ∧
      Nonempty (Θ.pullback (slice I X 0) ≅ Φ) ∧ Nonempty (Θ.pullback (slice I X 1) ≅ Ψ)) ↔
        theoryClass P Φ = theoryClass P Ψ := by
  have hslice : ∀ (Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ)) (t : ℝ)
      (Ξ : EuclideanFieldTheory n I X), Nonempty (Θ.pullback (slice I X t) ≅ Ξ) ↔
        ∀ q, pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, t)) (Θ.closedPart q).1.1 =
          (Ξ.closedPart q).1.1 := fun Θ t Ξ => by
    rw [nonempty_iso_iff]
    refine ⟨fun h q => ?_, fun h => Subtype.ext (funext fun q => ?_)⟩
    · exact (congrFun (closedForm_pullback (slice I X t) Θ) q).symm.trans
        (congrFun (congrArg Subtype.val h) q)
    · rw [closedForm_pullback]
      exact h q
  constructor
  · rintro ⟨Θ, -, h0, h1⟩
    refine DFinsupp.ext fun q => ?_
    rw [theoryClass_apply, theoryClass_apply, closedClass_eq_iff]
    rw [← (hslice Θ 0 Φ).1 h0 q, ← (hslice Θ 1 Ψ).1 h1 q]
    exact pullback_slice_sub_mem_exactForms (Θ.closedPart q).1.2
      (LinearMap.mem_ker.1 (Θ.closedPart q).2) 0 1
  · intro h
    have hex : ∀ q : ℕ, ∃ σ : LinearMap.ker (extDerivLinear (I.prod 𝓘(ℝ)) (X × ℝ) q),
        (¬P q → σ = 0) ∧
        pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, (0 : ℝ))) σ.1.1 = (Φ.closedPart q).1.1 ∧
        pullback I (I.prod 𝓘(ℝ)) (fun y : X => (y, (1 : ℝ))) σ.1.1 = (Ψ.closedPart q).1.1 := by
      intro q
      by_cases hq : P q
      · have e := congrArg (fun c => c ⟨q, hq⟩) h
        simp only [theoryClass_apply] at e
        obtain ⟨σ, hs, hd, h0, h1⟩ := (sub_mem_exactForms_iff_exists_slices (Φ.closedPart q).1.2
          (LinearMap.mem_ker.1 (Φ.closedPart q).2)).1 (closedClass_eq_iff.1 e)
        exact ⟨⟨⟨σ, hs⟩, LinearMap.mem_ker.2 hd⟩, fun h' => absurd hq h', h0, h1⟩
      · refine ⟨0, fun _ => rfl, ?_, ?_⟩
        · rw [hΦ q hq]
          exact pullback_zero _
        · rw [hΨ q hq]
          exact pullback_zero _
    choose σ hp h0 h1 using hex
    obtain ⟨Θ, hΘ⟩ := exists_closedPart_eq (n := n) σ fun q hq => hp q fun h => hq (hP q h)
    refine ⟨Θ, fun q hq => (hΘ q).trans (hp q hq), (hslice Θ 0 Φ).2 fun q => ?_,
      (hslice Θ 1 Ψ).2 fun q => ?_⟩
    · rw [hΘ, h0]
    · rw [hΘ, h1]

/-- The parts of the form of a sum of theories. -/
theorem closedPart_eq_add {Φ Ψ Θ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P + Ψ.onPath P) (q : ℕ) :
    Θ.closedPart q = Φ.closedPart q + Ψ.closedPart q :=
  Subtype.ext (Subtype.ext (congrFun (congrArg Subtype.val (closedForm_eq_add h)) q))

/-- **The class of a sum of theories is the sum of the classes.** -/
theorem theoryClass_eq_add {Φ Ψ Θ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P + Ψ.onPath P) :
    theoryClass P Θ = theoryClass P Φ + theoryClass P Ψ := by
  rw [theoryClass, theoryClass, theoryClass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [closedPart_eq_add h, map_add]

/-- The form of a product of theories has no part in a degree in which no parts of the two forms
multiply. -/
theorem closedPart_eq_zero_of_mul {Φ : EuclideanFieldTheory m I X} {Ψ : EuclideanFieldTheory n I X}
    {k : ℤ} {Θ : EuclideanFieldTheory k I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P * Ψ.onPath P) {r : ℕ}
    (h0 : ∀ p q, p + q = r → Φ.closedPart p = 0 ∨ Ψ.closedPart q = 0) : Θ.closedPart r = 0 := by
  refine Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v =>
    (closedForm_eq_wedge h r x v).trans (Finset.sum_eq_zero fun j _ => ?_)))
  rcases h0 _ _ (Finset.mem_antidiagonal.1 j.2) with e | e
  · rw [show Φ.closedForm.1 j.1.1 = 0 from congrArg (fun α => α.1.1) e, wedgeForms_zero_left]
    rfl
  · rw [show Ψ.closedForm.1 j.1.2 = 0 from congrArg (fun α => α.1.1) e, wedgeForms_zero_right]
    rfl

/-- **The class of a product of theories is the cup product of the classes.** -/
theorem theoryClass_eq_cup {Φ : EuclideanFieldTheory m I X} {Ψ : EuclideanFieldTheory n I X}
    {k : ℤ} {Θ : EuclideanFieldTheory k I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P =
      Φ.onPath P * Ψ.onPath P)
    (hR : ∀ p q, P p → Q q → R (p + q)) (hΦ : ∀ q, ¬P q → Φ.closedPart q = 0)
    (hΨ : ∀ q, ¬Q q → Ψ.closedPart q = 0) :
    theoryClass R Θ = DeRhamCup.cup I X hR (theoryClass P Φ) (theoryClass Q Ψ) := by
  set N := Module.finrank ℝ E + 1 with hN
  let F : ℕ × ℕ → ⨁ r : {r // R r}, deRhamCohomology I X r := fun j =>
    classIn R (j.1 + j.2) (DeRhamCup.wedgeClosed I X j.1 j.2 (Φ.closedPart j.1) (Ψ.closedPart j.2))
  have hr : ∀ r : ℕ, classIn R r (Θ.closedPart r) = ∑ j ∈ Finset.antidiagonal r, F j := by
    intro r
    choose β hβ using fun j : Finset.antidiagonal r => exists_closed_cast
      (Finset.mem_antidiagonal.1 j.2)
      (DeRhamCup.wedgeClosed I X _ _ (Φ.closedPart j.1.1) (Ψ.closedPart j.1.2))
    have e : Θ.closedPart r = ∑ j, β j := by
      refine Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
      rw [Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply]
      refine (closedForm_eq_wedge h r x v).trans ?_
      refine Eq.trans ?_ (ContinuousAlternatingMap.sum_apply _ _).symm
      exact Finset.sum_congr rfl fun j _ => (hβ j x v).symm
    rw [e, map_sum, ← Finset.sum_coe_sort (Finset.antidiagonal r)]
    exact Finset.sum_congr rfl fun j _ => classIn_cast _ _ _ (hβ j)
  have h0 : ∀ j : ℕ × ℕ, j ∉ Finset.range N ×ˢ Finset.range N → F j = 0 := by
    intro j hj
    have hj' : Module.finrank ℝ E < j.1 ∨ Module.finrank ℝ E < j.2 := by
      simp only [Finset.mem_product, Finset.mem_range] at hj
      omega
    rcases hj' with hj' | hj'
    · simp only [F, closedPart_eq_zero Φ hj', map_zero, LinearMap.zero_apply]
    · simp only [F, closedPart_eq_zero Ψ hj', map_zero]
  have hF : theoryClass R Θ = ∑ j ∈ Finset.range N ×ˢ Finset.range N, F j := by
    rw [theoryClass_eq_sum Θ (N := 2 * N) (by omega), ← Finset.sum_fiberwise_of_maps_to
      (s := Finset.range N ×ˢ Finset.range N) (t := Finset.range (2 * N)) (g := fun j => j.1 + j.2)]
    · refine Finset.sum_congr rfl fun r _ => (hr r).trans (Finset.sum_subset ?_ ?_).symm
      · exact fun j hj => Finset.mem_antidiagonal.2 (Finset.mem_filter.1 hj).2
      · exact fun j hj hj' => h0 j fun h' =>
          hj' (Finset.mem_filter.2 ⟨h', Finset.mem_antidiagonal.1 hj⟩)
    · intro j hj
      simp only [Finset.mem_product, Finset.mem_range] at hj ⊢
      omega
  rw [hF, theoryClass, theoryClass, LinearMap.map_sum₂, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hp : P p
  · by_cases hq : Q q
    · exact (cup_classIn hR hp hq _ _).symm
    · simp only [F, hΨ q hq, map_zero]
  · simp only [F, hΦ p hp, map_zero, LinearMap.zero_apply]

end FurtherTheorems.StolzTeichner
