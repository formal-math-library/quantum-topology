/-
Degrees of maps to the circle along loops given by one period.
-/
import Canon.Lemmas.BorderedFloer.GeneratorCount.Crossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.ArcClasses
import Mathlib.Algebra.Field.ZMod

/-!
# Degrees along loops

A path that ends where it begins is a loop, and the degree of a map to the circle along it is the
change of a logarithm along the path.  On a compact space a map to the circle has a logarithm on
an embedded contractible piece, by which it can be divided without a change of degrees.

## Main definitions

* `BorderedFloer.GeneratorCount.unwind`: a map to the circle divided by an exponential.

## Main results

* `BorderedFloer.GeneratorCount.degree_of_period`: degrees along embedded circles.
* `BorderedFloer.GeneratorCount.exists_log_on`: logarithms on a piece.
* `BorderedFloer.GeneratorCount.degree_unwind`: the division by an exponential.
-/

open Set Function Bruschlinsky FloerTheory.BorderedUniqueness.Baer
open scoped Topology Real

noncomputable section

namespace BorderedFloer.GeneratorCount

variable {X : Type*} [TopologicalSpace X] {g : ℝ → X}

/-- A path of length two that ends where it begins is a loop. -/
theorem exists_loop (hg : ContinuousOn g (Icc 0 2)) (h0 : g 2 = g 0) :
    ∃ γ : C(Circle, X), ∀ t ∈ Icc (0 : ℝ) 2, γ (Circle.exp (π * t)) = g t := by
  have : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
  let e := AddCircle.homeomorphCircle (T := (2 : ℝ)) two_ne_zero
  have hl : Continuous (AddCircle.liftIco (2 : ℝ) 0 g) :=
    AddCircle.liftIco_continuous (by simpa using h0.symm) (by simpa using hg)
  refine ⟨⟨fun u => AddCircle.liftIco 2 0 g (e.symm u), hl.comp e.symm.continuous⟩,
    fun t ht => ?_⟩
  have he : e.symm (Circle.exp (π * t)) = (t : AddCircle (2 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    ring
  show AddCircle.liftIco 2 0 g (e.symm _) = _
  rw [he]
  rcases ht.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_coe_apply ⟨ht.1, by simpa using h⟩
  · rw [AddCircle.coe_period, h0, ← AddCircle.coe_zero]
    exact AddCircle.liftIco_coe_apply ⟨le_rfl, by simp⟩

/-- The degree along a loop is the change of a logarithm along the path. -/
theorem degree_of_path {γ : C(Circle, X)} (hγ : ∀ t ∈ Icc (0 : ℝ) 2, γ (Circle.exp (π * t)) = g t)
    (f : C(X, Circle)) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 2))
    (he : ∀ t ∈ Icc (0 : ℝ) 2, Circle.exp (h t) = f (g t)) {d : ℤ}
    (hd : h 2 = h 0 + d * (2 * π)) : Circle.degree (f.comp γ) = d := by
  have hI : ∀ t ∈ Icc 0 (0 + 2 * π), t / π ∈ Icc (0 : ℝ) 2 := fun t ht =>
    ⟨div_nonneg ht.1 Real.pi_pos.le, by rw [div_le_iff₀ Real.pi_pos]; simpa using ht.2⟩
  refine degree_eq_of_lift_Icc (h := fun t => h (t / π)) (a := 0)
    (hh.comp (by fun_prop) hI) (fun t ht => ?_) ?_
  · rw [he _ (hI t ht), ← hγ _ (hI t ht), mul_div_cancel₀ _ Real.pi_ne_zero]
    rfl
  · rw [zero_add, mul_div_assoc, div_self Real.pi_ne_zero, mul_one, zero_div, hd]

/-- **Degrees from one period.**  If a path runs once round an embedded circle, the degree of a map
along the circle is up to sign, so modulo two, the change of a logarithm along the path. -/
theorem degree_of_period [T2Space X] {c : C(Circle, X)} (hc : Topology.IsEmbedding c)
    (hg : ContinuousOn g (Icc 0 2)) (hi : InjOn g (Ico 0 2)) (h0 : g 2 = g 0)
    (hr : range c = g '' Ico 0 2) (f : C(X, Circle)) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 2))
    (he : ∀ t ∈ Icc (0 : ℝ) 2, Circle.exp (h t) = f (g t)) {d : ℤ}
    (hd : h 2 = h 0 + d * (2 * π)) : (Circle.degree (f.comp c) : ZMod 2) = d := by
  obtain ⟨γ, hγ⟩ := exists_loop hg h0
  have hex : ∀ u : Circle, ∃ t ∈ Ico (0 : ℝ) 2, Circle.exp (π * t) = u := fun u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    refine ⟨toIcoMod Real.two_pi_pos 0 s / π, ⟨div_nonneg hs.1 Real.pi_pos.le, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ Real.pi_pos]
      simpa using hs.2
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, toIcoMod, zsmul_eq_mul, Circle.exp_sub,
        Circle.exp_int_mul_two_pi, div_one]
  have hγi : Injective γ := fun u v huv => by
    obtain ⟨s, hs, rfl⟩ := hex u
    obtain ⟨t, ht, rfl⟩ := hex v
    rw [hγ s (Ico_subset_Icc_self hs), hγ t (Ico_subset_Icc_self ht)] at huv
    rw [hi hs ht huv]
  have hγr : range c = range γ := by
    rw [hr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, hγ t (Ico_subset_Icc_self ht)⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hex u
      exact ⟨t, ht, (hγ t (Ico_subset_Icc_self ht)).symm⟩
  rcases degree_comp_of_range_eq hc (γ.continuous.isClosedEmbedding hγi).isEmbedding hγr f with
    e | e <;> rw [e, degree_of_path hγ f hh he hd]
  rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- **Logarithms on a piece.**  On a compact space a map to the circle has on an embedded
contractible piece a logarithm defined everywhere. -/
theorem exists_log_on {M B : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace B] [CompactSpace B] [ContractibleSpace B] (f : C(M, Circle)) {κ : C(B, M)}
    (hκ : Injective κ) : ∃ G : C(M, ℝ), ∀ z, f (κ z) = Circle.exp (G (κ z)) := by
  obtain ⟨L, hL⟩ := isNull_of_contractibleSpace (f.comp κ)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension (κ.continuous.isClosedEmbedding hκ) L
  exact ⟨G, fun z => (hL z).trans (congrArg _ (DFunLike.congr_fun hG z).symm)⟩

/-- A map to the circle divided by an exponential. -/
def unwind (f : C(X, Circle)) (G : C(X, ℝ)) : C(X, Circle) :=
  ⟨fun x => f x * Circle.exp (-G x), by fun_prop⟩

theorem unwind_apply (f : C(X, Circle)) (G : C(X, ℝ)) (x : X) :
    unwind f G x = f x * Circle.exp (-G x) :=
  rfl

/-- The division does not change degrees. -/
theorem degree_unwind (f : C(X, Circle)) (G : C(X, ℝ)) (c : C(Circle, X)) :
    Circle.degree ((unwind f G).comp c) = Circle.degree (f.comp c) := by
  let ω : C(X, Circle) := ⟨fun x => Circle.exp (-G x), by fun_prop⟩
  rw [show (unwind f G).comp c = f.comp c * ω.comp c from rfl, Circle.degree_mul,
    isNull_iff_degree_eq_zero.1 (⟨(-G).comp c, fun _ => rfl⟩ : IsNull (ω.comp c)), add_zero]

/-- Where the exponent is a logarithm the quotient is one. -/
theorem unwind_eq_one {f : C(X, Circle)} {G : C(X, ℝ)} {x : X} (h : f x = Circle.exp (G x)) :
    unwind f G x = 1 := by
  rw [unwind_apply, h, Circle.exp_neg, mul_inv_cancel]

end BorderedFloer.GeneratorCount
