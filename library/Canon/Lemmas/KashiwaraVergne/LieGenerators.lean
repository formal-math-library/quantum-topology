import Canon.Lemmas.KashiwaraVergne.Dynkin

/-!
# Lie series and brackets with the letters

By the theorem of Dynkin, Specht and Wever every Lie series in finitely many letters is, up to its
linear part, a finite sum of brackets of Lie series with the letters. So a linear map that respects
brackets is determined by its values on the letters, although a Lie series is an infinite sum of
iterated brackets of letters.

## Main results

* `KV.exists_eq_sum_bracket_gen`: a Lie series as a sum of brackets with the letters.
* `KV.lie_linearMap_ext_gen`: maps that respect brackets and agree on the letters are equal.
-/

open GradedCompletion (component degreeGE)
open FreeAlgebra (gradedPart)

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The iterated commutator of the letters along a word is a Lie series that starts in the degree
of the length of the word. -/
private theorem commWord_gen_mem {Y : Type*} (w : List Y) :
    commWord (gen : Y → Ass K Y) w ∈ lie K Y ∧
      commWord (gen : Y → Ass K Y) w ∈ degreeGE (gradedPart K Y) w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨(lie K Y).zero_mem, Submodule.zero_mem _⟩
  | append_singleton w z ih =>
    cases w with
    | nil => exact ⟨gen_mem_lie z, gen_mem_degreeGE_one z⟩
    | cons y w =>
      have e : commWord (gen : Y → Ass K Y) (y :: w ++ [z]) =
          commWord gen (y :: w) * gen z - gen z * commWord gen (y :: w) := by
        simp only [List.cons_append, commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e]
      refine ⟨mul_sub_mul_mem_lie ih.1 (gen_mem_lie z), ?_⟩
      rw [List.length_append, List.length_singleton]
      exact Submodule.sub_mem _ (mul_mem_degreeGE ih.2 (gen_mem_degreeGE_one z))
        (Ass.degreeGE_antitone (by omega) (mul_mem_degreeGE (gen_mem_degreeGE_one z) ih.2))

/-- **A Lie series is a sum of brackets with the letters**: besides its linear part, a Lie series
in finitely many letters `y` is `∑ y, [l_y, y]` for Lie series `l_y`. -/
theorem exists_eq_sum_bracket_gen [CharZero K] {Y : Type*} [Fintype Y] {f : Ass K Y}
    (hf : f ∈ lie K Y) :
    ∃ l : Y → Ass K Y, (∀ y, l y ∈ lie K Y) ∧
      f = ∑ y, (coeff [y] f • gen y + (l y * gen y - gen y * l y)) := by
  let s : Y → ℕ → Ass K Y := fun y d => ((d + 1 : ℕ) : K)⁻¹ •
    ∑ w : Fin d → Y, coeff (List.ofFn w ++ [y]) f • commWord gen (List.ofFn w)
  have hs : ∀ y d, s y d ∈ degreeGE (gradedPart K Y) d := fun y d =>
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (by
      have h := (commWord_gen_mem (K := K) (List.ofFn w)).2
      rwa [List.length_ofFn] at h))
  have hterm : ∀ d, FreeAlgebra.lift K (gen : Y → Ass K Y) (component (gradedPart K Y) (d + 1) f) =
      ∑ y, ((if d = 0 then coeff [y] f • gen y else 0) + (s y d * gen y - gen y * s y d)) := by
    intro d
    have e1 : ∀ G : (Fin (d + 1) → Y) → Ass K Y,
        ∑ w, G w = ∑ y, ∑ w : Fin d → Y, G (Fin.snoc w y) := fun G => by
      rw [← (Fin.snocEquiv fun _ : Fin (d + 1) => Y).sum_comp, Fintype.sum_prod_type]
      rfl
    have e2 : ∀ (w : Fin d → Y) (y : Y),
        List.ofFn (Fin.snoc w y : Fin (d + 1) → Y) = List.ofFn w ++ [y] := fun w y => by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
    have e3 : ∀ (w : Fin d → Y) (y : Y),
        (FreeAlgebra.basisFreeMonoid K Y).repr (component (gradedPart K Y) (d + 1) f)
          (FreeMonoid.ofList (List.ofFn w ++ [y])) = coeff (List.ofFn w ++ [y]) f := fun w y => by
      rw [coeff_eq_repr_component, List.length_append, List.length_ofFn, List.length_singleton]
    rw [lift_eq_sum_commWord gen (mem_lie_iff.1 hf (d + 1)) (Ass.component_mem (d + 1) f), e1,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [e2, e3, s]
    rcases d with _ | d
    · simp [commWord]
    · rw [if_neg (Nat.succ_ne_zero d), zero_add, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, List.ofFn_succ, List.cons_append]
      simp only [commWord, List.foldl_append, List.foldl_cons, List.foldl_nil]
  refine ⟨fun y => Ass.sum (s y), fun y => sum_mem_lie fun d => ?_, ?_⟩
  · exact (lie K Y).smul_mem _ ((lie K Y).toSubmodule.sum_mem fun w _ =>
      (lie K Y).smul_mem _ (commWord_gen_mem _).1)
  · apply eq_of_forall_sub_mem_degreeGE
    intro N
    apply Ass.degreeGE_antitone (Nat.le_succ N)
    have h1 := sub_lift_gen_mem_degreeGE f (N + 1 + 1)
    apply Ass.degreeGE_antitone (Nat.le_succ (N + 1)) at h1
    have h0 : component (gradedPart K Y) 0 f = 0 :=
      mem_degreeGE_iff.1 (mem_degreeGE_one_iff.2 (coeff_nil_of_mem_lie hf)) 0 one_pos
    rw [Finset.sum_range_succ', h0, add_zero, map_sum, Finset.sum_congr rfl fun d _ => hterm d,
      Finset.sum_comm] at h1
    have h2 := Submodule.sum_mem (degreeGE (gradedPart K Y) (N + 1)) (t := Finset.univ)
      (f := fun y => (Ass.sum (s y) - ∑ d ∈ Finset.range (N + 1), s y d) * gen y -
        gen y * (Ass.sum (s y) - ∑ d ∈ Finset.range (N + 1), s y d)) fun y _ =>
      Submodule.sub_mem _
        (mul_mem_degreeGE_left (sum_sub_partial_mem_degreeGE (hs y) (N + 1)) (gen y))
        (mul_mem_degreeGE_right (gen y) (sum_sub_partial_mem_degreeGE (hs y) (N + 1)))
    have h3 := Submodule.sub_mem _ h1 h2
    rw [sub_sub, ← Finset.sum_add_distrib] at h3
    refine (congrArg (fun t => f - t ∈ degreeGE (gradedPart K Y) (N + 1))
      (Finset.sum_congr rfl fun y _ => ?_)).mpr h3
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (Nat.succ_pos N)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sub_mul, mul_sub]
    abel

/-- **A map of Lie series is determined by its values on the letters**: two linear maps that take
brackets of Lie series to commutators and agree on the finitely many letters are equal, when the
common values have no constant term. No continuity is asked. -/
theorem lie_linearMap_ext_gen [CharZero K] {X Y : Type*} [Finite X] {φ ψ : lie K X →ₗ[K] Ass K Y}
    (hφ : ∀ f g, φ ⁅f, g⁆ = φ f * φ g - φ g * φ f) (hψ : ∀ f g, ψ ⁅f, g⁆ = ψ f * ψ g - ψ g * ψ f)
    (h : ∀ x, φ ⟨gen x, gen_mem_lie x⟩ = ψ ⟨gen x, gen_mem_lie x⟩)
    (h0 : ∀ x, coeff [] (ψ ⟨gen x, gen_mem_lie x⟩) = 0) : φ = ψ := by
  have := Fintype.ofFinite X
  have key : ∀ (N : ℕ) (f : lie K X), φ f - ψ f ∈ degreeGE (gradedPart K Y) N := by
    intro N
    induction N with
    | zero => exact fun f => mem_degreeGE_iff.2 fun d hd => absurd hd (Nat.not_lt_zero d)
    | succ N ih =>
      intro f
      obtain ⟨l, hl, hf⟩ := exists_eq_sum_bracket_gen f.2
      have e : f = ∑ x, (coeff [x] (f : Ass K X) • (⟨gen x, gen_mem_lie x⟩ : lie K X) +
          ⁅(⟨l x, hl x⟩ : lie K X), (⟨gen x, gen_mem_lie x⟩ : lie K X)⁆) := by
        refine Subtype.ext (hf.trans ?_)
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      have e' : ∀ θ : lie K X →ₗ[K] Ass K Y, (∀ f g, θ ⁅f, g⁆ = θ f * θ g - θ g * θ f) →
          (∀ x, θ ⟨gen x, gen_mem_lie x⟩ = ψ ⟨gen x, gen_mem_lie x⟩) →
          θ f = ∑ x, (coeff [x] (f : Ass K X) • ψ ⟨gen x, gen_mem_lie x⟩ +
            (θ ⟨l x, hl x⟩ * ψ ⟨gen x, gen_mem_lie x⟩ -
              ψ ⟨gen x, gen_mem_lie x⟩ * θ ⟨l x, hl x⟩)) := by
        intro θ hθ hx
        refine (congrArg θ e).trans ((map_sum θ _ _).trans (Finset.sum_congr rfl fun x _ => ?_))
        rw [map_add, map_smul, hθ, hx]
      rw [e' φ hφ h, e' ψ hψ fun _ => rfl, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun x _ => ?_
      have hx := mem_degreeGE_one_iff.2 (h0 x)
      have h2 := mul_mem_degreeGE hx (ih ⟨l x, hl x⟩)
      rw [add_comm 1 N, mul_sub] at h2
      have h1 := mul_mem_degreeGE (ih ⟨l x, hl x⟩) hx
      rw [sub_mul] at h1
      have h3 := Submodule.sub_mem _ h1 h2
      rwa [add_sub_add_left_eq_sub, sub_sub_sub_comm]
  exact LinearMap.ext fun f => eq_of_forall_sub_mem_degreeGE fun N => key N f

end KV
