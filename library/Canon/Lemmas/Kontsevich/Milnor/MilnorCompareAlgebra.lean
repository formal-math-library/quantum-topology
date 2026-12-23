/-
The algebra of the comparison of the Milnor sides of two string links.
-/
import Canon.Lemmas.Algebra.Lie.FreeCentralizer
import Canon.Lemmas.Kontsevich.Milnor.MilnorAlgebra
import Canon.Lemmas.RingTheory.GradedCompletionSucc

/-!
# Two systems of conjugation relations

Two systems of conjugation relations between series in the completed free algebra, with the same
left hand sides, are compared degree by degree.  This is the algebra of the comparison of two
string links with the same end points: the series `α j` and `α' j` at the bottom ends agree up
to the degree `k + 1` exactly when the holonomies `h j` and `h' j` of the longitudes agree up to
the degree `k`.

## Main results

* `GradedCompletion.component_sub_of_mul_eq_mul`: the first term of the difference of two
  conjugation relations.
* `FreeAlgebra.eq_zero_of_ι_mul_eq_of_repr_pow`: a homogeneous element which commutes with a
  variable and has no coefficient on its power is zero.
* `Kontsevich.Milnor.sub_mem_degreeGE_iff_of_mul_eq_mul`: the induction on the degree.
-/

open GradedCompletion

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The first term of the difference of two relations `E * G = G * B` and `E * G' = G' * B'`
between series with constant term `1`. -/
theorem component_sub_of_mul_eq_mul {n : ℕ} {E B B' G G' : GradedCompletion 𝒜}
    (hE : component 𝒜 0 E = 1) (hB : component 𝒜 0 B = 1) (hG' : component 𝒜 0 G' = 1)
    (hG : G - G' ∈ degreeGE 𝒜 n) (hBB : B - B' ∈ degreeGE 𝒜 (n + 1)) (h : E * G = G * B)
    (h' : E * G' = G' * B') :
    component 𝒜 1 E * component 𝒜 n (G - G') - component 𝒜 n (G - G') * component 𝒜 1 B =
      component 𝒜 (n + 1) (B - B') := by
  have hone : ∀ x : GradedCompletion 𝒜, component 𝒜 0 x = 1 → x - 1 ∈ degreeGE 𝒜 1 := fun x hx =>
    sub_one_mem_degreeGE_of_component hx fun d h0 h1 => absurd h1 (by omega)
  have h1 : ∀ x : GradedCompletion 𝒜, component 𝒜 1 (x - 1) = component 𝒜 1 x := fun x => by
    rw [map_sub, component_one, if_neg one_ne_zero, sub_zero]
  have e : (E - 1) * (G - G') = (G - G') * (B - 1) + G' * (B - B') := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, h, h']
    abel
  have h0' : G' ∈ degreeGE 𝒜 0 := by simp
  have key := congrArg (component 𝒜 (n + 1)) e
  rw [map_add, component_add_mul_of_mem_degreeGE hG (hone B hB)] at key
  have kE := component_add_mul_of_mem_degreeGE (hone E hE) hG
  rw [add_comm 1 n] at kE
  have kB := component_add_mul_of_mem_degreeGE h0' hBB
  rw [zero_add, hG', one_mul] at kB
  rw [kE, kB, h1, h1] at key
  exact sub_eq_iff_eq_add'.mpr key

/-- The first term of the difference of two products of series with constant term `1`. -/
theorem mul_sub_mul_component {n : ℕ} {u u' v v' : GradedCompletion 𝒜}
    (hu' : component 𝒜 0 u' = 1) (hv : component 𝒜 0 v = 1) (hu : u - u' ∈ degreeGE 𝒜 n)
    (hvv : v - v' ∈ degreeGE 𝒜 n) :
    u * v - u' * v' ∈ degreeGE 𝒜 n ∧ component 𝒜 n (u * v - u' * v') =
      component 𝒜 n (u - u') + component 𝒜 n (v - v') := by
  have e : u * v - u' * v' = (u - u') * v + u' * (v - v') := by
    simp only [sub_mul, mul_sub]
    abel
  have hv0 : v ∈ degreeGE 𝒜 0 := by simp
  have hu0 : u' ∈ degreeGE 𝒜 0 := by simp
  have k1 := component_add_mul_of_mem_degreeGE hu hv0
  have k2 := component_add_mul_of_mem_degreeGE hu0 hvv
  rw [add_zero, hv, mul_one] at k1
  rw [zero_add, hu', one_mul] at k2
  have m1 := mul_mem_degreeGE hu hv0
  have m2 := mul_mem_degreeGE hu0 hvv
  rw [add_zero] at m1
  rw [zero_add] at m2
  rw [e]
  exact ⟨add_mem m1 m2, by rw [map_add, k1, k2]⟩

end GradedCompletion

namespace FreeAlgebra

variable {K : Type*} [CommRing K] {X : Type*}

/-- A homogeneous element of degree `n` which commutes with the variable `j` and has coefficient
zero on the word `j ⋯ j` is zero. -/
theorem eq_zero_of_ι_mul_eq_of_repr_pow {n : ℕ} {f : FreeAlgebra K X} {j : X}
    (hf : f ∈ gradedPart K X n) (hc : ι K j * f = f * ι K j)
    (h0 : (basisFreeMonoid K X).repr f (FreeMonoid.ofList (List.replicate n j)) = 0) : f = 0 := by
  refine (basisFreeMonoid K X).repr.map_eq_zero_iff.mp (Finsupp.ext fun w => ?_)
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hlen : w.length = n
  · by_cases hall : ∀ x ∈ FreeMonoid.toList w, x = j
    · have e : w = FreeMonoid.ofList (List.replicate n j) :=
        FreeMonoid.toList.injective (List.eq_replicate_iff.mpr ⟨hlen, hall⟩)
      rwa [e]
    · exact repr_eq_zero_of_ι_mul_eq hc (by simpa using hall)
  · exact repr_eq_zero_of_mem_gradedPart hf hlen

end FreeAlgebra

namespace Kontsevich.Milnor

open FreeAlgebra

variable {K : Type*} [Field K] [CharZero K] {X : Type*} [Fintype X]

/-- **Two systems of end values.**  Let two systems of series be given which satisfy conjugation
relations with the same left hand sides `E j` and `Ebig`, as for the end values of two string
links with the same end points: as soon as the series `α` and `α'` agree up to a degree `n`, the
right hand sides agree up to that degree and differ in the degree `n + 1` as the series `α` and
`α'` do; the sums of `α` and of `α'` agree; the coefficients of the series `F` and `F'` add up to
zero in positive degrees; and if the first term of `h j - h' j`, of a degree at most `k`,
commutes with the variable `j`, it vanishes.  Then `α` and `α'` agree up to the degree `k + 1`
exactly when `h` and `h'` agree up to the degree `k`. -/
theorem sub_mem_degreeGE_iff_of_mul_eq_mul {k : ℕ}
    {α α' E B B' h h' : X → GradedCompletion (gradedPart K X)}
    {Ebig Bbig Bbig' F F' : GradedCompletion (gradedPart K X)}
    (hαsum : ∀ n, ∑ l, component (gradedPart K X) n (α l - α' l) = 0)
    (hα : ∀ l, α l - α' l ∈ degreeGE (gradedPart K X) 2)
    (hE0 : ∀ j, component (gradedPart K X) 0 (E j) = 1)
    (hE1 : ∀ j, component (gradedPart K X) 1 (E j) = ι K j)
    (hB0 : ∀ j, component (gradedPart K X) 0 (B j) = 1)
    (hB1 : ∀ j, component (gradedPart K X) 1 (B j) = ι K j)
    (hEbig0 : component (gradedPart K X) 0 Ebig = 1)
    (hEbig1 : component (gradedPart K X) 1 Ebig = ∑ l, ι K l)
    (hBbig0 : component (gradedPart K X) 0 Bbig = 1)
    (hBbig1 : component (gradedPart K X) 1 Bbig = ∑ l, ι K l)
    (hEB : ∀ n, 1 ≤ n → (∀ l, α l - α' l ∈ degreeGE (gradedPart K X) (n + 1)) → ∀ j,
      B j - B' j ∈ degreeGE (gradedPart K X) (n + 1) ∧
        component (gradedPart K X) (n + 1) (B j - B' j) =
          component (gradedPart K X) (n + 1) (α j - α' j))
    (hEBbig : ∀ n, 1 ≤ n → (∀ l, α l - α' l ∈ degreeGE (gradedPart K X) (n + 1)) →
      Bbig - Bbig' ∈ degreeGE (gradedPart K X) (n + 1) ∧
        component (gradedPart K X) (n + 1) (Bbig - Bbig') =
          ∑ l, component (gradedPart K X) (n + 1) (α l - α' l))
    (hF0 : component (gradedPart K X) 0 F = 1) (hF0' : component (gradedPart K X) 0 F' = 1)
    (hF : ∀ d, 1 ≤ d → lift K (fun _ : X => (1 : K)) (component (gradedPart K X) d F) = 0)
    (hF' : ∀ d, 1 ≤ d → lift K (fun _ : X => (1 : K)) (component (gradedPart K X) d F') = 0)
    (hh0 : ∀ j, component (gradedPart K X) 0 (h j) = 1)
    (hh0' : ∀ j, component (gradedPart K X) 0 (h' j) = 1)
    (hcent : ∀ j n, 1 ≤ n → n ≤ k → h j - h' j ∈ degreeGE (gradedPart K X) n →
      ι K j * component (gradedPart K X) n (h j - h' j) =
        component (gradedPart K X) n (h j - h' j) * ι K j →
      component (gradedPart K X) n (h j - h' j) = 0)
    (hrel : ∀ j, E j * (h j * F) = h j * F * B j)
    (hrel' : ∀ j, E j * (h' j * F') = h' j * F' * B' j)
    (hrelbig : Ebig * F = F * Bbig) (hrelbig' : Ebig * F' = F' * Bbig') :
    (∀ j, α j - α' j ∈ degreeGE (gradedPart K X) (k + 2)) ↔
      ∀ j, h j - h' j ∈ degreeGE (gradedPart K X) (k + 1) := by
  have hG0 : ∀ j, component (gradedPart K X) 0 (h' j * F') = 1 := fun j => by
    rw [component_zero_mul, hh0', hF0', one_mul]
  -- one step of the induction
  have step : ∀ n, 1 ≤ n → (∀ l, α l - α' l ∈ degreeGE (gradedPart K X) (n + 1)) →
      F - F' ∈ degreeGE (gradedPart K X) n → (∀ j, h j - h' j ∈ degreeGE (gradedPart K X) n) →
      F - F' ∈ degreeGE (gradedPart K X) (n + 1) ∧
        ∀ j, component (gradedPart K X) (n + 1) (α j - α' j) =
          ι K j * component (gradedPart K X) n (h j - h' j) -
            component (gradedPart K X) n (h j - h' j) * ι K j := by
    intro n hn hαn hFn hhn
    have hFz : component (gradedPart K X) n (F - F') = 0 := by
      have key := component_sub_of_mul_eq_mul hEbig0 hBbig0 hF0' hFn (hEBbig n hn hαn).1
        hrelbig hrelbig'
      rw [(hEBbig n hn hαn).2, hαsum, hEbig1, hBbig1, sub_eq_zero] at key
      refine eq_zero_of_sum_ι_mul_eq (component_mem n _) key ?_
      rw [map_sub, map_sub, hF n hn, hF' n hn, sub_self]
    refine ⟨mem_degreeGE_succ hFn hFz, fun j => ?_⟩
    obtain ⟨hG, hGn⟩ := mul_sub_mul_component (hh0' j) hF0 (hhn j) hFn
    have key := component_sub_of_mul_eq_mul (hE0 j) (hB0 j) (hG0 j) hG (hEB n hn hαn j).1
      (hrel j) (hrel' j)
    rw [(hEB n hn hαn j).2, hGn, hFz, add_zero, hE1, hB1] at key
    exact key.symm
  -- the induction, in both directions
  have base : ∀ u v : GradedCompletion (gradedPart K X), component (gradedPart K X) 0 u = 1 →
      component (gradedPart K X) 0 v = 1 → u - v ∈ degreeGE (gradedPart K X) 1 := fun u v hu hv =>
    mem_degreeGE.mpr fun d hd => by
      obtain rfl : d = 0 := by omega
      rw [map_sub, hu, hv, sub_self]
  have ind : ((∀ j, α j - α' j ∈ degreeGE (gradedPart K X) (k + 2)) ∨
      ∀ j, h j - h' j ∈ degreeGE (gradedPart K X) (k + 1)) → ∀ n, 1 ≤ n → n ≤ k + 1 →
      (∀ l, α l - α' l ∈ degreeGE (gradedPart K X) (n + 1)) ∧
        F - F' ∈ degreeGE (gradedPart K X) n ∧ ∀ j, h j - h' j ∈ degreeGE (gradedPart K X) n := by
    intro hyp n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => ⟨hα, base F F' hF0 hF0', fun j => base _ _ (hh0 j) (hh0' j)⟩
    | succ n hn ih =>
      intro hnk
      obtain ⟨hαn, hFn, hhn⟩ := ih (by omega)
      obtain ⟨hF1, hstep⟩ := step n hn hαn hFn hhn
      rcases hyp with hyp | hyp
      · have hz : ∀ j, component (gradedPart K X) n (h j - h' j) = 0 := fun j => by
          refine hcent j n hn (by omega) (hhn j) ?_
          rw [← sub_eq_zero, ← hstep j]
          exact mem_degreeGE.mp (hyp j) _ (by omega)
        refine ⟨fun l => mem_degreeGE_succ (hαn l) ?_, hF1,
          fun j => mem_degreeGE_succ (hhn j) (hz j)⟩
        rw [hstep l, hz l, mul_zero, zero_mul, sub_zero]
      · have hz : ∀ j, component (gradedPart K X) n (h j - h' j) = 0 := fun j =>
          mem_degreeGE.mp (hyp j) n (by omega)
        refine ⟨fun l => mem_degreeGE_succ (hαn l) ?_, hF1,
          fun j => mem_degreeGE_succ (hhn j) (hz j)⟩
        rw [hstep l, hz l, mul_zero, zero_mul, sub_zero]
  exact ⟨fun hyp => (ind (Or.inl hyp) (k + 1) (by omega) le_rfl).2.2,
    fun hyp => (ind (Or.inr hyp) (k + 1) (by omega) le_rfl).1⟩

end Kontsevich.Milnor
