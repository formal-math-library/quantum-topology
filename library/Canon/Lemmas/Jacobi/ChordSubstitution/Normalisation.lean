/-
Uniqueness in the equations of the unknot: the cabling of the circle has no fixed vector of
positive degree.
-/
import Canon.Lemmas.Jacobi.Cabling.Basic
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.RingTheory.GradedCompletionExpDiff

/-!
# The linear equations behind the normalisation of the unknot

The cabling `ψ^(n)` of the circle multiplies the symmetrization of a diagram with `m` legs by
`n ^ m`, and every open diagram of positive degree has a leg.  So for `n ≥ 2` it fixes no
non-zero class of positive degree.  So the two equations that the closures of one positive and
of one negative crossing on two strands, both unknots, impose on the value of the round circle
and on the anomaly have only one solution.

## Main results

* `Jacobi.cabling_mem_degreePart`: the cabling keeps the degree.
* `Jacobi.eq_zero_of_cabling_eq_self`: no fixed vector of positive degree.
* `Jacobi.eq_and_eq_of_leading_map`: two series are determined by two equations whose linear
  part is a map without fixed vectors.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- The cabling operation keeps the degree. -/
theorem cabling_mem_degreePart (k : Type*) [CommRing k] (n : ℕ) {d : ℕ} {x : ClosedSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.circle) d) :
    cabling k n x ∈ degreePart k (fun _ : Unit => SiteKind.circle) d := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨D, hD, rfl⟩
  rw [cabling_of]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [← hD]
  exact Submodule.subset_span ⟨D.cable f, rfl, rfl⟩

/-- An open diagram of positive degree has a leg. -/
theorem one_le_numLegs_of_degree_pos {D : TangleDiagram Unit} (h : 0 < D.degree) :
    1 ≤ D.numLegs () := by
  rw [Nat.one_le_iff_ne_zero]
  intro hL
  have hLe : IsEmpty D.L := ⟨fun l => by
    obtain ⟨⟨⟩, hs⟩ := D.legs_cover l
    rw [List.length_eq_zero_iff.mp (show (D.legs ()).length = 0 from hL)] at hs
    exact List.not_mem_nil hs⟩
  have hVe : IsEmpty D.V := ⟨fun v => by
    obtain ⟨l, -⟩ := D.linked_leg v
    exact hLe.elim l⟩
  unfold TangleDiagram.degree at h
  simp [Fintype.card_eq_zero] at h

variable {k : Type*} [Field k] [CharZero k]

/-- The operator `legScale n`, for `n ≥ 2`, fixes no non-zero combination of open diagrams of
positive degree. -/
theorem eq_zero_of_legScale_eq_self {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {b : OpenSpace k}
    (hb : b ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d)
    (h : legScale k (fun _ : Unit => SiteKind.asterisk) () rfl (n : k) b = b) : b = 0 := by
  have key : legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl
      (fun j => ((n : k) ^ j - 1)⁻¹)
      (legScale k (fun _ : Unit => SiteKind.asterisk) () rfl (n : k) b - b) = b := by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, add_sub_add_comm, map_add, hx, hy])
      (fun r x _ hx => by rw [map_smul, ← smul_sub, map_smul, hx]) hb
    rintro _ ⟨D, hD, rfl⟩
    have hL : 1 ≤ D.numLegs () := one_le_numLegs_of_degree_pos (hD ▸ hd)
    have hne : (n : k) ^ D.numLegs () - 1 ≠ 0 := by
      rw [← Nat.cast_pow, sub_ne_zero, Nat.cast_ne_one]
      exact (Nat.one_lt_pow (by omega) (by omega)).ne'
    rw [legScale_of, map_sub, map_smul, legWeight_of, smul_smul, ← sub_smul, ← sub_one_mul,
      mul_inv_cancel₀ hne, one_smul]
  rw [← key, h, sub_self, map_zero]

/-- For `n ≥ 2` the cabling of the circle fixes no non-zero class of positive degree. -/
theorem eq_zero_of_cabling_eq_self {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {x : ClosedSpace k}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.circle) d) (h : cabling k n x = x) :
    x = 0 := by
  have hbij := symmetrizationAt_bijective_of_circle (k := k) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  obtain ⟨b, rfl⟩ := hbij.2 x
  rw [cabling_symmetrizationAt] at h
  have hb := mem_degreePart_of_map_mem _
    (fun n x hx => symmetrizationAt_mem_degreePart_of_mem _ _ n x hx) hbij.1 hx
  rw [eq_zero_of_legScale_eq_self hn hd hb (hbij.1 h), map_zero]

section Series

open GradedCompletion

variable {A : Type*} [Ring A] [Algebra k A] {𝒜 : ℕ → Submodule k A} [SetLike.GradedMonoid 𝒜]

/-- A product of a series with constant term `1` by an exponential differs in degree `d` from a
second one, whose factors agree with the first below degree `d`, by the differences of the
factors. -/
theorem component_mul_exp_sub_component_mul_exp {v v' x x' : GradedCompletion 𝒜} {d : ℕ}
    (hv : component 𝒜 0 v = 1) (hx : x ∈ degreeGE 𝒜 1) (hx' : x' ∈ degreeGE 𝒜 1)
    (hvv : v - v' ∈ degreeGE 𝒜 d) (hxx : x - x' ∈ degreeGE 𝒜 d) :
    component 𝒜 d (v * exp x) - component 𝒜 d (v' * exp x') =
      (component 𝒜 d v - component 𝒜 d v') + (component 𝒜 d x - component 𝒜 d x') := by
  have h0 : component 𝒜 0 (exp x') = 1 := component_zero_exp x'
  have e : v * exp x - v' * exp x' = (v - v') * exp x' + v * (exp x - exp x') := by
    rw [sub_mul, mul_sub]
    abel
  rw [← map_sub, e, map_add, component_mul, component_mul,
    Finset.sum_eq_single (d, 0) (fun p hp hne => ?_) (fun h => absurd (by simp) h),
    Finset.sum_eq_single (0, d) (fun p hp hne => ?_) (fun h => absurd (by simp) h),
    h0, mul_one, hv, one_mul, map_sub, map_sub, component_exp_sub_component_exp hx hx' hxx]
  · have hlt : p.2 < d := by
      have := Finset.mem_antidiagonal.mp hp
      by_contra h
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [mem_degreeGE.mp (exp_sub_exp_mem_degreeGE hx hx' hxx) _ hlt, mul_zero]
  · have hlt : p.1 < d := by
      have := Finset.mem_antidiagonal.mp hp
      by_contra h
      exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
    rw [mem_degreeGE.mp hvv _ hlt, zero_mul]

variable {B : Type*} [AddCommGroup B] [Module k B]

/-- Let `P` take the series `v`, `ν` to series with constant term `1` and let `Fp`, `Fm` be two
linear maps which in the first degree where their argument does not vanish act as a map `f`
without fixed vectors in positive degree after `P`.  If `Fp`, `Fm` take `ν` to
`P ν exp (± θ/2)` and `v` to `P v exp (± α/2 + t (α - θ))` for a number `t`, then `P v = P ν` and
`α = θ`. -/
theorem eq_and_eq_of_leading_map (f : A →ₗ[k] A)
    (hfix : ∀ d, 1 ≤ d → ∀ a ∈ 𝒜 d, f a = a → a = 0) (P Fp Fm : B →ₗ[k] GradedCompletion 𝒜)
    (lead : ∀ d b, (∀ e < d, component 𝒜 e (P b) = 0) →
      component 𝒜 d (Fp b) = f (component 𝒜 d (P b)) ∧
        component 𝒜 d (Fm b) = f (component 𝒜 d (P b)))
    {v ν : B} {θ α : GradedCompletion 𝒜} (hθ : component 𝒜 0 θ = 0) (hα : component 𝒜 0 α = 0)
    (hν : component 𝒜 0 (P ν) = 1) (hv : component 𝒜 0 (P v) = 1)
    (hνp : Fp ν = P ν * exp ((2 : k)⁻¹ • θ)) (hνm : Fm ν = P ν * exp (-(2 : k)⁻¹ • θ))
    (t : k) (hvp : Fp v = P v * exp ((2 : k)⁻¹ • α + t • (α - θ)))
    (hvm : Fm v = P v * exp (-(2 : k)⁻¹ • α + t • (α - θ))) :
    P v = P ν ∧ α = θ := by
  have mem1 : ∀ x : GradedCompletion 𝒜, component 𝒜 0 x = 0 → x ∈ degreeGE 𝒜 1 := fun x hx =>
    mem_degreeGE.mpr fun e he => by rwa [Nat.lt_one_iff.mp he]
  have hθ1 := mem1 θ hθ
  have hα1 := mem1 α hα
  suffices key : ∀ d, component 𝒜 d (P v) = component 𝒜 d (P ν) ∧
      component 𝒜 d α = component 𝒜 d θ from
    ⟨GradedCompletion.ext fun d => (key d).1, GradedCompletion.ext fun d => (key d).2⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨hv.trans hν.symm, hα.trans hθ.symm⟩
    have hD : P v - P ν ∈ degreeGE 𝒜 d := mem_degreeGE.mpr fun e he => by
      rw [map_sub, (ih e he).1, sub_self]
    have hA : α - θ ∈ degreeGE 𝒜 d := mem_degreeGE.mpr fun e he => by
      rw [map_sub, (ih e he).2, sub_self]
    have low : ∀ e < d, component 𝒜 e (P (v - ν)) = 0 := fun e he => by
      rw [map_sub, map_sub, (ih e he).1, sub_self]
    have step : ∀ (c : k) (F : B →ₗ[k] GradedCompletion 𝒜),
        component 𝒜 d (F (v - ν)) = f (component 𝒜 d (P (v - ν))) →
        F ν = P ν * exp (c • θ) → F v = P v * exp (c • α + t • (α - θ)) →
        f (component 𝒜 d (P v) - component 𝒜 d (P ν)) =
          (component 𝒜 d (P v) - component 𝒜 d (P ν)) +
            (c + t) • (component 𝒜 d α - component 𝒜 d θ) := by
      intro c F hl h1 h2
      have hx : c • α + t • (α - θ) - c • θ = (c + t) • (α - θ) := by
        rw [add_smul, smul_sub c]
        abel
      rw [map_sub F, h1, h2, map_sub, map_sub P, map_sub,
        component_mul_exp_sub_component_mul_exp hv
          (Submodule.add_mem _ (Submodule.smul_mem _ c hα1)
            (Submodule.smul_mem _ t (Submodule.sub_mem _ hα1 hθ1)))
          (Submodule.smul_mem _ c hθ1) hD (by rw [hx]; exact Submodule.smul_mem _ _ hA),
        ← map_sub (component 𝒜 d) (c • α + t • (α - θ)), hx, map_smul, map_sub] at hl
      exact hl.symm
    have p1 := step _ Fp (lead d _ low).1 hνp hvp
    have p2 := step _ Fm (lead d _ low).2 hνm hvm
    have h := add_left_cancel (p1.symm.trans p2)
    rw [← sub_eq_zero, ← sub_smul, add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_mul,
      mul_inv_cancel₀ two_ne_zero, one_smul] at h
    rw [h, smul_zero, add_zero] at p1
    exact ⟨sub_eq_zero.mp (hfix d hd _
        (Submodule.sub_mem _ (component_mem d (P v)) (component_mem d (P ν))) p1),
      sub_eq_zero.mp h⟩

end Series

end Jacobi

end
