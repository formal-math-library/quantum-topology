/-
Generic link cobordisms: the birth and the death of a circle.
-/
import Canon.Lemmas.Knot.Cobordism.GenericExamples
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.PlaneDisc
import Canon.Lemmas.Diagram.PresentsAddLoop

/-!
# The cap and the cup are generic link cobordisms

* A horizontal circle about the origin is a link with one component whose vertical projection
  is a link diagram (`Knot.exists_link_carrier_eq_circle`).
* A surface of the plane `x₂ = 0` of `ℝ³ × ℝ` whose slices are the circles
  `x₀² + x₁² = ρ t`, for a function `ρ` that vanishes at most at one time, is a generic link
  cobordism (`Knot.LinkCobordism.isGeneric_of_forall_mem_iff`): its slices are empty or round
  circles but at that time.
* So the cap and the cup are generic (`Knot.isGeneric_capCobordism`,
  `Knot.isGeneric_cupCobordism`): the only slice of either that is not a link is a point, at the
  time `1 / 2`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- A point of the plane `x₂ = 0` at the distance `|r|` of the origin, `r ≠ 0`, is a point of
the horizontal circle of radius `r` about the origin. -/
theorem exists_smul_unknotCurve_eq {r : ℝ} (hr : r ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (h2 : x 2 = 0) (h : x 0 ^ 2 + x 1 ^ 2 = r ^ 2) : ∃ t, r • unknotCurve t = x := by
  have hy : r⁻¹ • x ∈ unknot.carrier := by
    rw [mem_carrier_unknot_iff]
    constructor
    · simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
      exact h
    · simp [h2]
  obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hy
  have ht' : unknotCurve t = r⁻¹ • x := ht
  exact ⟨t, by rw [ht', smul_smul, mul_inv_cancel₀ hr, one_smul]⟩

/-- The horizontal circle `x₂ = 0`, `x₀² + x₁² = ρ` with `ρ > 0` is the set of points of a link
with one component whose vertical projection is a link diagram. -/
theorem exists_link_carrier_eq_circle {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D : Diagram.PlaneDiagram 1), D.IsProjectionOf L ∧
        L.carrier = {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = ρ} := by
  have hr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hr2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  obtain ⟨D₀, hD₀⟩ := (Diagram.exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
    (fun i => i.elim0)).2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  set L := (unlink 0).snocCircle 0 (Real.sqrt ρ) hr (fun i => i.elim0) with hLdef
  have hlast : ∀ t, L (Fin.last 0) t = 0 + Real.sqrt ρ • unknotCurve t := fun t =>
    congrFun (Link.snocCircle_last (unlink 0) 0 (Real.sqrt ρ) hr (fun i => i.elim0)) t
  obtain ⟨D, hD, -⟩ := Diagram.PlaneDiagram.exists_isProjectionOf_snocCircle hD₀ hr
    (L := L) (fun i => i.elim0) hlast (fun i => i.elim0)
  refine ⟨L, D, hD, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, ht⟩ := Set.mem_iUnion.1 hx
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    subst hi
    have hxt : x = 0 + Real.sqrt ρ • unknotCurve t := by rw [← hlast t]; exact ht.symm
    subst hxt
    constructor
    · simp [unknotCurve]
    · simp only [unknotCurve, zero_add, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
      have := Real.cos_sq_add_sin_sq t
      nlinarith
  · rintro ⟨h2, h⟩
    obtain ⟨t, ht⟩ := exists_smul_unknotCurve_eq hr h2 (h.trans hr2.symm)
    refine Set.mem_iUnion.2 ⟨Fin.last 0, t, ?_⟩
    show L (Fin.last 0) t = x
    rw [hlast t, zero_add, ht]

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A link cobordism in the plane `x₂ = 0` whose slice at each time `t` is the circle
`x₀² + x₁² = ρ t` is generic when `ρ` vanishes at most at the time `t₀`: at any other time its
slice is empty or a round circle. -/
theorem isGeneric_of_forall_mem_iff {S : LinkCobordism L₀ L₁} (ρ : ℝ → ℝ) (t₀ : ℝ)
    (hS : ∀ x t, (x, t) ∈ S.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = ρ t)
    (hρ : ∀ t, t ≠ t₀ → ρ t ≠ 0) : S.IsGeneric := by
  refine (Set.finite_singleton t₀).subset ?_
  rintro t ⟨-, hbad⟩
  by_contra hne
  have hsl : {x | (x, t) ∈ S.carrier} = {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = ρ t} :=
    Set.ext fun x => hS x t
  rcases lt_or_gt_of_ne (hρ t hne) with h | h
  · obtain ⟨D, hD⟩ := (Diagram.exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
      (fun i => i.elim0)).2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    refine hbad ⟨0, unlink 0, D, hD, ?_⟩
    rw [hsl]
    ext x
    constructor
    · exact fun hx => (notMem_carrier_of_fin_zero _ x hx).elim
    · rintro ⟨-, hx⟩
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · obtain ⟨L, D, hD, hL⟩ := exists_link_carrier_eq_circle h
    exact hbad ⟨1, L, D, hD, hL.trans hsl.symm⟩

end LinkCobordism

/-- The cap is a generic link cobordism: its slices are empty before the time `1 / 2` and round
circles after it. -/
theorem isGeneric_capCobordism : capCobordism.IsGeneric := by
  refine LinkCobordism.isGeneric_of_forall_mem_iff capProfile (1 / 2) (fun x t => Iff.rfl)
    fun t ht => ?_
  rcases lt_or_gt_of_ne ht with h | h
  · exact (capProfile_neg h).ne
  · exact (capProfile_pos h).ne'

/-- The cup is a generic link cobordism: its slices are round circles before the time `1 / 2`
and empty after it. -/
theorem isGeneric_cupCobordism : cupCobordism.IsGeneric := by
  refine LinkCobordism.isGeneric_of_forall_mem_iff (fun t => capProfile (1 - t)) (1 / 2)
    (fun x t => mem_image_capFlip_iff x t) fun t ht => ?_
  rcases lt_or_gt_of_ne ht with h | h
  · exact (capProfile_pos (by linarith)).ne'
  · exact (capProfile_neg (by linarith)).ne

end Knot
