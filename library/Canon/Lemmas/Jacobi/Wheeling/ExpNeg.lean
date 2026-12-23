/-
The operator of the exponential of the opposite of the wheels series.
-/
import Canon.Lemmas.Jacobi.Wheeling.CompletedBijective
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The operator of `exp (-∑ b_m w_m)` is inverse to the wheeling map

The wheels element is `Ω = exp (∑ b_m w_m)`, so its inverse in the completed algebra of open
diagrams is the exponential `exp (-∑ b_m w_m)` of the opposite series. The operator of this
series, written as the sum over the terms of the series that can act on a diagram, is a
two-sided inverse of the wheeling map. In particular it keeps the degree, and applied to every
term of a series of open diagrams it is a bijection that the wheeling map undoes.

## Main statements

* `Jacobi.wheelingMap_inverse_of_exp_neg`: a linear map given on every diagram by the operators
  of the terms of `exp (-∑ b_m w_m)` is a two-sided inverse of the wheeling map.
* `Jacobi.mem_degreePart_of_exp_neg`, `Jacobi.mapL_bijective_of_exp_neg`,
  `Jacobi.wheelingMap_component_mapL_of_exp_neg`: such a map of the open diagrams keeps the
  degree, is bijective on the degree completion, and is undone there by the wheeling map.
-/

noncomputable section

namespace Jacobi

open TangleSpace GradedCompletion

variable (k : Type*) [Field k] [CharZero k]

/-- A linear map of a space of diagrams that sends every diagram `D` to the sum of the
operators of the terms of the series `exp (-∑ b_m w_m)` of degree at most the number of legs of
`D` at a free colour, applied to `D`, is a two-sided inverse of the wheeling map at this colour:
the series is the inverse of the wheels element. -/
theorem wheelingMap_inverse_of_exp_neg {S : Type} {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    {P' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hP' : ∀ d, component _ d P' = -(algebraMap ℚ k (modifiedBernoulli d) • wheel k d))
    {f : TangleSpace k κ →ₗ[k] TangleSpace k κ}
    (hf : ∀ D : TangleDiagram S, f (of k κ D) =
      (∑ d ∈ Finset.range (D.numLegs s + 1), diffOp k s hs (component _ d (exp P')))
        (of k κ D))
    (x : TangleSpace k κ) :
    wheelingMap k s hs (f x) = x ∧ f (wheelingMap k s hs x) = x := by
  obtain ⟨P, hΩ, hP0, hPb, hP⟩ := exists_wheelsElement_eq_exp k
  have hneg : P' = -P := GradedCompletion.ext fun d => by
    rw [hP', map_neg (component _ d) P, hP]
  subst hneg
  have hP0' : component _ 0 (-P) = 0 := by
    rw [map_neg (component _ 0) P, hP0, neg_zero]
  have hPb' : ∀ d, component _ d (-P) ∈ OpenSpace.balancedPart k d := fun d => by
    rw [map_neg (component _ d) P]
    exact neg_mem (hPb d)
  have hb : ∀ d, component _ d (wheelsElement k) ∈ OpenSpace.balancedPart k d := fun d => by
    rw [hΩ]
    exact GradedCompletion.component_exp_mem P hPb d
  have hb' : ∀ d, component _ d (exp (-P)) ∈ OpenSpace.balancedPart k d := fun d =>
    GradedCompletion.component_exp_mem (-P) hPb' d
  have h1 : wheelsElement k * exp (-P) = 1 := by
    rw [hΩ]
    exact exp_mul_exp_neg hP0
  have h2 : exp (-P) * wheelsElement k = 1 := by
    have h := exp_mul_exp_neg hP0'
    rwa [neg_neg P, ← hΩ] at h
  have hfN : ∀ N, ∀ y ∈ legsLE k κ s N, f y = diffOpUpTo k s hs N (exp (-P)) y := by
    intro N
    have h : legsLE k κ s N ≤ LinearMap.eqLocus f (diffOpUpTo k s hs N (exp (-P))) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_eqLocus, hf, diffOpUpTo_apply, LinearMap.sum_apply,
        LinearMap.sum_apply]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
      exact diffOp_apply_eq_zero_of_mem_legsLE k s hs (hb' d)
        (of_mem_legsLE k κ s D le_rfl) (by simpa using hd)
    exact fun y hy => h hy
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κ s x
  constructor
  · rw [hfN N x hN, wheelingMap_eq_diffOpUpTo k s hs (diffOpUpTo_mem_legsLE k s hs hb' hN),
      ← diffOpUpTo_mul k s hs hb hb' hN, h1, diffOpUpTo_one]
  · have hw : wheelingMap k s hs x ∈ legsLE k κ s N := by
      rw [wheelingMap_eq_diffOpUpTo k s hs hN]
      exact diffOpUpTo_mem_legsLE k s hs hb hN
    rw [hfN N _ hw, wheelingMap_eq_diffOpUpTo k s hs hN, ← diffOpUpTo_mul k s hs hb' hb hN, h2,
      diffOpUpTo_one]

variable {k}
  {f : TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k]
    TangleSpace k (fun _ : Unit => SiteKind.asterisk)}
  {P' : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- The terms of a series of open diagrams that is `-∑ b_m w_m` as a power series. -/
theorem component_eq_neg_of_coe_eq
    (hP' : (P' : PowerSeries (TangleSpace k (fun _ : Unit => SiteKind.asterisk)))
      = PowerSeries.mk fun m => -(algebraMap ℚ k (modifiedBernoulli m) • wheel k m)) (d : ℕ) :
    component _ d P' = -(algebraMap ℚ k (modifiedBernoulli d) • wheel k d) := by
  rw [component_apply, hP', PowerSeries.coeff_mk]

/-- A linear map of the space of open diagrams given on every diagram by the operators of the
terms of `exp (-∑ b_m w_m)` keeps the degree: the wheeling map, which undoes it, keeps the
degree and reflects it. -/
theorem mem_degreePart_of_exp_neg
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D) =
      (∑ d ∈ Finset.range (D.numLegs () + 1),
        diffOp k () (Or.inl rfl) (component _ d (exp P'))) (of k _ D))
    (hP' : (P' : PowerSeries (TangleSpace k (fun _ : Unit => SiteKind.asterisk)))
      = PowerSeries.mk fun m => -(algebraMap ℚ k (modifiedBernoulli m) • wheel k m))
    (d : ℕ) (a : TangleSpace k (fun _ : Unit => SiteKind.asterisk))
    (ha : a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d :=
  mem_degreePart_of_map_mem (wheelingMap k () (Or.inl rfl))
    (fun _ _ h => wheelingMap_mem_degreePart k () (Or.inl rfl) h)
    (wheelingMap_bijective () (Or.inl rfl)).1
    (by
      rw [(wheelingMap_inverse_of_exp_neg k () (Or.inl rfl)
        (component_eq_neg_of_coe_eq hP') hf a).1]
      exact ha)

/-- The wheeling map undoes, in every degree, a linear map of the space of open diagrams given
on every diagram by the operators of the terms of `exp (-∑ b_m w_m)` and applied to every term
of a series. -/
theorem wheelingMap_component_mapL_of_exp_neg
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D) =
      (∑ d ∈ Finset.range (D.numLegs () + 1),
        diffOp k () (Or.inl rfl) (component _ d (exp P'))) (of k _ D))
    (hP' : (P' : PowerSeries (TangleSpace k (fun _ : Unit => SiteKind.asterisk)))
      = PowerSeries.mk fun m => -(algebraMap ℚ k (modifiedBernoulli m) • wheel k m))
    (hdeg : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d)
    (d : ℕ) (y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    wheelingMap k () (Or.inl rfl) (component _ d (mapL f hdeg y)) = component _ d y := by
  rw [component_mapL]
  exact (wheelingMap_inverse_of_exp_neg k () (Or.inl rfl)
    (component_eq_neg_of_coe_eq hP') hf _).1

/-- A linear map of the space of open diagrams given on every diagram by the operators of the
terms of `exp (-∑ b_m w_m)`, applied to every term of a series, is a bijection of the degree
completion: the wheeling map is its inverse in every degree. -/
theorem mapL_bijective_of_exp_neg
    (hf : ∀ D : TangleDiagram Unit, f (of k _ D) =
      (∑ d ∈ Finset.range (D.numLegs () + 1),
        diffOp k () (Or.inl rfl) (component _ d (exp P'))) (of k _ D))
    (hP' : (P' : PowerSeries (TangleSpace k (fun _ : Unit => SiteKind.asterisk)))
      = PowerSeries.mk fun m => -(algebraMap ℚ k (modifiedBernoulli m) • wheel k m))
    (hdeg : ∀ d, ∀ a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      f a ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    Function.Bijective (mapL f hdeg) := by
  refine ⟨fun x y h => GradedCompletion.ext fun d => ?_, fun y => ?_⟩
  · rw [← wheelingMap_component_mapL_of_exp_neg hf hP' hdeg d x, h,
      wheelingMap_component_mapL_of_exp_neg hf hP' hdeg d y]
  · refine ⟨mapL (wheelingMap k () (Or.inl rfl))
      (fun _ _ hx => wheelingMap_mem_degreePart k () (Or.inl rfl) hx) y,
      GradedCompletion.ext fun d => ?_⟩
    rw [component_mapL, component_mapL]
    exact (wheelingMap_inverse_of_exp_neg k () (Or.inl rfl)
      (component_eq_neg_of_coe_eq hP') hf _).2

end Jacobi

end
