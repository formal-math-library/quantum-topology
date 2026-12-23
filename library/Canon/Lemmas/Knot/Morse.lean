/-
Basic facts about Morse links: the height, invariance of the Morse condition, standard examples.
-/
import Canon.Knot.Morse
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Morse links: basic facts

* `Knot.Link.contDiff_height`, `Knot.Link.periodic_height`, `Knot.Link.deriv_height`: the height
  along a component is smooth and periodic, and its derivative is the third coordinate of the
  velocity.
* `Knot.Link.IsMorse.finite_critical`, `Knot.Link.IsMorse.isLocalMax_iff`,
  `Knot.Link.IsMorse.exists_critical_ne`: critical points and local maxima of the height on a
  Morse link.
* `Knot.Link.isMorse_reverse`, `Knot.Link.isMorse_mirror`, `Knot.Link.isMorse_reindex`,
  `Knot.Link.isMorse_iff_component`, `Knot.Link.IsMorse.reparam`: the Morse condition does not
  depend on orientations, labels or parametrizations, and is preserved by the mirror image.
* `Knot.isMorse_rotX_unknot`, `Knot.isMorse_leftTrefoil`, `Knot.not_isMorse_unknot`: the vertical
  circle and the trefoil are Morse knots, the plane circle is not.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {n : ℕ}

/-- The height along a component is a smooth function of the parameter. -/
theorem contDiff_height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : ContDiff ℝ ∞ (L.height i) :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)

/-- The height along a component has period `2π`. -/
theorem periodic_height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : Function.Periodic (L.height i) (2 * Real.pi) := fun s => by
  change L i (s + 2 * Real.pi) 2 = L i s 2
  rw [L.periodic i s]

/-- The derivative of the height is the third coordinate of the velocity, so the critical points
of the height on the link are the points where the tangent line is horizontal. -/
theorem deriv_height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : deriv (L.height i) t = deriv (L i) t 2 :=
  (deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) t) 2).symm

/-- On a Morse link the height has finitely many critical parameters in a period, on each
component. -/
theorem IsMorse.finite_critical
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsMorse)
    (i : Fin n) : {t ∈ Set.Icc 0 (2 * Real.pi) | deriv (L.height i) t = 0}.Finite :=
  NondegenerateCritical.finite_critical ((contDiff_height L i).of_le (by norm_cast)) (hL i) 0 _

/-- On a Morse link the local maxima of the height are the critical points with negative second
derivative. -/
theorem IsMorse.isLocalMax_iff
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsMorse)
    (i : Fin n) (t : ℝ) :
    IsLocalMax (L.height i) t ↔
      deriv (L.height i) t = 0 ∧ deriv (deriv (L.height i)) t < 0 :=
  NondegenerateCritical.isLocalMax_iff ((contDiff_height L i).of_le (by norm_cast)) (hL i) t

/-- On a Morse knot the height is critical at two distinct points of the knot, a highest and a
lowest one. -/
theorem IsMorse.exists_critical_ne
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ∃ s t, deriv (K.height 0) s = 0 ∧ deriv (K.height 0) t = 0 ∧ K 0 s ≠ K 0 t := by
  have hc : Continuous (K.height 0) := (K.contDiff_height 0).continuous
  obtain ⟨s, -, hs⟩ := NondegenerateCritical.exists_forall_le_of_periodic hc Real.two_pi_pos
    (K.periodic_height 0) 0
  obtain ⟨t, -, ht⟩ := NondegenerateCritical.exists_forall_ge_of_periodic hc Real.two_pi_pos
    (K.periodic_height 0) 0
  have hs0 : deriv (K.height 0) s = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hs)
  have ht0 : deriv (K.height 0) t = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall ht)
  refine ⟨s, t, hs0, ht0, fun hst => ?_⟩
  have hval : K.height 0 s = K.height 0 t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
  have hconst : K.height 0 = fun _ => K.height 0 s := by
    funext x
    exact le_antisymm (hs x) (hval ▸ ht x)
  apply hK 0 s hs0
  rw [hconst]
  simp

/-- A link is a Morse link if and only if each of its components is a Morse knot. -/
theorem isMorse_iff_component
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsMorse ↔ ∀ i, (L.component i).IsMorse :=
  ⟨fun h i _ t => h i t, fun h i t => h i 0 t⟩

/-- Relabelling the components does not affect the Morse condition. -/
theorem isMorse_reindex (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).IsMorse ↔ L.IsMorse :=
  ⟨fun h i t => by
    have h1 := h (σ.symm i) t
    have e : (L.reindex σ).height (σ.symm i) = L.height i := by
      funext s
      change L (σ (σ.symm i)) s 2 = L i s 2
      rw [Equiv.apply_symm_apply]
    rw [e] at h1
    exact h1, fun h i t => h (σ i) t⟩

/-- The height along a component of the reversed link. -/
theorem height_reverse (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : L.reverse.height i = fun s => L.height i (-s) := rfl

/-- The height along a component of the mirror image. -/
theorem height_mirror (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : L.mirror.height i = fun s => -L.height i s := rfl

/-- Reversing the orientation of all components does not affect the Morse condition. -/
theorem isMorse_reverse (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.IsMorse ↔ L.IsMorse := by
  have key : ∀ (i : Fin n) (t : ℝ), (deriv (L.reverse.height i) t = 0 ↔
      deriv (L.height i) (-t) = 0) ∧
      deriv (deriv (L.reverse.height i)) t = deriv (deriv (L.height i)) (-t) := by
    intro i t
    have e1 : deriv (fun s => L.height i (-s)) = fun s => -deriv (L.height i) (-s) :=
      funext fun s => deriv_comp_neg (L.height i) s
    have e2 : deriv (fun s => -deriv (L.height i) (-s)) t = deriv (deriv (L.height i)) (-t) := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    rw [height_reverse, e1, e2]
    exact ⟨neg_eq_zero, rfl⟩
  constructor
  · intro h i t
    have h1 := h i (-t)
    rw [(key i (-t)).1, (key i (-t)).2, neg_neg] at h1
    exact h1
  · intro h i t
    rw [(key i t).1, (key i t).2]
    exact h i (-t)

/-- The mirror image of a Morse link is a Morse link, and conversely. -/
theorem isMorse_mirror (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.IsMorse ↔ L.IsMorse := by
  have key : ∀ (i : Fin n) (t : ℝ), (deriv (L.mirror.height i) t = 0 ↔
      deriv (L.height i) t = 0) ∧
      (deriv (deriv (L.mirror.height i)) t ≠ 0 ↔ deriv (deriv (L.height i)) t ≠ 0) := by
    intro i t
    have e1 : deriv (fun s => -L.height i s) = fun s => -deriv (L.height i) s :=
      funext fun s => deriv.fun_neg
    have e2 : deriv (fun s => -deriv (L.height i) s) t = -deriv (deriv (L.height i)) t :=
      deriv.fun_neg
    rw [height_mirror, e1, e2]
    exact ⟨neg_eq_zero, not_congr neg_eq_zero⟩
  constructor
  · intro h i t h0
    exact (key i t).2.1 (h i t ((key i t).1.2 h0))
  · intro h i t h0
    exact (key i t).2.2 (h i t ((key i t).1.1 h0))

/-- The Morse condition does not depend on the parametrization: reparametrizing the components of
a Morse link by lifts of orientation-preserving diffeomorphisms of the circle gives a Morse
link. -/
theorem IsMorse.reparam {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    (L.reparam φ hφ hpos hper).IsMorse := by
  intro i t
  have hh : ContDiff ℝ ∞ (L.height i) := contDiff_height L i
  have hh1 : Differentiable ℝ (L.height i) := hh.differentiable (by simp)
  have hh2 : Differentiable ℝ (deriv (L.height i)) :=
    NondegenerateCritical.differentiable_deriv (hh.of_le (by norm_cast))
  have hφ1 : Differentiable ℝ (φ i) := (hφ i).differentiable (by simp)
  have hφ2 : Differentiable ℝ (deriv (φ i)) :=
    NondegenerateCritical.differentiable_deriv ((hφ i).of_le (by norm_cast))
  have e : (L.reparam φ hφ hpos hper).height i = fun s => L.height i (φ i s) := rfl
  have e1 : deriv (fun s => L.height i (φ i s)) =
      fun s => deriv (L.height i) (φ i s) * deriv (φ i) s :=
    funext fun s => deriv_comp s (hh1 _) (hφ1 s)
  rw [e, e1]
  intro h0
  have hc : deriv (L.height i) (φ i t) = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact h
    · exact absurd h (hpos i t).ne'
  have e2 : deriv (fun s => deriv (L.height i) (φ i s) * deriv (φ i) s) t =
      deriv (deriv (L.height i)) (φ i t) * deriv (φ i) t * deriv (φ i) t := by
    have hd1 : HasDerivAt (fun s => deriv (L.height i) (φ i s))
        (deriv (deriv (L.height i)) (φ i t) * deriv (φ i) t) t :=
      (hh2 (φ i t)).hasDerivAt.comp t (hφ1 t).hasDerivAt
    have hd : HasDerivAt (fun s => deriv (L.height i) (φ i s) * deriv (φ i) s)
        (deriv (deriv (L.height i)) (φ i t) * deriv (φ i) t * deriv (φ i) t +
          deriv (L.height i) (φ i t) * deriv (deriv (φ i)) t) t :=
      hd1.mul (hφ2 t).hasDerivAt
    rw [hd.deriv, hc, zero_mul, add_zero]
  rw [e2]
  exact mul_ne_zero (mul_ne_zero (hL i _ hc) (hpos i t).ne') (hpos i t).ne'

end Link

/-! ### Standard knots -/

/-- The height along the plane circle `(cos t, sin t, 0)` vanishes. -/
theorem height_unknot : unknot.height 0 = fun _ => 0 := rfl

/-- The height along the trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is
`sin 3t`. -/
theorem height_leftTrefoil : leftTrefoil.height 0 = fun t => Real.sin (3 * t) := rfl

/-- The quarter turn about the first axis takes the plane circle to the vertical circle
`(cos t, 0, sin t)`, along which the height is `sin t`. -/
theorem height_rotX_unknot :
    (unknot.mapEquiv (rotX (Real.pi / 2))).height 0 = fun t => Real.sin t := by
  funext t
  change (unknot.mapEquiv (rotX (Real.pi / 2)) 0 t) 2 = Real.sin t
  rw [mapEquiv_rotX_unknot_apply]
  rfl

/-- The vertical round circle `(cos t, 0, sin t)` is a Morse knot. -/
theorem isMorse_rotX_unknot : (unknot.mapEquiv (rotX (Real.pi / 2))).IsMorse := by
  intro i t
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [height_rotX_unknot]
  exact sin_nondegenerate t

/-- The plane circle `(cos t, sin t, 0)` is not a Morse knot: the height is constant on it. -/
theorem not_isMorse_unknot : ¬ unknot.IsMorse := by
  intro h
  have h0 := h 0 0
  rw [height_unknot] at h0
  simp at h0

/-- The trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is a Morse knot. -/
theorem isMorse_leftTrefoil : leftTrefoil.IsMorse := by
  intro i t
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [height_leftTrefoil]
  exact sin_three_nondegenerate t

end Knot
