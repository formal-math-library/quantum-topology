/-
The positive meridian of a component of a link in the 3-sphere links this component once.
-/
import Canon.Lemmas.Kirby.SurgeryMeridianLinking
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Published3.Knot.LinkUnion

/-!
# Linking numbers of positive meridians

The positive meridian of a component of a link in the 3-sphere has linking number `1` with this
component and `0` with the others.

## Main result

* `Knot.Tube.exists_link_positiveMeridian`
-/

open Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The positive meridian links its component once.**  A link in the 3-sphere and the positive
meridian of its `i`-th component form a link, and in it the meridian has linking number `1` with the
`i`-th component and `0` with every other component. -/
theorem exists_link_positiveMeridian (T : Tube L) (i : Fin n) :
    ∃ P : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      (∀ j t, P j.castSucc t = L j t) ∧
      (∀ t, P (Fin.last n) t = T.positiveMeridian i (Circle.exp t)) ∧
      ∀ j, P.sphereLinkingNumber j.castSucc (Fin.last n) = if j = i then 1 else 0 := by
  obtain ⟨c, hc, hT⟩ := T.exists_conjOn_positiveMeridian
  set T' := T.conjOn c
  have hoff (j : Fin n) (s : ℝ) (w : ℂ) (h : j = i → w ≠ 0) : T' i (0, w) ≠ L j s := fun e => by
    rw [← T'.core] at e
    obtain ⟨rfl, hw, -⟩ := T'.injective e
    exact h rfl hw
  let K := T'.torusKnot i 1 0 2 two_ne_zero isCoprime_one_left
  have hK (k : Fin 1) (t : ℝ) : K k t = T' i (0, 2 * Complex.exp (t * Complex.I)) := by
    show T' i (((0 : ℤ) : ℝ) * t, 2 * Complex.exp ((((1 : ℤ) : ℝ) * t : ℝ) * Complex.I)) = _
    simp
  have hd : Disjoint L.carrier K.carrier := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 hx'
    exact hoff j s _ (fun _ => mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
      ((hK k t).symm.trans ht)
  let P := Published3.linkUnion L K hd
  have hP (j : Fin n) (t : ℝ) : P j.castSucc t = L j t := congrFun (Fin.append_left L K j) t
  have hP' (t : ℝ) : P (Fin.last n) t = T' i (0, 2 * Complex.exp (t * Complex.I)) :=
    (congrFun (Fin.append_right L K 0) t).trans (hK 0 t)
  refine ⟨P, hP, fun t => (hP' t).trans (by rw [hT, Circle.coe_exp]), fun j => ?_⟩
  let f : Fin 2 ↪ Fin (n + 1) := ⟨![j.castSucc, Fin.last n], by
    rw [Function.Injective, Fin.forall_fin_two]
    simp [Fin.forall_fin_two, (Fin.castSucc_lt_last j).ne, (Fin.castSucc_lt_last j).ne']⟩
  refine (Link.sphereLinkingNumber_sublink P f 0 1).symm.trans ?_
  have h0 (t : ℝ) : P.sublink f 0 t = L j t := hP j t
  have h1 (t : ℝ) : P.sublink f 1 t = T' i (0, 2 * Complex.exp (t * Complex.I)) := hP' t
  have hexp (t : ℝ) : Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I) =
      Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_periodic]
  split_ifs with hj
  · subst hj
    refine Eq.trans (SkeinStructure.NullType.sphereLinkingNumber_eq_of_homotopy (P.sublink f)
      (T'.meridianPair j) h0
      (G := fun p => T' j (0, ((2 - (p.1 : ℝ) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)))
      ((T'.continuous j).comp (by fun_prop)) (fun u t => ?_) ?_ (fun t => ?_) fun t => ?_)
      (T'.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair.1 hc j)
    · show T' j (0, _ * Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I)) = _
      rw [hexp]
    · rintro p ⟨s, hs⟩
      refine hoff j s _ (fun _ => mul_ne_zero ?_ (Complex.exp_ne_zero _)) (hs.symm.trans (h0 s))
      exact Complex.ofReal_ne_zero.2 (by linarith [p.1.2.2])
    · rw [h1]
      simp
    · show _ = T' j (0, Complex.exp (t * Complex.I))
      norm_num
  · refine SkeinStructure.NullType.sphereLinkingNumber_eq_zero_of_contraction (P.sublink f)
      (G := fun p => T' i (0, ((2 * (1 - (p.1 : ℝ)) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)))
      ((T'.continuous i).comp (by fun_prop)) (fun u t => ?_) ?_ (fun t => ?_) fun t => ?_
    · show T' i (0, _ * Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I)) = _
      rw [hexp]
    · rintro p ⟨s, hs⟩
      exact hoff j s _ (fun h => absurd h hj) (hs.symm.trans (h0 s))
    · rw [h1]
      simp
    · simp

end Knot.Tube
