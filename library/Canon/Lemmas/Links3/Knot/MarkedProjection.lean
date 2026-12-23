/-
The rule for the vertices of the marked diagram of a link, in terms of the given directions.
-/
import Canon.Lemmas.Links3.Knot.IntervalBundle
import Canon.Published3.Knot.MarkedProjection

/-!
# The vertices of the marked diagram of a link

A marked corner lies between the two half-branches ahead of the vertex, or between the two behind
it, exactly when the crossing of the link is positive.

## Main results

* `Published3.IsMarkedProjection.isAhead_iff`: the rule for the vertices of the marked diagram of a
  link.
* `Published3.isMarkedProjection_iff`: a link in the interior of an interval bundle has the marked
  diagram `D` exactly when it projects to the curves of `D` and satisfies this rule.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published3

open Diagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {o : Manifold.Orientation I N} {J : ModelWithCorners ℝ E' H'}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : N → F} {n : ℕ}
  {D : MarkedDiagram J F n} {K : Knot.Link I N n}
  {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The two branches at a vertex are transversal in every chart of the surface. -/
theorem planeDet_deriv_ne_zero
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) (hy : D i s ∈ e.source) :
    planeDet (deriv (e ∘ D i) s) (deriv (e ∘ D j) t) ≠ 0 := by
  have hd : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i s) :=
    (he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e (D i s)) :=
    (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)
  have hinj : Function.Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i s)) := by
    have h1 := mfderiv_comp (D i s) hd' hd
    have h2 : e.symm ∘ e =ᶠ[𝓝 (D i s)] id :=
      Filter.eventually_of_mem (e.open_source.mem_nhds hy) fun y hy => e.left_inv hy
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    intro v w hvw
    have h3 := DFunLike.congr_fun h1 v
    have h4 := DFunLike.congr_fun h1 w
    exact h3.trans ((congrArg _ hvw).trans h4.symm)
  have hder {k : Fin n} {u : ℝ} (hk : D k u = D i s) : deriv (e ∘ D k) u =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i s) (mfderiv 𝓘(ℝ, ℝ) J (D k) u (1 : ℝ)) := by
    have h1 := mfderiv_comp u (hk ▸ hd) ((D.contMDiff k u).mdifferentiableAt (by simp))
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h1, hk]
    rfl
  rw [hder rfl, hder h.symm]
  refine planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2 fun a b hab => ?_)
  refine LinearIndependent.pair_iff.1 (D.transversal h hne) a b (hinj ?_)
  exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).trans
    (hab.trans (map_zero _).symm)

omit [IsManifold I ∞ N] in
/-- The velocity of a projected branch that is run through in one of the two directions. -/
theorem deriv_proj_comp (h : ∀ i s, p (K i s) = D i s) (i : Fin n) (s a : ℝ) :
    deriv (e ∘ p ∘ fun u => K i (s + a * u)) 0 = a • deriv (e ∘ D i) s := by
  have h1 : (e ∘ p ∘ fun u => K i (s + a * u)) = fun u => (e ∘ D i) (s + a * u) :=
    funext fun u => congrArg e (h i _)
  rw [h1]
  refine (deriv_comp_mul_left a (fun v => (e ∘ D i) (s + v)) 0).trans ?_
  rw [mul_zero, deriv_comp_const_add, add_zero]

/-- **The rule at a vertex.**  The two branches form a positive crossing along the half-branches
that bound the marked corner exactly when the marked corner fits the sign of the crossing. -/
theorem isPositiveCrossing_aheadSign_iff (B : IntervalBundle o J p) (hp : ∀ i s, p (K i s) = D i s)
    {i j : Fin n} {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t)
    (hs : I.IsInteriorPoint (K i s)) (ht : I.IsInteriorPoint (K j t)) :
    IsPositiveCrossing o J p (fun u => K i (s + D.aheadSign i s * u))
      (fun u => K j (t + D.aheadSign j t * u)) 0 0 ↔
        ((D.IsAhead i s ↔ D.IsAhead j t) ↔ IsPositiveCrossing o J p (K i) (K j) s t) := by
  obtain ⟨c, hc, hy⟩ := B.exists_mem_source' _ (D.interior' i s)
  have hB := B.isProductChart' c hc
  have hs' : K i s ∈ c.1.source := by
    rw [hB.source_eq]
    exact ⟨hs, by rwa [hp]⟩
  have ht' : K j t ∈ c.1.source := by
    rw [hB.source_eq]
    exact ⟨ht, by rwa [hp, ← h]⟩
  have hd (i : Fin n) (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) I (K i) s :=
    (K.contMDiff i s).mdifferentiableAt (by simp)
  have hd' (i : Fin n) (s a : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u => K i (s + a * u)) 0 := by
    refine (hd i _).comp (0 : ℝ) (f := fun u => s + a * u) ?_
    exact DifferentiableAt.mdifferentiableAt (by fun_prop)
  have hps : p (K i s) = p (K j t) := by rw [hp, hp, h]
  have hdet := planeDet_deriv_ne_zero hB.base.1 hB.base.2 h hne hy
  have hz : c.1 (K i s) 2 - c.1 (K j t) 2 ≠ 0 := by
    intro h0
    refine hne (K.injective' i j s t ?_)
    rw [← hB.fibrePoint_eq hs', ← hB.fibrePoint_eq ht', hps, sub_eq_zero.1 h0]
  have hK (i : Fin n) : c.2 ∘ p ∘ K i = c.2 ∘ D i := funext fun s => congrArg c.2 (hp i s)
  rw [isPositiveCrossing_iff hB (hd i s) (hd j t) hps hs' ht',
    isPositiveCrossing_iff hB (hd' i s _) (hd' j t _) (by simpa using hps) (by simpa using hs')
      (by simpa using ht'), deriv_proj_comp hp, deriv_proj_comp hp, hK, hK]
  have hX := mul_ne_zero hdet hz
  have hab (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
      planeDet (a • u) (b • v) = a * b * planeDet u v := by
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hab, mul_zero, mul_zero, add_zero, add_zero, mul_assoc]
  unfold MarkedDiagram.aheadSign
  have hneg : 0 < -(planeDet (deriv (c.2 ∘ D i) s) (deriv (c.2 ∘ D j) t) *
      (c.1 (K i s) 2 - c.1 (K j t) 2)) ↔ ¬ 0 < planeDet (deriv (c.2 ∘ D i) s)
        (deriv (c.2 ∘ D j) t) * (c.1 (K i s) 2 - c.1 (K j t) 2) := by
    rw [neg_pos, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hX⟩
  split_ifs with h1 h2 h2 <;> simp [h1, h2, hneg]

/-- In the marked diagram of a link, the marked corner lies between the two half-branches ahead of
the vertex, or between the two behind it, exactly when the crossing of the link is positive. -/
theorem IsMarkedProjection.isAhead_iff (hD : IsMarkedProjection D o p K) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) :
    (D.IsAhead i s ↔ D.IsAhead j t) ↔ IsPositiveCrossing o J p (K i) (K j) s t := by
  obtain ⟨B⟩ := hD.nonempty_intervalBundle
  obtain ⟨-, φ, e, hφ, hs, ht, -⟩ := hD.isPositiveCrossing i j s t h hne
  simp only [mul_zero, add_zero] at hs ht
  rw [hφ.source_eq] at hs ht
  exact (isPositiveCrossing_aheadSign_iff B hD.proj_eq h hne hs.1 ht.1).1
    (hD.isPositiveCrossing i j s t h hne)

/-- A link in the interior of an interval bundle has the marked diagram `D` exactly when it projects
to the curves of `D` and the marked corners fit the signs of the crossings. -/
theorem isMarkedProjection_iff (B : IntervalBundle o J p) (hK : ∀ i s, I.IsInteriorPoint (K i s)) :
    IsMarkedProjection D o p K ↔ (∀ i s, p (K i s) = D i s) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ((D.IsAhead i s ↔ D.IsAhead j t) ↔ IsPositiveCrossing o J p (K i) (K j) s t) :=
  ⟨fun h => ⟨h.proj_eq, fun _ _ _ _ => h.isAhead_iff⟩, fun h => ⟨⟨B⟩, h.1, fun i j s t hv hne =>
    (isPositiveCrossing_aheadSign_iff B h.1 hv hne (hK i s) (hK j t)).2 (h.2 i j s t hv hne)⟩⟩

end Published3
