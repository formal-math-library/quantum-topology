/-
The parities of the curves through two joined handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ReversedTube
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SlideCore

/-!
# The parities of the curves through two joined handles

Let a surface have a tube in a closed four-manifold in which no turn bounds, and let every closed
curve of the surface be contractible in the manifold.  If one handle of the surface goes through
another one, the parity of a curve through both is the sum of the parities of the two circles which
it follows.

## Main results

* `HandleCalculus.Gompf.IsJoined.tubeParity_annulusTube`: the parities of the two curves.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour CircleModel TurnBounds)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {M : ClosedFour}
  {t : S × EuclideanSpace ℝ (Fin 2) → M.carrier} {P P' A : Circle × ℝ → S}
  {ε ε' E : Circle × Circle → S} {C : Set S} {r : ℝ}

/-- An annulus is a chart. -/
theorem IsAnnulus.mem_chartSet (hA : IsAnnulus o A) (θ : Circle) : (θ, 0) ∈ chartSet o A :=
  ⟨hA.isLocalDiffeomorph _, hA.preserves _⟩

/-- The core of an annulus is embedded. -/
theorem IsAnnulus.injective_core (hA : IsAnnulus o A) : Injective fun θ => A (θ, 0) :=
  fun _ _ he => (Prod.ext_iff.1 (hA.injective he)).1

/-- An angle of the strip is determined by its point of the circle. -/
theorem IsJoined.eq_of_exp_eq (hE : IsJoined o C ε ε' E r) {x : ℝ} (hx : x ∈ Icc 0 r)
    (he : Circle.exp x = Circle.exp r) : x = r := by
  have h3 := Real.pi_gt_three
  have h1 := hE.lt_one
  have h2 := congrArg (fun z : Circle => Complex.arg z) he
  simpa only [Circle.arg_exp (show -π < x by linarith [hx.1]) (show x ≤ π by linarith [hx.2]),
    Circle.arg_exp (show -π < r by linarith [hE.pos]) (show r ≤ π by linarith)] using h2

/-- The wedge lies in the strip. -/
theorem IsJoined.mem_strip (hE : IsJoined o C ε ε' E r) {p : Circle × Circle} (hp : p ∈ wedge) :
    p ∈ strip r := by
  have h0 : Circle.exp r ≠ 1 := fun h0 =>
    hE.pos.ne (hE.eq_of_exp_eq ⟨le_rfl, hE.pos.le⟩ (Circle.exp_zero.trans h0.symm))
  refine ⟨⟨0, ⟨le_rfl, hE.pos.le⟩, by rwa [Circle.exp_zero]⟩, fun hp' => ?_⟩
  rcases hp with hp | hp <;> rw [hp'] at hp <;> exact h0 hp

variable (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
  (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)

include ht hti hto in
/-- The parity of the tube of a chart depends on the chart near the core. -/
theorem tubeParity_annulusTube_congr (hP : ∀ θ, (θ, 0) ∈ chartSet o P)
    (hPi : Injective fun θ => P (θ, 0)) (h : ∀ θ, P' =ᶠ[𝓝 (θ, 0)] P) :
    tubeParity (annulusTube t P') = tubeParity (annulusTube t P) := by
  have h1 : ∀ θ : Circle, (((0, θ) : CircleModel).2, -((0, θ) : CircleModel).1 2) = (θ, (0 : ℝ)) :=
    fun θ => Prod.ext rfl neg_zero
  refine tubeParity_congr (eventually_isCircleTube
    (fun θ => (annulusTube_positive ht hto (h1 θ ▸ hP θ)).1)
    (fun θ => (annulusTube_positive ht hto (h1 θ ▸ hP θ)).2) fun θ θ' he => hPi ?_) fun θ => ?_
  · simp only [annulusTube_zero] at he
    exact (Prod.ext_iff.1 (hti he)).1
  · have hc : Continuous fun p : CircleModel => (p.2, -p.1 2) := by fun_prop
    filter_upwards [hc.continuousAt (h1 θ ▸ h θ)] with p hp
    exact congrArg (fun x => t (x, !₂[p.1 0, p.1 1])) hp

variable [ConnectedSpace M.carrier] [ConnectedSpace S]
  (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
  (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
  (h : IsHandleSystem o ![ε, ε']) (hE : IsJoined o C ε ε' E r) (hA : IsAnnulus o A)

include ht hti hto hM hn h hE hA

/-- The parity of the first curve through two joined handles. -/
theorem tubeParity_annulusTube_firstCurve (hA1 : ∀ θ, A (θ, 0) = firstCurve ε' E r θ) :
    tubeParity (annulusTube t A) = tubeParity (firstTube fun p => t (ε p.1, p.2)) +
      tubeParity (firstTube fun p => t (ε' p.1, p.2)) := by
  have hF : IsPositive (Surface.circleOrientation.prod Manifold.lineOrientation)
      (Surface.circleOrientation.prod Surface.circleOrientation) (Prod.map id Circle.exp) :=
    isPositive_exp.id_prodMap
  have hw1 : ∀ θ : Circle, (θ, Circle.exp 0) ∈ wedge := fun θ => .inr (by simp)
  have h2 := tubeParity_annulusTube_slide hM ht hti hto hn hE.pos
    (P := fun p => E (p.1, Circle.exp p.2)) (Q := fun p => ε' (p.1, Circle.exp p.2))
    (fun θ x hx hne => ?_) (fun θ θ' he => ?_) (fun θ => ?_) (fun y _ => ?_)
    (fun θ θ' he => ?_) ?_ hA.mem_chartSet hA.injective_core ?_ fun θ hθ => ?_
  · refine h2.trans (congrArg₂ (· + ·) ?_ rfl)
    refine tubeParity_annulusTube_congr (P := fun p => ε (p.1, Circle.exp p.2)) ht hti hto
      (fun θ => mem_chartSet_comp hF (h.isLocalDiffeomorphAt 0 _ (hw1 θ))
        (h.preservesAt 0 _ (hw1 θ))) (fun θ θ' he => ?_) fun θ => ?_
    · exact (Prod.ext_iff.1 (h.injOn 0 (hw1 θ) (hw1 θ') he)).1
    · exact (by fun_prop : Continuous fun p : Circle × ℝ => (p.1, Circle.exp p.2)).continuousAt
        (hE.eventuallyEq _ (hw1 θ))
  · have hs : (θ, Circle.exp x) ∈ strip r := ⟨⟨x, hx, .inr rfl⟩, fun he =>
      hne (Prod.ext (Prod.ext_iff.1 he).1 (hE.eq_of_exp_eq hx (Prod.ext_iff.1 he).2))⟩
    exact mem_chartSet_comp hF (hE.isLocalDiffeomorphAt _ hs) (hE.preservesAt _ hs)
  · exact (Prod.ext_iff.1 (hE.injOn (hE.mem_strip (hw1 θ)) (hE.mem_strip (hw1 θ')) he)).1
  · exact mem_chartSet_comp hF (h.isLocalDiffeomorphAt 1 _ (hw1 θ)) (h.preservesAt 1 _ (hw1 θ))
  · exact mem_chartSet_comp hF (h.isLocalDiffeomorphAt 1 (1, Circle.exp y) (.inl rfl))
      (h.preservesAt 1 _ (.inl rfl))
  · exact (Prod.ext_iff.1 (h.injOn 1 (hw1 θ) (hw1 θ') he)).1
  · filter_upwards [hE.eq_wedgeEnd] with v hv
    refine hv.trans (congrArg ε' (Prod.ext rfl ((Circle.exp_sub_two_pi _).symm.trans
      (congrArg Circle.exp ?_))))
    ring
  · refine (hA1 _).trans ((if_pos rfl).trans ?_)
    rw [show Circle.exp (-π) = -1 from Circle.ext (by simp)]
  · exact (hA1 θ).trans (if_neg hθ)

/-- The parity of the second curve through two joined handles. -/
theorem tubeParity_annulusTube_secondCurve (hA1 : ∀ θ, A (θ, 0) = secondCurve ε' E r θ) :
    tubeParity (annulusTube t A) = tubeParity (secondTube fun p => t (ε p.1, p.2)) +
      tubeParity (secondTube fun p => t (ε' p.1, p.2)) := by
  let c : Circle := Circle.exp r * Circle.exp r
  have hc : ∀ θ, c * θ⁻¹ = Circle.exp r → θ = Circle.exp r := fun θ hθ =>
    (mul_left_cancel (mul_inv_eq_iff_eq_mul.1 hθ)).symm
  have hF := isPositive_secondAnnulus
  have hw1 : ∀ θ : Circle, (Circle.exp (-0), θ) ∈ wedge := fun θ => .inl (by simp)
  have h2 := tubeParity_annulusTube_slide hM ht hti hto hn hE.pos
    (P := fun p => E (Circle.exp (- -p.2), c * p.1⁻¹))
    (Q := fun p => ε' (Circle.exp (-p.2), p.1))
    (A := fun p => A (c * p.1⁻¹, -p.2))
    (fun θ x hx hne => ?_) (fun θ θ' he => ?_) (fun θ => ?_) (fun y _ => ?_)
    (fun θ θ' he => ?_) ?_ (fun θ => ?_) (fun θ θ' he => ?_) ?_ fun θ hθ => ?_
  · have hE2 : tubeParity (annulusTube t fun p => E (Circle.exp (-p.2), p.1)) =
        tubeParity (annulusTube t fun p => ε (Circle.exp (-p.2), p.1)) :=
      tubeParity_annulusTube_congr ht hti hto
        (fun θ => mem_chartSet_comp hF (h.isLocalDiffeomorphAt 0 _ (hw1 θ))
          (h.preservesAt 0 _ (hw1 θ))) (fun θ θ' he =>
            (Prod.ext_iff.1 (h.injOn 0 (hw1 θ) (hw1 θ') he)).2) fun θ =>
              (by fun_prop : Continuous fun p : Circle × ℝ =>
                (Circle.exp (-p.2), p.1)).continuousAt (hE.eventuallyEq _ (hw1 θ))
    have hs : ∀ e : Circle × Circle → S, (annulusTube t fun p => e (Circle.exp (-p.2), p.1)) =
        secondTube fun p => t (e p.1, p.2) := fun e => funext fun p => by
      simp [annulusTube, secondTube]
    have hw2 : ∀ θ, (Circle.exp (-0), θ) ∈ strip r := fun θ => hE.mem_strip (hw1 θ)
    have hE1 := tubeParity_annulusTube_reverse hM ht hti hto hn
      (P := fun p => E (Circle.exp (-p.2), p.1)) (fun θ => mem_chartSet_comp hF
        (hE.isLocalDiffeomorphAt _ (hw2 θ)) (hE.preservesAt _ (hw2 θ)))
          (fun θ θ' he => (Prod.ext_iff.1 (hE.injOn (hw2 θ) (hw2 θ') he)).2) c
    rw [← hs, ← hs, ← hE2, ← hE1, ← tubeParity_annulusTube_reverse hM ht hti hto hn
      hA.mem_chartSet hA.injective_core c]
    exact h2
  · have hs : (Circle.exp (- -x), c * θ⁻¹) ∈ strip r := by
      rw [neg_neg]
      exact ⟨⟨x, hx, .inl rfl⟩, fun he => hne (Prod.ext (hc _ (Prod.ext_iff.1 he).2)
        (hE.eq_of_exp_eq hx (Prod.ext_iff.1 he).1))⟩
    exact mem_chartSet_comp (hF.comp (isPositive_reverse c)) (hE.isLocalDiffeomorphAt _ hs)
      (hE.preservesAt _ hs)
  · exact inv_injective (mul_left_cancel (Prod.ext_iff.1 (hE.injOn (hE.mem_strip (.inl (by simp)))
      (hE.mem_strip (.inl (by simp))) he)).2)
  · exact mem_chartSet_comp hF (h.isLocalDiffeomorphAt 1 _ (hw1 θ)) (h.preservesAt 1 _ (hw1 θ))
  · exact mem_chartSet_comp hF (h.isLocalDiffeomorphAt 1 (Circle.exp (-y), 1) (.inr rfl))
      (h.preservesAt 1 _ (.inr rfl))
  · exact (Prod.ext_iff.1 (h.injOn 1 (hw1 θ) (hw1 θ') he)).2
  · let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[v 1, -v 0]
    have hwn : ∀ v, ‖w v‖ = ‖v‖ := fun v => by
      simp [w, EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]
    have hwt : Tendsto w (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        simp only [hwn]
        exact (continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv h0
        exact hv (norm_eq_zero.1 ((hwn v).symm.trans (norm_eq_zero.2 h0)))
    filter_upwards [hwt.eventually hE.eq_wedgeEnd] with v hv
    refine Eq.trans (congrArg E (Prod.ext ?_ ?_)) (hv.trans (congrArg ε' (Prod.ext ?_ ?_)))
    · exact congrArg Circle.exp (neg_neg _)
    · show Circle.exp r * Circle.exp r * (Circle.exp (r + v 0))⁻¹ = Circle.exp (r + -v 0)
      rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]
      congr 1
      ring
    · show Circle.exp (π + 2 * Real.arctan (v 1 / ‖w v‖ ^ 2)) = _
      rw [hwn, neg_sub, sub_neg_eq_add, add_comm]
    · show Circle.exp (π - 2 * Real.arctan (-v 0 / ‖w v‖ ^ 2)) = _
      rw [hwn, neg_div, Real.arctan_neg, mul_neg, sub_neg_eq_add]
  · exact mem_chartSet_comp (isPositive_reverse c) (hA.isLocalDiffeomorph _) (hA.preserves _)
  · exact inv_injective (mul_left_cancel (Prod.ext_iff.1 (hA.injective he)).1)
  · rw [mul_inv_cancel_right, neg_zero, hA1, neg_neg,
      show Circle.exp π = -1 from Circle.ext (by simp)]
    exact if_pos rfl
  · rw [neg_zero, hA1, neg_neg]
    exact if_neg fun he => hθ (hc θ he)

omit ht hti hto hM hn h hE hA in
/-- **The parities of the curves through two joined handles.** -/
theorem IsJoined.tubeParity_annulusTube (hM : ∀ x : M.carrier, ¬TurnBounds univ x)
    (ht : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t) (hti : Injective t)
    (hto : (o.prod (Manifold.Orientation.euclidean 2)).Preserves M.orientation t)
    (hn : ∀ γ : C(Circle, M.carrier), (∀ θ, γ θ ∈ range fun p => t (p, 0)) → γ.Nullhomotopic)
    (h : IsHandleSystem o ![ε, ε']) (hE : IsJoined o C ε ε' E r) (hA : IsAnnulus o A) :
    ((∀ θ, A (θ, 0) = firstCurve ε' E r θ) → tubeParity (annulusTube t A) =
      tubeParity (firstTube fun p => t (ε p.1, p.2)) +
        tubeParity (firstTube fun p => t (ε' p.1, p.2))) ∧
    ((∀ θ, A (θ, 0) = secondCurve ε' E r θ) → tubeParity (annulusTube t A) =
      tubeParity (secondTube fun p => t (ε p.1, p.2)) +
        tubeParity (secondTube fun p => t (ε' p.1, p.2))) :=
  ⟨tubeParity_annulusTube_firstCurve ht hti hto hM hn h hE hA,
    tubeParity_annulusTube_secondCurve ht hti hto hM hn h hE hA⟩

end HandleCalculus.Gompf
