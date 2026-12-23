/-
Lemmas only: maps to the circle that do not wind about any component do not wind along parallels.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Manifold.SurgeryCircleMaps
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianCircleMap

/-!
# Degrees along parallels

A map to the circle on the exterior of a link of the sphere that has degree zero on every meridian
extends over the tubes.  As the sphere is simply connected, it has degree zero on every parallel.

## Main results

* `FloerLinks.GrigsbyNi.degree_parallel_eq_zero`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A map of the exterior that winds about no component winds along no parallel.** -/
theorem degree_parallel_eq_zero (T : Tube L) {g : SphereThree → Circle}
    (hg : ContinuousOn g (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hmer : ∀ (i : Fin n) (f : C(Circle, Circle)),
      (∀ u : Circle, f u = g (T.circleTube i (1, (u : ℂ)))) → Circle.degree f = 0)
    (j : Fin n) (f : C(Circle, Circle)) (hf : ∀ z : Circle, f z = g (T.circleTube j (z, 1))) :
    Circle.degree f = 0 := by
  classical
  have hmem : ∀ i z, ∀ w : ℂ, 1 ≤ ‖w‖ →
      T.circleTube i (z, w) ∈ (⋃ k, T.circleTube k '' (univ ×ˢ ball 0 1))ᶜ := by
    intro i z w hw h
    obtain ⟨k, ⟨y, v⟩, ⟨-, hv⟩, he⟩ := mem_iUnion.1 h
    rcases eq_or_ne k i with rfl | hki
    · obtain rfl : v = w := congrArg Prod.snd (T.injective_circleTube k he)
      exact absurd (mem_ball_zero_iff.1 hv) hw.not_gt
    · exact disjoint_left.1 (T.disjoint_range_circleTube hki) ⟨_, rfl⟩ ⟨_, he.symm⟩
  have hdir : ∀ w : ℂ, 1 ≤ ‖((Circle.exp w.arg : Circle) : ℂ)‖ := fun w =>
    (Circle.norm_coe _).ge
  let h : Fin n → Circle × ℂ → Circle := fun i p =>
    g (T.circleTube i (p.1, ((Circle.exp p.2.arg : Circle) : ℂ)))
  have hc : ∀ i, ContinuousOn (h i) {p : Circle × ℂ | p.2 ≠ 0} := fun i =>
    hg.comp ((T.isOpenEmbedding_circleTube i).continuous.comp_continuousOn
      (continuousOn_fst.prodMk (continuous_subtype_val.comp_continuousOn
        fun p hp => (continuousOn_exchangeCircles p hp).fst))) fun p _ => hmem i _ _ (hdir _)
  choose F hFout hFdeg using fun i => Circle.exists_extend_solidTorus (h := h i) (hc i)
    fun f hf => hmer i f fun u => by
      rw [hf]
      show g (T.circleTube i (1, ((Circle.exp (u : ℂ).arg : Circle) : ℂ))) = _
      rw [Circle.exp_arg]
  let G : SphereThree → Circle := fun x =>
    if h : ∃ i p, T.circleTube i p = x ∧ ‖p.2‖ ≤ 1 then F h.choose h.choose_spec.choose else g x
  have hin : ∀ i p, ‖p.2‖ ≤ 1 → G (T.circleTube i p) = F i p := fun i p hp => by
    have h : ∃ k q, T.circleTube k q = T.circleTube i p ∧ ‖q.2‖ ≤ 1 := ⟨i, p, rfl, hp⟩
    have hi : h.choose = i := by_contra fun hne => disjoint_left.1
      (T.disjoint_range_circleTube hne) ⟨_, h.choose_spec.choose_spec.1⟩ (mem_range_self _)
    show dite _ _ _ = _
    rw [dif_pos h]
    generalize h.choose_spec.choose = q', h.choose_spec.choose_spec.1 = e at *
    revert q'
    rw [hi]
    exact fun q' e => congrArg (F i) (T.injective_circleTube i e)
  have hone : ∀ i z, ∀ w : ℂ, ‖w‖ = 1 → F i (z, w) = g (T.circleTube i (z, w)) := fun i z w hw => by
    rw [hFout i _ hw.ge]
    show g (T.circleTube i (z, ((Circle.exp w.arg : Circle) : ℂ))) = _
    have e := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at e
    rw [Circle.coe_exp, e]
  set X := (⋃ k, T.circleTube k '' (univ ×ˢ ball 0 1))ᶜ
  let W : Option (Fin n) → Set SphereThree := fun o =>
    o.elim X fun i => T.circleTube i '' (univ ×ˢ closedBall 0 1)
  have hout : ∀ x ∈ X, G x = g x := fun x hx => by
    by_cases h : ∃ i p, T.circleTube i p = x ∧ ‖p.2‖ ≤ 1
    · obtain ⟨i, ⟨z, w⟩, rfl, hp⟩ := h
      have hw : ‖w‖ = 1 := hp.antisymm (not_lt.1 fun hlt =>
        hx (mem_iUnion.2 ⟨i, (z, w), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩))
      rw [hin i _ hp, hone i z w hw]
    · exact dif_neg h
  have hG : Continuous G := by
    refine (locallyFinite_of_finite W).continuous (eq_univ_of_forall fun a => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases ha : a ∈ X
      · exact mem_iUnion.2 ⟨none, ha⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_notMem.1 ha)
        exact mem_iUnion.2 ⟨some i, image_mono (prod_mono subset_rfl ball_subset_closedBall) hi⟩
    · cases o with
      | none => exact (isOpen_iUnion fun i => (T.isOpenEmbedding_circleTube i).isOpenMap _
          (isOpen_univ.prod isOpen_ball)).isClosed_compl
      | some i => exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          (T.isOpenEmbedding_circleTube i).continuous).isClosed
    · cases o with
      | none => exact hg.congr hout
      | some i =>
        have hinv : ContinuousOn (invFun (T.circleTube i)) (range (T.circleTube i)) :=
          (T.isOpenEmbedding_circleTube i).isInducing.continuousOn_iff.2
            (continuousOn_id.congr fun x hx => invFun_eq hx)
        refine ((F i).continuous.comp_continuousOn
          (hinv.mono (image_subset_range _ _))).congr ?_
        rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        rw [hin i p (mem_closedBall_zero_iff.1 hp), comp_apply,
          leftInverse_invFun (T.injective_circleTube i) p]
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨r, hr⟩ := Circle.exp_surjective (G (T j (0, 1)))
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨G, hG⟩ : C(SphereThree, Circle)) (T j (0, 1)) r hr
  refine Circle.degree_eq_of_lift (F := fun t => ℓ (T j (t, 1)))
    (ℓ.continuous.comp ((T.continuous j).comp (by fun_prop))) (fun t => ?_) (t := 0) ?_
  · rw [hf, T.circleTube_exp]
    exact (congrFun hℓ _).trans (hout _ (T.circleTube_exp j t 1 ▸ hmem j _ 1 (by simp)))
  · rw [T.periodic]
    simp

end FloerLinks.GrigsbyNi

end
