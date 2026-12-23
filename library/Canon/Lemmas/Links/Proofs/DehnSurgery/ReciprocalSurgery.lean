import Canon.DehnSurgery.Knot
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Surgery with coefficient `1 / m` on a knot, in two forms

`DehnSurgery.IsReciprocalSurgery` says that an oriented 3-manifold is the `1 / m` surgery along a
given zero-framed tube of a parametrised knot. `Canon.IsReciprocalSurgery` says the same of a knot
given as a set, with a tube on `S¹ × ℂ` that is part of what is asserted to exist. A tube of period
`2π` is read on the circle by `Knot.Tube.circleTube`, and every tube on the circle arises in this
way; along this translation the two relations agree, for every coefficient and for all oriented
manifolds.

## Main results

* `Published.Links.DehnSurgery.t2Space_of_isReciprocalGluing`: the result of the surgery on a
  Hausdorff manifold is Hausdorff.
* `Published.Links.DehnSurgery.isReciprocalSurgery_iff_isReciprocalGluing`: agreement along one
  tube.
* `Published.Links.DehnSurgery.isReciprocalSurgery_iff`: agreement of the two relations.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Published.Links.DehnSurgery

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A manifold with gluing data of a surgery on a Hausdorff manifold is Hausdorff: a point of the
new core is separated from a point outside the new solid torus by a thinner solid torus. -/
theorem t2Space_of_isReciprocalGluing {o : Canon.ManifoldOrientation (𝓡 3) M}
    {o' : Canon.ManifoldOrientation (𝓡 3) N} {K : Set M} {n : ℤ} {τ : Circle × ℂ → M}
    {σ : Circle × ℂ → N} {ψ : M → N} (h : Canon.IsReciprocalGluing o o' K n τ σ ψ) :
    T2Space N := by
  obtain ⟨hτ, -⟩ := h.tube
  have hK : IsOpen Kᶜ := by
    rw [← hτ.range_core]
    exact (isCompact_range (hτ.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hψ : ∀ W : Set M, IsOpen W → W ⊆ Kᶜ → IsOpen (ψ '' W) := fun W hW hWK => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ p :=
      (h.contMDiffOn.contMDiffAt (hK.mem_nhds (hWK hp))).of_le (by simp)
    rw [← Manifold.map_nhds_eq_of_bijective_mfderiv h1 (h.orientation p (hWK hp)).bijective]
    exact Filter.image_mem_map (hW.mem_nhds hp)
  have hσ := h.newTube_isOpenEmbedding.isOpenMap
  -- a point outside the new solid torus and another point
  have hsep : ∀ x y : N, x ≠ y → y ∉ range σ →
      ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := fun x y hxy hy => by
    obtain ⟨p, hp, rfl⟩ : y ∈ ψ '' Kᶜ := h.image_compl.symm.subset fun ⟨z, hz⟩ => hy ⟨_, hz⟩
    by_cases hx : x ∈ range fun z : Circle => σ (z, 0)
    · obtain ⟨z, rfl⟩ := hx
      have hc : IsClosed (τ '' (univ ×ˢ Metric.closedBall 0 1)) :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image
          hτ.isOpenEmbedding.continuous).isClosed
      have hpc : p ∉ τ '' (univ ×ˢ Metric.closedBall 0 1) := by
        rintro ⟨⟨w, x⟩, -, rfl⟩
        have hx : x ≠ 0 := fun hx => hp (hτ.range_core ▸ ⟨w, by rw [hx]⟩)
        exact hy ⟨_, (h.gluing w x hx).symm⟩
      refine ⟨_, _, hσ _ (isOpen_univ.prod (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))),
        hψ _ (hK.inter hc.isOpen_compl) inter_subset_left,
        ⟨_, ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, rfl⟩, ⟨p, ⟨hp, hpc⟩, rfl⟩, ?_⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨w, x⟩, hx, rfl⟩ ⟨q, ⟨hq, hqc⟩, hqe⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact (h.image_compl.subset ⟨q, hq, hqe⟩) ⟨w, rfl⟩
      refine hqc ⟨Canon.reciprocalTwist (-n) (w, x), ⟨mem_univ _,
        Metric.ball_subset_closedBall hx.2⟩, h.injOn (hτ.notMem hx0) hq ?_⟩
      rw [hqe]
      refine (h.gluing _ _ hx0).trans (congrArg σ (?_ : Canon.reciprocalTwist n
        (Canon.reciprocalTwist (-n) (w, x)) = (w, x)))
      rw [Canon.reciprocalTwist_reciprocalTwist, add_neg_cancel, Canon.reciprocalTwist_zero]
    · obtain ⟨q, hq, rfl⟩ : x ∈ ψ '' Kᶜ := h.image_compl.symm.subset hx
      obtain ⟨U, V, hU, hV, hqU, hpV, hd⟩ := t2_separation fun e : q = p => hxy (e ▸ rfl)
      refine ⟨_, _, hψ _ (hU.inter hK) inter_subset_right, hψ _ (hV.inter hK) inter_subset_right,
        ⟨q, ⟨hqU, hq⟩, rfl⟩, ⟨p, ⟨hpV, hp⟩, rfl⟩, disjoint_left.2 ?_⟩
      rintro _ ⟨a, ⟨haU, ha⟩, rfl⟩ ⟨b, ⟨hbV, hb⟩, e⟩
      exact disjoint_left.1 hd haU (h.injOn hb ha e ▸ hbV)
  refine ⟨fun x y hxy => ?_⟩
  by_cases hy : y ∈ range σ
  · by_cases hx : x ∈ range σ
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation fun e : a = b => hxy (e ▸ rfl)
      exact ⟨_, _, hσ U hU, hσ V hV, mem_image_of_mem _ ha, mem_image_of_mem _ hb,
        (disjoint_image_iff h.newTube_isOpenEmbedding.injective).2 hd⟩
    · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := hsep y x hxy.symm hx
      exact ⟨V, U, hV, hU, hb, ha, hd.symm⟩
  · exact hsep x y hxy hy

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The carrier of a knot is the image of its only component. -/
theorem range_eq_carrier (L : Knot.Link (𝓡 3) M 1) : range (L 0) = L.carrier := by
  rw [Knot.Link.carrier]
  exact ((iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)).symm

variable {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {L : Knot.Link (𝓡 3) M 1} {T : Knot.Tube L} {m : ℤ}

/-- A surgery along a zero-framed tube has gluing data on the circle: the new solid torus, turned
so that its parallel is the parallel of the tube. -/
theorem exists_isReciprocalGluing (h : DehnSurgery.IsReciprocalSurgery oM T m oN) :
    ∃ (σ : Circle × ℂ → N) (ψ : M → N),
      Canon.IsReciprocalGluing oM.toOther oN.toOther L.carrier m (T.circleTube 0) σ ψ := by
  classical
  obtain ⟨h0, hN, hT, e, g, r, s, he, hes, ⟨oU, hU, hUe⟩, hgs, hgo, hcov, hdet, hglue⟩ := h
  obtain ⟨C, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hgs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hdet hglue
  have hC : ∀ i t, C i t = g i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := Manifold3.SurgeryData.range_eq_complement he.isInducing
    (fun i => (hgs i).continuous) hcov hglue hC
  let T'' := T'.twist fun i => -r i
  have hkey : ∀ (y : L.complement) (t : ℝ) (x : ℂ), x ≠ 0 → (y : M) = T 0 (m * x.arg + t, x) →
      e y = T'' 0 (t, x) := by
    intro y t x hx hy
    obtain ⟨u, hu⟩ : ∃ u : ℝ, Complex.exp ((u : ℂ) + (x.arg : ℂ) * Complex.I) = x :=
      ⟨Real.log ‖x‖, Complex.exp_log hx⟩
    generalize x.arg = θ at hy hu
    subst hu
    rw [Knot.Tube.twist_apply_exp, hT']
    refine hglue 0 y t u _ (hy.trans (congrArg (T 0) (Prod.ext ?_ ?_)))
    · have h1 : (s 0 : ℝ) - m * r 0 = 1 := by
        have := hdet 0
        simp only [mul_one] at this
        exact_mod_cast this
      simp only [Int.cast_neg]
      linear_combination (-t) * h1
    · simp
  let ψ : M → N := fun y => if hy : y ∈ L.complement then e ⟨y, hy⟩ else T'' 0 (0, 0)
  have hψ : ∀ y : L.complement, ψ y = e y := fun y => dif_pos y.2
  have hψe : ψ ∘ Subtype.val = e := funext hψ
  have hψs : ∀ y ∈ L.complement, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun y hy =>
    (contMDiffAt_subtype_iff (f := ψ) (U := L.complement) (x := ⟨y, hy⟩)).1
      (show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ Subtype.val) _ from hψe ▸ hes _)
  refine ⟨T''.circleTube 0, ψ, range_eq_carrier L ▸ T.isSeifertFramedTube_circleTube hT h0 0,
    T''.isOpenEmbedding_circleTube 0, T''.isLocalDiffeomorph_circleTube 0,
    fun y hy => (hψs y hy).contMDiffWithinAt, fun y hy z hz hyz => ?_, ?_, fun y hy => ?_,
    fun z x hx => ?_⟩
  · have h1 : e ⟨y, hy⟩ = e ⟨z, hz⟩ := (hψ ⟨y, hy⟩).symm.trans (hyz.trans (hψ ⟨z, hz⟩))
    exact congrArg Subtype.val (he.injective h1)
  · rw [T''.range_circleTube_core, range_eq_carrier]
    refine Eq.trans ?_ hr
    rw [← hψe, range_comp, Subtype.range_coe]
    rfl
  · refine (oM.preservesAt_iff_other oN ψ y).1 ?_
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (w := (⟨y, hy⟩ : L.complement)) (hU _) (hψe ▸ hUe _)
      ((hψs y hy).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  · obtain ⟨φ, rfl⟩ : ∃ φ, Circle.exp φ = z := ⟨_, Circle.exp_arg z⟩
    have h1 : Canon.reciprocalTwist m (Circle.exp φ, x) = (Circle.exp (φ - m * x.arg), x) := by
      refine Prod.ext ?_ rfl
      change Circle.exp φ * Circle.exp x.arg ^ (-m) = _
      rw [sub_eq_add_neg, Circle.exp_add, zpow_neg, Circle.exp_neg, Circle.exp_intCast_mul]
    rw [h1, Knot.Tube.circleTube_exp, Knot.Tube.circleTube_exp]
    exact (hψ ⟨_, T.mem_complement 0 φ hx⟩).trans (hkey _ _ x hx (by rw [add_sub_cancel]))

/-- **Agreement along one tube.** An oriented manifold is the `1 / m` surgery along the tube `T` of
a knot, in the sense of `DehnSurgery.IsReciprocalSurgery`, exactly when there are gluing data
`Canon.IsReciprocalGluing` with coefficient `1 / m` along `T` read on the circle. -/
theorem isReciprocalSurgery_iff_isReciprocalGluing :
    DehnSurgery.IsReciprocalSurgery oM T m oN ↔ ∃ (σ : Circle × ℂ → N) (ψ : M → N),
      Canon.IsReciprocalGluing oM.toOther oN.toOther L.carrier m (T.circleTube 0) σ ψ := by
  refine ⟨exists_isReciprocalGluing, fun ⟨σ, ψ, h⟩ => ?_⟩
  have := t2Space_of_isReciprocalGluing h
  have hs : Manifold3.IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => m) oN :=
    Manifold3.isOrientedDehnSurgery_of_reciprocalGluing h
  refine ⟨(T.isZeroFramed_iff_isSeifertFramedTube hs.2.1).2 fun i => ?_, hs⟩
  rw [Subsingleton.elim i 0, range_eq_carrier]
  exact h.tube

/-- **Agreement of the two relations.** An oriented manifold is the result of surgery with
coefficient `1 / n` on the set `K`, in the sense of `Canon.IsReciprocalSurgery`, exactly when `K` is
the image of a parametrised knot with a tube along which the manifold is the `1 / n` surgery in the
sense of `DehnSurgery.IsReciprocalSurgery`. -/
theorem isReciprocalSurgery_iff {o : Canon.ManifoldOrientation (𝓡 3) M}
    {o' : Canon.ManifoldOrientation (𝓡 3) N} {K : Set M} {n : ℤ} :
    Canon.IsReciprocalSurgery o o' K n ↔ ∃ (L : Knot.Link (𝓡 3) M 1) (T : Knot.Tube L),
      L.carrier = K ∧ DehnSurgery.IsReciprocalSurgery (Manifold.Orientation.ofOther o) T n
        (Manifold.Orientation.ofOther o') := by
  constructor
  · rintro ⟨τ, σ, ψ, h⟩
    obtain ⟨hτ, -⟩ := h.tube
    refine ⟨hτ.link, hτ.tube, hτ.carrier_link,
      isReciprocalSurgery_iff_isReciprocalGluing.2 ⟨σ, ψ, ?_⟩⟩
    rw [hτ.carrier_link, hτ.circleTube_tube]
    exact h
  · rintro ⟨L, T, rfl, h⟩
    obtain ⟨σ, ψ, h⟩ := isReciprocalSurgery_iff_isReciprocalGluing.1 h
    exact ⟨_, σ, ψ, h⟩

end Published.Links.DehnSurgery
