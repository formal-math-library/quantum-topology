import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.INV.BandPants
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.FingerDisc
import Canon.Lemmas.Links2.Proofs.FreeStabilisation.CirclePair
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood

/-!
# Free stabilisations and free discs

In a free pair two circles lie with the new basepoint in a closed disc and meet in two points.  The
proofs use the two round circles of a disc about the new basepoint.  These are the same pairs: the
closed disc lies in a smooth plane that misses everything else, in which the two circles become
round, and the new basepoint lies inside both of them and can be moved to the centre.  So the free
stabilisations of the proofs are the official ones.

## Main results

* `Published2.Links.FreeStabilisation.isFree_iff`: free pairs are the round pairs of free discs.
* `Published2.Links.FreeStabilisation.isFreeStabilisation_iff`: the free stabilisations agree.
-/

noncomputable section

open Canon.PlaneCurves FloerAnalysis FloerAnalysis.BP Function HeegaardFloer Matrix Metric Set
open Published2.AttachingCircles Published2.FreeStabilisation Topology
open scoped ComplexConjugate ContDiff Manifold Real

namespace Published2.Links.FreeStabilisation

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- In a plane of the surface that misses the other circles and basepoints, a round circle that is
one of the attaching circles surrounds the remaining basepoint. -/
theorem mem_image_ball [T2Space S] {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) {k n : ℕ} {w : S}
    {W : Fin k → S} {a : Circle → S} {A : Fin n → Circle → S}
    (h : IsPointedSet (vecCons w W) (vecCons a A)) (hA : Disjoint (range ψ) (⋃ i, range (A i)))
    (hW : Disjoint (range ψ) (range W)) {c : ℂ} (hc : ψ '' sphere c 1 = range a) :
    w ∈ ψ '' ball c 1 := by
  have hq : ψ c ∉ ⋃ i, range (vecCons a A i) := fun hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    cases i using Fin.cases with
    | zero =>
      obtain ⟨z, hz, hzc⟩ := hc.ge hi
      obtain rfl := hψ.injective hzc
      simp at hz
    | succ i => exact disjoint_left.1 hA (mem_range_self c) (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨m, hm, -⟩ := h.existsUnique_mem (ψ c) hq
  have hsub := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hψ.isOpenMap _ (isOpen_ball (x := c) (ε := 1)))
    ((isCompact_closedBall c 1).image hψ.continuous).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun x hx => by
      refine (em (x ∈ ψ '' closedBall c 1)).imp ?_ id
      rintro ⟨z, hz, rfl⟩
      rw [← ball_union_sphere] at hz
      refine hz.elim (mem_image_of_mem ψ) fun hz => ?_
      exact (connectedComponentIn_subset _ _ hx
        (mem_iUnion.2 ⟨0, hc.le (mem_image_of_mem ψ hz)⟩)).elim)
    ⟨ψ c, mem_connectedComponentIn hq, mem_image_of_mem ψ (mem_ball_self one_pos)⟩ hm
  cases m using Fin.cases with
  | zero => exact hsub
  | succ i => exact (disjoint_left.1 hW (image_subset_range _ _ hsub) ⟨i, rfl⟩).elim

variable [RiemannSurface S]

/-- The circles in a smooth plane of the surface are smooth loops of the plane, whose velocities
are those of the circles read in the plane. -/
theorem exists_isLoop {e : ℂ → S} (he : IsDisc e univ) :
    ∃ L : ℂ → ℂ →L[ℝ] ℂ, ∀ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      (∀ u, velocity c u ≠ 0) → range c ⊆ range e → ∃ α : ℝ → ℂ, IsLoop α ∧
        (∀ t, e (α t) = c (Circle.exp (2 * π * t))) ∧
        ∀ t, L (α t) (deriv α t) = (2 * π) • velocity c (Circle.exp (2 * π * t)) := by
  let L (z : ℂ) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z
  refine ⟨L, fun c hc hv hce => ?_⟩
  obtain ⟨q, hqs, hq, -⟩ := he.exists_lift hc.contMDiff
  have hmem θ : c (Circle.exp θ) ∈ e '' univ := image_univ ▸ hce (mem_range_self _)
  have heq θ : e (q θ) = c (Circle.exp θ) := by
    obtain ⟨w, -, hw⟩ := hmem θ
    rw [hq θ w (mem_univ w) hw.symm, hw]
  have hd θ : L (q θ) (deriv q θ) = velocity c (Circle.exp θ) := by
    rw [← RegionIndex.curveVelocity_comp_exp
      ((hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)), ← funext heq]
    exact (curveVelocity_comp (he.mdifferentiableAt (mem_univ _))
      ((hqs θ (hmem θ)).differentiableAt (by simp)).hasDerivAt).symm
  have hdv t : L (q (2 * π * t)) (deriv (fun t => q (2 * π * t)) t) =
      (2 * π) • velocity c (Circle.exp (2 * π * t)) := by
    rw [deriv_comp_mul_left, map_smul, hd]
  refine ⟨fun t => q (2 * π * t), ⟨?_, fun t => ?_, fun s t h => ?_, fun t h => ?_⟩,
    fun t => heq _, hdv⟩
  · exact (contDiff_iff_contDiffAt.2 fun θ => hqs θ (hmem θ)).comp (contDiff_const.mul contDiff_id)
  · refine he.injOn (mem_univ _) (mem_univ _) ?_
    rw [heq, heq, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · have h' := (heq _).symm.trans ((congrArg e h).trans (heq _))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective h').symm
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))⟩
  · have h' := hdv t
    rw [h, map_zero] at h'
    exact smul_ne_zero Real.two_pi_pos.ne' (hv _) h'.symm

/-- A closed disc in an open set of a closed surface lies in a smooth plane in this set. -/
theorem exists_plane [CompactSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {φ : closedBall (0 : ℂ) 1 → S} (hφ : IsEmbedding φ) {W : Set S} (hW : IsOpen W)
    (hφW : range φ ⊆ W) :
    ∃ e : ℂ → S, IsDisc e univ ∧ range φ ⊆ range e ∧ range e ⊆ W := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨T, D, -, -⟩ := MOV.exists_closedSurface_diffeomorph S hS
  have : SecondCountableTopology T.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) T.carrier
  let k : ℂ → T.carrier := fun z => D (extend Subtype.val φ (fun _ => φ 0) z)
  have hk (z : closedBall (0 : ℂ) 1) : k z = D (φ z) :=
    congrArg D (Subtype.val_injective.extend_apply ..)
  have hkd : Canon.IsDiscMap k := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun y hy z hz h => ?_⟩
    · rw [show (closedBall (0 : ℂ) 1).domRestrict k = D ∘ φ from funext hk]
      exact D.continuous.comp hφ.continuous
    · have h' := (hk ⟨y, hy⟩).symm.trans (h.trans (hk ⟨z, hz⟩))
      exact congrArg Subtype.val (hφ.injective (D.injective h'))
  obtain ⟨e, he, hes, hei, hsub, heW⟩ := hkd.exists_smooth_plane
    (hW.preimage D.symm.continuous) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [hk ⟨z, hz⟩, mem_preimage, D.symm_apply_apply]
      exact hφW (mem_range_self _))
  obtain ⟨κ, hκ, hQ⟩ := INV.exists_isDisc_of_immersion (Q := D.symm ∘ e) isOpen_univ
    isPreconnected_univ (fun _ _ => mem_univ _) (D.symm.contMDiff.comp hes).contMDiffOn
    (D.symm.injective.comp he.injective).injOn fun z _ => by
      rw [mfderiv_comp z (D.symm.contMDiff.mdifferentiableAt (by simp))
        (hes.mdifferentiableAt (by simp))]
      exact (D.symm.mfderivToContinuousLinearEquiv (by simp) (e z)).injective.comp (hei z)
  have hr : range ((D.symm ∘ e) ∘ κ) = D.symm '' range e := by
    rw [Surjective.range_comp, range_comp]
    rcases hκ with rfl | rfl
    · exact surjective_id
    · exact star_involutive.surjective
  refine ⟨_, hQ, ?_, ?_⟩ <;> rw [hr]
  · rintro _ ⟨z, rfl⟩
    exact ⟨k z, hsub (mem_image_of_mem k z.2), by rw [hk, D.symm_apply_apply]⟩
  · exact image_subset_iff.2 heW

end Surface

variable {D : PointedDiagram}

/-- The circles of a free pair are the two round circles of a disc about the new basepoint that
misses everything else. -/
theorem exists_isFreeDisc {P : NewPair D} (h : P.IsFree) :
    ∃ ψ : ℂ → D.Surface, IsFreeDisc D ∅ P.w ψ univ ∧ ψ '' sphere (-(1 / 2)) 1 = range P.lower ∧
      ψ '' sphere (1 / 2) 1 = range P.upper := by
  obtain ⟨h2, φ, hφ, hsub, hdis⟩ := h
  have hcl : IsClosed ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w) :=
    ((isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (D.upper_isSmoothEmbedding j).contMDiff.continuous).isClosed)).union
      (finite_range D.w).isClosed
  obtain ⟨e, he, hφe, heW⟩ := exists_plane D.isOfType hφ hcl.isOpen_compl
    (subset_compl_iff_disjoint_right.2 hdis)
  obtain ⟨L, hloop⟩ := exists_isLoop he
  obtain ⟨α, hα, heα, hα'⟩ := hloop P.lower (P.lower_isPointedSet.isCircleSystem.1 0)
    ((Diag.isCurveFamily_of_isSmoothEmbedding P.lower_isPointedSet.isCircleSystem.1
      P.lower_isPointedSet.isCircleSystem.2.1).velocity_ne_zero 0)
    ((subset_union_left.trans (subset_insert _ _)).trans (hsub.trans hφe))
  obtain ⟨β, hβ, heβ, hβ'⟩ := hloop P.upper (P.upper_isPointedSet.isCircleSystem.1 0)
    ((Diag.isCurveFamily_of_isSmoothEmbedding P.upper_isPointedSet.isCircleSystem.1
      P.upper_isPointedSet.isCircleSystem.2.1).velocity_ne_zero 0)
    ((subset_union_right.trans (subset_insert _ _)).trans (hsub.trans hφe))
  have hr {c : Circle → D.Surface} {γ : ℝ → ℂ} (h : ∀ t, e (γ t) = c (Circle.exp (2 * π * t))) :
      e '' range γ = range c := by
    rw [← range_comp, show e ∘ γ = c ∘ fun t => Circle.exp (2 * π * t) from funext h]
    refine Surjective.range_comp (fun u => ?_) c
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ Real.two_pi_pos.ne')⟩
  have hei : Injective e := injOn_univ.1 he.injOn
  obtain ⟨G, hGα, hGβ⟩ := exists_diffeomorph_circles hα hβ (fun s t hst h0 => by
      refine P.transverse 0 0 (Circle.exp (2 * π * s)) (Circle.exp (2 * π * t))
        ((heα s).symm.trans ((congrArg e hst).trans (heβ t))) ?_
      have h1 := BP.im_conj_map_mul_map (L (α s)) (deriv α s) (deriv β t)
      rw [h0, mul_zero, hα', hst, hβ', starRingEnd_apply, star_smul, smul_mul_smul_comm,
        Complex.smul_im, smul_eq_zero] at h1
      exact h1.resolve_left (by simp [Real.pi_ne_zero]))
    (by rw [← ncard_image_of_injective _ hei, image_inter hei, hr heα, hr heβ, h2])
  have hψ : IsOpenEmbedding (e ∘ G) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_univ.1 he.contMDiffOn.continuousOn) hei
      fun U hU => he.isOpen_image hU (subset_univ U)).comp G.toHomeomorph.isOpenEmbedding
  have hA : Disjoint (range e) (obstacles D ∅ P.w) := by
    rw [obstacles, empty_sdiff, union_empty]
    exact subset_compl_iff_disjoint_right.1 heW
  have hG := hA.mono_left (range_comp_subset_range G e)
  have hsphere {c : ℂ} {γ : ℝ → ℂ} {a : Circle → D.Surface}
      (hG : G '' sphere c 1 = range γ) (hγ : ∀ t, e (γ t) = a (Circle.exp (2 * π * t))) :
      (e ∘ G) '' sphere c 1 = range a := by
    rw [image_comp, hG, hr hγ]
  obtain ⟨y, hy, hyw⟩ := mem_image_ball hψ P.lower_isPointedSet
    (hG.mono_right fun _ hx => Or.inl (Or.inl (Or.inl hx)))
    (hG.mono_right fun _ hx => Or.inl (Or.inr hx)) (hsphere hGα heα)
  obtain ⟨z, hz, hzw⟩ := mem_image_ball hψ P.upper_isPointedSet
    (hG.mono_right fun _ hx => Or.inl (Or.inl (Or.inr hx)))
    (hG.mono_right fun _ hx => Or.inl (Or.inr hx)) (hsphere hGβ heβ)
  obtain rfl := hψ.injective (hyw.trans hzw.symm)
  obtain ⟨τ, hτ0, hτ, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) (isOpen_ball.inter isOpen_ball)
    ((convex_ball (-(1 / 2) : ℂ) 1).inter (convex_ball (1 / 2) 1)).isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := 0) (b := y) (by simp; norm_num) ⟨hy, hz⟩
  have hes := contMDiffOn_univ.1 he.contMDiffOn
  have hGτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (τ.trans G) := (τ.trans G).contMDiff
  obtain ⟨κ, hκ, hQ⟩ := INV.exists_isDisc_of_immersion (Q := e ∘ τ.trans G) isOpen_univ
    isPreconnected_univ (fun _ _ => mem_univ _) (hes.comp hGτ).contMDiffOn
    (hei.comp (τ.trans G).injective).injOn fun z _ => by
      rw [mfderiv_comp z (hes.mdifferentiableAt (by simp)) (hGτ.mdifferentiableAt (by simp))]
      exact (bijective_of_det_ne_zero (he.det_pos _ (mem_univ _)).ne').injective.comp
        ((τ.trans G).mfderivToContinuousLinearEquiv (by simp) z).injective
  have hκs {c : ℂ} (hc : c.im = 0) : κ '' sphere c 1 = sphere c 1 := by
    rcases hκ with rfl | rfl
    · exact image_id _
    · conv_rhs => rw [← Complex.conj_eq_iff_im.2 hc]
      exact Complex.conjLIE.toIsometryEquiv.image_sphere c 1
  have hQs {c : ℂ} (hc : c.im = 0) (h : ∀ x ∈ sphere c 1, τ x = x) :
      ((e ∘ τ.trans G) ∘ κ) '' sphere c 1 = (e ∘ G) '' sphere c 1 := by
    rw [image_comp, hκs hc]
    exact image_congr fun x hx => congrArg (e ∘ G) (h x hx)
  refine ⟨_, ⟨finite_empty, hQ, subset_univ _, ?_, ?_⟩, ?_, ?_⟩
  · rw [Function.comp_apply, show κ 0 = 0 by rcases hκ with rfl | rfl <;> simp]
    exact (congrArg (e ∘ G) hτ0).trans hyw
  · refine hA.mono_left ((image_subset_range _ _).trans ?_)
    exact (range_comp_subset_range _ _).trans (range_comp_subset_range _ _)
  · rw [hQs (by simp) fun x hx => hτ x fun h => ?_, hsphere hGα heα]
    exact (mem_ball.1 h.1).ne hx
  · rw [hQs (by simp) fun x hx => hτ x fun h => ?_, hsphere hGβ heβ]
    exact (mem_ball.1 h.2).ne hx

/-- The round circles of a free disc are a free pair. -/
theorem isFree_pairData {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}
    (h : IsFreeDisc D ∅ p ψ O) : (pairDataEquiv D h.pairData).1.IsFree :=
  (isFree_fingerDisc_iff h.isFingerDisc).2
    (h.disjoint_range (by simp) fun _ hx => Or.inl (Or.inl (Or.inl hx)))

/-- **Free pairs are the pairs of round circles in free discs.** -/
theorem isFree_iff {P : NewPair D} :
    P.IsFree ↔ ∃ (ψ : ℂ → D.Surface) (O : Set ℂ) (h : IsFreeDisc D ∅ P.w ψ O),
      range h.pairData.a = range P.lower ∧ range h.pairData.b = range P.upper := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hl, hu⟩ := exists_isFreeDisc h
    exact ⟨ψ, univ, hψ, (range_discCircle ψ _).trans hl, (range_discCircle ψ _).trans hu⟩
  · rintro ⟨ψ, O, h, hl, hu⟩
    obtain ⟨h2, φ, hφ, hsub, hdis⟩ := isFree_pairData h
    change (range h.pairData.a ∩ range h.pairData.b).ncard = 2 at h2
    change insert (ψ 0) (range h.pairData.a ∪ range h.pairData.b) ⊆ range φ at hsub
    rw [hl, hu] at h2 hsub
    exact ⟨h2, φ, hφ, h.centre ▸ hsub, hdis⟩

/-- The diagrams to which an enlarged diagram is diffeomorphic depend on the points of the new
circles only. -/
theorem areDiffeomorphic_congr {P P' : NewPair D} (hl : range P.lower = range P'.lower)
    (hu : range P.upper = range P'.upper) (hw : P.w = P'.w) {D' : PointedDiagram} :
    PointedDiagram.AreDiffeomorphic P.diagram ∅ D' ∅ ↔
      PointedDiagram.AreDiffeomorphic P'.diagram ∅ D' ∅ := by
  have h {f : D.Surface → D'.Surface} {a b : Circle → D.Surface}
      {A : Fin D.d → Circle → D.Surface} (hab : range a = range b) :
      (fun i => range (f ∘ vecCons a A i)) = fun i => range (f ∘ vecCons b A i) :=
    funext (Fin.cases (by simp [range_comp, hab]) fun _ => rfl)
  simp only [PointedDiagram.AreDiffeomorphic, PointedDiagram.IsPointedDiffeomorphism,
    NewPair.diagram, h hl, h hu, hw]

/-- **The free stabilisations agree**: a diagram is an official free stabilisation exactly when the
proofs obtain it, up to a diffeomorphism, from the round circles of a free disc. -/
theorem isFreeStabilisation_iff {D' : PointedDiagram} :
    IsFreeStabilisation D D' ↔ INV.IsFreeStep D D' := by
  constructor
  · rintro ⟨P, hP, hD⟩
    obtain ⟨ψ, O, h, hl, hu⟩ := isFree_iff.1 hP
    exact ⟨P.w, ψ, O, h, (areDiffeomorphic_congr (P' := (pairDataEquiv D h.pairData).1) hl.symm
      hu.symm h.centre.symm).1 hD⟩
  · rintro ⟨p, ψ, O, h, hD⟩
    exact ⟨_, isFree_pairData h, hD⟩

end Published2.Links.FreeStabilisation
