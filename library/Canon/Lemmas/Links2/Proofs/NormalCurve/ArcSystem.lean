/-
Systems of normal arcs of an ideal triangulation: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.NormalCurve.TorusCurves
import Canon.Lemmas.Links2.Proofs.NormalCurve.ArcTimes
import Canon.Lemmas.Surface.NormalRealisation.Curves

/-!
# Systems of normal arcs

The arcs of the proofs are defined for all times.  Beyond an end each of them continues as the arc
that is joined to it, run through in the opposite direction, so that the arcs can be put together
without a change of their parametrisation.  Between the times `0` and `1` they are an official
system of normal arcs, where nothing is asked of the parametrisations.  Conversely, the arcs of an
official system are pieces of closed curves, and these closed curves run through each arc at such a
speed that it continues beyond its ends as the proofs ask.

## Main results

* `Published2.Links.NormalCurve.isArcSystem`: the arc systems of the proofs are official ones.
* `Published2.Links.NormalCurve.exists_isArcSystem`: an official system is one of the proofs, up to
  the parametrisations of its arcs.
* `Published2.Links.NormalCurve.isArcSystem_iff`: so the official systems are those of the proofs,
  with other smooth parametrisations of the arcs.
-/

open scoped Manifold ContDiff
open Set Surface

namespace Published2.Links.NormalCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E P : Type*} {T : Surface.IdealTriangulation S F E} {α : P → ℝ → S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The arcs of the proofs are simple and disjoint between their ends. -/
theorem eq_of_apply_eq {face : P → F} {y : P → ℝ → Fin 3 → ℝ} {a b : P → Fin 3}
    {mate : P × Bool → P × Bool} {ρ : ℝ} (h : T.IsArcSystem α face y a b mate ρ) {p p' : P}
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (e : α p s = α p' t) :
    p = p' ∧ s = t := by
  rcases h.inj p p' s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht) e with h | h
  · exact h
  · obtain ⟨β, β', -, rfl, -⟩ := h
    cases β <;> simp at hs

/-- **Arc systems.**  On a surface without boundary, a finite arc system of the proofs is an
official system of normal arcs. -/
theorem isArcSystem [BoundarylessManifold (𝓡∂ 2) S] [Finite P] {face : P → F}
    {y : P → ℝ → Fin 3 → ℝ} {a b : P → Fin 3} {mate : P × Bool → P × Bool} {ρ : ℝ}
    (h : T.IsArcSystem α face y a b mate ρ) :
    Published2.NormalCurve.IsArcSystem (𝓡∂ 2) T α where
  exists_isFaceArc p := by
    choose hmem hval using h.lift p
    refine ⟨face p, (h.contMDiff p).contMDiffOn, fun t ht => ?_,
      fun s hs t ht e => (eq_of_apply_eq h hs ht e).2, a p, b p,
      fun t => ⟨y p (projIcc 0 1 zero_le_one t), hmem _ (projIcc 0 1 zero_le_one t).2⟩,
      h.side_ne p, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        ((h.contMDiff p).mdifferentiable (by simp) t)]
      exact fun h0 => h.mfderiv_ne_zero p t (ContinuousLinearMap.ext_ring h0)
    · refine (Continuous.subtype_mk ?_ _).continuousOn
      exact (h.continuousOn p).comp_continuous (by fun_prop) fun t => Subtype.prop _
    · simp only [projIcc_of_mem zero_le_one ht]
      exact hval t ht
    · simp only [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
      exact h.pos p t ht
    · simpa using h.start p
    · simpa using h.finish p
  eq_of_apply_eq _ _ _ hs _ ht e := eq_of_apply_eq h hs ht e
  exists_isNormalSystem := by
    obtain ⟨n, γ, hγ, hr⟩ := h.exists_isNormalSystem
    exact ⟨n, γ, isNormalSystem_iff.1 hγ, hr⟩

/-- Every official system of normal arcs is, up to the parametrisations of the arcs, an arc system
of the proofs. -/
theorem exists_isArcSystem [T2Space S] (h : Published2.NormalCurve.IsArcSystem (𝓡∂ 2) T α) :
    ∃ (β : P → ℝ → S) (face : P → F) (y : P → ℝ → Fin 3 → ℝ) (a b : P → Fin 3)
      (mate : P × Bool → P × Bool) (ρ : ℝ), T.IsArcSystem β face y a b mate ρ ∧
        ∀ p, ∃ κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 1, α p t = β p (κ t) := by
  obtain ⟨n, γ, hγ, hr⟩ := h.exists_isNormalSystem
  obtain ⟨j, u, d, hu⟩ := exists_isTimes h hγ.toIsCurveSystem hr
  have := hu.finite h hγ hr
  have hdd : ∀ p, d p * d p = 1 := fun p => by
    rcases hu.direction p with h | h <;> rw [h] <;> norm_num
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the arcs run through at unit speed near their ends
  obtain ⟨ρ, ψ, hρ, hρ1, hψ⟩ := exists_speed (L := fun p => d p * (u p 1 - u p 0)) fun p => by
    linarith [hu.strictMonoOn p h0 h1 one_pos]
  choose hsm hder hstart hfinish using hψ
  set w : P → ℝ → ℝ := fun p s => u p 0 + d p * ψ p s with hw
  have hwd : ∀ p s, HasDerivAt (w p) (d p * deriv (ψ p) s) s := fun p s =>
    (((hsm p).differentiable (by simp) s).hasDerivAt.const_mul _).const_add _
  have hwne : ∀ p s, d p * deriv (ψ p) s ≠ 0 := fun p s =>
    mul_ne_zero (left_ne_zero_of_mul_eq_one (hdd p)) (hder p s).ne'
  have hψ0 : ∀ p, ψ p 0 = 0 := fun p => hstart p 0 hρ.le
  have hψ1 : ∀ p, ψ p 1 = d p * (u p 1 - u p 0) := fun p => by
    rw [hfinish p 1 (by linarith)]; ring
  have hw01 : ∀ p s, s = 0 ∨ s = 1 → ∃ β, s = endTime β ∧ w p s = u p (endTime β) := by
    rintro p _ (rfl | rfl)
    · exact ⟨false, rfl, by simp [hw, hψ0, endTime]⟩
    · refine ⟨true, rfl, ?_⟩
      simp only [hw, hψ1, endTime]
      linear_combination (u p 1 - u p 0) * hdd p
  have hκ : ∀ p, ∃ κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 1,
      α p t = γ (j p) (w p (κ t)) := by
    intro p
    obtain ⟨κ, hκ⟩ := exists_orderIso (f := fun t => d p * (u p t - u p 0)) (g := ψ p)
      (continuousOn_const.mul ((hu.continuousOn p).sub continuousOn_const))
      (fun s hs t ht hst => by
        have := hu.strictMonoOn p hs ht hst
        dsimp only at this ⊢
        linarith)
      (hsm p).continuous.continuousOn ((strictMono_of_deriv_pos (hder p)).strictMonoOn _)
      (by simp [hψ0]) (hψ1 p).symm
    refine ⟨κ, fun t => ?_⟩
    rw [← hu.apply_eq p t t.2]
    congr 1
    simp only [hw, ← hκ t]
    linear_combination -(u p t - u p 0) * hdd p
  choose κ hκ using hκ
  choose f hf using h.exists_isFaceArc
  choose k l η hkl hη hηα hηpos hη0 hη1 using fun p => (hf p).exists_passage
  choose mate hmj hmk hmd using hu.exists_mate h.exists_isFaceArc hγ hr
  have hread : ∀ q x, |x| < ρ → IdealTriangulation.arcEnd (fun p s => γ (j p) (w p s)) q x =
      γ (j q.1) (u q.1 (endTime q.2) + inward (d q.1) q.2 * x) := by
    rintro ⟨p, β⟩ x hx
    rw [abs_lt] at hx
    cases β
    · simp [IdealTriangulation.arcEnd, hw, endTime, inward, hstart p x hx.2.le]
    · simp only [IdealTriangulation.arcEnd, hw, endTime, inward, if_true,
        hfinish p (1 - x) (by linarith)]
      congr 1
      linear_combination (u p 1 - u p 0) * hdd p
  have hend : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, γ (j p) (w p s) ∈ ⋃ e, T.edgeSet e ↔ s = 0 ∨ s = 1 := by
    intro p s hs
    have h2 := hκ p ((κ p).symm ⟨s, hs⟩)
    rw [OrderIso.apply_symm_apply] at h2
    rw [← h2, mem_edges_iff (hf p) (Subtype.prop _), coe_eq_zero_iff, coe_eq_one_iff]
  refine ⟨fun p s => γ (j p) (w p s), f, fun p s => η p ((κ p).symm (projIcc 0 1 zero_le_one s)), k,
    l, mate, ρ, ⟨hρ, hρ1, fun p => ?_, fun p s => ?_, fun p => ?_, fun p => ?_, fun p s hs => ?_,
      fun p s hs => ?_, fun p => ?_, fun p => ?_, hkl, fun q => ?_, fun q => ?_, fun q x hx => ?_,
      fun p p' s hs s' hs' e => ?_⟩, fun p => ⟨κ p, hκ p⟩⟩
  · exact (hγ.contMDiff (j p)).comp
      (contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_const.mul (hsm p))))
  · intro h0
    have h2 := Published2.NormalCurve.velocity_comp
      ((hγ.contMDiff (j p)).mdifferentiable (by simp) (w p s)) (hwd p s)
    have h3 : (d p * deriv (ψ p) s) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ (j p)) (w p s) (1 : ℝ) = 0 :=
      h2.symm.trans (congrArg (fun L => L (1 : ℝ)) h0)
    exact (smul_ne_zero (hwne p s) (hγ.velocity_ne_zero (j p) (w p s))) h3
  · intro t e he
    obtain ⟨U, hU, φ, hφ, hc, c, hc0, hφγ⟩ := (isNormalSystem_iff.2 hγ).3 (j p) (w p t) e he
    exact ⟨U, hU, φ, hφ, hc, _, mul_ne_zero hc0 (hwne p t), hφγ.comp t (hwd p t)⟩
  · exact continuous_subtype_val.comp_continuousOn ((hη p).comp
      (continuous_subtype_val.comp ((κ p).symm.continuous.comp continuous_projIcc)).continuousOn
      fun s _ => Subtype.prop _)
  · refine ⟨Subtype.prop _, (hηα p _ (Subtype.prop _)).trans ?_⟩
    rw [hκ p, OrderIso.apply_symm_apply, projIcc_of_mem zero_le_one hs]
  · rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    exact hηpos p _ (coe_mem_Ioo _ hs)
  · rw [projIcc_left]
    exact (congrArg (fun t : Icc (0 : ℝ) 1 => (η p t : Fin 3 → ℝ) (k p + 2) = 0)
      (κ p).symm.map_bot).mpr (hη0 p)
  · rw [projIcc_right]
    exact (congrArg (fun t : Icc (0 : ℝ) 1 => (η p t : Fin 3 → ℝ) (l p + 2) = 0)
      (κ p).symm.map_top).mpr (hη1 p)
  · intro h'
    have h2 := hmd q
    rw [h'] at h2
    rcases hu.inward_eq q.1 q.2 with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  · obtain ⟨m, hm⟩ := hmk q
    obtain ⟨m', hm'⟩ := hmk (mate q)
    refine (hu.eq_of_end h.eq_of_apply_eq hγ.periodic (k := m + m')
      ((hmj _).trans (hmj _)).symm ?_ ?_).symm
    · rw [hm', hm, Int.cast_add, add_assoc]
    · rw [hmd, hmd, neg_neg]
  · obtain ⟨m, hm⟩ := hmk q
    rw [hread _ _ hx, hread _ _ (by rwa [abs_neg]), hmj, hm, hmd]
    have := (hγ.periodic (j q.1)).int_mul m (u q.1 (endTime q.2) + inward (d q.1) q.2 * -x)
    rw [← this]
    congr 1
    ring
  · by_cases he : γ (j p) (w p s) ∈ ⋃ e, T.edgeSet e
    · obtain ⟨β, rfl, hβ⟩ := hw01 p s ((hend p s hs).1 he)
      obtain ⟨β', rfl, hβ'⟩ := hw01 p' s' ((hend p' s' hs').1 (e ▸ he))
      rw [hβ, hβ'] at e
      obtain ⟨hj, m, hm⟩ := hγ.eq_of_apply_eq _ _ _ _ e
      by_cases hdir : inward (d p) β = inward (d p') β'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.eq_of_end h.eq_of_apply_eq hγ.periodic (q := (p, β))
          (q' := (p', β')) hj hm hdir)
        exact .inl ⟨rfl, rfl⟩
      · obtain ⟨m', hm'⟩ := hmk (p, β)
        refine .inr ⟨β, β', hu.eq_of_end h.eq_of_apply_eq hγ.periodic (k := m - m')
          ((hmj _).trans hj) ?_ ?_, ?_, ?_⟩
        · rw [hm, hm']
          push_cast
          ring
        · rw [hmd]
          rcases hu.inward_eq p β with h2 | h2 <;> rcases hu.inward_eq p' β' with h3 | h3 <;>
            first | exact absurd (h2.trans h3.symm) hdir | rw [h2, h3, neg_neg] | rw [h2, h3]
        · cases β <;> rfl
        · cases β' <;> rfl
    · have he' : γ (j p') (w p' s') ∉ ⋃ e, T.edgeSet e := e ▸ he
      rw [hend p s hs, not_or] at he
      rw [hend p' s' hs', not_or] at he'
      obtain ⟨rfl, h2⟩ := h.eq_of_apply_eq p p'
        _ (coe_mem_Ioo (κ p).symm (x := ⟨s, hs⟩)
          ⟨lt_of_le_of_ne hs.1 (Ne.symm he.1), lt_of_le_of_ne hs.2 he.2⟩)
        _ (coe_mem_Ioo (κ p').symm (x := ⟨s', hs'⟩)
          ⟨lt_of_le_of_ne hs'.1 (Ne.symm he'.1), lt_of_le_of_ne hs'.2 he'.2⟩)
        (by rw [hκ, hκ, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, e])
      exact .inl ⟨rfl, congrArg Subtype.val ((κ p).symm.injective (Subtype.ext h2))⟩

/-- **Systems of normal arcs.**  On a surface without boundary, the official systems of normal arcs
are exactly the finite arc systems of the proofs, with other parametrisations of the arcs by smooth
curves without stops. -/
theorem isArcSystem_iff [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] :
    Published2.NormalCurve.IsArcSystem (𝓡∂ 2) T α ↔
      Finite P ∧ (∀ p, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α p) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α p) (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
      ∃ (β : P → ℝ → S) (face : P → F) (y : P → ℝ → Fin 3 → ℝ) (a b : P → Fin 3)
        (mate : P × Bool → P × Bool) (ρ : ℝ), T.IsArcSystem β face y a b mate ρ ∧
          ∀ p, ∃ κ : Icc (0 : ℝ) 1 ≃o Icc (0 : ℝ) 1, ∀ t : Icc (0 : ℝ) 1, α p t = β p (κ t) := by
  constructor
  · intro h
    obtain ⟨n, γ, hγ, hr⟩ := h.exists_isNormalSystem
    obtain ⟨j, u, d, hu⟩ := exists_isTimes h hγ.toIsCurveSystem hr
    refine ⟨hu.finite h hγ hr, fun p => ?_, exists_isArcSystem h⟩
    obtain ⟨f, hf⟩ := h.exists_isFaceArc p
    exact ⟨hf.contMDiffOn, hf.velocity_ne_zero⟩
  · rintro ⟨_, hα, β, face, y, a, b, mate, ρ, h, hβ⟩
    have h' := isArcSystem h
    choose κ hκ using hβ
    have hκ' : ∀ p t (ht : t ∈ Icc (0 : ℝ) 1), α p t = β p (κ p ⟨t, ht⟩) :=
      fun p t ht => hκ p ⟨t, ht⟩
    have hinj : ∀ p p', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, α p s = α p' t →
        p = p' ∧ s = t := fun p p' s hs t ht e => by
      rw [hκ' p s (Ioo_subset_Icc_self hs), hκ' p' t (Ioo_subset_Icc_self ht)] at e
      obtain ⟨rfl, h2⟩ := h'.eq_of_apply_eq p p' _ (coe_mem_Ioo _ hs) _ (coe_mem_Ioo _ ht) e
      exact ⟨rfl, congrArg Subtype.val ((κ p).injective (Subtype.ext h2))⟩
    refine ⟨fun p => ?_, hinj, ?_⟩
    · obtain ⟨f, hf⟩ := h'.exists_isFaceArc p
      obtain ⟨k, l, η, hkl, hη, hηβ, hηpos, hη0, hη1⟩ := hf.exists_passage
      refine ⟨f, (hα p).1, (hα p).2, fun s hs t ht e => (hinj p p s hs t ht e).2, k, l,
        fun t => η (κ p (projIcc 0 1 zero_le_one t)), hkl, hη.comp (continuous_subtype_val.comp
          ((κ p).continuous.comp continuous_projIcc)).continuousOn fun t _ => Subtype.prop _,
        fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
      · rw [hηβ _ (Subtype.prop _), projIcc_of_mem zero_le_one ht, hκ' p t ht]
      · beta_reduce
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
        exact hηpos _ (coe_mem_Ioo _ ht)
      · beta_reduce
        rwa [projIcc_left, (coe_eq_zero_iff (κ p) _).2 rfl]
      · beta_reduce
        rwa [projIcc_right, (coe_eq_one_iff (κ p) _).2 rfl]
    · obtain ⟨n, γ, hγ, hr⟩ := h'.exists_isNormalSystem
      refine ⟨n, γ, hγ, hr.trans (iUnion_congr fun p => ?_)⟩
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨(κ p).symm ⟨t, ht⟩, Subtype.prop _, by rw [hκ p, OrderIso.apply_symm_apply]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨κ p ⟨t, ht⟩, Subtype.prop _, (hκ' p t ht).symm⟩

end Published2.Links.NormalCurve
