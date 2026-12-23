/-
The bracket of a free class with a curve is the bracket of transversal closed curves.
-/
import Canon.Lemmas.Goldman.Loops.Arcs
import Canon.Lemmas.Goldman.Loops.ClassBracket

/-!
# The bracket of transversal closed curves

For closed curves `α` and `β` meeting transversally, `β` immersed, the bracket of the free class
of `α` with `β` is the sum over the crossings of Goldman's bracket.  So that bracket depends on
`α` only through its free class.

* `Goldman.freeClassOf_loopFrom`: the loops of a closed curve have its free class.
* `Goldman.finite_crossingPairs`: transversal curves have finitely many crossings.
* `Goldman.pathCrossings_loopFrom`: the crossings along the loop of a closed curve.
* `Goldman.classBracket_mk_eq_loopBracket`: the two brackets agree.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Two independent vectors of the plane have nonzero determinant. -/
theorem planeDet_ne_zero_of_linearIndependent {u v : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![u, v]) : planeDet u v ≠ 0 := by
  intro h0
  have hpair := LinearIndependent.pair_iff.1 h
  have key : ∀ i, u i = 0 ∧ v i = 0 := by
    intro i
    have e : v i • u + (-(u i)) • v = 0 := by
      ext j
      fin_cases i <;> fin_cases j <;> simp [planeDet] at h0 ⊢ <;> linarith
    exact ⟨neg_eq_zero.1 (hpair _ _ e).2, (hpair _ _ e).1⟩
  exact h.ne_zero 0 (PiLp.ext fun i => (key i).1)

/-- The loops of a closed curve at its parameters have the free class of the curve. -/
theorem freeClassOf_loopFrom (α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (s : Circle) :
    freeClassOf (Path.Homotopic.Quotient.mk (loopFrom α s)) =
      FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S)) := by
  obtain ⟨u, rfl⟩ : ∃ u, (1 : Circle) * Circle.exp u = s :=
    ⟨(s : ℂ).arg, by rw [one_mul, Circle.exp_arg]⟩
  rw [mk_eq_freeClassOf (loopFrom α 1) _ fun t => by simp [loopFrom], loopFrom_eq_arc_conj α 1 u,
    freeClassOf_conj]

/-- The velocity of a curve run at another speed. -/
theorem pathVelocity_comp_const_mul {g : ℝ → S} {c τ : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) g (c * τ)) :
    pathVelocity (𝓡 2) (fun σ => g (c * σ)) τ = c • pathVelocity (𝓡 2) g (c * τ) := by
  have h1 : HasFDerivAt (fun σ : ℝ => c * σ) (c • ContinuousLinearMap.id ℝ ℝ) τ :=
    (hasFDerivAt_id τ).const_mul c
  have h2 := hg.hasMFDerivAt.comp τ h1.hasMFDerivAt
  unfold pathVelocity
  rw [show (fun σ => g (c * σ)) = g ∘ fun σ : ℝ => c * σ from rfl, h2.mfderiv]
  exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 2) g (c * τ)) (show c • (1 : ℝ) = c • 1 from rfl)).trans
    (map_smul (mfderiv 𝓘(ℝ) (𝓡 2) g (c * τ)) c (1 : ℝ))

variable [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A curve meets an immersed one that it crosses transversally at finitely many parameters. -/
theorem finite_preimage_range (o : Manifold.Orientation (𝓡 2) S)
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    (htr : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    (α ⁻¹' range β).Finite := by
  refine IsCompact.finite (((isCompact_range β.contMDiff.continuous).isClosed.preimage
    α.contMDiff.continuous).isCompact) (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
  rw [inf_principal_eq_bot]
  have hg : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun σ : ℝ => α (s * Circle.exp σ)) 0 :=
    ((α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt
      (by simp) : _)
  have h := eventually_notMem_range o hβ hg fun t ht => by
    rw [pathVelocity_mul_circleExp]
    simp only [Circle.exp_zero, mul_one] at ht ⊢
    exact planeDet_ne_zero_of_linearIndependent (htr s t ht.symm)
  rw [eventually_nhdsWithin_iff] at h
  show ∀ᶠ s' in 𝓝[≠] s, s' ∈ (α ⁻¹' range β)ᶜ
  rw [eventually_nhdsWithin_iff, ← map_mul_circleExp_nhds s, eventually_map]
  filter_upwards [h] with u hu hne
  exact hu fun h0 => hne (by rw [show u = 0 from h0, Circle.exp_zero, mul_one]; rfl)

/-- Transversal curves, one of them immersed, have finitely many crossings. -/
theorem finite_crossingPairs (o : Manifold.Orientation (𝓡 2) S)
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    (htr : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    {st : Circle × Circle | α st.1 = β st.2}.Finite := by
  have hfin := finite_preimage_range o hβ htr
  refine (hfin.prod (hfin.biUnion fun s _ => finite_preimage o β hβ (α s))).subset ?_
  rintro ⟨s, t⟩ h
  have hs : s ∈ α ⁻¹' range β := ⟨t, (show α s = β t from h).symm⟩
  exact ⟨hs, mem_biUnion hs (show α s = β t from h).symm⟩

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The loop of a closed curve on its line of parameters. -/
theorem extend_loopFrom_eventuallyEq (α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (s₀ : Circle) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (loopFrom α s₀).extend =ᶠ[𝓝 τ] fun σ => α (s₀ * Circle.exp (2 * π * σ)) := by
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
  exact Path.extend_apply _ (Ioo_subset_Icc_self hx)

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The loop of a closed curve has the velocity of the curve, times `2π`. -/
theorem pathVelocity_loopFrom (α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (s₀ : Circle) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ) (𝓡 2) (loopFrom α s₀).extend τ ∧
      pathVelocity (𝓡 2) (loopFrom α s₀).extend τ =
        (2 * π) • circleVelocity α (s₀ * Circle.exp (2 * π * τ)) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun u : ℝ => α (s₀ * Circle.exp u)) (2 * π * τ) :=
    ((α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt
      (by simp) : _)
  refine ⟨(hd.comp τ
    (differentiableAt_id.const_mul (2 * π)).mdifferentiableAt).congr_of_eventuallyEq
    (extend_loopFrom_eventuallyEq α s₀ hτ), ?_⟩
  rw [pathVelocity_congr (extend_loopFrom_eventuallyEq α s₀ hτ)]
  show pathVelocity (𝓡 2) (fun σ => (fun u : ℝ => α (s₀ * Circle.exp u)) (2 * π * σ)) τ = _
  rw [pathVelocity_comp_const_mul hd, pathVelocity_mul_circleExp]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The loop of a curve crosses transversally where the curve does. -/
theorem isTransverseAt_loopFrom {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (htr : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t])
    (s₀ : Circle) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsTransverseAt id β (loopFrom α s₀).extend τ := by
  refine ⟨(pathVelocity_loopFrom α s₀ hτ).1, fun t ht => ?_⟩
  have he : (loopFrom α s₀).extend τ = α (s₀ * Circle.exp (2 * π * τ)) :=
    (extend_loopFrom_eventuallyEq α s₀ hτ).eq_of_nhds
  have h := planeDet_ne_zero_of_linearIndependent
    (htr (s₀ * Circle.exp (2 * π * τ)) t (he.symm.trans ht.symm))
  rw [Function.id_comp, (pathVelocity_loopFrom α s₀ hτ).2]
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub] at h ⊢
  exact mul_ne_zero two_ne_zero (mul_ne_zero Real.pi_ne_zero h)

variable [PathConnectedSpace S]

omit [PathConnectedSpace S] in
/-- **The crossings along the loop of a closed curve.**  The sum over the crossings of the loop of
`α` at `s₀`, lifted from the class `c`, runs over the crossings of `α` with `β`. -/
theorem pathCrossings_loopFrom (o : Manifold.Orientation (𝓡 2) S)
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    (htr : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t])
    {s₀ : Circle} (hs₀ : α s₀ ∉ range β) {x₀ : S} (a : Path.Homotopic.Quotient x₀ x₀)
    (c : Path.Homotopic.Quotient x₀ (α s₀)) :
    pathCrossings o β a (loopFrom α s₀) c =
      ∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2}, Finsupp.single
        (freeClassOf (((c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1.1))).symm.trans
          (a.trans (c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1.1))))).trans
            (Path.Homotopic.Quotient.mk ((loopFrom β st.1.2).cast st.2 st.2))))
        (intersectionSign o α β st.1.1 st.1.2) := by
  classical
  set γ := loopFrom α s₀ with hγdef
  set e : ℝ → Circle := fun τ => s₀ * Circle.exp (2 * π * τ) with hedef
  have hext : ∀ τ ∈ Ioo (0 : ℝ) 1, γ.extend τ = α (e τ) := fun τ hτ =>
    (extend_loopFrom_eventuallyEq α s₀ hτ).eq_of_nhds
  set T := {τ ∈ Ioo (0 : ℝ) 1 | γ.extend τ ∈ range β}
  have hTfin : T.Finite := finite_crossings (q := id) o hβ continuous_id
    γ.continuous_extend.continuousOn (by rw [id, γ.extend_zero]; exact hs₀)
    (by rw [id, γ.extend_one]; exact hs₀) fun τ hτ _ => isTransverseAt_loopFrom htr s₀ hτ
  have h2π : ∀ {τ : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → 2 * π * τ ∈ Ico 0 (2 * π) := fun hτ =>
    ⟨by nlinarith [Real.two_pi_pos, hτ.1], by nlinarith [Real.two_pi_pos, hτ.2]⟩
  set f : Circle × Circle → (FreeLoopClass S →₀ ℤ) := fun st =>
    if h : α st.1 = β st.2 then Finsupp.single
      (freeClassOf (((c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1))).symm.trans
        (a.trans (c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1))))).trans
          (Path.Homotopic.Quotient.mk ((loopFrom β st.2).cast h h))))
      (intersectionSign o α β st.1 st.2) else 0 with hfdef
  have hC : {st : Circle × Circle | α st.1 = β st.2} =
      ⋃ τ ∈ T, Prod.mk (e τ) '' (β ⁻¹' {γ.extend τ}) := by
    ext ⟨s, t⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hu := argFrom_mem_Ico s₀ s
      set r := argFrom s₀ s / (2 * π)
      have hes : e r = s := by
        show s₀ * Circle.exp (2 * π * (argFrom s₀ s / (2 * π))) = s
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_exp_argFrom]
      have hr0 : r ≠ 0 := fun h0 => hs₀ ⟨t, by
        rw [← h, show s = s₀ by simpa [hedef, h0] using hes.symm]⟩
      have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨(div_nonneg hu.1 Real.two_pi_pos.le).lt_of_ne hr0.symm,
        (div_lt_one Real.two_pi_pos).2 hu.2⟩
      exact ⟨r, ⟨hrI, by rw [hext r hrI, hes]; exact ⟨t, h.symm⟩⟩, t,
        (by rw [mem_preimage, hext r hrI, hes]; exact h.symm), hes, rfl⟩
    · rintro ⟨τ, hτ, t', ht', rfl, rfl⟩
      rw [mem_preimage, hext τ hτ.1] at ht'
      exact ht'.symm
  have hdisj : T.PairwiseDisjoint fun τ => Prod.mk (e τ) '' (β ⁻¹' {γ.extend τ}) := by
    intro τ hτ τ' hτ' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ⟨t', -, h⟩
    refine hne (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
    rw [← argFrom_eq (h2π hτ.1) (rfl : e τ = _), ← argFrom_eq (h2π hτ'.1) (rfl : e τ' = _),
      show e τ' = e τ from congrArg Prod.fst h]
  have hR : (∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2}, Finsupp.single
        (freeClassOf (((c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1.1))).symm.trans
          (a.trans (c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ st.1.1))))).trans
            (Path.Homotopic.Quotient.mk ((loopFrom β st.1.2).cast st.2 st.2))))
        (intersectionSign o α β st.1.1 st.1.2)) =
      ∑ᶠ st ∈ {st : Circle × Circle | α st.1 = β st.2}, f st := by
    refine Eq.trans ?_ (finsum_subtype_eq_finsum_cond (f := f)
      (fun st : Circle × Circle => α st.1 = β st.2))
    refine finsum_congr fun st => ?_
    simp only [hfdef, dif_pos st.2]
  rw [hR, hC, finsum_mem_biUnion hdisj hTfin fun τ _ => (finite_preimage o β hβ _).image _]
  refine finsum_congr fun τ => finsum_congr fun hτ => ?_
  rw [finsum_mem_image (Prod.mk_right_injective (e τ)).injOn]
  refine finsum_congr fun t => finsum_congr fun ht => ?_
  have hst : α (e τ) = β t := (hext τ hτ.1).symm.trans (ht : β t = γ.extend τ).symm
  have hA : prefixLift γ c τ = (⟨α (e τ),
      c.trans (Path.Homotopic.Quotient.mk (arcTo α s₀ (e τ)))⟩ : UniversalCover S x₀) := by
    refine Sigma.ext (hext τ hτ.1) ?_
    show HEq (c.trans (prefixClass γ τ)) _
    have h : prefixClass γ τ =
        (Path.Homotopic.Quotient.mk (arcTo α s₀ (e τ))).cast rfl (hext τ hτ.1) := by
      rw [prefixClass, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      ext r
      change α (s₀ * Circle.exp (2 * π *
        ((Icc.convexComb 0 (projIcc 0 1 zero_le_one τ) r : unitInterval) : ℝ))) = _
      simp [arcTo, argFrom_eq (h2π hτ.1) (rfl : e τ = _),
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hτ.1), mul_comm, mul_left_comm]
      ring_nf
    rw [h]
    generalize hext τ hτ.1 = q
    revert q
    generalize γ.extend τ = y
    rintro rfl
    rfl
  rw [(pathVelocity_loopFrom α s₀ hτ.1).2, crossingSign_smul _ _ _ Real.two_pi_pos,
    ← intersectionSign_eq_crossingSign o α β hst, hA, hfdef]
  simp only [dif_pos hst]
  refine (congrArg _ (dif_pos hst.symm)).trans ?_
  rw [Finsupp.smul_single, zsmul_one, Int.cast_id]

omit [T2Space S] [PathConnectedSpace S] in
/-- A path with its ends renamed has the same sum over crossings. -/
theorem pathCrossings_cast (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    {x₀ p p' q q' : S} (a : Path.Homotopic.Quotient x₀ x₀) (γ : Path p p') (hp : q = p)
    (hp' : q' = p') (c : Path.Homotopic.Quotient x₀ q) :
    pathCrossings o β a (γ.cast hp hp') c = pathCrossings o β a γ (c.cast rfl hp.symm) := by
  subst hp hp'
  induction c using Path.Homotopic.Quotient.ind
  rfl

/-- **The bracket of a class with a curve from a transversal representative.**  For an immersed
curve `β` and a curve `α` crossing it transversally, the bracket of the free class of `α` with
`β` is Goldman's bracket of the two curves. -/
theorem classBracket_mk_eq_loopBracket (o : Manifold.Orientation (𝓡 2) S)
    {α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    (htr : ∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) :
    classBracket o β (FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S))) =
      loopBracket o α β := by
  have hfin := finite_preimage_range o hβ htr
  have hinf : (range fun u : Ico (0 : ℝ) (2 * π) => (1 : Circle) * Circle.exp u).Infinite := by
    have : Infinite (Ico (0 : ℝ) (2 * π)) := (Ico_infinite Real.two_pi_pos).to_subtype
    refine infinite_range_of_injective fun u v h => Subtype.ext ?_
    rw [← argFrom_eq u.2 (rfl : (1 : Circle) * Circle.exp u = _),
      ← argFrom_eq v.2 (rfl : (1 : Circle) * Circle.exp v = _)]
    exact congrArg _ h
  obtain ⟨s₀, -, hs₀⟩ := (hinf.sdiff hfin).nonempty
  rw [← freeClassOf_loopFrom α s₀, classBracket_eq_pathCrossings o hβ _ hs₀
    (fun τ hτ _ => isTransverseAt_loopFrom htr s₀ hτ), pathCrossings_loopFrom o hβ htr hs₀]
  refine finsum_congr fun st => ?_
  congr 1
  have hne : st.1.1 ≠ s₀ := fun h => hs₀ ⟨st.1.2, by rw [← h]; exact st.2.symm⟩
  rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc _
    (Path.Homotopic.Quotient.mk (loopFrom α s₀)), symm_arcTo_trans_loopFrom α hne,
    ← loopFrom_eq_arcTo_trans α hne.symm, ← Path.Homotopic.Quotient.mk_trans]
  rfl

end Goldman

end
