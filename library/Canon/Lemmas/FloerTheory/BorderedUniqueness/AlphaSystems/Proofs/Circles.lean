/-
Systems of α-curves with the same lower body are joined to systems with the same circles.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Proofs.BetaSystems
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.CapTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.CappedIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.DiscClearing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideConnected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideKills
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SystemMoves

/-!
# The circles of systems with the same lower body

The circles of two systems with the same lower body kill each other in the punctured surface, so
isotopies and handleslides lead from the one family to the other.  An isotopy carries the arcs
along.  Before a handleslide the arcs are pushed off the pants in the capped surface, where these
are a disc, and then the circle slides off them; neither changes the lower body.

## Main results

* `FloerTheory.BorderedUniqueness.exists_alphaJoined_circles`: the joined system.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves IsLocalCocycle
  HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The puncture is adherent to the points off the curves. -/
theorem AlphaSystem.puncture_mem_closure (A : AlphaSystem H) :
    H.puncture ∈ closure A.2.pointsᶜ := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  set Θ : Set ℂ := range fun q => Complex.exp ((H.angle q : ℂ) * Complex.I)
  obtain ⟨w, ⟨θ, -, rfl⟩, hwΘ⟩ := ((Ioo_infinite zero_lt_one).image
    (f := fun θ : ℝ => (Circle.exp θ : ℂ)) fun a ha b hb hab => by
      have h3 := Real.pi_gt_three
      have := congrArg Complex.arg hab
      rwa [Circle.arg_exp (by linarith [ha.1]) (by linarith [ha.2]),
        Circle.arg_exp (by linarith [hb.1]) (by linarith [hb.2])] at this).exists_notMem_finite
    (finite_range _) (t := Θ)
  set u : Circle := Circle.exp θ
  have hr := A.1.2
  set f : ℝ → H.Surface := fun t => H.endChart.symm (((A.1 : ℝ) : ℂ) * ((t : ℂ) * u))
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 H.puncture) := by
    have hc : ContinuousAt f 0 := ContinuousAt.comp (g := H.endChart.symm)
      (H.endChart.continuousAt_symm (by simp [htgt])) (by fun_prop)
    have h0 : f 0 = H.puncture := by
      simp only [f, Complex.ofReal_zero, zero_mul, mul_zero]
      rw [← hp0, H.endChart.left_inv hp]
    exact h0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hn : ‖(t : ℂ) * (u : ℂ)‖ = t := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  have hb : (t : ℂ) * (u : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hn.trans_lt ht.2)
  have hd : f t ∈ endDisc H A.1 := by
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
    rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_lt_of_lt_one_right hr.1 ht.2
  rintro ((h | h) | h)
  · have he : f t = H.endChart.symm 0 := by
      rw [mem_singleton_iff.1 h, ← hp0, H.endChart.left_inv hp]
    have := H.endChart.symm.injOn (show ((A.1 : ℝ) : ℂ) * ((t : ℂ) * u) ∈ H.endChart.target by
      rw [htgt]
      exact mem_ball_zero_iff.2 (by
        rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact (mul_lt_of_lt_one_right hr.1 ht.2).trans_le hr.2))
      (show (0 : ℂ) ∈ H.endChart.target by simp [htgt]) he
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hr.1.ne' (Complex.ofReal_eq_zero.1 h0)
    · have := hn.symm.trans (by rw [h0, norm_zero])
      exact ht.1.ne' this
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (A.2.circle_spec.1 i).2 hi hd
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases (A.2.arc_rays i _ hb).1 hi with h0 | ⟨q, -, hq⟩
    · exact ht.1.ne' (by rw [← hn, h0, norm_zero])
    · rw [hn] at hq
      exact (show (u : ℂ) ∉ Θ from hwΘ)
        ⟨q, (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.1.ne') hq).symm⟩

/-- **The circles of a system form a complete system of the punctured surface.** -/
theorem AlphaSystem.exists_isCompleteSystem (A : AlphaSystem H) :
    ∃ γ : Fin H.alphaCount → Circle → punctured H,
      Sutured.Slides.IsCompleteSystem γ ∧ ∀ j, Subtype.val ∘ γ j = A.2.alpha j := by
  have hpr : ∀ j u, A.2.alpha j u ∈ punctured H := fun j u e =>
    A.puncture_notMem_range j ⟨u, mem_singleton_iff.1 e⟩
  refine ⟨fun j u => ⟨A.2.alpha j u, hpr j u⟩, ⟨fun j => ?_, fun i j hij => ?_, fun x hx hK => ?_⟩,
    fun _ => rfl⟩
  · exact isSmoothEmbedding_val_comp_iff.1 (A.2.circle_spec.1 j).1
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (A.2.circle_spec.2 hij) ⟨u, rfl⟩ ⟨v, congrArg Subtype.val hv⟩
  set V : Set (punctured H) := (⋃ j, range fun u => (⟨A.2.alpha j u, hpr j u⟩ : punctured H))ᶜ
  -- no connected set off the circles through the point comes near the puncture
  have key : ∀ S : Set H.Surface, IsPreconnected S → (x : H.Surface) ∈ S →
      (∀ y ∈ S, y ≠ H.puncture ∧ y ∉ ⋃ j, range (A.2.alpha j)) → H.puncture ∉ closure S := by
    intro S hS hxS hoff hpS
    have hSp : H.puncture ∉ S := fun h => (hoff _ h).1 rfl
    have hpre : IsPreconnected (Subtype.val ⁻¹' S : Set (punctured H)) := by
      refine (Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image).1 ?_
      rwa [image_val_preimage hSp]
    have hsub : (Subtype.val ⁻¹' S : Set (punctured H)) ⊆ connectedComponentIn V x := by
      refine hpre.subset_connectedComponentIn hxS fun v hv hv' => ?_
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hv'
      exact (hoff _ hv).2 (mem_iUnion.2 ⟨j, u, congrArg Subtype.val hu⟩)
    have hc : IsClosed (Subtype.val '' closure (connectedComponentIn V x) : Set H.Surface) :=
      (hK.image continuous_subtype_val).isClosed
    have hS' : S ⊆ Subtype.val '' closure (connectedComponentIn V x) := by
      conv_lhs => rw [← image_val_preimage hSp]
      exact image_mono (hsub.trans subset_closure)
    obtain ⟨w, -, hw⟩ := closure_minimal hS' hc hpS
    exact w.2 hw
  by_cases hxa : ∃ i, (x : H.Surface) ∈ range (A.2.arc i)
  · obtain ⟨i, u, hu⟩ := hxa
    set e : ℝ → Circle := fun t => Circle.exp (2 * π * t)
    have hec : Continuous e := by fun_prop
    have he1 : ∀ t ∈ Ioo (0 : ℝ) 1, e t ≠ 1 := fun t ht h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      have ht' : t = m := by
        have : 2 * π * t = 2 * π * m := by rw [hm]; ring
        exact mul_left_cancel₀ Real.two_pi_pos.ne' this
      rw [ht'] at ht
      have h1 : (0 : ℤ) < m := by exact_mod_cast ht.1
      have h2 : m < 1 := by exact_mod_cast ht.2
      omega
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, e t = u := by
      obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
      refine ⟨Int.fract (θ / (2 * π)), ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_,
        Int.fract_lt_one _⟩, ?_⟩
      · obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 h.symm
        refine x.2 (mem_singleton_iff.2 (hu.symm.trans ?_))
        rw [show Circle.exp θ = 1 from Circle.exp_eq_one.2 ⟨m, by
          rw [hm]; field_simp⟩, (A.2.arc_spec.1 i).2.1]
      · refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩
        rw [Int.fract]
        push_cast
        field_simp
        ring
    refine key ((A.2.arc i ∘ e) '' Ioo 0 1) (isPreconnected_Ioo.image _
      ((A.2.arc_spec.1 i).1.continuous.comp hec).continuousOn) ⟨t, ht, hu⟩ ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨fun h => he1 s hs ((A.2.arc_spec.1 i).1.injective
        (h.trans (A.2.arc_spec.1 i).2.1.symm)), A.arc_notMem_circles i _⟩
    · have h0 : (A.2.arc i ∘ e) 0 = H.puncture := by
        simp [e, (A.2.arc_spec.1 i).2.1]
      rw [← h0]
      exact ((A.2.arc_spec.1 i).1.continuous.comp hec).continuousAt.continuousWithinAt
        |>.mem_closure_image (by rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
  · refine key A.2.pointsᶜ A.2.connected.isPreconnected ?_
      (fun y hy => ⟨fun h => hy ?_, fun h => hy ?_⟩) A.puncture_mem_closure
    · rintro ((h | h) | h)
      · exact x.2 h
      · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        exact hx (mem_iUnion.2 ⟨j, u, Subtype.ext hu⟩)
      · exact hxa (mem_iUnion.1 h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)

/-- Systems with the circles of `γ` and of `δ` in the punctured surface: if `γ` kills `δ` there,
the circles of the first system kill those of the second. -/
theorem isKilledBy_preimage {A B : AlphaSystem H} {γ δ : Fin H.alphaCount → Circle → punctured H}
    (hA : ∀ i, range (A.2.alpha i) = range (Subtype.val ∘ γ i))
    (hB : ∀ i, range (B.2.alpha i) = range (Subtype.val ∘ δ i))
    (h : ∀ j, Sutured.Slides.IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (j : Fin H.alphaCount) :
    Sutured.Slides.IsKilledBy
      (fun i => (Subtype.val ⁻¹' range (A.2.alpha i) : Set ({H.puncture}ᶜ : Set H.Surface)))
      (Subtype.val ⁻¹' range (B.2.alpha j)) := by
  have he : ∀ (η : Fin H.alphaCount → Circle → punctured H) i,
      (Subtype.val ⁻¹' range (Subtype.val ∘ η i) : Set (punctured H)) = range (η i) := fun η i => by
    rw [range_comp, preimage_image_eq _ Subtype.val_injective]
  simp only [hA, hB]
  intro G _ φ hφ hk
  exact (congrArg (Killed φ) (he δ j)).mpr
    (h j G φ hφ fun i => (congrArg (Killed φ) (he γ i)).mp (hk i))

/-- Two transports along one path have the same value. -/
theorem values_eq_of_follows {G : Type} [Group G] {φ : H.Surface → H.Surface → G}
    (hφ : IsLocalCocycle φ) {c : ℝ → H.Surface} (hc : Continuous c) {ν μ : ℝ → G}
    (hν : Follows φ c ν) (hμ : Follows φ c μ) : ν 1 * (ν 0)⁻¹ = μ 1 * (μ 0)⁻¹ :=
  hφ.values_eq_of_homotopy (F := fun q : ℝ × ℝ => c q.2) (hc.comp continuous_snd)
    (x₀ := c 0) (x₁ := c 1) (fun _ => rfl) (fun _ => rfl) hν hμ

/-- **An isotopy of the circles.**  The arcs are carried along. -/
theorem exists_circles_of_isotopy {A' B : AlphaSystem H}
    {γ δ : Fin H.alphaCount → Circle → punctured H} (hγ : Sutured.Slides.IsCompleteSystem γ)
    (hδ : Sutured.Slides.IsCompleteSystem δ) (hi : IsSmoothCircleIsotopy ∅ γ δ)
    (h : HaveSameLower B A') (hB : ∀ i, range (B.2.alpha i) = range (Subtype.val ∘ γ i)) :
    ∃ B' : AlphaSystem H, AlphaJoined B B' ∧ HaveSameLower B' A' ∧
      ∃ ρ : Fin H.alphaCount ≃ Fin H.alphaCount,
        ∀ i, range (B'.2.alpha i) = range (Subtype.val ∘ δ (ρ i)) := by
  obtain ⟨N, hN, Ψ, ρ, hΨ⟩ := exists_ambientIsotopy_of_isotopy hγ.disjoint hδ.disjoint hi
  obtain ⟨B', ha, hc⟩ := exists_alphaSystem_of_isotopy B hN Ψ
  have hr : ∀ i, range (B'.2.alpha i) = range (Subtype.val ∘ δ (ρ i)) := fun i => by
    rw [ha, range_comp, hB, hΨ]
  have hstep : Sutured.Slides.IsSystemStep γ δ := ⟨hγ, hδ, Or.inl hi⟩
  obtain ⟨hk, hk'⟩ := (hstep.comp (Equiv.refl _)).isKilledBy
  refine ⟨B', .single (Or.inl (Or.inl fun V _ => ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞,
    ⟨(SurfaceMatch.refl H).positive, Eventually.of_forall fun _ => rfl, fun _ _ => rfl⟩, N, hN, Ψ,
    fun i => by rw [Diffeomorph.coe_refl, image_id, hc, range_comp], Equiv.refl _,
    fun i => by rw [Diffeomorph.coe_refl, image_id, Equiv.refl_apply, ha, range_comp]⟩)),
    h.of_values ?_ ?_ ?_ ?_, ρ, hr⟩
  · exact isKilledBy_preimage (δ := fun i => δ (ρ i)) hB hr fun i => hk (ρ i)
  · refine isKilledBy_preimage (γ := fun i => δ (ρ i)) hr hB fun i G _ φ hφ hA => ?_
    exact hk' i G φ hφ fun j => ρ.apply_symm_apply j ▸ hA (ρ.symm j)
  · refine fun q s hs => hs.congr fun i => ?_
    filter_upwards [(B.2.arc_spec.1 i).1.continuous.continuousAt.preimage_mem_nhds
      ((B.2.arc_spec.1 i).2.1.symm ▸ hN)] with u hu
    rw [hc]
    exact Ψ.map_eq_self 1 _ hu
  · intro G _ φ hφ _ q s hs ν μ hν hμ
    obtain ⟨e0, e1⟩ := arcRun_ends B q hs
    refine hφ.values_eq_of_homotopy (F := fun w : ℝ × ℝ => Ψ.map w.1 (arcRun B q s w.2))
      (x₀ := H.puncture) (x₁ := H.puncture)
      (Ψ.contMDiff_map.continuous.comp
        (continuous_fst.prodMk ((continuous_arcRun B q s).comp continuous_snd)))
      (fun t => ?_) (fun t => ?_) (by simpa only [Ψ.map_zero] using hν) ?_
    · exact (congrArg (Ψ.map t) e0).trans (Ψ.map_eq_self t _ (mem_of_mem_nhds hN))
    · exact (congrArg (Ψ.map t) e1).trans (Ψ.map_eq_self t _ (mem_of_mem_nhds hN))
    · have : (fun s' => Ψ.map 1 (arcRun B q s s')) = arcRun B' q s := funext fun s' => by
        simp only [arcRun, hc, comp_apply]
      rwa [this]

/-- A circle off the circles of a capping is one of the capped surface. -/
theorem isSmoothEmbedding_incl_comp {n : ℕ} {γ : Fin n → Circle → H.Surface}
    (C : Sutured.Slides.Capping γ) {c : Circle → H.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hd : ∀ u, c u ∉ ⋃ l, range (γ l)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (C.incl ∘ c) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hUo : IsOpen (⋃ l, range (γ l))ᶜ := C.isClosed_circles.isOpen_compl
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (fun u => (C.contMDiffOn_incl.contMDiffAt (hUo.mem_nhds (hd u))).comp u
      hc.contMDiff.contMDiffAt)
    (fun u v h => hc.isEmbedding.injective (C.injOn_incl (hd u) (hd v) h)) fun u => ?_
  rw [mfderiv_comp u ((C.contMDiffOn_incl.contMDiffAt
    (hUo.mem_nhds (hd u))).mdifferentiableAt (by simp))
    (hc.contMDiff.mdifferentiableAt (by simp))]
  exact (C.injective_mfderiv_incl _ (hd u)).comp (hc.isImmersion.injective_mfderiv (by simp) u)

/-- **The arcs leave the pants.**  Before a circle slides, moves which keep the circles and the
lower body clear the pants of the arcs. -/
theorem exists_arcs_off_pants {A' B : AlphaSystem H} (h : HaveSameLower B A') {U : Set ℂ}
    {P : ℂ → H.Surface} (hU : IsOpen U) (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ))
    (hp : H.puncture ∉ P '' Manifold3.discWithHoles 2) {i j : Fin H.alphaCount}
    (hdis : ∀ l, l ≠ i → l ≠ j →
      Disjoint (P '' Manifold3.discWithHoles 2) (range (B.2.alpha l)))
    {c : Circle → H.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hbd : BP.boundaryImages P = {range (B.2.alpha i), range (B.2.alpha j), range c}) :
    ∃ B₁ : AlphaSystem H, AlphaJoined B B₁ ∧ HaveSameLower B₁ A' ∧ B₁.2.alpha = B.2.alpha ∧
      ∀ l, Disjoint (P '' Manifold3.discWithHoles 2) (range (B₁.2.arc l)) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : SecondCountableTopology H.Surface := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  obtain ⟨C⟩ := Sutured.Slides.nonempty_capping (fun l => (B.2.circle_spec.1 l).1) B.2.circle_spec.2
  set Γ : Set H.Surface := ⋃ l, range (B.2.alpha l)
  obtain ⟨hcΓ, g, hgc, hgi, hgs, hgP, hgsub, q₀, hq₀⟩ :=
    C.exists_pantsDisc hU hsub hinj hP hdiff hdis hbd
  set D := g '' closedBall 0 1
  have hcen : ∀ x ∉ Γ, C.incl x ∉ range C.centre := fun x hx => incl_notMem_centres C hx
  have hpD : C.incl H.puncture ∉ D := fun hD => by
    rcases hgsub hD with ⟨x, hx, he⟩ | hq
    · exact hp (C.injOn_incl hx.2 B.puncture_notMem_circles he ▸ hx.1)
    · exact hcen _ B.puncture_notMem_circles hq
  set K : Set C.Surface := ⋃ l, C.incl '' range (B.2.arc l)
  have hK : IsCompact K := isCompact_iUnion fun l =>
    (isCompact_range (B.2.arc_spec.1 l).1.continuous).image_of_continuousOn
      (C.contMDiffOn_incl.continuousOn.mono fun x ⟨s, hs⟩ => hs ▸ B.arc_notMem_circles l s)
  have hKc : Disjoint K (range C.centre) := disjoint_left.2 fun z hz => by
    obtain ⟨l, _, ⟨s, rfl⟩, rfl⟩ := mem_iUnion.1 hz
    exact hcen _ (B.arc_notMem_circles l s)
  set F : Set C.Surface := insert (C.incl H.puncture) (range C.centre \ D)
  have hF : IsClosed F := (((finite_range C.centre).subset sdiff_subset).insert _).isClosed
  obtain ⟨W, hW, hWF, Φ, hΦ⟩ := Sutured.Slides.exists_isotopy_clearing (g := g) ⟨hgc, hgi⟩
    (isSmoothEmbedding_incl_comp C hc fun u => disjoint_left.1 hcΓ (mem_range_self u))
    (hgs.trans (range_comp _ _).symm) hK hq₀ (disjoint_right.1 hKc (mem_range_self q₀)) hF
    (disjoint_left.2 fun z hz hzD => hz.elim (fun e => hpD (e ▸ hzD)) fun h => h.2 hzD)
  have hN : Wᶜ ∈ 𝓝 (C.incl H.puncture) :=
    hW.isClosed.isOpen_compl.mem_nhds (disjoint_right.1 hWF (mem_insert _ _))
  have hΦc : ∀ l, Disjoint (Φ.map 1 '' (C.incl '' range (B.2.arc l))) (range C.centre) :=
    fun l => disjoint_left.2 <| by
      rintro _ ⟨y, hy, rfl⟩ hz
      have hyK : y ∈ K := mem_iUnion.2 ⟨l, hy⟩
      by_cases hzD : Φ.map 1 y ∈ D
      · exact disjoint_left.1 hΦ (mem_image_of_mem _ hyK) hzD
      · have hfix : Φ.map 1 (Φ.map 1 y) = Φ.map 1 y :=
          Φ.map_eq_self 1 _ fun hW' => disjoint_left.1 hWF hW' (mem_insert_of_mem _ ⟨hz, hzD⟩)
        exact disjoint_left.1 hKc hyK ((Φ.map 1).injective hfix ▸ hz)
  obtain ⟨B₁, ha, hc₁⟩ :=
    exists_alphaSystem_of_capped B C hN (Φ.map 1) (fun z hz => Φ.map_eq_self 1 z hz) hΦc
  have hr : ∀ l, Φ.map 1 '' (C.incl '' range (B.2.arc l)) = C.incl '' range (B₁.2.arc l) :=
    fun l => by
      rw [← range_comp, ← range_comp, ← range_comp]
      exact congrArg range (funext fun s => (hc₁ l s).symm)
  have hoff : ∀ l s, B₁.2.arc l s ∉ Γ := fun l s => by
    simpa only [ha] using B₁.arc_notMem_circles l s
  refine ⟨B₁, alphaJoined_of_cappedIsotopy B B₁ ⟨Equiv.refl _, fun l => by simp [ha]⟩ C hN Φ hr,
    h.of_values ?_ ?_ ?_ ?_, ha, fun l => disjoint_right.2 ?_⟩
  · intro l
    rw [ha]
    exact fun G _ φ _ hA => hA l
  · intro l
    rw [ha]
    exact fun G _ φ _ hA => hA l
  · refine fun q s hs => hs.congr fun l => ?_
    have hNl : (fun u => C.incl (B.2.arc l u)) ⁻¹' Wᶜ ∈ 𝓝 (1 : Circle) := by
      refine (ContinuousAt.comp (g := C.incl) (C.contMDiffOn_incl.continuousOn.continuousAt
        (C.isClosed_circles.isOpen_compl.mem_nhds (B.arc_notMem_circles l 1)))
        (B.2.arc_spec.1 l).1.continuous.continuousAt).preimage_mem_nhds ?_
      rwa [show (C.incl ∘ B.2.arc l) 1 = C.incl H.puncture from
        congrArg C.incl (B.2.arc_spec.1 l).2.1]
    filter_upwards [hNl] with u hu
    exact C.injOn_incl (hoff l u) (B.arc_notMem_circles l u)
      ((hc₁ l u).trans (Φ.map_eq_self 1 _ hu))
  · intro G _ φ hφ hA q s hs ν μ hν hμ
    obtain ⟨e0, e1⟩ := arcRun_ends B q hs
    have hcont : Continuous fun t => C.incl (arcRun B q s t) :=
      C.contMDiffOn_incl.continuousOn.comp_continuous (continuous_arcRun B q s)
        fun t => B.arc_notMem_circles _ _
    refine C.values_eq_of_homotopy hφ hA (c := arcRun B q s) (c' := arcRun B₁ q s)
      (fun t => B.arc_notMem_circles _ _) (fun t => hoff _ _)
      (F := fun w => Φ.map w.1 (C.incl (arcRun B q s w.2)))
      (Φ.contMDiff_map.continuous.comp (continuous_fst.prodMk (hcont.comp continuous_snd)))
      (fun t => Φ.map_zero _) (fun t => (hc₁ _ _).symm) (fun t => ?_) (fun t => ?_) hν hμ
    · simp only [e0, Φ.map_eq_self _ _ (mem_of_mem_nhds hN)]
    · simp only [e1, Φ.map_eq_self _ _ (mem_of_mem_nhds hN)]
  · rintro _ ⟨s, rfl⟩ hQ
    refine disjoint_left.1 hΦ ?_ (hgP (mem_image_of_mem C.incl ⟨hQ, hoff l s⟩))
    rw [hc₁]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨l, mem_image_of_mem _ (mem_range_self s)⟩)

/-- **A handleslide of the circles.**  The arcs leave the pants, then the circle slides. -/
theorem exists_circles_of_handleslide {A' B : AlphaSystem H}
    {γ δ : Fin H.alphaCount → Circle → punctured H} (hγ : Sutured.Slides.IsCompleteSystem γ)
    (hδ : Sutured.Slides.IsCompleteSystem δ) (hs : IsSmoothHandleslide ∅ γ δ)
    (h : HaveSameLower B A') (hB : ∀ i, range (B.2.alpha i) = range (Subtype.val ∘ γ i)) :
    ∃ B' : AlphaSystem H, AlphaJoined B B' ∧ HaveSameLower B' A' ∧
      ∃ ρ : Fin H.alphaCount ≃ Fin H.alphaCount,
        ∀ i, range (B'.2.alpha i) = range (Subtype.val ∘ δ (ρ i)) := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have hstep : Sutured.Slides.IsSystemStep γ δ := ⟨hγ, hδ, Or.inr hs⟩
  obtain ⟨ρ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ :=
    isSmoothHandleslide_reindex (δ := B.2.alpha) (δ' := fun l => Subtype.val ∘ δ l)
      (isSmoothHandleslide_val hs) (Equiv.refl _) (Equiv.refl _) hB fun _ => rfl
  set η : Fin H.alphaCount → Circle → H.Surface := fun l => Subtype.val ∘ δ (ρ l)
  have hη : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (η l) := fun l =>
    isSmoothEmbedding_val_comp_iff.2 (hδ.isSmoothEmbedding _)
  have hbd' : BP.boundaryImages P = {range (B.2.alpha i), range (B.2.alpha j), range (η j)} := hbd
  obtain ⟨B₁, hjoin, h₁, ha₁, harcs⟩ := exists_arcs_off_pants h hU hsub hinj hP hdiff
    (disjoint_singleton_right.1 havoid) hdis (hη j) hbd'
  set Q := Manifold3.discWithHoles 2
  have hpQ : H.puncture ∉ P '' Q := disjoint_singleton_right.1 havoid
  have hηQ : range (η j) ⊆ P '' Q :=
    ((BP.pants_image_topology hU hsub hinj hP hdiff).2.2 _
      (show range (η j) ∈ BP.boundaryImages P by simp [hbd'])).1
  have hηp : ∀ l, H.puncture ∉ range (η l) := fun l ⟨u, hu⟩ =>
    (δ (ρ l) u).2 (mem_singleton_iff.2 hu)
  have hηd : Pairwise fun l l' => Disjoint (range (η l)) (range (η l')) := fun l l' hll => by
    simp only [η, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective (hδ.disjoint (ρ.injective.ne hll))
  have harc : ∀ a l, Disjoint (range (B₁.2.arc a)) (range (η l)) := fun a l => by
    rcases eq_or_ne l j with rfl | hlj
    · exact (harcs a).symm.mono_right hηQ
    · rw [show range (η l) = range (B₁.2.alpha l) by rw [ha₁]; exact hl l hlj]
      exact (B₁.2.arc_spec.1 a).2.2.2 l
  -- the new circles do not cut the surface
  set T : Set H.Surface := {H.puncture} ∪ (⋃ l : {l // l ≠ j}, range (B.2.alpha l)) ∪
    ⋃ a, range (B₁.2.arc a)
  have hsplit : ∀ (C : Fin H.alphaCount → Set H.Surface),
      (∀ l, l ≠ j → C l = range (B.2.alpha l)) →
      ({H.puncture} ∪ (⋃ l, C l) ∪ ⋃ a, range (B₁.2.arc a)) = T ∪ C j := fun C hC => by
    ext x
    simp only [T, mem_union, mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ((hx | ⟨l, hx⟩) | hx)
      · exact Or.inl (Or.inl (Or.inl hx))
      · rcases eq_or_ne l j with rfl | hlj
        exacts [Or.inr hx, Or.inl (Or.inl (Or.inr ⟨l, hlj, hC l hlj ▸ hx⟩))]
      · exact Or.inl (Or.inr hx)
    · rintro (((hx | ⟨l, hlj, hx⟩) | hx) | hx)
      exacts [Or.inl (Or.inl hx), Or.inl (Or.inr ⟨l, (hC l hlj).symm ▸ hx⟩), Or.inr hx,
        Or.inl (Or.inr ⟨j, hx⟩)]
  have hTQ : T ∩ P '' Q ⊆ range (B.2.alpha i) := by
    rintro x ⟨(hx | hx) | hx, hxQ⟩
    · exact absurd (mem_singleton_iff.1 hx ▸ hxQ) hpQ
    · obtain ⟨⟨l, hlj⟩, hx⟩ := mem_iUnion.1 hx
      rcases eq_or_ne l i with rfl | hli
      exacts [hx, absurd hx (disjoint_left.1 (hdis l hli hlj) hxQ)]
    · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
      exact absurd hx (disjoint_left.1 (harcs a) hxQ)
  have hT : IsClosed T :=
    (isClosed_singleton.union (isClosed_iUnion_of_finite fun l =>
      (isCompact_range (B.2.circle_spec.1 _).1.isEmbedding.continuous).isClosed)).union
      (isClosed_iUnion_of_finite fun a =>
        (isCompact_range (B₁.2.arc_spec.1 a).1.continuous).isClosed)
  have hconn : IsConnected ({H.puncture} ∪ (⋃ l, range (η l)) ∪ ⋃ a, range (B₁.2.arc a))ᶜ := by
    rw [hsplit (fun l => range (η l)) hl]
    refine ⟨?_, Sutured.Slides.isPreconnected_compl_slide hU hsub hinj hP hdiff hT hbd'
      (fun x hx => Or.inl (Or.inr (mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩))) hTQ ?_⟩
    · obtain ⟨-, -, hbdry⟩ := BP.pants_image_topology hU hsub hinj hP hdiff
      have hjmem : range (η j) ∈ BP.boundaryImages P := by simp [hbd']
      obtain ⟨x, hx⟩ : (interior (P '' Q)).Nonempty := closure_nonempty_iff.1
        ((range_nonempty (η j)).mono (hbdry _ hjmem).2.1)
      have hoff : ∀ a ∈ BP.boundaryImages P, x ∉ a := fun a ha hxa =>
        (mem_closure_iff.1 ((hbdry a ha).2.2 hxa) _ isOpen_interior hx).elim
          fun _ hy => hy.2 (interior_subset hy.1)
      refine ⟨x, ?_⟩
      rintro (hT' | hT')
      · exact hoff _ (show range (B.2.alpha i) ∈ BP.boundaryImages P by simp [hbd'])
          (hTQ ⟨hT', interior_subset hx⟩)
      · exact hoff _ hjmem hT'
    · rw [← hsplit (fun l => range (B.2.alpha l)) fun _ _ => rfl, ← ha₁]
      exact B₁.2.connected.isPreconnected
  obtain ⟨B₂, ha₂, hc₂⟩ := exists_alphaSystem_of_circles B₁ hη hηd hηp harc hconn
  have hslide : IsCircleSlide B₁ B₂ := by
    refine ⟨fun a => by rw [hc₂], Equiv.refl _, i, j, hij, fun l hlj => ?_, U, P, hU, hsub, hinj,
      hP, hdiff, ?_, fun l hli hlj => ?_, ?_⟩
    · rw [ha₁, ha₂, Equiv.refl_apply]
      exact hl l hlj
    · rw [hc₂, disjoint_union_right, disjoint_singleton_right, disjoint_iUnion_right]
      exact ⟨hpQ, harcs⟩
    · rw [ha₁]
      exact hdis l hli hlj
    · rw [ha₁, ha₂, Equiv.refl_apply]
      exact hbd'
  have hB₁ : ∀ l, range (B₁.2.alpha l) = range (Subtype.val ∘ γ l) := fun l => ha₁ ▸ hB l
  have hB₂ : ∀ l, range (B₂.2.alpha l) = range (Subtype.val ∘ δ (ρ l)) := fun l => by rw [ha₂]
  obtain ⟨hk, hk'⟩ := hstep.isKilledBy
  refine ⟨B₂, hjoin.tail (Or.inl (Or.inr (Or.inl hslide))), h₁.of_values ?_ ?_ ?_ ?_, ρ, hB₂⟩
  · exact isKilledBy_preimage (δ := fun l => δ (ρ l)) hB₁ hB₂ fun l => hk (ρ l)
  · refine isKilledBy_preimage (γ := fun l => δ (ρ l)) hB₂ hB₁ fun l G _ φ hφ hA => ?_
    exact hk' l G φ hφ fun m => ρ.apply_symm_apply m ▸ hA (ρ.symm m)
  · exact fun q s hs' => hs'.congr fun a => Eventually.of_forall fun u => by rw [hc₂]
  · intro G _ φ hφ _ q s _ ν μ hν hμ
    have he : arcRun B₂ q s = arcRun B₁ q s := funext fun t => by simp only [arcRun, hc₂]
    exact values_eq_of_follows hφ (continuous_arcRun B₁ q s) hν (he ▸ hμ)

/-- **The circles.**  A system is joined, keeping its lower body, to one with the circles of any
system with the same lower body. -/
theorem exists_alphaJoined_circles (A A' : AlphaSystem H) (h : HaveSameLower A A') :
    ∃ A'' : AlphaSystem H, AlphaJoined A A'' ∧ HaveSameLower A'' A' ∧
      ∃ σ : Fin H.alphaCount ≃ Fin H.alphaCount,
        ∀ i, range (A''.2.alpha i) = range (A'.2.alpha (σ i)) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : SecondCountableTopology H.Surface := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  obtain ⟨γ₀, hγ₀, hγ₀v⟩ := A.exists_isCompleteSystem
  obtain ⟨δ₀, hδ₀, hδ₀v⟩ := A'.exists_isCompleteSystem
  have hrA : ∀ i, (Subtype.val ⁻¹' range (A.2.alpha i) : Set (punctured H)) = range (γ₀ i) :=
    fun i => by rw [← hγ₀v, range_comp, preimage_image_eq _ Subtype.val_injective]
  have hrA' : ∀ i, (Subtype.val ⁻¹' range (A'.2.alpha i) : Set (punctured H)) = range (δ₀ i) :=
    fun i => by rw [← hδ₀v, range_comp, preimage_image_eq _ Subtype.val_injective]
  obtain ⟨σ, hchain⟩ := Sutured.Slides.systemsJoined_of_killed hγ₀ hδ₀
    (fun j G _ φ hφ hk => (congrArg (Killed φ) (hrA' j)).mp
      (h.2.1 j G φ hφ fun i => (congrArg (Killed φ) (hrA i)).mpr (hk i)))
    fun i G _ φ hφ hk => (congrArg (Killed φ) (hrA i)).mp
      (h.1 i G φ hφ fun j => (congrArg (Killed φ) (hrA' j)).mpr (hk j))
  suffices hmain : ∀ γ, Relation.ReflTransGen Sutured.Slides.IsSystemStep γ₀ γ →
      ∃ B : AlphaSystem H, AlphaJoined A B ∧ HaveSameLower B A' ∧
        ∃ ρ : Fin H.alphaCount ≃ Fin H.alphaCount,
          ∀ i, range (B.2.alpha i) = range (Subtype.val ∘ γ (ρ i)) by
    obtain ⟨B, hB, hB', ρ, hρ⟩ := hmain _ hchain
    exact ⟨B, hB, hB', ρ.trans σ, fun i => by
      rw [hρ, comp_apply, hδ₀v, Equiv.trans_apply]⟩
  intro γ hγ
  induction hγ with
  | refl => exact ⟨A, .refl, h, Equiv.refl _, fun i => by rw [Equiv.refl_apply, hγ₀v]⟩
  | @tail γ δ _ hstep ih =>
    obtain ⟨B, hB, hB', ρ, hρ⟩ := ih
    obtain ⟨h₁, h₂, h₃⟩ := hstep.comp ρ
    obtain ⟨B', hj, hl, ρ', hρ'⟩ := h₃.elim (exists_circles_of_isotopy h₁ h₂ · hB' hρ)
      (exists_circles_of_handleslide h₁ h₂ · hB' hρ)
    exact ⟨B', hB.trans hj, hl, ρ'.trans ρ, hρ'⟩

end FloerTheory.BorderedUniqueness

end
