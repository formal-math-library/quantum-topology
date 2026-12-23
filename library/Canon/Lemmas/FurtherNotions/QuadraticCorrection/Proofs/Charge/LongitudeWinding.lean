/-
The winding of the transverse field of a charge along the longitudes of the link.
-/
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.OuterSpace

/-!
# The transverse field along the longitudes

Let a manifold be obtained by surgery on a framed link, and let `v` be a field with a transverse
field `w` of a charge.  Read in space, let `v` be joined outside some tubes of the link with a
field without zeros of the whole of space.  A second vector independent of the latter moves along,
and `w` winds about it.  Round the components of the link the windings are odd, round the zeros of
`w` they are one, so along a longitude the winding is the charge up to odd multiples of the
linking numbers.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_odd_hasLogShift_longitude`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter Canon

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink} {C : Canon.Link}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **The winding of the transverse field along a longitude.** -/
theorem exists_odd_hasLogShift_longitude (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hF : F.toLink.HasTubeFramings τ F.framingNumber) (hc : F.toLink.IsChargeField τ ψ σ v w C)
    (hk : ∀ i j, AreDisjointLoops (C.curve j) (F.curve i)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {P Q : C(E3, E3)} (hPQ : ∀ x, LinearIndependent ℝ ![P x, Q x])
    {A B : C(unitInterval × ↥(outerSpace τ r), E3)}
    (hAB : ∀ p, LinearIndependent ℝ ![A p, B p])
    (h0 : ∀ x : outerSpace τ r, A (0, x) = P x ∧ B (0, x) = Q x)
    (h1 : ∀ x : outerSpace τ r, A (1, x) = pullVector (ψ ∘ toSphereThree) (fun q => v q) x) :
    ∃ d : Fin F.numComponents → ℤ, (∀ i, Odd (d i)) ∧
      ∀ (l : Fin F.numComponents) (hl : ∀ t, τ l (t, (r : ℂ)) ∈ outerSpace τ r),
        HasLogShift (fun t => acrossCoord
          (pullVector (ψ ∘ toSphereThree) (fun q => v q) (τ l (t, (r : ℂ))))
          (B (1, ⟨_, hl t⟩)) (pullVector (ψ ∘ toSphereThree) w (τ l (t, (r : ℂ)))))
          (F.toLink.locusCharge C hk l + ∑ i, F.linkingMatrix l i * d i) := by
  classical
  have hτ := g.tubes
  set V : E3 → E3 := pullVector (ψ ∘ toSphereThree) fun q => v q with hV
  set W : E3 → E3 := pullVector (ψ ∘ toSphereThree) w with hW
  have hVc : ∀ {x}, x ∉ F.toLink.image → ContinuousAt V x := fun hx =>
    continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior hx) v.continuous_toFun
  have hWc : ∀ {x}, x ∉ F.toLink.image → ContinuousAt W x := fun hx =>
    continuousAt_pullVector (g.isLocalDiffeomorphAt_exterior hx) hc.1
  have hVW : ∀ {x}, x ∉ F.toLink.image → x ∉ C.image → LinearIndependent ℝ ![V x, W x] :=
    fun hx hxC => hc.linearIndependent_pullVector g hx hxC
  have hout : ∀ {x}, x ∈ outerSpace τ r → x ∉ F.toLink.image := fun hx =>
    outerSpace_subset_complement hτ hr hx
  -- the second vector as a function of space
  let B₁ : E3 → E3 := fun x => if h : x ∈ outerSpace τ r then B (1, ⟨x, h⟩) else 0
  have hB₁ : ∀ x : outerSpace τ r, B₁ x = B (1, x) := fun x => dif_pos x.2
  have hB₁c : ContinuousOn B₁ (outerSpace τ r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (B.continuous.comp (continuous_const.prodMk continuous_id)).congr fun x => (hB₁ x).symm
  have hVB : ∀ x ∈ outerSpace τ r, LinearIndependent ℝ ![V x, B₁ x] := fun x hx => by
    have h := hAB (1, ⟨x, hx⟩)
    rwa [h1 ⟨x, hx⟩, ← hB₁ ⟨x, hx⟩] at h
  -- the winding on the homology of the complement
  obtain ⟨R, hR, hRid, hRr⟩ := exists_outerRetraction hτ hr
  let Z := F.toLink.withLocus C hc.2.2.2.1
  have hZm : ∀ {x}, x ∈ Z.complement ↔ x ∉ F.toLink.image ∧ x ∉ C.image := fun {x} => by
    rw [Canon.Link.complement, mem_compl_iff, Link.mem_image_withLocus, not_or]
  have hRC : ∀ (x : F.toLink.complement), x.1 ∉ C.image → R x ∉ C.image := fun x hx h => by
    by_cases e : R x = x.1
    · exact hx (e ▸ h)
    · obtain ⟨i, p, hp, ep⟩ := hRr x e
      rw [ep] at h
      exact hc.apply_notMem_locus g _ (norm_pos_iff.1 (hp ▸ hr)) (hp.trans_lt hr1) h
  let ι : C(↥Z.complement, ↥F.toLink.complement) :=
    ⟨fun x => ⟨x, (hZm.1 x.2).1⟩, continuous_subtype_val.subtype_mk _⟩
  let f₀ : E3 → ℂ := fun x => acrossCoord (V x) (B₁ x) (W x)
  have hf₀ : ContinuousOn f₀ (outerSpace τ r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_acrossCoord
      (continuous_iff_continuousAt.2 fun x => (hVc (hout x.2)).comp continuousAt_subtype_val)
      (continuousOn_iff_continuous_domRestrict.1 hB₁c)
      (continuous_iff_continuousAt.2 fun x => (hWc (hout x.2)).comp continuousAt_subtype_val)
  let f : C(↥Z.complement, ℂ) := ⟨fun x => f₀ (R (ι x)),
    hf₀.comp_continuous (R.continuous.comp ι.continuous) fun x => hR _⟩
  have hf : ∀ x, f x ≠ 0 := fun x => acrossCoord_ne_zero (hVB _ (hR _))
    (hVW (hout (hR _)) (hRC _ (hZm.1 x.2).2))
  have hfx : ∀ x : Z.complement, x.1 ∈ outerSpace τ r → f x = f₀ x := fun x hx =>
    congrArg f₀ (hRid (ι x) hx)
  obtain ⟨k, hkχ⟩ := Z.exists_eq_sum_linkingNumber_smul (planarWindingHom f hf)
  obtain ⟨κ, hκ⟩ := hc.exists_frameParity_eq g
  have hκ1 : ∀ m, κ m = 1 := fun m => by
    have hs : tubeSign (τ m) ≠ 0 := by
      rcases (hτ.tubeSign_mul_tripleProduct_pos m (0, 0)).1 with h | h <;> simp [h]
    obtain ⟨c, γ, hL, hC, hcγ, hodd, hlL, hlC⟩ := hc.exists_tube_meridian g hs
    have e := (hκ c γ hL hC hcγ).symm.trans hodd
    simpa [hlL, hlC] using e
  have hfγ : ∀ {γ : ℝ → E3}, Continuous γ → (∀ t, γ t ∈ outerSpace τ r) →
      Continuous fun t => f₀ (γ t) := fun hγ h => hf₀.comp_continuous hγ h
  have hlk : ∀ {γ c c' : ℝ → E3} (h : AreDisjointLoops γ c) (h' : AreDisjointLoops γ c'),
      c = c' → Canon.linkingNumber h = Canon.linkingNumber h' := by
    rintro γ c _ h h' rfl
    rfl
  -- the winding on a loop outside the tubes and off the zeros
  have hval : ∀ {γ : ℝ → E3}, ContDiff ℝ 1 γ → Periodic γ 1 → (∀ t, γ t ∈ outerSpace τ r) →
      (∀ t, γ t ∉ C.image) → ∀ (hL : ∀ i, AreDisjointLoops γ (F.curve i))
      (hC : ∀ j, AreDisjointLoops γ (C.curve j)), ∃ m : ℤ, HasLogShift (fun t => f₀ (γ t)) m ∧
        m = ∑ i, Canon.linkingNumber (hL i) * k (Fin.castAdd C.numComponents i) +
          ∑ j, Canon.linkingNumber (hC j) * k (Fin.natAdd F.toLink.numComponents j) ∧
        (m : ZMod 2) = ∑ i, (Canon.linkingNumber (hL i) : ZMod 2) +
          ∑ j, (Canon.linkingNumber (hC j) : ZMod 2) := by
    intro γ hs hper hmem hmC hL hC
    obtain ⟨c, hct⟩ := exists_circleLoop (S := Z.complement) hs.continuous hper fun t =>
      hZm.2 ⟨hout (hmem t), hmC t⟩
    have hcm : ∀ z, (c z : E3) ∈ outerSpace τ r := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      rw [hct]
      exact hmem t
    obtain ⟨m, hm⟩ := exists_hasLogShift (f := fun t => f₀ (γ t)) (hfγ hs.continuous hmem)
      (fun t => by simp only [hper t]) fun t => acrossCoord_ne_zero (hVB _ (hmem t))
        (hVW (hout (hmem t)) (hmC t))
    refine ⟨m, hm, ?_, ?_⟩
    · have hγ : ∀ i, AreDisjointLoops γ ((F.toLink.withLocus C hc.2.2.2.1).curve i) :=
        Fin.addCases (fun i => by rw [Link.withLocus_curve_castAdd]; exact hL i) fun j => by
          rw [Link.withLocus_curve_natAdd]; exact hC j
      have h := hkχ c γ hγ hct
      rw [planarWindingHom_loopHomologyClass hf (k := m) (by
        simpa only [hfx _ (hcm _), hct] using hm)] at h
      rw [h]
      exact (Fin.sum_univ_add _).trans (congrArg₂ _
        (Finset.sum_congr rfl fun i _ => congrArg (· * _)
          (hlk _ _ (Link.withLocus_curve_castAdd hc.2.2.2.1 i)))
        (Finset.sum_congr rfl fun j _ => congrArg (· * _)
          (hlk _ _ (Link.withLocus_curve_natAdd hc.2.2.2.1 j))))
    · have h := hκ c γ hL hC hct
      simp only [hκ1, one_mul] at h
      rw [← h, Link.IsChargeField.frame, frameParity_loopHomologyClass]
      let Bc : C(Circle, E3) := ⟨fun z => B₁ (c z),
        hB₁c.comp_continuous (continuous_subtype_val.comp c.continuous) hcm⟩
      let Vc : C(Circle, E3) := ⟨fun z => V (c z), continuous_iff_continuousAt.2 fun z =>
        (hVc (hout (hcm z))).comp (f := fun z => (c z : E3))
          (continuous_subtype_val.comp c.continuous).continuousAt⟩
      have hVBc : ∀ z, LinearIndependent ℝ ![Vc z, Bc z] := fun z => hVB _ (hcm z)
      refine Eq.symm ((frameParity_eq_add_winding Vc Bc _ hVBc _ (k := m) ?_).trans ?_)
      · refine cast (congrArg (fun f => HasLogShift f m) (funext fun t => ?_)) hm
        rw [← hct]
        rfl
      · rw [add_eq_right]
        let c' : C(Circle, E3) := ⟨fun z => c z, continuous_subtype_val.comp c.continuous⟩
        let q : C(unitInterval × Circle, unitInterval × ↥(outerSpace τ r)) :=
          ⟨fun p => (p.1, ⟨c p.2, hcm p.2⟩), continuous_fst.prodMk
            ((continuous_subtype_val.comp (c.continuous.comp continuous_snd)).subtype_mk _)⟩
        obtain ⟨y, hy⟩ := ((id_nullhomotopic E3).comp_left c').comp_right (spacePairMap P Q hPQ)
        refine (frameParity_eq_of_family (A.comp q) (B.comp q) (fun p => hAB _) (P.comp c')
          (Q.comp c') Vc Bc (fun z => hPQ _) hVBc (fun z => h0 ⟨_, hcm z⟩)
          fun z => ⟨h1 ⟨_, hcm z⟩, (hB₁ ⟨_, hcm z⟩).symm⟩).symm.trans ?_
        rw [← map_zero SpinBall.parity, ← loopHomologyClass_eq_zero_of_homotopic_const hy]
        rfl
  -- round a circle of zeros the winding is one
  have hone : ∀ j, k (Fin.natAdd F.toLink.numComponents j) = 1 := fun j => by
    let i : Fin Z.numComponents := Fin.natAdd F.toLink.numComponents j
    obtain ⟨x, D, hxc, hx0, hxD, hpos, -, hμ⟩ := Z.exists_meridian_disc i
    rw [show Z.curve i = C.curve j from Link.withLocus_curve_natAdd hc.2.2.2.1 j] at hx0 hpos
    obtain ⟨v₀, W₀, hv₀, hW₀, hWd, hWpos⟩ := hc.2.2.2.2.2.2 j 0
    have hp0 := hc.2.2.2.1 j 0
    have hV0 : V (C.curve j 0) = v₀ :=
      pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hp0) hv₀
    have hWe : W =ᶠ[𝓝 (C.curve j 0)] W₀ := by
      filter_upwards [hW₀, F.toLink.isCompact_image.isClosed.isOpen_compl.mem_nhds hp0]
          with y hy hyL
      exact pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hyL) hy
    have hW0 : W (C.curve j 0) = 0 :=
      pullVector_eq_of_differential (g.isLocalDiffeomorphAt_exterior hp0) (by
        rw [map_zero]; exact (hc.2.2.2.2.1 j 0).symm)
    have hU : x ⁻¹' outerSpace τ r ∈ 𝓝 0 := hxc.continuousAt.preimage_mem_nhds <| by
      rw [hx0]
      refine outerSpace_mem_nhds hτ fun m p hp e => ?_
      have hC : τ m (p.1, p.2) ∈ C.image := mem_iUnion.2 ⟨j, 0, e.symm⟩
      rcases eq_or_ne p.2 0 with h | h
      · rw [h, hτ.core] at hC
        obtain ⟨j', u, hu⟩ := mem_iUnion.1 hC
        exact hc.2.2.2.1 j' u (hu ▸ mem_iUnion.2 ⟨m, p.1, rfl⟩)
      · exact hc.apply_notMem_locus g p.1 h (hp.trans_lt hr1) hC
    have hev := eventually_hasLogShift_acrossCoord (a := fun z => V (x z))
      (c := fun z => B₁ (x z)) (b := fun z => W (x z))
      (D := (fderiv ℝ W₀ (C.curve j 0)).comp D) hU
      (fun z hz => ((hVc (hout hz)).comp hxc.continuousAt).continuousWithinAt)
      (hB₁c.comp hxc.continuousOn fun z hz => hz)
      (fun z hz => ((hWc (hout hz)).comp hxc.continuousAt).continuousWithinAt)
      ((hx0.symm ▸ hWd.hasFDerivAt.congr_of_eventuallyEq hWe :
        HasFDerivAt W (fderiv ℝ W₀ (C.curve j 0)) (x 0)).comp 0 hxD)
      (by simp only [hx0, hW0]) (hVB _ (mem_preimage.1 (mem_of_mem_nhds hU))) (by
        simp only [hx0, hV0]
        exact hWpos _ _ hpos)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨s, hs, hs0, hsε⟩ := (hev.and (Ioo_mem_nhdsGT hε)).exists
    obtain ⟨μ, hμ, hμt⟩ := hμ s hs0
    have hd := Z.areDisjointLoops_of_isMeridianLoop hμ
    have hin : ∀ t, x ((s : ℂ) * unitPoint t) ∈ outerSpace τ r := fun t => hεU <| by
      rw [mem_ball_zero_iff, norm_mul, norm_unitPoint, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
      exact hsε
    have h := (planarWindingHom_loopHomologyClass hf (c := μ) (k := 1) (by
      refine cast (congrArg (fun f => HasLogShift f 1) (funext fun t => ?_)) hs
      rw [hfx _ (by rw [hμt]; exact hin t), hμt])).symm.trans (hkχ μ _ hd fun t => rfl)
    refine (h.trans ((Finset.sum_eq_single i (fun l _ hl => ?_) fun h =>
      absurd (Finset.mem_univ _) h).trans ?_)).symm
    · rw [Z.linkingNumber_isMeridianLoop hμ l (hd l), if_neg hl, zero_smul]
    · rw [Z.linkingNumber_isMeridianLoop hμ i (hd i), if_pos rfl, one_smul]
  simp only [hone, mul_one] at hval
  refine ⟨fun i => k (Fin.castAdd C.numComponents i), fun i => ?_, fun l hl => ?_⟩
  · -- round a component of the link the winding is odd
    have hδ : 0 < √2 * r := by positivity
    obtain ⟨μ, hμ, hμt⟩ := (hτ.shrink (δ := fun _ => √2 * r) fun _ => hδ).exists_circle_meridian i
    have hL := F.toLink.areDisjointLoops_of_isMeridianLoop hμ
    have hp : ∀ t : ℝ, ∃ z : ℂ, ‖z‖ = r ∧ (μ (Circle.exp (2 * π * t)) : E3) = τ i (0, z) :=
      fun t => ⟨_, by
        rw [squeeze_unitPoint hδ, norm_mul, norm_unitPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        field_simp, hμt t⟩
    have hmC : ∀ t : ℝ, (μ (Circle.exp (2 * π * t)) : E3) ∉ C.image := fun t => by
      obtain ⟨z, hz, e⟩ := hp t
      rw [e]
      exact hc.apply_notMem_locus g 0 (norm_pos_iff.1 (hz ▸ hr)) (hz.trans_lt hr1)
    obtain ⟨m, -, e1, e2⟩ := hval (hL i).contDiff_left (hL i).periodic_left (fun t => by
      obtain ⟨z, hz, e⟩ := hp t
      exact mem_of_eq_of_mem e (apply_mem_outerSpace hτ hz.ge)) hmC hL fun j =>
        ⟨(hL i).contDiff_left, (C.smooth j).of_le (by simp), (hL i).periodic_left, C.periodic j,
          fun s t e => hmC s (mem_iUnion.2 ⟨j, t, e.symm⟩)⟩
    rw [e1] at e2
    push_cast at e2
    have e := add_right_cancel e2
    simp only [fun j => F.toLink.linkingNumber_isMeridianLoop hμ j (hL j), Int.cast_ite,
      Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    exact ZMod.intCast_eq_one_iff_odd.1 e
  · -- the linking numbers of a longitude
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hn : ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * r‖ < 1 := fun s hs => by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.1,
        Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_left hr.le hs.2).trans_lt hr1
    have hoff : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, τ l (t, (s : ℂ) * r) ∉ C.image := fun t s hs h => by
      rcases eq_or_ne ((s : ℂ) * r) 0 with h0 | h0
      · rw [h0, hτ.core] at h
        obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
        exact hc.2.2.2.1 j u (hu ▸ mem_iUnion.2 ⟨l, t, rfl⟩)
      · exact hc.apply_notMem_locus g t h0 (hn s hs) h
    have hγs : ContDiff ℝ 1 fun t => τ l (t, (r : ℂ)) :=
      ((hτ.smooth l).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hγp : Periodic (fun t => τ l (t, (r : ℂ))) 1 := fun t => hτ.periodic l t _
    have hγC : ∀ t, τ l (t, (r : ℂ)) ∉ C.image := fun t => by
      simpa using hoff t 1 ⟨zero_le_one, le_rfl⟩
    have hL : ∀ i, AreDisjointLoops (F.curve i) fun t => τ l (t, (r : ℂ)) := fun i =>
      ⟨(F.smooth i).of_le (by simp), hγs, F.periodic i, hγp, fun s t e =>
        hτ.apply_notMem_image t hr0 (mem_iUnion.2 ⟨i, s, e⟩)⟩
    have hC : ∀ j, AreDisjointLoops (C.curve j) fun t => τ l (t, (r : ℂ)) := fun j =>
      ⟨(C.smooth j).of_le (by simp), hγs, C.periodic j, hγp, fun s t e =>
        hγC t (mem_iUnion.2 ⟨j, s, e⟩)⟩
    obtain ⟨m, hm, e, -⟩ := hval hγs hγp hl hγC (fun i => (hL i).symm) fun j => (hC j).symm
    have eL : ∀ i, Canon.linkingNumber (hL i).symm = F.linkingMatrix l i := fun i => by
      rw [linkingNumber_comm (hL i), F.linkingNumber_longitude_of_pos hF l i hr]
    have eC : ∀ j, Canon.linkingNumber (hC j).symm = Canon.linkingNumber (hk l j) := fun j => by
      rw [linkingNumber_comm (hC j), Link.linkingNumber_longitude_eq_of_thin hτ hoff (hk l j)]
    simp only [eL, eC] at e
    rw [Link.locusCharge, add_comm, ← e]
    refine cast (congrArg (fun f => HasLogShift f m) (funext fun t => ?_)) hm
    simp only [f₀, hB₁ ⟨_, hl t⟩]

end FurtherNotions.QuadraticCorrection

end
