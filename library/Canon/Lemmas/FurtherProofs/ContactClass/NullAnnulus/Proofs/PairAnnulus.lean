/-
The annulus between two new binding circles and the old binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.PositiveTriple
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPage

/-!
# The annulus about two new binding circles

In an open book with two more binding circles about a point of the binding, a flat annulus in the
page separates the new circles from the old binding.  It is a twist annulus: it is positive, and
each of the two parts of the page reaches the binding.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.isTwistAnnulus`: the annulus.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

open Module in
/-- A basis that is a positive triple has the orientation of the manifold. -/
theorem IsPositiveTriple.orientation_eq {x : M}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (h : IsPositiveTriple o x (b (finCongr finrank_euclideanSpace_fin.symm 0))
      (b (finCongr finrank_euclideanSpace_fin.symm 1))
      (b (finCongr finrank_euclideanSpace_fin.symm 2))) : b.orientation = o.toFun x := by
  obtain ⟨b', hb', hpos⟩ := h
  rw [← hb', eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  refine lt_of_lt_of_eq hpos (congrArg b'.det (funext fun i => ?_))
  fin_cases i <;> rfl

namespace IsTurnedBook

variable (hT : IsTurnedBook o T ρ H)

include hT

/-- The negative real points of the discs of a tube lie in the page. -/
theorem tube_mem_openPage (i : Fin n) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    T i (t, ((-r : ℝ) : ℂ)) ∈ openPage L ρ := by
  have h0 : ((-r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (neg_ne_zero.2 hr.ne')
  refine ⟨?_, fun hm => ?_⟩
  · rw [mem_ofPred_eq, hT.angle_tube i t _ h0, Complex.norm_real, norm_neg,
      Real.norm_of_nonneg hr.le, Complex.ofReal_neg, neg_div,
      div_self (Complex.ofReal_ne_zero.2 hr.ne')]
  · obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
    rw [← T.core] at hs
    exact h0 (T.injective hs).2.1.symm

end IsTurnedBook

omit [IsManifold (𝓡 3) ∞ M] in
/-- A set that contains a radius of a disc of the tube reaches the binding. -/
theorem mem_closure_of_tube {Z : Set M} (i : Fin n) (t : ℝ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), T i (t, ((-r : ℝ) : ℂ)) ∈ Z) : L i t ∈ closure Z := by
  have h1 : Continuous fun r : ℝ => T i (t, ((-r : ℝ) : ℂ)) := (T.continuous i).comp (by fun_prop)
  have h2 := h1.tendsto 0
  rw [neg_zero, Complex.ofReal_zero, T.core] at h2
  exact mem_closure_of_tendsto (h2.mono_left nhdsWithin_le_nhds) h

namespace IsPairBook

variable (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b) (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ)
  (hσ1 : 76 * σ ≤ 1)

include h hT

/-- Away from the new circles the angle turns with the disc coordinate of the tube. -/
theorem im_mfderiv_angle [T2Space M] {p : ℝ × ℂ} (hp : p.2 ≠ 0) (hp0 : p.2.im = 0)
    (h5 : T j p ∉ roundImage T j t₀ σ (Metric.closedBall 0 5)) (v : ℝ × ℂ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' (T j p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p v)).im =
      ‖p.2‖⁻¹ * v.2.im := by
  have hnot : T j p ∉ ⋃ i, range (L' i) := fun hm => by
    rcases h.mem_binding_iff.1 hm with hL | ⟨ζ, θ, hζ, hx⟩
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hL
      rw [← T.core] at ht
      exact hp (T.injective ht).2.1.symm
    · exact h5 ⟨ζ, by rcases hζ with rfl | rfl <;> simp, θ, hx⟩
  have hρ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ' (T j p) :=
    (h.isTurnedBook.contMDiffAt_angle _ hnot).mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p :=
    (T.contMDiff_self j).mdifferentiable (by simp) p
  have h1 := mfderiv_comp_apply p hρ hTd v
  have hC := (isCompact_roundImage T j t₀ σ
    (isCompact_closedBall 0 5)).isClosed.isOpen_compl.preimage (T.continuous j)
  have h2 : (fun q : ℝ × ℂ => q.2.im * ‖q.2‖⁻¹) =ᶠ[𝓝 p] fun q => (ρ' (T j q)).im := by
    filter_upwards [hC.mem_nhds h5, (isOpen_ne.preimage continuous_snd).mem_nhds hp] with q hq hq0
    rw [h.angle_eq _ fun ζ θ h3 h4 => hq ⟨ζ, mem_closedBall_zero_iff.2 h3, θ, h4⟩,
      hT.angle_tube j q.1 q.2 hq0, Complex.div_ofReal_im, div_eq_mul_inv]
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => q.2.im * ‖q.2‖⁻¹) _ p :=
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt).mul
      (((differentiableAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).norm ℝ hp).inv
        (norm_ne_zero_iff.2 hp)).hasFDerivAt
  have h4 : HasFDerivAt (fun q : ℝ × ℂ => (ρ' (T j q)).im)
      (Complex.imCLM.comp (fderiv ℝ (ρ' ∘ T j) p)) p :=
    Complex.imCLM.hasFDerivAt.comp p (hρ.comp p hTd).differentiableAt.hasFDerivAt
  have h6 := DFunLike.congr_fun (h4.unique (h3.congr_of_eventuallyEq h2.symm)) v
  rw [mfderiv_eq_fderiv] at h1
  refine (congrArg Complex.im h1.symm).trans (h6.trans ?_)
  simp [hp0]

include hσ hσ1

/-- The pieces of the new page less a circle about the new circles reach the binding. -/
theorem nonempty_closure_inter [T2Space M] (hP : IsPreconnected (openPage L ρ)) {q : M}
    (hq : q ∈ openPage L' ρ' \ (fun ζ => roundMap T j t₀ σ ζ π) '' Metric.sphere 0 15) :
    (closure (connectedComponentIn (openPage L' ρ' \
      (fun ζ => roundMap T j t₀ σ ζ π) '' Metric.sphere 0 15) q) ∩ ⋃ i, range (L' i)).Nonempty := by
  set f : ℂ → M := fun ζ => roundMap T j t₀ σ ζ π
  have key : ∀ Z : Set M, IsPreconnected Z → Z ⊆ openPage L' ρ' \ f '' Metric.sphere 0 15 → q ∈ Z →
      (∃ i t, L' i t ∈ closure Z) → (closure (connectedComponentIn
        (openPage L' ρ' \ f '' Metric.sphere 0 15) q) ∩ ⋃ i, range (L' i)).Nonempty :=
    fun Z hZ hZC hqZ ⟨i, t, hx⟩ => ⟨L' i t, closure_mono
      (hZ.subset_connectedComponentIn hqZ hZC) hx, mem_iUnion.2 ⟨i, t, rfl⟩⟩
  by_cases hin : q ∈ roundImage T j t₀ σ (Metric.ball 0 15)
  · -- the piece about the new circles
    refine key _ (h.isPreconnected_disc hT hσ hσ1 (r := 15) (by norm_num)) ?_ ⟨hin, hq.1⟩
      ⟨a, 0, mem_closure_of_tube (T := T') a 0 ?_⟩
    · rintro _ ⟨⟨ζ, hζ, θ, rfl⟩, hx⟩
      refine ⟨hx, fun ⟨ζ', hζ', he⟩ => ?_⟩
      rw [mem_ball_zero_iff] at hζ
      rw [mem_sphere_zero_iff_norm] at hζ'
      have h1 := bounds_of_norm_le (ζ := ζ) (by linarith)
      have h2 := bounds_of_norm_le (ζ := ζ') (by linarith)
      rw [(eq_of_roundMap_eq hσ hσ1 he h2.1 h2.2.le h1.1 h1.2.le).1] at hζ'
      exact hζ.ne hζ'
    · obtain ⟨κ, hκ, hT'⟩ := h.tube_left
      filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      refine ⟨⟨_, ?_, _, (hT' 0 ((-r : ℝ) : ℂ) ?_).symm⟩, h.isTurnedBook.tube_mem_openPage a 0 hr.1⟩
      · rw [mem_ball_zero_iff, show (κ : ℂ) * ((-r : ℝ) : ℂ) * Complex.exp (-(0 : ℝ) * Complex.I) =
          ((κ * r : ℝ) : ℂ) * Complex.exp (π * Complex.I) by simp]
        exact (norm_pairPoint_le (mul_pos hκ hr.1).le le_rfl (by norm_num)).trans_lt (by norm_num)
      · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hr.1.le]
        exact hr.2.le
  · -- the other piece
    have hsub : roundImage T j t₀ σ (Metric.closedBall 0 5) ⊆
        roundImage T j t₀ σ (Metric.closedBall 0 15) :=
      fun _ ⟨ζ, hζ, h1⟩ => ⟨ζ, Metric.closedBall_subset_closedBall (by norm_num) hζ, h1⟩
    have hq' : q ∉ roundImage T j t₀ σ (Metric.closedBall 0 15) := by
      rintro ⟨ζ, hζ, θ, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hζ).lt_or_eq with h1 | h1
      · exact hin ⟨ζ, mem_ball_zero_iff.2 h1, θ, rfl⟩
      · have h2 : 9 / 2 ≤ ‖ζ‖ := by linarith
        have h3 : pairFunction ζ ≠ 0 := (pairFunction_of_le h2).trans_ne
          (Complex.ofReal_ne_zero.2 (by nlinarith))
        have h4 := bounds_of_norm_le (ζ := ζ) (by linarith)
        exact hq.2 ⟨ζ, mem_sphere_zero_iff_norm.2 h1, (pagePoint_of_le h2).symm.trans
          (roundMap_eq_pagePoint h3
            ((h.roundMap_mem_openPage_iff hT hσ hσ1 h4.1 h4.2 h3).1 hq.1)).symm⟩
    have hZ := hT.isPreconnected_sdiff_disc (j := j) (t₀ := t₀) (C := ∅) hσ hσ1
      (by norm_num : (0 : ℝ) ≤ 15) (by norm_num) (empty_disjoint _) (by rwa [sdiff_empty])
    rw [sdiff_empty] at hZ
    refine key _ hZ (fun x hx => ⟨(h.mem_openPage_iff fun h1 => hx.2 (hsub h1)).2 hx.1,
      fun ⟨ζ, hζ, he⟩ => hx.2 ⟨ζ, Metric.sphere_subset_closedBall hζ, π, he⟩⟩)
      ⟨(h.mem_openPage_iff fun h1 => hq' (hsub h1)).1 hq.1, hq'⟩ ⟨e j, t₀, ?_⟩
    rw [h.apply_old]
    refine mem_closure_of_tube (T := T) j t₀ ?_
    filter_upwards [Ioo_mem_nhdsGT hσ] with r hr
    refine ⟨hT.tube_mem_openPage j t₀ hr.1, fun ⟨ζ, hζ, θ, he⟩ => ?_⟩
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm ζ).trans (mem_closedBall_zero_iff.1 hζ))).1
    have h1 := congrArg norm (T.injective he).2.1
    rw [norm_mul_exp (by nlinarith), Complex.norm_real, norm_neg, Real.norm_of_nonneg hr.1.le] at h1
    nlinarith [hr.2]

/-- **The annulus** about the new circles. -/
theorem isTwistAnnulus [T2Space M] (hP : IsPreconnected (openPage L ρ)) :
    IsTwistAnnulus o L' ρ' fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π := by
  let g : ℂ → ℝ × ℂ := fun z => (t₀ + 10 * σ * z.im, ((10 * σ * z.re - 40 * σ : ℝ) : ℂ))
  let D : ℂ →L[ℝ] ℝ × ℂ := ((10 * σ) • Complex.imCLM).prod
    (Complex.ofRealCLM.comp ((10 * σ) • Complex.reCLM))
  have hg : ∀ z, HasFDerivAt g D z := fun z =>
    (((Complex.imCLM.hasFDerivAt (x := z)).const_mul (10 * σ)).const_add t₀).prodMk
      (Complex.ofRealCLM.hasFDerivAt.comp z
        (((Complex.reCLM.hasFDerivAt (x := z)).const_mul (10 * σ)).sub_const (40 * σ)))
  have hA : ∀ z, roundMap T j t₀ σ (-10 * Complex.I * z) π = T j (g z) := fun z => by
    rw [roundMap, Complex.exp_pi_mul_I]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [g]
      ring
    · simp [g]
      ring
  have hgs : ContDiff ℝ ∞ g := by
    refine ContDiff.prodMk (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff))
      (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub
        contDiff_const))
  have hTs := T.contMDiff_self j
  have hmf : ∀ z v, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (T j ∘ g) z v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (g z) (D v) := fun z v => by
    have h1 := mfderiv_comp_apply z (g := T j) (f := g) (hTs.mdifferentiable (by simp) _)
      (hg z).differentiableAt.mdifferentiableAt v
    rwa [mfderiv_eq_fderiv, (hg z).fderiv] at h1
  have hD : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have h3 : 10 * σ * v.im = 0 := h1
    have h4 : 10 * σ * v.re = 0 := Complex.ofReal_eq_zero.1 h2
    exact Complex.ext (by simpa [hσ.ne'] using h4) (by simpa [hσ.ne'] using h3)
  have hn : ∀ z : ℂ, ‖-10 * Complex.I * z‖ = 10 * ‖z‖ := fun z => by simp
  have hb : ∀ z : ℂ, ‖z‖ < 3 → |(-10 * Complex.I * z).re| ≤ 36 ∧ -40 < (-10 * Complex.I * z).im :=
    fun z hz => by
      have h1 := hn z
      exact ⟨(Complex.abs_re_le_norm _).trans (by linarith),
        by linarith [(abs_le.1 (Complex.abs_im_le_norm (-10 * Complex.I * z))).1]⟩
  have hmem : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 → T j (g z) ∈ openPage L' ρ' := fun z hz hz' => by
    have h1 : 9 / 2 ≤ ‖-10 * Complex.I * z‖ := by linarith [hn z]
    rw [← hA, ← pagePoint_of_le h1]
    exact h.pagePoint_mem hT hσ hσ1 (hb z hz').1 (hb z hz').2
      ((pairFunction_of_le h1).trans_ne (Complex.ofReal_ne_zero.2 (by nlinarith)))
  rw [show (fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π) = T j ∘ g from funext hA]
  exact
  { contMDiffOn := (hTs.comp hgs.contMDiff).contMDiffOn
    injOn := fun z hz z' hz' he => mul_left_cancel₀ (by simp) (eq_of_roundMap_eq hσ hσ1
      ((hA z).trans (he.trans (hA z').symm)) (hb z hz.2).1 (hb z hz.2).2.le (hb z' hz'.2).1
        (hb z' hz'.2).2.le).1
    mapsTo := fun z hz => hmem z hz.1 hz.2
    injective_mfderiv := fun z _ _ v v' hv => by
      rw [hmf, hmf] at hv
      exact hD (T.mfderiv_self_injective j _ hv)
    orientation_eq := fun z hz hz' b h0 h1 h2 => by
      have hre : 10 * σ * z.re - 40 * σ < 0 := by
        have := (abs_le.1 (Complex.abs_re_le_norm z)).2
        nlinarith
      let Dt : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (g z)
      obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := Dt.toLinearMap) (by simp [Complex.finrank_real_complex])).1
          (T.mfderiv_self_injective j (g z)) (b (finCongr finrank_euclideanSpace_fin.symm 2))
      have hw' : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (g z) w =
        b (finCongr finrank_euclideanSpace_fin.symm 2) := hw
      have h3 := h.im_mfderiv_angle hT (p := g z) (Complex.ofReal_ne_zero.2 hre.ne)
        (Complex.ofReal_im _) (fun ⟨ζ, h4, θ, h5⟩ => by
          rw [mem_closedBall_zero_iff] at h4
          have h6 := Complex.abs_re_le_norm ζ
          have h7 := (abs_le.1 (Complex.abs_im_le_norm ζ)).1
          rw [(eq_of_roundMap_eq hσ hσ1 (h5.trans (hA z).symm) (h6.trans (by linarith))
            (by linarith) (hb z hz').1 (hb z hz').2.le).1, hn] at h4
          linarith) w
      have h4 : w.2.im < 0 := by
        let X : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' (T j (g z))
          (b (finCongr finrank_euclideanSpace_fin.symm 2))
        have h5 : X.im = ‖(g z).2‖⁻¹ * w.2.im := (congrArg (fun v =>
          (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' (T j (g z)) v).im) hw'.symm).trans h3
        have h6 : 0 < (conj (ρ' (T j (g z))) * X).im := h2
        rw [show ρ' (T j (g z)) = -1 from (hmem z hz hz').1, map_neg, map_one, neg_one_mul,
          Complex.neg_im, h5, neg_pos] at h6
        exact (pos_iff_neg_of_mul_neg h6).1
          (inv_pos.2 (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hre.ne)))
      refine IsPositiveTriple.orientation_eq ?_
      rw [h0.trans (hmf z (1 : ℂ)), h1.trans (hmf z Complex.I), ← hw']
      refine isPositiveTriple_of_preservesAt (hT.preservesOrientation j (g z)) ?_
      rw [Module.Basis.det_apply, Matrix.det_fin_three]
      simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
        Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
      simp [D]
      nlinarith [mul_pos hσ hσ]
    nonempty_closure_inter := fun q hq => by
      have h1 : (T j ∘ g) '' Metric.sphere 0 (3 / 2) =
          (fun ζ => roundMap T j t₀ σ ζ π) '' Metric.sphere 0 15 := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨_, by rw [mem_sphere_zero_iff_norm, hn, mem_sphere_zero_iff_norm.1 hz]; norm_num,
            hA z⟩
        · rintro ⟨ζ, hζ, rfl⟩
          refine ⟨Complex.I / 10 * ζ, mem_sphere_zero_iff_norm.2 ?_, (hA _).symm.trans ?_⟩
          · rw [norm_mul, norm_div, Complex.norm_I, mem_sphere_zero_iff_norm.1 hζ]
            norm_num
          · congr 1
            linear_combination (-ζ) * Complex.I_sq
      rw [h1] at hq ⊢
      exact h.nonempty_closure_inter hT hσ hσ1 hP hq }

end IsPairBook

end FurtherProofs.ContactClass
