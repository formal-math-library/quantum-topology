import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Tangent
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.LineTurns

/-!
# The turns round a zero

Near an isolated zero of a tangent field, where the map is the field of the surface, the field
turns round the small circles, against a lift of the map over the small discs, by `τ` times its
index.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eventually_disc_zero`
-/

open Set Function Filter Metric Bundle FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.SpinPairing EulerVect PoleDegree HeegaardFloer

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- **The turns round a zero.** -/
theorem eventually_disc_zero (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {n : M → ℝ × ℂ} (hn : Continuous n) {p : S}
    (hnw : ∀ᶠ x in 𝓝 p, n (ι x) = L (ι x) (w (ι x))) {Y : S → ℂ}
    (hY : ∀ᶠ x in 𝓝[≠] p, ContinuousAt (TransverseField.component Y (chartAt ℂ p)) x) {k : ℤ}
    (hk : ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => TransverseField.component Y (chartAt ℂ p)
      ((chartAt ℂ p).symm (chartAt ℂ p p + r * rim θ))) k) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ (d : C(closedBall (0 : ℂ) 1, M)) (s : closedBall (0 : ℂ) 1 → ℂ × ℂ),
      (∀ z, d (discRim z) = ι (coordCircle p r z)) ∧ Continuous s ∧
      (∀ a, IsSpinor (n (d a)) (s a) ∧ s a ≠ 0) ∧
      Winds (fun θ => normal (s (discRim (Circle.exp θ)))
        (tangentValue ι L Y (coordCircle p r (Circle.exp θ)))) (τ * k) := by
  set φ := chartAt ℂ p
  obtain ⟨T, hTc, hT⟩ := exists_chartVel_family hι hLc p
  rw [eventually_nhdsWithin_iff] at hY
  obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (φ.open_target.mem_nhds (mem_chart_target ℂ p))
    ((φ.continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
      (by rw [φ.left_inv (mem_chart_source ℂ p)]; exact inter_mem hnw hY)))
  filter_upwards [hk, Ioc_mem_nhdsGT hr₁] with r hw hr
  have hu : ∀ a : closedBall (0 : ℂ) 1, φ p + r * (a : ℂ) ∈ closedBall (φ p) r₁ := fun a => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 a.2)).trans hr.2
  have hT' : ∀ a : closedBall (0 : ℂ) 1, φ p + r * (a : ℂ) ∈ φ.target := fun a => (hsub (hu a)).1
  have hac : Continuous fun a : closedBall (0 : ℂ) 1 => φ p + r * (a : ℂ) := by fun_prop
  have hxc : Continuous fun a : closedBall (0 : ℂ) 1 => φ.symm (φ p + r * (a : ℂ)) :=
    φ.continuousOn_symm.comp_continuous hac hT'
  set f : C(closedBall (0 : ℂ) 1, M) := ⟨fun a => ι (φ.symm (φ p + r * (a : ℂ))),
    hι.continuous.comp hxc⟩
  have hfn : ∀ a, n (f a) = L (f a) (w (f a)) := fun a => (hsub (hu a)).2.1
  have htri : ∀ a : closedBall (0 : ℂ) 1, 0 < (τ : ℝ) *
      surfaceTriple ι L w φ (φ p + r * (a : ℂ)) := fun a => hsign p _ (hT' a)
  have hf0 : ∀ a, n (f a) ≠ 0 := fun a e => by
    have h := htri a
    rw [surfaceTriple, ← show n (f a) = L (ι (φ.symm (φ p + r * (a : ℂ))))
      (w (ι (φ.symm (φ p + r * (a : ℂ))))) from hfn a, e] at h
    simp [triple] at h
  -- the lift
  set clip : ℂ → closedBall (0 : ℂ) 1 := fun z =>
    ⟨((max 1 ‖z‖)⁻¹ : ℝ) * z, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _⟩
  have hclip : Continuous clip := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    ((continuous_const.max continuous_norm).inv₀ fun z => by positivity)).mul continuous_id) _
  have hclipa : ∀ a : closedBall (0 : ℂ) 1, clip a = a := fun a => Subtype.ext (by
    simp [clip, max_eq_left (mem_closedBall_zero_iff.1 a.2)])
  obtain ⟨σ, hσc, hσ⟩ := exists_hasPoleDegree_lift (f := fun z : ℂ => n (f (clip z)))
    (hn.comp (f.continuous.comp hclip)).continuousOn fun z _ => hf0 _
  set s : closedBall (0 : ℂ) 1 → ℂ × ℂ := fun a => σ a
  have hsn : ∀ a, IsSpinor (n (f a)) (s a) ∧ s a ≠ 0 := fun a => by
    simpa [hclipa] using hσ a a.2
  have hsc : Continuous s := hσc.domRestrict
  -- the linear maps
  set K : closedBall (0 : ℂ) 1 → ℂ →L[ℝ] ℝ × ℂ := fun a => T (φ p + r * (a : ℂ))
  have hKc : Continuous K := hTc.comp_continuous hac hT'
  have him : ∀ a, 0 < (τ : ℝ) * (normal (s a) (K a Complex.I) / normal (s a) (K a 1)).im :=
    fun a => by
      have h := htri a
      rw [surfaceTriple, ← hT, ← hT, ← show n (f a) = L (ι (φ.symm (φ p + r * (a : ℂ))))
        (w (ι (φ.symm (φ p + r * (a : ℂ))))) from hfn a] at h
      have hd : 0 < (τ : ℝ) * (conj (normal (s a) (K a 1)) * normal (s a) (K a Complex.I)).im :=
        normal_det_pos (τ := τ) (hf0 a) (hsn a).1 (hsn a).2 h
      have hν : normal (s a) (K a 1) ≠ 0 := fun e => by simp [e] at hd
      rw [Complex.div_im, ← sub_div, ← mul_div_assoc]
      refine div_pos ?_ (Complex.normSq_pos.2 hν)
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hd
      linarith
  -- the field on the rim
  have hrim : ∀ θ : ℝ, ((discRim (Circle.exp θ) : closedBall (0 : ℂ) 1) : ℂ) = rim θ := fun θ => by
    simp [discRim, rim, Circle.coe_exp]
  set g : ℝ → ℂ := fun θ => TransverseField.component Y φ (φ.symm (φ p + r * rim θ)) with hg
  have hgK : ∀ θ, tangentValue ι L Y (coordCircle p r (Circle.exp θ)) =
      K (discRim (Circle.exp θ)) (g θ) := fun θ => by
    have hm : φ p + r * rim θ ∈ φ.target := hrim θ ▸ hT' (discRim (Circle.exp θ))
    show surfaceVel ι L _ (Y _) = _
    have e : coordCircle p r (Circle.exp θ) = φ.symm (φ p + r * rim θ) := by
      simp [coordCircle, φ, rim, Circle.coe_exp]
    rw [e, surfaceVel_eq_chartVel hι (IsManifold.chart_mem_maximalAtlas p) (φ.map_target hm),
      φ.right_inv hm, ← hT]
    simp only [K, hrim, hg]
    rfl
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => by
    have hm : φ p + r * rim θ ∈ closedBall (φ p) r₁ := hrim θ ▸ hu (discRim (Circle.exp θ))
    have hne : φ.symm (φ p + r * rim θ) ∈ ({p}ᶜ : Set S) := fun e => by
      have := congrArg φ (mem_singleton_iff.1 e)
      rw [φ.right_inv (hsub hm).1, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at this
      exact this.elim hr.1.ne' fun h => by simpa [norm_rim] using congrArg (‖·‖) h
    have hrc : ContinuousAt (fun θ : ℝ => φ p + r * rim θ) θ := by unfold rim; fun_prop
    exact ContinuousAt.comp (x := θ) (f := fun θ : ℝ => φ.symm (φ p + r * rim θ))
      ((hsub hm).2.2 hne) (ContinuousAt.comp (φ.continuousAt_symm (hsub hm).1) hrc)
  have hper : ∀ θ, rim (θ + 2 * π) = rim θ := fun θ => by
    simp [rim, add_mul, Complex.exp_add]
  refine ⟨f, s, fun z => rfl, hsc, hsn, ?_⟩
  simp only [hgK]
  rcases hτ with rfl | rfl
  · simpa using winds_normal_of_disc hsc hKc (fun a => by simpa using him a) hgc
      (fun θ => by simp only [hg, hper θ]) hw
  · have h := winds_normal_of_disc hsc
      (L := fun a => (K a).comp (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap)
      (hKc.clm_comp continuous_const) (fun a => ?_) (f := fun θ => conj (g θ))
      (Complex.continuous_conj.comp hgc) (fun θ => by simp only [hg, hper θ]) hw.conj
    · simpa using h
    · have := him a
      have e : normal (s a) (-K a Complex.I) = -normal (s a) (K a Complex.I) := by
        rw [← neg_one_smul ℝ (K a Complex.I), normal_smul]
        simp
      simp [e, neg_div] at this ⊢
      linarith

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
