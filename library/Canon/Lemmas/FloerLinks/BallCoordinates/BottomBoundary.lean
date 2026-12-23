/-
The bottom of product coordinates is the positive boundary of the inner ball.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.CollarGerm
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereDet
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OutwardMap

/-!
# The bottom of product coordinates

The top of product coordinates of a morphism of linked balls is by definition the positive
boundary of the outer ball.  The Jacobian of the coordinates keeps its sign from top to bottom and
both ends cross the round spheres outwards, so the bottom is the positive boundary of the inner
ball.

## Main results

* `FloerLinks.Ball.det_pos_of_isBoundary_top`: the coordinates have positive Jacobian.
* `FloerLinks.Ball.exists_isBoundary_bottom`: the bottom is positive.
-/

open Set Function Metric Module Manifold Filter FoamCat
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The round shell is connected. -/
theorem isPreconnected_roundShell : IsPreconnected roundShell := by
  have : PreconnectedSpace S₃ := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank']; simp) 0 1)
  have he : roundShell =
      (fun q : S₃ × ℝ => q.2 • (q.1 : E₄)) '' (univ ×ˢ Icc (1 / 2 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      have hn : x ≠ 0 := fun h => by
        have := hx.1
        rw [h, norm_zero] at this
        norm_num at this
      exact ⟨(⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hn)⟩, ‖x‖),
        ⟨mem_univ _, hx⟩, smul_inv_smul₀ (norm_ne_zero_iff.2 hn) x⟩
    · rintro ⟨⟨p, r⟩, ⟨-, hr⟩, rfl⟩
      have hn : ‖r • (p : E₄)‖ = r := UnitBall.norm_radial p (by linarith [hr.1])
      exact ⟨hn.symm ▸ hr.1, hn.symm ▸ hr.2⟩
  rw [he]
  exact (isPreconnected_univ.prod isPreconnected_Icc).image _
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn

variable {X Y : BallLink} {f : BallCobordism X Y} {Θ : S₃ × ℝ → Y.space}
  {P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} {Q : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space}
  {K : OpenPartialHomeomorph E₄ E₄}

/-- A map of the space that carries the round shell to itself, read at one of its two spheres as a
unit sphere by the factor `a`, has positive radial derivative there. -/
theorem inner_fderiv_pos_scaled {a σ : ℝ} (ha : a = 1 ∧ σ = -1 ∨ a = 1 / 2 ∧ σ = 1)
    (hK : roundShell ⊆ K.source) (hKs : ContDiffOn ℝ ∞ K K.source)
    (hKd : ∀ x ∈ K.source, Bijective (fderiv ℝ K x)) (hKA : K '' roundShell = roundShell)
    (hKn : ∀ x ∈ sphere (0 : E₄) 1, ‖K (a • x)‖ = a) {x : E₄} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y => a⁻¹ • K (a • y)) (fderiv ℝ K (a • x)) x ∧
      0 < ⟪a⁻¹ • K (a • x), fderiv ℝ K (a • x) x⟫ := by
  have ha0 : 0 < a := by rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hmem : a • x ∈ roundShell := by
    have hn : ‖a • x‖ = a := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ha0.le]
    show _ ∧ _
    rw [hn]
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hd : HasFDerivAt K (fderiv ℝ K (a • x)) (a • x) :=
    ((hKs.contDiffAt (K.open_source.mem_nhds (hK hmem))).differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt (fun y => a⁻¹ • K (a • y)) (fderiv ℝ K (a • x)) x := by
    have h := (hd.comp x ((hasFDerivAt_id x).const_smul a)).const_smul a⁻¹
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [ha0.ne']
  refine ⟨hg, ?_⟩
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hgn : ∀ y, ‖a⁻¹ • K (a • y)‖ = ‖K (a • y)‖ / a := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le), inv_mul_eq_div]
  have := inner_fderiv_self_pos_of_side (g := fun y => a⁻¹ • K (a • y)) hσ hx
    hg.differentiableAt (hg.fderiv.symm ▸ hKd _ (hK hmem))
    (fun y hy => by rw [hgn, hKn y hy, div_self ha0.ne']) (by
      have hnear : ∀ᶠ y in 𝓝 x, |‖y‖ - 1| < 1 / 2 :=
        (continuous_norm.sub continuous_const).abs.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by norm_num [hx]))
      filter_upwards [hnear] with y hy hside
      rw [abs_lt] at hy
      have hn : ‖a • y‖ = a * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg ha0.le]
      have hy' : a • y ∈ roundShell := by
        show _ ∧ _
        rw [hn]
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
      obtain ⟨h1, h2⟩ := hKA.le (mem_image_of_mem K hy')
      rw [hgn]
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
  rwa [hg.fderiv] at this

/-- The top of product coordinates is positive, so their Jacobian is positive on the shell. -/
theorem det_pos_of_isBoundary_top (hΘ : f.IsAnnulusChart Θ)
    (hP : UnitBall.orientation.Preserves Y.orientation P)
    (hPQ : ∀ q, P (UnitBall.half q) = f.embedding (Q q))
    (hK : roundShell ⊆ K.source) (hKs : ContDiffOn ℝ ∞ K K.source)
    (hKd : ∀ x ∈ K.source, Bijective (fderiv ℝ K x)) (hKA : K '' roundShell = roundShell)
    (hKE : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
      K ((1 / 2 + 1 / 2 * t) • (p : E₄)) = UnitBall.val (P.symm (Θ (p, t))))
    {x : E₄} (hx : x ∈ roundShell) :
    0 < LinearMap.det (fderiv ℝ K x : E₄ →ₗ[ℝ] E₄) := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨-, -, -, -, htop, -, -⟩ := hΘ
  have h1 : ∀ p : S₃, K p = UnitBall.val (P.symm (Θ (p, 1))) := fun p => by
    have h := hKE p 1 (right_mem_Icc.2 zero_le_one)
    rwa [show (1 / 2 + 1 / 2 * (1 : ℝ)) = 1 by norm_num, one_smul] at h
  have hn : ∀ p : S₃, ‖K p‖ = 1 := fun p => by
    rw [h1]
    exact (nested_norms hPQ _).2.2.1 (htop.2.2.1 ▸ ⟨p, rfl⟩)
  have hA : ∀ p : S₃, (p : E₄) ∈ roundShell := fun p => by
    show _ ∧ _
    rw [norm_eq_of_mem_sphere p]
    norm_num
  let k : S₃ → S₃ := fun p => ⟨K p, mem_sphere_zero_iff_norm.2 (hn p)⟩
  have hks : ContMDiff (𝓡 3) (𝓡 3) ∞ k :=
    ((hKs.contMDiffOn).comp_contMDiff contMDiff_coe_sphere fun p => hK (hA p)).codRestrict_sphere
      fun p => mem_sphere_zero_iff_norm.2 (hn p)
  have hcomm : id ∘ (fun p => Θ (p, 1)) = (fun p : S₃ => P (UnitBall.retract (p : E₄))) ∘ k :=
    funext fun p => by
      show Θ (p, 1) = P (UnitBall.retract (K p))
      rw [h1, show UnitBall.retract (UnitBall.val (P.symm (Θ (p, 1)))) = P.symm (Θ (p, 1)) from
        UnitBall.val_injective (UnitBall.coe_retract (UnitBall.norm_val_le _)), P.apply_symm_apply]
  have hk := htop.preserves_of_comp (isBoundary_comp_retract hP) mdifferentiable_id
    (Manifold.Orientation.Preserves.id _) (hks.mdifferentiable (by simp)) hcomm
  let e : S₃ := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨hd, hrad⟩ := inner_fderiv_pos_scaled (a := 1) (σ := -1) (Or.inl ⟨rfl, rfl⟩) hK hKs hKd
    hKA (fun y hy => by rw [one_smul]; exact hn ⟨y, hy⟩) (norm_eq_of_mem_sphere e)
  simp only [one_smul, inv_one] at hd hrad
  have hdet := (preservesAt_sphere_iff_det_pos (g := K) (fun p => rfl)
    (hks.mdifferentiable (by simp) e) hd.differentiableAt (hKd _ (hK (hA e))) hrad).1 (hk e)
  exact det_fderiv_pos_of_bijective isPreconnected_roundShell
    ((hKs.continuousOn_fderiv_of_isOpen K.open_source (by simp)).mono hK)
    (fun y hy => hKd y (hK hy)) (hA e) hdet hx

/-- **The bottom of product coordinates is positive.** -/
theorem exists_isBoundary_bottom (hΘ : f.IsAnnulusChart Θ) :
    ∃ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ (∀ p, f.embedding (j p) = Θ (p, 0)) ∧
      (sphereOrientation 3).IsBoundary j X.orientation := by
  have : Fact (finrank ℝ E₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨P, Q, K, hP, hQ, hPQ, hK, -, hKs, -, hKd, hKA, hKE⟩ := exists_shellCoordinates hΘ
  have hdet : ∀ {x : E₄}, x ∈ roundShell → 0 < LinearMap.det (fderiv ℝ K x : E₄ →ₗ[ℝ] E₄) :=
    fun hx => det_pos_of_isBoundary_top hΘ hP hPQ hK hKs hKd hKA hKE hx
  obtain ⟨-, hinj, -, himg, -, hbot, -⟩ := hΘ
  have h0 : ∀ p : S₃, K ((1 / 2 : ℝ) • (p : E₄)) = UnitBall.val (P.symm (Θ (p, 0))) := fun p => by
    have h := hKE p 0 (left_mem_Icc.2 zero_le_one)
    rwa [show (1 / 2 + 1 / 2 * (0 : ℝ)) = 1 / 2 by norm_num] at h
  have hA : ∀ p : S₃, (1 / 2 : ℝ) • (p : E₄) ∈ roundShell := fun p => by
    show _ ∧ _
    rw [UnitBall.norm_radial p (by norm_num)]
    norm_num
  have hn : ∀ p : S₃, ‖K ((1 / 2 : ℝ) • (p : E₄))‖ = 1 / 2 := fun p => by
    rw [h0]
    exact (nested_norms hPQ _).2.1.1 (hbot ▸ ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  set g : E₄ → E₄ := fun y => (1 / 2 : ℝ)⁻¹ • K ((1 / 2 : ℝ) • y) with hg
  have hgn : ∀ p : S₃, g p ∈ sphere (0 : E₄) 1 := fun p => mem_sphere_zero_iff_norm.2 <| by
    rw [hg, norm_smul, hn p]
    norm_num
  let k : S₃ → S₃ := fun p => ⟨g p, hgn p⟩
  have hks : ContMDiff (𝓡 3) (𝓡 3) ∞ k := by
    have h : ContMDiff (𝓡 3) (𝓡 4) ∞ fun p : S₃ => g p :=
      ((contDiff_id.const_smul ((1 / 2 : ℝ)⁻¹)).contMDiff.comp
        ((hKs.contMDiffOn).comp_contMDiff
          ((contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff.comp contMDiff_coe_sphere)
          fun p => hK (hA p)))
    exact h.codRestrict_sphere hgn
  have hkp : (sphereOrientation 3).Preserves (sphereOrientation 3) k := fun p => by
    obtain ⟨hd, hrad⟩ := inner_fderiv_pos_scaled (a := 1 / 2) (σ := 1) (Or.inr ⟨rfl, rfl⟩) hK hKs
      hKd hKA (fun y hy => hn ⟨y, hy⟩) (norm_eq_of_mem_sphere p)
    refine (preservesAt_sphere_iff_det_pos (g := g) (fun q => rfl) (hks.mdifferentiable (by simp) p)
      hd.differentiableAt ?_ ?_).2 ?_ <;> rw [hd.fderiv]
    · exact hKd _ (hK (hA p))
    · exact hrad
    · exact hdet (hA p)
  have hki : Injective k := fun p q h => by
    have h' : K ((1 / 2 : ℝ) • (p : E₄)) = K ((1 / 2 : ℝ) • (q : E₄)) :=
      smul_right_injective E₄ (by norm_num : (1 / 2 : ℝ)⁻¹ ≠ 0) (congrArg Subtype.val h)
    exact Subtype.ext (smul_right_injective E₄ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (K.injOn (hK (hA p)) (hK (hA q)) h'))
  have hksurj : Surjective k := fun z => by
    have hzn : ‖(1 / 2 : ℝ) • (z : E₄)‖ = 1 / 2 := UnitBall.norm_radial z (by norm_num)
    have hy : P (UnitBall.retract ((1 / 2 : ℝ) • (z : E₄))) ∈ Θ '' (univ ×ˢ {0}) := by
      rw [hbot, (nested_norms hPQ _).2.1, P.symm_apply_apply, UnitBall.coe_retract (by
        rw [hzn]; norm_num), hzn]
    obtain ⟨⟨p, t⟩, ⟨-, (ht : t = 0)⟩, hpt⟩ := hy
    subst ht
    refine ⟨p, Subtype.ext ?_⟩
    show g p = z
    rw [hg]
    dsimp only
    rw [h0, hpt, P.symm_apply_apply, UnitBall.coe_retract (by rw [hzn]; norm_num)]
    exact inv_smul_smul₀ (by norm_num) _
  refine ⟨(fun p : S₃ => Q (UnitBall.retract (p : E₄))) ∘ k,
    (Q.contMDiff.comp (UnitBall.contMDiffOn_retract.comp_contMDiff contMDiff_coe_sphere
      fun p => sphere_subset_closedBall p.2)).comp hks, fun p => ?_,
    (isBoundary_comp_retract hQ).comp_of_preserves (hks.of_le (by simp))
      (hks.continuous.isClosedEmbedding hki).isEmbedding hksurj hkp⟩
  show f.embedding (Q (UnitBall.retract (g p))) = _
  rw [← hPQ]
  refine (congrArg P (UnitBall.val_injective ?_)).trans (P.apply_symm_apply _)
  rw [UnitBall.coe_half, UnitBall.coe_retract (mem_sphere_zero_iff_norm.1 (hgn p)).le, hg, ← h0]
  exact smul_inv_smul₀ (by norm_num) _

end FloerLinks.Ball

end
