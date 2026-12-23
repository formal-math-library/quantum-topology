import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.CapMotion

/-!
# Paths of diffeomorphisms of the ball: the frame at the pole

A path of diffeomorphisms keeping the unit ball, from a map which is the identity near the sphere
to the identity, is corrected by a path of rotations, trivial at the ends, so that it fixes the
pole and keeps the direction of the first axis there.

## Main definitions and results

* `HandleCalculus.Gamma4.IsBallPath`: such a path;
* `HandleCalculus.Gamma4.exists_isBallPath`: a path which is right on the ball is made right
  near it;
* `HandleCalculus.Gamma4.exists_fix_pole`: the rotations.
-/

noncomputable section

open Set Filter Function Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The pole of the unit sphere. -/
def pole : E3 := EuclideanSpace.single 2 1

/-- The first axis. -/
def firstAxis : E3 := EuclideanSpace.single 0 1

/-- The pole is on the sphere. -/
theorem norm_pole : ‖pole‖ = 1 := by simp [pole]

/-- The pole is on the sphere. -/
theorem pole_mem_sphere : pole ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 norm_pole

/-- A path of diffeomorphisms keeping the unit ball which, near the ball, begins as `g` and ends
as the identity. -/
structure IsBallPath (g : E3 → E3) (Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) : Prop where
  contDiff : ContDiff ℝ ∞ fun q : ℝ × E3 => Φ q.1 q.2
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × E3 => (Φ q.1).symm q.2
  image_ball : ∀ t, Φ t '' closedBall 0 1 = closedBall 0 1
  start : ∀ᶠ x in 𝓝ˢ (closedBall (0 : E3) 1), Φ 0 x = g x
  finish : ∀ᶠ x in 𝓝ˢ (closedBall (0 : E3) 1), Φ 1 x = x

namespace IsBallPath

variable {g : E3 → E3} {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}

/-- A path followed by one which keeps the ball and is trivial at the ends. -/
theorem trans (hΦ : IsBallPath g Φ) {Ψ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΨ : ContDiff ℝ ∞ fun q : ℝ × E3 => Ψ q.1 q.2)
    (hΨ' : ContDiff ℝ ∞ fun q : ℝ × E3 => (Ψ q.1).symm q.2)
    (hΨD : ∀ t, Ψ t '' closedBall 0 1 = closedBall 0 1) (h0 : ∀ x, Ψ 0 x = x)
    (h1 : ∀ x, Ψ 1 x = x) : IsBallPath g fun t => (Φ t).trans (Ψ t) where
  contDiff := hΨ.comp (contDiff_fst.prodMk hΦ.contDiff)
  contDiff_symm := hΦ.contDiff_symm.comp (contDiff_fst.prodMk hΨ')
  image_ball t := by
    show (fun x => Ψ t (Φ t x)) '' closedBall 0 1 = _
    rw [← image_image (Ψ t) (Φ t), hΦ.image_ball, hΨD]
  start := hΦ.start.mono fun x hx => (h0 _).trans hx
  finish := hΦ.finish.mono fun x hx => (h1 _).trans hx

/-- A change of time which fixes the ends. -/
theorem reparam (hΦ : IsBallPath g Φ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h0 : σ 0 = 0)
    (h1 : σ 1 = 1) : IsBallPath g fun t => Φ (σ t) where
  contDiff := hΦ.contDiff.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  contDiff_symm := hΦ.contDiff_symm.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  image_ball t := hΦ.image_ball _
  start := by simp only [h0]; exact hΦ.start
  finish := by simp only [h1]; exact hΦ.finish

/-- The members keep the sphere. -/
theorem mem_sphere (hΦ : IsBallPath g Φ) (t : ℝ) {x : E3} (hx : x ∈ sphere (0 : E3) 1) :
    Φ t x ∈ sphere (0 : E3) 1 :=
  (image_sphere_of_image_closedBall (Φ t) (hΦ.image_ball t)).le (mem_image_of_mem _ hx)

/-- The inverses of the members keep the sphere. -/
theorem symm_mem_sphere (hΦ : IsBallPath g Φ) (t : ℝ) {x : E3} (hx : x ∈ sphere (0 : E3) 1) :
    (Φ t).symm x ∈ sphere (0 : E3) 1 := by
  obtain ⟨y, hy, rfl⟩ := (image_sphere_of_image_closedBall (Φ t) (hΦ.image_ball t)).ge hx
  rwa [(Φ t).symm_apply_apply]

/-- Both ends are the identity near the sphere if `g` is. -/
theorem ends (hΦ : IsBallPath g Φ) (hg : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), g x = x) :
    ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), Φ 0 x = x ∧ Φ 1 x = x := by
  filter_upwards [hg, hΦ.start.filter_mono (nhdsSet_mono sphere_subset_closedBall),
    hΦ.finish.filter_mono (nhdsSet_mono sphere_subset_closedBall)] with x h h0 h1
  exact ⟨h0.trans h, h1⟩

end IsBallPath

/-- A path of diffeomorphisms of the ball which begins as `g` and ends as the identity on the
ball is changed to one which does so near the ball. -/
theorem exists_isBallPath (g : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × E3 => Φ q.1 q.2)
    (hΦ' : ContDiff ℝ ∞ fun q : ℝ × E3 => (Φ q.1).symm q.2)
    (hD : ∀ t, Φ t '' closedBall 0 1 = closedBall 0 1) (h0 : EqOn (Φ 0) g (closedBall 0 1))
    (h1 : EqOn (Φ 1) id (closedBall 0 1)) : ∃ Ψ, IsBallPath g Ψ := by
  let k : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => g.trans ((Φ 0).symm.trans (Φ t))
  have happ : ∀ t x, k t x = Φ t ((Φ 0).symm (g x)) := fun t x => rfl
  have hgD : g '' closedBall 0 1 = closedBall 0 1 := h0.image_eq.symm.trans (hD 0)
  have hkD : ∀ t, k t '' closedBall 0 1 = closedBall 0 1 := fun t => by
    show (fun x => Φ t ((Φ 0).symm (g x))) '' closedBall 0 1 = _
    rw [← image_image (fun y => Φ t ((Φ 0).symm y)) g, hgD, ← image_image (Φ t) (Φ 0).symm]
    conv_lhs => rw [← hD 0, image_image (Φ 0).symm]
    simp [hD t]
  have hk1 : ∀ x ∈ closedBall (0 : E3) 1, k 1 x = x := fun x hx => by
    rw [happ, ← h0 hx, (Φ 0).symm_apply_apply]
    exact h1 hx
  have hkd : ∀ x ∈ closedBall (0 : E3) 1, fderiv ℝ (k 1) x = ContinuousLinearMap.id ℝ E3 := by
    intro x hx
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : E3) 1) x :=
      uniqueDiffWithinAt_convex (convex_closedBall _ _)
        ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩
        (subset_closure hx)
    have hk := ((k 1).contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
      (s := closedBall (0 : E3) 1)
    exact hu.eq hk ((hasFDerivWithinAt_id x _).congr hk1 (hk1 x hx))
  obtain ⟨Θ, hΘ, hΘ', hΘ0, -, hΘK, hev⟩ := exists_straighten_near (k 1).contMDiff.contDiff
    (isCompact_closedBall (0 : E3) 1) hk1
    (fun x hx s _ => by
      rw [hkd x hx, ← add_smul, sub_add_cancel, one_smul]
      exact injective_id) isOpen_univ (subset_univ _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΘ hΘ'
  refine ⟨fun t => (k t).trans (Θ t), hΘ.contDiff.comp (contDiff_fst.prodMk
      (hΦ.comp (contDiff_fst.prodMk ((Φ 0).symm.contMDiff.contDiff.comp
        (g.contMDiff.contDiff.comp contDiff_snd))))),
    g.symm.contMDiff.contDiff.comp ((Φ 0).contMDiff.contDiff.comp (hΦ'.comp
      (contDiff_fst.prodMk hΘ'.contDiff))), fun t => ?_, Eventually.of_forall fun x => ?_, ?_⟩
  · show (fun x => Θ t (k t x)) '' closedBall 0 1 = _
    rw [← image_image (Θ t) (k t), hkD, image_congr (hΘK t), image_id']
  · show Θ 0 (k 0 x) = g x
    rw [hΘ0, happ, (Φ 0).apply_symm_apply]
  · exact hev

/-- **The frame at the pole.** Rotations, trivial at both ends, make a path of the ball fix the
pole and the direction of the first axis there. -/
theorem exists_fix_pole {g : E3 → E3} {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} (hΦ : IsBallPath g Φ)
    (hg : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), g x = x) :
    ∃ Ψ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, IsBallPath g Ψ ∧ (∀ t, Ψ t pole = pole) ∧
      ∀ t, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (Ψ t) pole firstAxis = a • firstAxis := by
  set u : ℝ → E3 := fun t => Φ t pole
  set d : ℝ → E3 := fun t => fderiv ℝ (Φ t) pole firstAxis
  have hu : ContDiff ℝ ∞ u := hΦ.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hd : ContDiff ℝ ∞ d :=
    ContDiff.fderiv_apply (f := fun t x => Φ t x) hΦ.contDiff contDiff_const contDiff_const le_rfl
  have hder : ∀ t x, HasFDerivAt (Φ t) (fderiv ℝ (Φ t) x) x := fun t x =>
    ((Φ t).contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
  have hd0 : ∀ t, d t ≠ 0 := fun t h => by
    have hinj : Injective (fderiv ℝ (Φ t) pole) := by
      rw [← mfderiv_eq_fderiv]
      exact ((Φ t).mfderivToContinuousLinearEquiv (by simp) pole).injective
    have := (injective_iff_map_eq_zero _).1 hinj firstAxis h
    simp [firstAxis] at this
  have hu1 : ∀ t, ⟪u t, u t⟫ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hΦ.mem_sphere t pole_mem_sphere),
      one_pow]
  have hud : ∀ t, ⟪u t, d t⟫ = 0 := fun t => by
    let c : ℝ → E3 := fun θ => Real.cos θ • pole + Real.sin θ • firstAxis
    have hc0 : c 0 = pole := by simp [c]
    have hc : HasDerivAt c firstAxis 0 := by
      simpa using ((Real.hasDerivAt_cos 0).smul_const pole).fun_add
        ((Real.hasDerivAt_sin 0).smul_const firstAxis)
    have hcS : ∀ θ, c θ ∈ sphere (0 : E3) 1 := fun θ => by
      rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
        one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [c, pole, firstAxis]
    have hf : HasDerivAt (fun θ => Φ t (c θ)) (d t) 0 :=
      (hc0.symm ▸ hder t pole : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) pole) (c 0)).comp_hasDerivAt 0 hc
    have h := hf.inner ℝ hf
    rw [show (fun θ => ⟪Φ t (c θ), Φ t (c θ)⟫) = fun _ => (1 : ℝ) from funext fun θ => by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (hΦ.mem_sphere t (hcS θ)),
        one_pow], hc0] at h
    have h' := h.unique (hasDerivAt_const 0 1)
    show ⟪Φ t pole, d t⟫ = 0
    linarith [real_inner_comm (d t) (Φ t pole)]
  set v : ℝ → E3 := fun t => ‖d t‖⁻¹ • d t
  have hv : ContDiff ℝ ∞ v := ((hd.norm ℝ hd0).inv fun t => norm_ne_zero_iff.2 (hd0 t)).smul hd
  have hv1 : ∀ t, ⟪v t, v t⟫ = 1 := fun t => by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hd0 t)), one_pow]
  have huv : ∀ t, ⟪u t, v t⟫ = 0 := fun t => by rw [real_inner_smul_right, hud, mul_zero]
  set w : ℝ → E3 := fun t => WithLp.toLp 2
    ![u t 1 * v t 2 - u t 2 * v t 1, u t 2 * v t 0 - u t 0 * v t 2, u t 0 * v t 1 - u t 1 * v t 0]
  have hcoord : ∀ {f : ℝ → E3}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ fun t => f t i :=
    fun hf i => contDiff_euclidean.1 hf i
  have hw : ContDiff ℝ ∞ w := contDiff_euclidean.2 fun i => by
    fin_cases i <;>
      exact ((hcoord hu _).mul (hcoord hv _)).sub ((hcoord hu _).mul (hcoord hv _))
  have hi3 : ∀ a b : E3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hw0 : ∀ t, ⟪u t, w t⟫ = 0 ∧ ⟪v t, w t⟫ = 0 ∧ ⟪w t, w t⟫ = 1 := fun t => by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi3]; simp [w]; ring
    · rw [hi3]; simp [w]; ring
    · have h1 := hu1 t; have h2 := hv1 t; have h3 := huv t
      rw [hi3] at h1 h2 h3 ⊢
      simp [w]
      linear_combination (v t 0 * v t 0 + v t 1 * v t 1 + v t 2 * v t 2) * h1 + h2 -
        (u t 0 * v t 0 + u t 1 * v t 1 + u t 2 * v t 2) * h3
  -- the rotations
  let L : ℝ → E3 →L[ℝ] E3 := fun t => (EuclideanSpace.proj (0 : Fin 3)).smulRight (v t) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (w t) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (u t)
  let P : ℝ → E3 → E3 := fun t y => WithLp.toLp 2 ![⟪v t, y⟫, ⟪w t, y⟫, ⟪u t, y⟫]
  have hLx : ∀ t x, L t x = x 0 • v t + x 1 • w t + x 2 • u t := fun t x => rfl
  have hPL : ∀ t x, P t (L t x) = x := fun t x => by
    obtain ⟨huw, hvw, hww⟩ := hw0 t
    ext i
    fin_cases i <;>
      simp only [P, hLx, inner_add_right, real_inner_smul_right, hv1, hu1, huv, huw, hvw, hww,
        real_inner_comm (u t) (v t), real_inner_comm (u t) (w t), real_inner_comm (v t) (w t),
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero, mul_one, add_zero,
        zero_add]
  have hnu : ∀ t, ‖u t‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.1 (hΦ.mem_sphere t pole_mem_sphere)
  have hLP : ∀ t y, L t (P t y) = y := fun t y => by
    obtain ⟨x, rfl⟩ := LinearMap.injective_iff_surjective.1
      (LeftInverse.injective (hPL t) : Injective (L t : E3 →ₗ[ℝ] E3)) y
    exact congrArg (L t) (hPL t x)
  have hLs : ContDiff ℝ ∞ fun q : ℝ × E3 => L q.1 q.2 := by
    simp only [hLx]
    have hx : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    exact (((hx 0).smul (hv.comp contDiff_fst)).add ((hx 1).smul (hw.comp contDiff_fst))).add
      ((hx 2).smul (hu.comp contDiff_fst))
  have hPs : ContDiff ℝ ∞ fun q : ℝ × E3 => P q.1 q.2 := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [(hv.comp contDiff_fst).inner ℝ contDiff_snd,
      (hw.comp contDiff_fst).inner ℝ contDiff_snd,
      (hu.comp contDiff_fst).inner ℝ contDiff_snd]
  have hnorm : ∀ t x, ‖L t x‖ = ‖x‖ := fun t x => by
    obtain ⟨huw, hvw, hww⟩ := hw0 t
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hi3 x x, hLx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hv1, hu1,
      huv, huw, hvw, hww, real_inner_comm (u t) (v t), real_inner_comm (u t) (w t),
      real_inner_comm (v t) (w t)]
    ring
  let Rt : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t => ⟨⟨P t, L t, hLP t, hPL t⟩,
    (hPs.comp (contDiff_const.prodMk contDiff_id)).contMDiff, (L t).contDiff.contMDiff⟩
  have hends : ∀ t, t = 0 ∨ t = 1 → ∀ x, Rt t x = x := fun t ht x => by
    have hev : (Φ t : E3 → E3) =ᶠ[𝓝 pole] id := by
      refine Eventually.filter_mono (nhds_le_nhdsSet pole_mem_sphere) ((hΦ.ends hg).mono ?_)
      intro y hy
      rcases ht with rfl | rfl
      exacts [hy.1, hy.2]
    have hut : u t = pole := hev.self_of_nhds
    have hdt : d t = firstAxis := by
      show fderiv ℝ (Φ t) pole firstAxis = _
      rw [hev.fderiv_eq, fderiv_id]
      rfl
    have hvt : v t = firstAxis := by simp [v, hdt, firstAxis]
    have hLid : L t x = x := by
      rw [hLx]
      ext i
      fin_cases i <;> simp [w, hut, hvt, pole, firstAxis]
    show P t x = x
    conv_lhs => rw [← hLid]
    exact hPL t x
  refine ⟨fun t => (Φ t).trans (Rt t), hΦ.trans hPs hLs (fun t => ?_) (hends 0 (.inl rfl))
    (hends 1 (.inr rfl)), fun t => ?_, fun t => ⟨‖d t‖, norm_pos_iff.2 (hd0 t), ?_⟩⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show P t x ∈ closedBall (0 : E3) 1
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [← hnorm t, hLP]
      exact hx
    · exact fun hy => ⟨L t y, mem_closedBall_zero_iff.2 ((hnorm t y).trans_le
        (mem_closedBall_zero_iff.1 hy)), hPL t y⟩
  · show P t (u t) = pole
    obtain ⟨huw, hvw, hww⟩ := hw0 t
    ext i
    fin_cases i <;>
      simp [P, pole, hnu, real_inner_comm (u t) (v t), huv, real_inner_comm (u t) (w t), huw]
  · have hP : IsBoundedLinearMap ℝ (P t) := by
      let M : E3 →L[ℝ] E3 := (LinearEquiv.ofBijective (L t : E3 →ₗ[ℝ] E3)
        ⟨LeftInverse.injective (hPL t), fun y => ⟨P t y, hLP t y⟩⟩).symm.toContinuousLinearEquiv
      have : P t = M := funext fun y => by
        conv_rhs => rw [← hLP t y]
        exact (LinearEquiv.symm_apply_apply _ (P t y)).symm
      rw [this]
      exact M.isBoundedLinearMap
    have h := (hP.hasFDerivAt (x := Φ t pole)).comp pole (hder t pole)
    show fderiv ℝ (P t ∘ Φ t) pole firstAxis = _
    rw [h.fderiv]
    show P t (d t) = _
    have hdv : L t (‖d t‖ • firstAxis) = d t := by
      rw [map_smul, hLx]
      simp [firstAxis, v, smul_inv_smul₀ (norm_ne_zero_iff.2 (hd0 t))]
    exact (congrArg (P t) hdv.symm).trans (hPL t _)

end HandleCalculus.Gamma4

end
