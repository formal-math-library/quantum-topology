/-
Cobordisms of linked balls with the inner ball in any position.
-/
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.KhovanovStudies.Ball.MovedBall
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.LinkedBalls.Cylinders

/-!
# Any position of the inner ball

By the disc theorem two positive embeddings of a ball in the interior of a ball differ by an
isotopy of the outer ball that fixes a neighbourhood of its boundary.  So every cobordism of
linked balls is carried to one whose inner ball has any given position, and the two have one class
in the category.

## Main results

* `KhovanovStudies.Ball.exists_isotopy_carrying`: the disc theorem with an isotopy.
* `KhovanovStudies.Ball.exists_equivalent_embedding_eq`: every position of the inner ball occurs.
* `KhovanovStudies.Ball.exists_homMk_eq_embedding_eq`: it occurs in every class.
* `KhovanovStudies.Ball.exists_homMk_eq_and_embedding_ne`: two positions of the inner ball, one class.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module Manifold FoamCat AdditionalLemmas.LinkedBalls

noncomputable section

namespace KhovanovStudies.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- A positive embedding of the unit ball into its interior extends to a map of four-space that
embeds it, with positive Jacobian at the centre. -/
theorem exists_extension_of_embedding {m : UnitBall.Pt → UnitBall.Pt}
    (hm : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ m) (hinj : Injective m)
    (ho : UnitBall.orientation.Preserves UnitBall.orientation m)
    (hint : ∀ q, ‖UnitBall.val (m q)‖ < 1) :
    ∃ F : E₄ → E₄, ContDiff ℝ ∞ F ∧ Injective F ∧ (∀ x, Bijective (fderiv ℝ F x)) ∧
      0 < (fderiv ℝ F 0).det ∧ ∀ q, F (UnitBall.val q) = UnitBall.val (m q) := by
  set B := closedBall (0 : E₄) 1
  set e : E₄ → E₄ := fun x => UnitBall.val (m (UnitBall.retract x))
  have hes : ContDiffOn ℝ ∞ e B := contMDiffOn_iff_contDiffOn.1
    ((UnitBall.contMDiff_val.comp hm).comp_contMDiffOn UnitBall.contMDiffOn_retract)
  have hu : UniqueDiffOn ℝ B :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [B, interior_closedBall])
  have hde : ∀ x ∈ B, ∀ w, fderivWithin ℝ e B x w = UnitBall.dVal (m (UnitBall.retract x))
      (mfderiv (𝓡∂ 4) (𝓡∂ 4) m (UnitBall.retract x)
        (mfderivWithin (𝓡 4) (𝓡∂ 4) UnitBall.retract B x w)) := fun x hx w => by
    have h := mfderiv_comp_mfderivWithin (I' := 𝓡∂ 4) (I'' := 𝓡 4) (g := UnitBall.val ∘ m) x
      (((UnitBall.contMDiff_val.comp hm) _).mdifferentiableAt (by simp))
      ((UnitBall.contMDiffOn_retract x hx).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hu x hx))
    rw [mfderivWithin_eq_fderivWithin, mfderiv_comp _
      ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
      ((hm _).mdifferentiableAt (by simp))] at h
    exact DFunLike.congr_fun h w
  have hbij : ∀ x ∈ B, Bijective (fderivWithin ℝ e B x) := fun x hx => by
    have hi : Injective (fderivWithin ℝ e B x) := fun v w h => by
      obtain ⟨A, hA, -⟩ := ho (UnitBall.retract x)
      rw [hde x hx, hde x hx, ← hA, ← hA] at h
      have hr := UnitBall.mfderiv_val_retract (mem_closedBall_zero_iff.1 hx)
      rw [← hr v, A.injective ((UnitBall.bijective_mfderiv_val _).1 h), hr w]
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (fderivWithin ℝ e B x).toLinearMap) hi⟩
  have h0 : (0 : E₄) ∈ B := mem_closedBall_self zero_le_one
  have hdet : 0 < LinearMap.det (fderivWithin ℝ e B 0 : E₄ →ₗ[ℝ] E₄) := by
    obtain ⟨b, hb, hbo⟩ := UnitBall.exists_positive_basis (mem_closedBall_zero_iff.1 h0)
    obtain ⟨c, hco, hc⟩ := Manifold.Orientation.PreservesAt.exists_basis (ho _) rfl b hbo
    have hp := UnitBall.det_pos_of_positive_basis
      (v := fun i => c (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i))
      (fun i => rfl) hco
    rw [show (fun i => UnitBall.dVal _ (c (Fin.cast
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i))) =
      (fderivWithin ℝ e B 0 : E₄ →ₗ[ℝ] E₄) ∘
        ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis from funext fun i => by
      rw [comp_apply, ContinuousLinearMap.coe_coe, hde 0 h0, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, ← hb i, hc]
      simp, Basis.det_comp, Basis.det_self, mul_one] at hp
    exact hp
  have heinj : InjOn e B := fun x hx y hy h =>
    UnitBall.injOn_retract hx hy (hinj (UnitBall.val_injective h))
  obtain ⟨G, -, hG⟩ := FloerLinks.Ball.exists_diffeomorph_half_smul_eq hes heinj hbij hdet
    fun x _ => mem_ball_zero_iff.2 (hint _)
  set F : E₄ → E₄ := fun x => G ((1 / 2 : ℝ) • x)
  have h2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hF : ContDiff ℝ ∞ F := G.contMDiff.contDiff.comp (contDiff_id.const_smul _)
  refine ⟨F, hF, G.injective.comp (smul_right_injective _ h2), fun x => ?_, ?_, fun q => ?_⟩
  · have hd : fderiv ℝ F x = (fderiv ℝ G ((1 / 2 : ℝ) • x)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E₄) :=
      ((G.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ))).fderiv
    have hGb : Bijective (mfderiv (𝓡 4) (𝓡 4) G ((1 / 2 : ℝ) • x)) :=
      (G.mfderivToContinuousLinearEquiv (by simp) _).bijective
    rw [mfderiv_eq_fderiv] at hGb
    rw [hd]
    exact hGb.comp ⟨smul_right_injective _ h2, fun y => ⟨(1 / 2 : ℝ)⁻¹ • y, smul_inv_smul₀ h2 y⟩⟩
  · have h : fderiv ℝ F 0 = fderivWithin ℝ e B 0 := by
      rw [← fderivWithin_congr hG (hG 0 h0)]
      exact ((hF.differentiable (by simp) 0).fderivWithin (hu 0 h0)).symm
    rw [h]
    exact hdet
  · refine (hG _ (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le q))).trans ?_
    show UnitBall.val (m (UnitBall.retract (UnitBall.val q))) = _
    rw [show UnitBall.retract (UnitBall.val q) = q from
      UnitBall.val_injective (UnitBall.coe_retract (UnitBall.norm_val_le q))]

/-- **The disc theorem with an isotopy.**  Two positive embeddings of a linked ball in the interior
of another differ by an isotopy of the latter that fixes a neighbourhood of its boundary. -/
theorem exists_isotopy_carrying {X Y : BallLink} {e e' : X.space → Y.space}
    (he : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e) (he' : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e')
    (hinj : Injective e) (hinj' : Injective e')
    (ho : X.orientation.Preserves Y.orientation e) (ho' : X.orientation.Preserves Y.orientation e')
    (hr : range e ⊆ (𝓡∂ 4).interior Y.space) (hr' : range e' ⊆ (𝓡∂ 4).interior Y.space) :
    ∃ (U : Set Y.space) (ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      IsOpen U ∧ (𝓡∂ 4).boundary Y.space ⊆ U ∧ IsIsotopyFixing U ψ ∧ ∀ x, ψ 1 (e x) = e' x := by
  obtain ⟨PX, hX⟩ := FloerLinks.Ball.exists_preserves_diffeomorph X
  obtain ⟨PY, hY⟩ := FloerLinks.Ball.exists_preserves_diffeomorph Y
  have hY' : Y.orientation.Preserves UnitBall.orientation PY.symm :=
    hY.of_inverse PY.apply_symm_apply (PY.contMDiff.mdifferentiable (by simp))
      (PY.symm.contMDiff.mdifferentiable (by simp))
  -- the two embeddings read in the unit balls
  have read : ∀ e : X.space → Y.space, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e → Injective e →
      X.orientation.Preserves Y.orientation e → range e ⊆ (𝓡∂ 4).interior Y.space →
      (∀ q, ‖UnitBall.val (PY.symm (e (PX q)))‖ < 1) ∧
      ∃ Θ : ℝ → E₄ → E₄, IsSupportedFamily univ Θ ∧
        ∀ q, Θ 1 (UnitBall.val q) = UnitBall.val (PY.symm (e (PX q))) := by
    intro e he hinj ho hr
    have hint : ∀ q, ‖UnitBall.val (PY.symm (e (PX q)))‖ < 1 := fun q =>
      FloerLinks.Ball.mem_interior_pt_iff.1 <| by
        rw [← Brouwer.image_interior_of_homeomorph (𝓡∂ 4) (𝓡∂ 4) PY.symm.toHomeomorph]
        exact mem_image_of_mem _ (hr ⟨_, rfl⟩)
    obtain ⟨F, hF, hFi, hFd, hF0, hFv⟩ := exists_extension_of_embedding
      (m := fun q => PY.symm (e (PX q))) (PY.symm.contMDiff.comp (he.comp PX.contMDiff))
      (PY.symm.injective.comp (hinj.comp PX.injective))
      (fun q => (hY' _).comp ((ho _).comp (hX q) ((he _).mdifferentiableAt (by simp))
          ((PX.contMDiff q).mdifferentiableAt (by simp)))
        ((PY.symm.contMDiff _).mdifferentiableAt (by simp))
        (((he.comp PX.contMDiff) q).mdifferentiableAt (by simp)))
      hint
    obtain ⟨Θ, hΘ, hΘF⟩ := exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _)
      hF.contDiffOn hFi.injOn (fun x _ => hFd x) hF0
    exact ⟨hint, Θ, hΘ, fun q => (hΘF.self_of_nhdsSet _
      (mem_closedBall_zero_iff.2 (UnitBall.norm_val_le q))).trans (hFv q)⟩
  obtain ⟨hint, Θ, hΘ, hΘe⟩ := read e he hinj ho hr
  obtain ⟨hint', Θ', hΘ', hΘe'⟩ := read e' he' hinj' ho' hr'
  obtain ⟨Λ, hΛ, hΛΘ⟩ := hΘ.exists_inverse
  have hΞ := hΘ'.comp hΛ
  set Ξ : ℝ → E₄ → E₄ := fun t x => Θ' t (Λ t x)
  -- both inner balls lie in a smaller ball, which the squeeze fixes
  have hc : ∀ e : X.space → Y.space, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e →
      IsCompact (range fun q => UnitBall.val (PY.symm (e (PX q)))) := fun e he =>
    isCompact_range (UnitBall.contMDiff_val.continuous.comp
      (PY.symm.continuous.comp (he.continuous.comp PX.continuous)))
  obtain ⟨r, hr1, hrK⟩ := exists_lt_subset_ball ((hc e he).union (hc e' he')).isClosed
    (union_subset (range_subset_iff.2 fun q => mem_ball_zero_iff.2 (hint q))
      (range_subset_iff.2 fun q => mem_ball_zero_iff.2 (hint' q)))
  obtain ⟨s, σ, hs, hσ, hsb, hσs, -, hsfix, -⟩ :=
    exists_radialSqueeze (E := E₄) (le_max_right r 0) (max_lt hr1 one_pos)
  set i : E₄ → Y.space := fun v => PY (UnitBall.retract (s v))
  have hsB : ∀ v, s v ∈ closedBall (0 : E₄) 1 := fun v => mem_closedBall_zero_iff.2 (hsb v).le
  have hi : ContMDiff (𝓡 4) (𝓡∂ 4) ∞ i :=
    PY.contMDiff.comp (UnitBall.contMDiffOn_retract.comp_contMDiff hs.contMDiff hsB)
  set R : Y.space → E₄ := fun y => UnitBall.val (PY.symm y)
  have hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ R := UnitBall.contMDiff_val.comp PY.symm.contMDiff
  have hRi : R ∘ i = s := funext fun v => by
    show UnitBall.val (PY.symm (PY (UnitBall.retract (s v)))) = s v
    rw [PY.symm_apply_apply]
    exact UnitBall.coe_retract (hsb v).le
  have hii : Injective i := fun v w h => by
    rw [← hσs v, ← hσs w, ← congrFun hRi v, ← congrFun hRi w, comp_apply, comp_apply, h]
  have hid : ∀ v, Bijective (mfderiv (𝓡 4) (𝓡∂ 4) i v) := fun v => by
    have hsd : Injective (fderiv ℝ s v) := by
      have h : HasFDerivAt (σ ∘ s) ((fderiv ℝ σ (s v)).comp (fderiv ℝ s v)) v :=
        ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hsb v)))).differentiableAt
          (by simp)).hasFDerivAt.comp v (hs.differentiable (by simp) v).hasFDerivAt
      rw [show σ ∘ s = id from funext hσs] at h
      exact LeftInverse.injective (g := fderiv ℝ σ (s v)) fun u =>
        DFunLike.congr_fun (h.unique (hasFDerivAt_id v)) u
    have h := mfderiv_comp v ((hR _).mdifferentiableAt (by simp))
      ((hi v).mdifferentiableAt (by simp))
    rw [hRi, mfderiv_eq_fderiv] at h
    have hinj : Injective (mfderiv (𝓡 4) (𝓡∂ 4) i v) := fun a b hab => hsd <| by
      have ha := DFunLike.congr_fun h a
      have hb := DFunLike.congr_fun h b
      exact ha.trans ((congrArg (mfderiv (𝓡∂ 4) (𝓡 4) R (i v)) hab).trans hb.symm)
    let D : E₄ →ₗ[ℝ] E₄ := (mfderiv (𝓡 4) (𝓡∂ 4) i v).toLinearMap
    exact ⟨hinj, LinearMap.surjective_of_injective (f := D) hinj⟩
  have hopen : Topology.IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.continuous hii (IsLocalDiffeomorph.isOpenMap fun v =>
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall hi) (hid v))
  obtain ⟨hΞs, hΞ0, -, C, hC, -, hΞC⟩ := id hΞ
  obtain ⟨Φ, hΦs, hΦi, hΦ0, hΦC⟩ := Port.exists_diffeomorph_extend (P := ℝ) hopen hi hid
    (g := Ξ) (hΞs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) hΞ.bijective
    (fun t v => by
      rw [mfderiv_eq_fderiv]
      exact hΞ.bijective_fderiv t v)
    hC hΞC
  refine ⟨(i '' C)ᶜ, Φ, (hC.image hi.continuous).isClosed.isOpen_compl, ?_,
    ⟨hΦs, hΦ0 0 (funext hΞ0), fun t y hy => hΦC t y hy⟩, fun x => ?_⟩
  · rintro _ hy ⟨v, -, rfl⟩
    rw [← PY.image_boundary (by simp)] at hy
    obtain ⟨q, hq, e⟩ := hy
    rw [show q = UnitBall.retract (s v) from PY.injective e] at hq
    have h := (UnitBall.isBoundaryPoint_iff _).1 hq
    rw [UnitBall.coe_retract (hsb v).le] at h
    exact (hsb v).ne h
  · obtain ⟨q, rfl⟩ : ∃ q, PX q = x := ⟨PX.symm x, PX.apply_symm_apply x⟩
    have fix : ∀ e : X.space → Y.space,
        UnitBall.val (PY.symm (e (PX q))) ∈ ball (0 : E₄) r →
          i (UnitBall.val (PY.symm (e (PX q)))) = e (PX q) := fun e he => by
      show PY (UnitBall.retract (s _)) = _
      rw [hsfix _ ((mem_ball_zero_iff.1 he).le.trans (le_max_left r 0)),
        show UnitBall.retract (UnitBall.val (PY.symm (e (PX q)))) = PY.symm (e (PX q)) from
          UnitBall.val_injective (UnitBall.coe_retract (UnitBall.norm_val_le _)),
        PY.apply_symm_apply]
    rw [← fix e (hrK (Or.inl ⟨q, rfl⟩)), hΦi]
    show i (Θ' 1 (Λ 1 _)) = _
    rw [← hΘe q, (hΛΘ 1 _).1, hΘe' q]
    exact fix e' (hrK (Or.inr ⟨q, rfl⟩))

/-- **Any position of the inner ball.**  Every cobordism is carried to one whose inner ball is any
given positive embedding in the interior. -/
theorem exists_equivalent_embedding_eq {X Y : BallLink} (f : BallCobordism X Y)
    {e : X.space → Y.space} (he : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e) (hinj : Injective e)
    (ho : X.orientation.Preserves Y.orientation e) (hr : range e ⊆ (𝓡∂ 4).interior Y.space) :
    ∃ g : BallCobordism X Y, (∀ x, g.embedding x = e x) ∧ IsCarriedTo f g := by
  obtain ⟨U, ψ, hU, hbU, hψ, hfe⟩ := exists_isotopy_carrying f.contMDiff_embedding' he
    f.injective_embedding' hinj f.preserves_embedding' ho f.range_subset_interior' hr
  obtain ⟨g, hg, -, hfg⟩ := exists_equivalent_of_isotopy f hU hbU hψ
  exact ⟨g, fun x => (hg x).trans (hfe x), hfg⟩

/-- The class of any cobordism has a representative with the inner ball of any other one. -/
theorem exists_homMk_eq_embedding_eq {X Y : BallLink} (f h : BallCobordism X Y) :
    ∃ g : BallCobordism X Y, (∀ x, g.embedding x = h.embedding x) ∧
      BallCat.homMk f = BallCat.homMk g := by
  obtain ⟨g, hg, hfg⟩ := exists_equivalent_embedding_eq f h.contMDiff_embedding'
    h.injective_embedding' h.preserves_embedding' h.range_subset_interior'
  exact ⟨g, hg, FurtherNotions.LinkedBalls.homMk_eq_of_isCarriedTo hfg⟩

/-- **One class, two positions of the inner ball.**  Cobordisms of the ball with the unknot with
different embeddings can have the same class. -/
theorem exists_homMk_eq_and_embedding_ne :
    ∃ f g : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      (∃ x, f.embedding x ≠ g.embedding x) ∧ BallCat.homMk f = BallCat.homMk g :=
  let ⟨f, g, h, hfg⟩ := exists_equivalent_and_embedding_ne
  ⟨f, g, h, FurtherNotions.LinkedBalls.homMk_eq_of_isCarriedTo hfg⟩

end KhovanovStudies.Ball

end
