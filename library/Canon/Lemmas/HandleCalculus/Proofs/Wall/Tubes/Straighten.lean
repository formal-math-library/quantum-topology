/-
Tubes with one core differ by a fibrewise linear map, up to isotopy.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.FamilyEmbedding
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Straightening a circle tube in the coordinates of another

Two circle tubes of a closed four-manifold with the same parametrised core differ, after an
ambient isotopy and near the core, by a fibrewise linear map with positive determinant: the
transition map is joined to its differential along the normal spaces by straight lines.

## Main definitions

* `HandleCalculus.Wall.coverModel`: the covering of the model tube by four-space.
* `HandleCalculus.Wall.linearTube`: a tube precomposed with a fibrewise linear map.

## Main results

* `HandleCalculus.Wall.IsCircleTube.exists_straighten`: straightening.
-/

open Set Function Filter Topology Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

/-- The covering of the model tube about a circle by the product of the normal space and the
line. -/
def coverModel (x : EuclideanSpace ℝ (Fin 3) × ℝ) : CircleModel :=
  (x.1, Circle.exp x.2)

/-- A map on the model tube precomposed with a family of linear maps of the normal space. -/
def linearTube {M : Type*} (T : CircleModel → M)
    (g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (p : CircleModel) : M :=
  T (g p.2 p.1, p.2)

/-- The covering of the model tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coverModel :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ((𝓡 3).prod (𝓡 1)) ∞ coverModel := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph.prodMap
    Manifold.isLocalDiffeomorph_circleExp

variable {Z : ClosedFour} {T T' : CircleModel → Z.carrier}

/-- The inverse of a circle tube is smooth on its range. -/
theorem IsCircleTube.contMDiffOn_invFun (hT : IsCircleTube Z T) :
    ContMDiffOn (𝓡∂ 4) ((𝓡 3).prod (𝓡 1)) ∞ (invFun T) (range T) := by
  have : Nonempty CircleModel := ⟨(0, 1)⟩
  rintro _ ⟨p, rfl⟩
  have hd := hT.isLocalDiffeomorph p
  refine (hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
  exact hT.injective ((invFun_eq (f := T) (b := y) ⟨hd.localInverse y, hy⟩).trans hy.symm)

/-- A fibrewise linear map with positive orientation has positive determinants. -/
theorem det_pos_of_preservesAt
    {g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g)
    {θ : Circle} (hinj : Injective (g θ))
    (h : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (fun p : CircleModel => (g p.2 p.1, p.2)) (0, θ)) :
    0 < LinearMap.det (g θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo
      (g θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj).toContinuousLinearEquiv
  have hA : ∀ a, A a = g θ a := fun _ => rfl
  let q : CircleModel → CircleModel := fun p => (g p.2 p.1, p.2)
  have hq : ContMDiff ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ q :=
    ((hg.comp contMDiff_snd).clm_apply contMDiff_fst).prodMk contMDiff_snd
  have hP : ContMDiff ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (Prod.map A id : CircleModel → CircleModel) :=
    (A.toContinuousLinearMap.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hval : (Prod.map A id : CircleModel → CircleModel) (0, θ) = q (0, θ) :=
    Prod.ext (hA 0) rfl
  have heq : ∀ v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1),
      mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) (Prod.map A id) ((0, θ) : CircleModel) v =
        mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) q (0, θ) v := fun v => by
    refine (mfderiv_prod_eq_add_apply (hP.mdifferentiableAt (by simp))).trans
      (Eq.trans ?_ (mfderiv_prod_eq_add_apply (hq.mdifferentiableAt (by simp))).symm)
    have h1 : (fun a : EuclideanSpace ℝ (Fin 3) =>
        (Prod.map A id : CircleModel → CircleModel) (a, θ)) = fun a => q (a, θ) :=
      funext fun a => Prod.ext (hA a) rfl
    have h2 : (fun θ' : Circle => (Prod.map A id : CircleModel → CircleModel) (0, θ')) =
        fun θ' => q (0, θ') :=
      funext fun θ' => Prod.ext (by simp [q]) rfl
    show mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 1))
        (fun a => (Prod.map A id : CircleModel → CircleModel) (a, θ)) (0 : EuclideanSpace ℝ (Fin 3))
          v.1 +
      mfderiv (𝓡 1) ((𝓡 3).prod (𝓡 1))
        (fun θ' => (Prod.map A id : CircleModel → CircleModel) (0, θ')) θ v.2 = _
    rw [h1, h2]
    rfl
  obtain ⟨B, hB, hBo⟩ := h
  have hprod : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation)
      (Prod.map A id : CircleModel → CircleModel) (0, θ) := by
    refine ⟨B, fun v => (hB v).trans (heq v).symm, hBo.trans ?_⟩
    rw [hval]
  have hfst := Manifold.Orientation.PreservesAt.fst_of_prodMap hprod
    (Surface.circleOrientation.preservesAt_id θ)
    (by
      show Bijective (mfderiv (𝓡 3) (𝓡 3) A 0)
      rw [mfderiv_eq_fderiv, A.fderiv]
      exact A.bijective)
    ((A.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    mdifferentiableAt_id
  rcases lt_trichotomy (LinearMap.det (g θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) 0
    with hlt | h0 | hgt
  · exact absurd ((Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff A).2 hlt 0)
      hfst.not_neg
  · exact absurd h0 (A.toLinearEquiv.isUnit_det').ne_zero
  · exact hgt

/-- The angle from a point of the circle to another is smooth off the antipode. -/
theorem contMDiffAt_arg_mul_inv {P : Type*} [TopologicalSpace P] {EP : Type*}
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] {u v : P → Circle} {p : P}
    (hu : ContMDiffAt IP (𝓡 1) ∞ u p) (hv : ContMDiffAt IP (𝓡 1) ∞ v p)
    (h : ((u p * (v p)⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt IP 𝓘(ℝ) ∞ (fun q => ((u q * (v q)⁻¹ : Circle) : ℂ).arg) p :=
  (Manifold.contDiffAt_arg h).contMDiffAt.comp p
    (contMDiff_coe_sphere.contMDiffAt.comp p (hu.mul hv.inv))

/-- Two tubes with one parametrised core have a transition map near it, read on the line. -/
theorem IsCircleTube.exists_transition (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    (hcore : ∀ θ, T' (0, θ) = T (0, θ)) :
    ∃ (S : Set CircleModel) (a : CircleModel → EuclideanSpace ℝ (Fin 3)) (d : CircleModel → ℝ),
      IsOpen S ∧ (∀ θ, ((0, θ) : CircleModel) ∈ S) ∧
      ContMDiffOn ((𝓡 3).prod (𝓡 1)) (𝓡 3) ∞ a S ∧ ContMDiffOn ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ) ∞ d S ∧
      (∀ θ, a (0, θ) = 0 ∧ d (0, θ) = 0) ∧
      ∀ p ∈ S, T' p = T (a p, p.2 * Circle.exp (d p)) := by
  let ψ : CircleModel → CircleModel := fun p => invFun T (T' p)
  set W : Set CircleModel := T' ⁻¹' range T
  have hW : IsOpen W := hT.isOpen_range.preimage hT'.isLocalDiffeomorph.contMDiff.continuous
  have hψ : ContMDiffOn ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ ψ W :=
    hT.contMDiffOn_invFun.comp hT'.isLocalDiffeomorph.contMDiff.contMDiffOn fun _ hp => hp
  set S : Set CircleModel :=
    W ∩ (fun p => (((ψ p).2 * p.2⁻¹ : Circle) : ℂ)) ⁻¹' Complex.slitPlane with hS
  have hψ0 : ∀ θ, ψ (0, θ) = (0, θ) := fun θ => by
    show invFun T (T' (0, θ)) = _
    rw [hcore, leftInverse_invFun hT.injective]
  refine ⟨S, fun p => (ψ p).1, fun p => (((ψ p).2 * p.2⁻¹ : Circle) : ℂ).arg,
    ContinuousOn.isOpen_inter_preimage ?_ hW Complex.isOpen_slitPlane, fun θ => ?_, ?_, ?_,
    fun θ => ?_, fun p hp => ?_⟩
  · exact continuous_subtype_val.comp_continuousOn
      ((continuous_snd.comp_continuousOn hψ.continuousOn).mul
        (continuous_snd.inv.continuousOn))
  · refine ⟨⟨_, (hcore θ).symm⟩, ?_⟩
    show (((ψ (0, θ)).2 * θ⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [hψ0]
    simp
  · exact contMDiff_fst.comp_contMDiffOn (hψ.mono inter_subset_left)
  · exact fun p hp => (contMDiffAt_arg_mul_inv
      (contMDiffAt_snd.comp p (hψ.contMDiffAt (hW.mem_nhds hp.1))) contMDiffAt_snd
      hp.2).contMDiffWithinAt
  · refine ⟨congrArg Prod.fst (hψ0 θ), ?_⟩
    show (((ψ (0, θ)).2 * θ⁻¹ : Circle) : ℂ).arg = 0
    rw [hψ0]
    simp
  · rw [Circle.exp_arg, mul_comm, inv_mul_cancel_right]
    exact (invFun_eq hp.1).symm

/-- The differential, on the axis, of the straight line from a map which vanishes on the axis to
its differential along the normal space, with the height straightened likewise. -/
theorem exists_hasFDerivAt_lineMap {A : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {G : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    {s : ℝ} (hA : HasFDerivAt A (fderiv ℝ A (0, s)) (0, s))
    (hD : HasFDerivAt D (fderiv ℝ D (0, s)) (0, s)) (hA0 : ∀ u : ℝ, A (0, u) = 0)
    (hD0 : ∀ u : ℝ, D (0, u) = 0)
    (hGs : G s = (fderiv ℝ A (0, s)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) (t : ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((1 - t) • A x + t • G x.2 x.1, x.2 + (1 - t) * D x)) L (0, s) ∧
      (∀ v, L v = (G s v.1, v.2 + (1 - t) * fderiv ℝ D (0, s) (v.1, 0))) := by
  have hdG : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × ℝ => G x.2 x.1)
      ((G s).comp (ContinuousLinearMap.fst ℝ _ _) +
        ((fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) × ℝ => G x.2) (0, s)).flip
          (0 : EuclideanSpace ℝ (Fin 3)))) ((0 : EuclideanSpace ℝ (Fin 3)), s) :=
    ((hG.comp contDiff_snd).differentiable (by simp)
      ((0 : EuclideanSpace ℝ (Fin 3)), s)).hasFDerivAt.clm_apply hasFDerivAt_fst
  refine ⟨_, ((hA.const_smul (1 - t)).add (hdG.const_smul t)).prodMk
    (hasFDerivAt_snd.add (hD.const_smul (1 - t))), fun v => ?_⟩
  have haxis : ∀ r : ℝ, fderiv ℝ A ((0 : EuclideanSpace ℝ (Fin 3)), s) (0, r) = 0 ∧
      fderiv ℝ D ((0 : EuclideanSpace ℝ (Fin 3)), s) (0, r) = 0 := fun r => by
    have h1 : HasFDerivAt (fun u : ℝ => A ((0 : EuclideanSpace ℝ (Fin 3)), u)) _ s :=
      hA.comp s (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 3)) s)
    have h2 : HasFDerivAt (fun u : ℝ => D ((0 : EuclideanSpace ℝ (Fin 3)), u)) _ s :=
      hD.comp s (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 3)) s)
    exact ⟨DFunLike.congr_fun (h1.unique ((hasFDerivAt_const _ s).congr_of_eventuallyEq
      (Eventually.of_forall hA0))) r, DFunLike.congr_fun (h2.unique
      ((hasFDerivAt_const _ s).congr_of_eventuallyEq (Eventually.of_forall hD0))) r⟩
  obtain ⟨v, r⟩ := v
  have hv : ((v, r) : EuclideanSpace ℝ (Fin 3) × ℝ) = (v, 0) + (0, r) := by simp
  have h2 : fderiv ℝ A (0, s) (v, r) = G s v := by
    rw [hGs, hv, map_add, (haxis r).1, add_zero]
    rfl
  have h3 : fderiv ℝ D (0, s) (v, r) = fderiv ℝ D (0, s) (v, 0) := by
    rw [hv, map_add, (haxis r).2, add_zero]
  refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, h2,
      ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_fst',
      map_zero, add_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
  · simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, h3]

/-- The differential of a tube read on the covering is bijective. -/
theorem IsCircleTube.bijective_mfderiv_cover {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4)
      (fun y => T (coverModel y)) x) := by
  have hc := isLocalDiffeomorph_coverModel
  rw [show (fun y => T (coverModel y)) = T ∘ coverModel from rfl,
    mfderiv_comp _ (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))]
  exact ((hT.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    ((hc x).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The differential of a tube after a map of the covering which fixes a point. -/
theorem IsCircleTube.mfderiv_cover_comp {T : CircleModel → Z.carrier} (hT : IsCircleTube Z T)
    {Λ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ}
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hΛ : HasFDerivAt Λ L x) (hx : Λ x = x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (coverModel (Λ y))) x =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (coverModel y)) x).comp L := by
  have hc := isLocalDiffeomorph_coverModel
  refine (mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)) (g := fun y => T (coverModel y))
    (f := Λ) x ((hT.isLocalDiffeomorph.contMDiff.comp hc.contMDiff).mdifferentiableAt (by simp))
    hΛ.hasMFDerivAt.mdifferentiableAt).trans ?_
  rw [hΛ.hasMFDerivAt.mfderiv]
  have key : ∀ q, q = x → ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4)
      (fun y => T (coverModel y)) q).comp L :
        EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (coverModel y)) x).comp L := by
    rintro q rfl
    rfl
  exact key _ hx

/-- Two tubes with one core are joined near it by straight lines to the second one read through
a fibrewise linear map, through maps with bijective differential along the core. -/
theorem IsCircleTube.exists_lineFamily (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    (hcore : ∀ θ, T' (0, θ) = T (0, θ)) :
    ∃ (g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (S : Set CircleModel) (F : ℝ × CircleModel → Z.carrier),
      ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g ∧
      (∀ θ, Injective (g θ)) ∧ IsOpen S ∧ (∀ θ, ((0, θ) : CircleModel) ∈ S) ∧
      ContMDiffOn (𝓘(ℝ).prod ((𝓡 3).prod (𝓡 1))) (𝓡∂ 4) ∞ F (univ ×ˢ S) ∧
      (∀ t θ, F (t, (0, θ)) = T (0, θ)) ∧ (∀ p ∈ S, F (0, p) = T' p) ∧
      (∀ p, F (1, p) = linearTube T g p) ∧
      ∀ t θ, Bijective (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun p => F (t, p))
        ((0 : EuclideanSpace ℝ (Fin 3)), θ)) := by
  obtain ⟨S, a, d, hS, hS0, ha, hd, hzero, htrans⟩ := hT.exists_transition hT' hcore
  set c := coverModel
  have hc := isLocalDiffeomorph_coverModel
  set S' : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := c ⁻¹' S
  have hS' : IsOpen S' := hS.preimage hc.contMDiff.continuous
  have ha' : ContDiffOn ℝ ∞ (fun x => a (c x)) S' :=
    contMDiffOn_iff_contDiffOn.1 (ha.comp hc.contMDiff.contMDiffOn fun _ hx => hx)
  have hd' : ContDiffOn ℝ ∞ (fun x => d (c x)) S' :=
    contMDiffOn_iff_contDiffOn.1 (hd.comp hc.contMDiff.contMDiffOn fun _ hx => hx)
  set g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun θ => fderiv ℝ (fun v => a (v, θ)) 0 with hgdef
  have hD : ∀ s : ℝ, HasFDerivAt (fun x => a (c x))
      (fderiv ℝ (fun x => a (c x)) (0, s)) ((0 : EuclideanSpace ℝ (Fin 3)), s) := fun s =>
    ((ha'.differentiableOn (by simp) _ (hS0 _)).differentiableAt
      (hS'.mem_nhds (hS0 _))).hasFDerivAt
  have hgexp : ∀ s : ℝ, g (Circle.exp s) = (fderiv ℝ (fun x => a (c x)) (0, s)).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) := fun s => by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => a (c (v, s)))
        ((fderiv ℝ (fun x => a (c x)) (0, s)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) 0 :=
      HasFDerivAt.comp (f := fun v : EuclideanSpace ℝ (Fin 3) => (v, s)) 0 (hD s)
        (hasFDerivAt_prodMk_left (0 : EuclideanSpace ℝ (Fin 3)) s)
    exact h1.fderiv
  have hgsm : ContDiff ℝ ∞ fun s : ℝ => g (Circle.exp s) := by
    simp only [hgexp]
    refine ContDiff.clm_comp ?_ contDiff_const
    exact (ha'.fderiv_of_isOpen hS' (m := ∞) (by simp)).comp_contDiff
      (contDiff_const.prodMk contDiff_id) fun s => hS0 _
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g :=
    fun θ => by
      obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
      have hl := Manifold.isLocalDiffeomorph_circleExp (n := ∞) s
      refine (hgsm.contMDiff.contMDiffAt.comp _
        hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
      exact congrArg g hy.symm
  -- the straight lines from the transition map to its differential
  let F : ℝ × CircleModel → Z.carrier := fun q =>
    T ((1 - q.1) • a q.2 + q.1 • g q.2.2 q.2.1, q.2.2 * Circle.exp ((1 - q.1) * d q.2))
  have hFS : ContMDiffOn (𝓘(ℝ).prod ((𝓡 3).prod (𝓡 1))) (𝓡∂ 4) ∞ F (univ ×ˢ S) := by
    refine hT.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact (((contMDiff_const.sub contMDiff_fst).contMDiffOn).smul
        (ha.comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)).add
        ((contMDiff_fst.smul ((hg.comp (contMDiff_snd.comp contMDiff_snd)).clm_apply
          (contMDiff_fst.comp contMDiff_snd))).contMDiffOn)
    · exact (contMDiff_snd.comp contMDiff_snd).contMDiffOn.mul
        (Manifold.isLocalDiffeomorph_circleExp.contMDiff.comp_contMDiffOn
          (((contMDiff_const.sub contMDiff_fst).contMDiffOn).mul
            (hd.comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)))
  have hF0 : ∀ t θ, F (t, (0, θ)) = T (0, θ) := fun t θ => by
    simp [F, (hzero θ).1, (hzero θ).2]
  have hFzero : ∀ p ∈ S, F (0, p) = T' p := fun p hp => by
    rw [htrans p hp]
    simp [F]
  -- the slices are local diffeomorphisms along the core
  have hslice : ∀ t s : ℝ, ∃ L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ,
      (∀ v, L v = (g (Circle.exp s) v.1,
        v.2 + (1 - t) * fderiv ℝ (fun x => d (c x)) (0, s) (v.1, 0))) ∧
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun x => F (t, c x)) (0, s) =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (c y)) (0, s)).comp L := by
    intro t s
    obtain ⟨L, hL, hLv⟩ := exists_hasFDerivAt_lineMap (A := fun x => a (c x))
      (D := fun x => d (c x)) (G := fun u => g (Circle.exp u)) hgsm (hD s)
      ((hd'.differentiableOn (by simp) _ (hS0 _)).differentiableAt
        (hS'.mem_nhds (hS0 _))).hasFDerivAt (fun u => (hzero _).1) (fun u => (hzero _).2)
      (hgexp s) t
    refine ⟨L, hLv, ?_⟩
    have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun x => F (t, c x)) (0, s) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (coverModel
          ((1 - t) • a (c y) + t • g (Circle.exp y.2) y.1, y.2 + (1 - t) * d (c y)))) (0, s) :=
      Filter.EventuallyEq.mfderiv_eq (Eventually.of_forall fun x => by
        simp only [F, c, coverModel, Circle.exp_add])
    exact h1.trans
      (hT.mfderiv_cover_comp hL (by simp [c, coverModel, (hzero _).1, (hzero _).2]))
  have hginj : ∀ θ, Injective (g θ) := fun θ => by
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
    obtain ⟨L, hL, hLd⟩ := hslice 0 s
    have hb : Injective L := fun u v huv => by
      have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun x => F (0, c x)) (0, s) =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T' (c y)) (0, s) :=
        Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hS'.mem_nhds (hS0 _)) fun x hx =>
          hFzero (c x) hx)
      refine (hT'.bijective_mfderiv_cover ((0 : EuclideanSpace ℝ (Fin 3)), s)).1 ?_
      rw [← h2, hLd]
      exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun y => T (c y)) (0, s))
        huv
    intro v w h
    have hh : L (v, -fderiv ℝ (fun x => d (c x)) (0, s) (v, 0)) =
        L (w, -fderiv ℝ (fun x => d (c x)) (0, s) (w, 0)) := by
      exact (hL _).trans ((Prod.ext h (by simp)).trans (hL _).symm)
    exact congrArg Prod.fst (hb hh)
  have hbij : ∀ t : ℝ, ∀ θ : Circle, Bijective (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4)
      (fun p => F (t, p)) ((0 : EuclideanSpace ℝ (Fin 3)), θ)) := fun t θ => by
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
    obtain ⟨L, hL, hLd⟩ := hslice t s
    have hb : Injective L := fun u v huv => by
      rw [hL, hL] at huv
      have h3 := hginj _ (congrArg Prod.fst huv)
      have h2 := congrArg Prod.snd huv
      simp only [h3] at h2
      exact Prod.ext h3 (add_right_cancel h2)
    have hLb : Bijective L :=
      ⟨hb, (LinearMap.injective_iff_surjective
        (f := (L : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ))).1 hb⟩
    have hbc := (hT.bijective_mfderiv_cover ((0 : EuclideanSpace ℝ (Fin 3)), s)).comp hLb
    have hFc : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun p => F (t, p))
        (c ((0 : EuclideanSpace ℝ (Fin 3)), s)) :=
      ((hFS.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun p (hp : p ∈ S) =>
        ⟨trivial, hp⟩).contMDiffAt (hS.mem_nhds (hS0 _))).mdifferentiableAt (by simp)
    have h4 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) (fun x => F (t, c x)) (0, s) =
        (mfderiv ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (fun p => F (t, p))
          (c ((0 : EuclideanSpace ℝ (Fin 3)), s))).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ((𝓡 3).prod (𝓡 1)) c (0, s)) :=
      mfderiv_comp _ hFc (hc.contMDiff.mdifferentiableAt (by simp))
    rw [h4] at hLd
    refine (Bijective.of_comp_iff _
      ((hc ((0 : EuclideanSpace ℝ (Fin 3)), s)).mfderivToContinuousLinearEquiv
        (by simp)).bijective).1 ?_
    exact ⟨fun u v h => hbc.1 ((DFunLike.congr_fun hLd u).symm.trans
      (h.trans (DFunLike.congr_fun hLd v))), fun y => (hbc.2 y).imp fun v hv =>
      (DFunLike.congr_fun hLd v).trans hv⟩
  exact ⟨g, S, F, hg, hginj, hS, hS0, hFS, hF0, hFzero,
    fun p => by simp [F, linearTube], hbij⟩

/-- A fibrewise linear change of a tube which agrees near a core point with a positive map has
positive determinant there. -/
theorem IsCircleTube.det_pos_of_eventuallyEq (hT : IsCircleTube Z T)
    {g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g)
    {θ : Circle} (hinj : Injective (g θ)) {f : CircleModel → Z.carrier}
    (hf : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      Z.orientation f ((0 : EuclideanSpace ℝ (Fin 3)), θ))
    (hev : linearTube T g =ᶠ[𝓝 ((0 : EuclideanSpace ℝ (Fin 3)), θ)] f) :
    0 < LinearMap.det (g θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  let q : CircleModel → CircleModel := fun p => (g p.2 p.1, p.2)
  have hq : ContMDiff ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ q :=
    ((hg.comp contMDiff_snd).clm_apply contMDiff_fst).prodMk contMDiff_snd
  refine det_pos_of_preservesAt hg hinj ?_
  have h1 : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
      Z.orientation (T ∘ q) ((0 : EuclideanSpace ℝ (Fin 3)), θ) :=
    hf.congr_of_eventuallyEq hev.symm
  exact Manifold.Orientation.PreservesAt.of_comp_left (hT.preserves _) h1
    (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))

/-- **Straightening.**  A tube with the core of another is moved by an ambient isotopy supported
in any open set about the core to agree near it with the other precomposed by a fibrewise linear
map of positive determinant. -/
theorem IsCircleTube.exists_straighten (hT : IsCircleTube Z T) (hT' : IsCircleTube Z T')
    (hcore : ∀ θ, T' (0, θ) = T (0, θ)) {U : Set Z.carrier} (hU : IsOpen U)
    (hTU : circleCore T ⊆ U) :
    ∃ (g : Circle → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (ε : ℝ),
      ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∞ g ∧
      (∀ θ, 0 < LinearMap.det (g θ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) ∧
      IsAmbientIsotopy Z U Φ ∧ (∀ t θ, Φ t (T (0, θ)) = T (0, θ)) ∧ 0 < ε ∧
      ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (T' p) = linearTube T g p := by
  obtain ⟨g, S, F, hg, hginj, hS, hS0, hFS, hF0, hFzero, hFone, hbij⟩ :=
    hT.exists_lineFamily hT' hcore
  -- the uniform neighbourhood of the core
  set K : Set CircleModel := ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ
  set O : Set (ℝ × CircleModel) := (univ ×ˢ S) ∩ F ⁻¹' U
  have hO : IsOpen O := hFS.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hS) hU
  have hKO : Icc (0 : ℝ) 1 ×ˢ K ⊆ O := by
    rintro ⟨t, v, θ⟩ ⟨-, hv, -⟩
    rw [mem_singleton_iff] at hv
    subst hv
    refine ⟨⟨trivial, hS0 θ⟩, ?_⟩
    show F (t, (0, θ)) ∈ U
    rw [hF0]
    exact hTU ⟨(0, θ), rfl, rfl⟩
  obtain ⟨N, hN, hKN, hNO, hNemb⟩ := exists_open_injOn_family hO (hFS.mono inter_subset_left)
    (isCompact_singleton.prod isCompact_univ) hKO
    (fun t _ => by
      rintro ⟨v, θ⟩ ⟨hv, -⟩ ⟨w, θ'⟩ ⟨hw, -⟩ h
      rw [mem_singleton_iff] at hv hw
      subst hv hw
      exact hT.injective ((hF0 t θ).symm.trans (h.trans (hF0 t θ'))))
    (fun t _ p hp => by
      obtain ⟨v, θ⟩ := p
      obtain rfl : v = 0 := hp.1
      exact hbij t θ)
  obtain ⟨u, w, hu, -, h0u, hwu, huw⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_univ (X := Circle)) hN hKN
  obtain ⟨ε, hε, hεu⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (h0u (mem_singleton _)))
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 3)) ε ×ˢ (univ : Set Circle) ⊆ N :=
    (prod_mono hεu hwu).trans huw
  have hFN : ContMDiffOn (𝓘(ℝ).prod ((𝓡 3).prod (𝓡 1))) (𝓡∂ 4) ∞ F (Icc (0 : ℝ) 1 ×ˢ N) :=
    hFS.mono (hNO.trans inter_subset_left)
  have hC : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ε ×ˢ (univ : Set Circle)) :=
    (isCompact_closedBall _ ε).prod isCompact_univ
  obtain ⟨Φ, σ, hΦ, -, -, hσ1, hσI, htrack⟩ := exists_ambientIsotopy_of_family
    (I' := (𝓡 3).prod (𝓡 1)) (X := CircleModel) (F := F) hN hFN hC hball
    (fun t ht => (hNemb t ht).1.mono hball) (fun t ht p hp => (hNemb t ht).2 p (hball hp)) hU
    fun t ht p hp => (hNO (mk_mem_prod ht (hball hp))).2
  have hend : ∀ p : CircleModel, ‖p.1‖ ≤ ε → Φ 1 (T' p) = linearTube T g p := fun p hp => by
    have hp' : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ε ×ˢ (univ : Set Circle) :=
      ⟨mem_closedBall_zero_iff.2 hp, trivial⟩
    rw [← hFzero p (hNO (mk_mem_prod (left_mem_Icc.2 zero_le_one) (hball hp'))).1.2, htrack 1 p hp',
      hσ1, hFone]
  have hfix : ∀ t θ, Φ t (T (0, θ)) = T (0, θ) := fun t θ => by
    have h := htrack t (0, θ) ⟨mem_closedBall_self hε.le, trivial⟩
    rw [hF0, hF0] at h
    exact h
  refine ⟨g, Φ, ε, hg, fun θ =>
    hT.det_pos_of_eventuallyEq (f := Φ 1 ∘ T') hg (hginj θ) ?_ ?_, hΦ, hfix, hε, hend⟩
  · exact (hΦ.preserves 1 _).comp (hT'.preserves ((0 : EuclideanSpace ℝ (Fin 3)), θ))
      ((Φ 1).mdifferentiable (by simp) _)
      (hT'.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  · exact eventually_of_mem (prod_mem_nhds (closedBall_mem_nhds _ hε) univ_mem) fun p hp =>
      (hend p (mem_closedBall_zero_iff.1 hp.1)).symm

end HandleCalculus.Wall
