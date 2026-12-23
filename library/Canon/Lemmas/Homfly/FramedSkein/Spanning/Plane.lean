/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Annulus
import Canon.Lemmas.Homfly.FramedSkein.UnknotTube

/-!
# The empty link spans the framed skein of three-space

The plane is embedded in the annulus as an open half plane of the punctured plane, so that over
every closed curve of the plane there is a knot which is a scalar in the skein of the annulus.
By the induction on diagrams the whole skein of the thickened plane goes to scalars, and the
embedding followed by the unknotted tube is isotopic to the identity of three-space.

## Main definitions

* `Homfly.PlaneSpanning.halfPlaneChart`: the embedding of the plane in the annulus.
* `Homfly.PlaneSpanning.tubeMove`: the isotopy of three-space.

## Main results

* `Homfly.FramedSkein.exists_mk_eq_smul_empty`: the empty link spans the skein of three-space.
-/

open Set Function Skein Real
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- The image of a diagram under an embedding of surfaces is a diagram. -/
theorem IsDiagram.comp_embedding {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H} {J' : ModelWithCorners ℝ E' H'}
    {F F' : Type*} [TopologicalSpace F] [ChartedSpace H F] [TopologicalSpace F']
    [ChartedSpace H' F'] [BoundarylessManifold J' F'] {n : ℕ} {γ : Fin n → ℝ → F}
    (h : IsDiagram J γ) {ψ : F → F'} (hψ : ContMDiff J J' ∞ ψ) (hinj : Injective ψ)
    (hd : ∀ x, Injective (mfderiv J J' ψ x)) :
    IsDiagram J' fun i t => ψ (γ i t) := by
  set D : F → (E →L[ℝ] E') := fun x => mfderiv J J' ψ x with hD
  have hvel : ∀ i t, pathVelocity J' (fun t => ψ (γ i t)) t = D (γ i t) (pathVelocity J (γ i) t) :=
    fun i t => by
      unfold pathVelocity
      rw [show mfderiv 𝓘(ℝ, ℝ) J' (fun t => ψ (γ i t)) t =
          (mfderiv J J' ψ (γ i t)).comp (mfderiv 𝓘(ℝ, ℝ) J (γ i) t) from
        mfderiv_comp (g := ψ) t (hψ.mdifferentiableAt (by simp))
          ((h.contMDiff i).mdifferentiableAt (by simp))]
      rfl
  refine ⟨fun i => hψ.comp (h.contMDiff i), fun i t => congrArg ψ (h.periodic i t),
    fun i t h0 => h.velocity_ne_zero i t (hd (γ i t) ?_),
    fun _ _ => BoundarylessManifold.isInteriorPoint, fun i t j t' he hne => ?_,
    fun i t j t' l t'' he he' hne => h.eq_or_eq i t j t' l t'' (hinj he) (hinj he') hne⟩
  · exact ((hvel i t).symm.trans h0).trans (map_zero (D (γ i t))).symm
  · rw [hvel, hvel, ← hinj he]
    refine LinearIndependent.pair_iff.2 fun a c hac =>
      LinearIndependent.pair_iff.1 (h.transverse i t j t' (hinj he) hne) a c (hd (γ i t) ?_)
    show D (γ i t) _ = D (γ i t) 0
    rw [map_add, map_smul, map_smul, map_zero]
    exact hac

end Goldman

namespace Homfly.PlaneSpanning

/-- The plane, oriented first coordinate first. -/
def planeProd : Manifold.Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  Manifold3.realLine.prod Manifold3.realLine

/-- The change of coordinates before the half plane is wound on the annulus. -/
def halfPlaneCoord (q : ℝ × ℝ) : ℝ × ℝ :=
  (arctan q.2, -q.1 - Real.log (1 + q.2 ^ 2) / 2)

/-- The embedding of the plane in the annulus: `(x, y)` goes to the point `e^x (1, y)` of the
punctured plane. -/
def halfPlaneChart (q : ℝ × ℝ) : Circle × ℝ :=
  Prod.map Circle.exp (id : ℝ → ℝ) (halfPlaneCoord q)

/-- The change of coordinates is smooth. -/
theorem contDiff_halfPlaneCoord : ContDiff ℝ ∞ halfPlaneCoord :=
  (Real.contDiff_arctan.comp contDiff_snd).prodMk
    (contDiff_fst.neg.sub (((contDiff_const.add (contDiff_snd.pow 2)).log
      fun q => ne_of_gt (by positivity)).div_const 2))

/-- The embedding is smooth. -/
theorem contMDiff_halfPlaneChart :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ halfPlaneChart := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ halfPlaneCoord :=
    ContMDiff.prodMk ((Real.contDiff_arctan.contMDiff).comp contMDiff_snd)
      (contMDiff_fst.neg.sub ((((contDiff_const.add (contDiff_id.pow 2)).log
        fun t : ℝ => ne_of_gt (show (0 : ℝ) < 1 + t ^ 2 by positivity)).div_const
          2).contMDiff.comp contMDiff_snd))
  exact (contMDiff_circleExp.prodMap contMDiff_id).comp h

/-- The embedding is injective. -/
theorem injective_halfPlaneChart : Injective halfPlaneChart := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [halfPlaneChart, halfPlaneCoord, Prod.map, id, Prod.mk.injEq] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1
  have hm0 : m = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one (abs_lt.2
    ⟨by nlinarith [arctan_lt_pi_div_two y', neg_pi_div_two_lt_arctan y, Real.pi_pos],
      by nlinarith [neg_pi_div_two_lt_arctan y', arctan_lt_pi_div_two y, Real.pi_pos]⟩)
  have hy : y = y' := arctan_injective (by rw [hm, hm0]; simp)
  subst hy
  exact Prod.ext (by linarith [h.2]) rfl

/-- The embedding keeps orientation. -/
theorem preserves_halfPlaneChart :
    planeProd.Preserves Skein.annulusOrientation halfPlaneChart := fun q => by
  have hp : (1 + q.2 ^ 2) ≠ 0 := ne_of_gt (by positivity)
  have hd : HasFDerivAt halfPlaneCoord
      ((((0 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / (1 + q.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(q.2 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    have h1 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
    have h0 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)
    refine (h1.arctan.prodMk (h0.neg.sub ((((h1.pow 2).const_add 1).log hp).mul_const'
      (1 / 2 : ℝ)))).congr_fderiv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
    · refine ContinuousLinearMap.ext fun w => ?_
      simp
      field_simp
      ring
    · intro w
      simp [halfPlaneCoord]
      ring
  refine Manifold.Orientation.PreservesAt.comp (g := Prod.map Circle.exp (id : ℝ → ℝ))
    (f := halfPlaneCoord) (Lens.preserves_annulusCover _)
    (Manifold.Orientation.preservesAt_plane_of_det_pos rfl rfl hd (by
      rw [Manifold.det_plane_linear]
      simp
      positivity))
    (Lens.mdifferentiable_annulusCover _) (Manifold.hasMFDerivAt_plane hd).mdifferentiableAt

/-- Three-space as the thickened plane. -/
def planeSplit (p : EuclideanSpace ℝ (Fin 3)) : (ℝ × ℝ) × ℝ :=
  ((p 0, p 1), p 2)

/-- The splitting keeps orientation. -/
theorem preserves_planeSplit : (Manifold.Orientation.euclidean 3).Preserves
    (thickenedOrientation planeProd) planeSplit :=
  preserves_splitPlane

/-- The splitting is smooth. -/
theorem contMDiff_planeSplit : ContMDiff (𝓡 3) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ planeSplit :=
  have h : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  ((h 0).prodMk (h 1)).prodMk (h 2)

/-- The splitting is injective. -/
theorem injective_planeSplit : Injective planeSplit := fun p q h => by
  simp only [planeSplit, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2]

/-- The splitting covers the thickened plane once. -/
theorem isLatticeCover_planeSplit :
    IsLatticeCover ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) planeSplit ⊥ :=
  ⟨contMDiff_planeSplit, fun x => injective_mfderiv_of_preserves preserves_planeSplit x,
    fun _ => BoundarylessManifold.isInteriorPoint, fun x y => by
      rw [AddSubgroup.mem_bot, sub_eq_zero, injective_planeSplit.eq_iff]⟩

variable {R : Type*} [CommRing R] {a z δ : R}

/-- The map of skeins induced by the embedding of the plane in the annulus. -/
def planeToAnnulus : FramedSkeinAlgebra planeProd a z δ →ₗ[R]
    FramedSkeinAlgebra Skein.annulusOrientation a z δ :=
  FramedSkein.map (o := thickenedOrientation planeProd)
    (o' := thickenedOrientation Skein.annulusOrientation) (j := Prod.map halfPlaneChart id)
    a z δ (contMDiff_halfPlaneChart.prodMap contMDiff_id)
    (injective_halfPlaneChart.prodMap injective_id)
    (preserves_prodMap_realLine preserves_halfPlaneChart
      (contMDiff_halfPlaneChart.mdifferentiable (by simp)))

/-- The map on a link. -/
theorem planeToAnnulus_mk {n : ℕ} (b : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    planeToAnnulus (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ (fun i p => Prod.map halfPlaneChart id (b i p))
        (hb.comp_of_preserves (contMDiff_halfPlaneChart.prodMap contMDiff_id)
          (injective_halfPlaneChart.prodMap injective_id)
          (preserves_prodMap_realLine preserves_halfPlaneChart
            (contMDiff_halfPlaneChart.mdifferentiable (by simp)))) :=
  FramedSkein.map_mk _ _ _ _ _ _ b hb

/-- The map keeps stacks. -/
theorem planeToAnnulus_stack (x y : FramedSkeinAlgebra planeProd a z δ) :
    planeToAnnulus (x * y) = planeToAnnulus x * planeToAnnulus y := by
  have h : (LinearMap.llcomp R _ _ _ planeToAnnulus).comp
      (FramedSkeinAlgebra.mul planeProd a z δ) =
      ((FramedSkeinAlgebra.mul Skein.annulusOrientation a z δ).compl₂ planeToAnnulus).comp
        planeToAnnulus := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      FramedSkeinAlgebra.mul_mk, planeToAnnulus_mk]
    refine FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
    funext q
    induction i using Fin.addCases <;> simp [Prod.map]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The map as a homomorphism of algebras. -/
def planeAlgHom : FramedSkeinAlgebra planeProd a z δ →ₐ[R]
    FramedSkeinAlgebra Skein.annulusOrientation a z δ :=
  AlgHom.ofLinearMap planeToAnnulus
    ((planeToAnnulus_mk Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
      (FramedSkein.mk_congr _ a z δ
        (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0)))
    planeToAnnulus_stack

/-- **In the skein of the annulus every link of the thickened plane is a scalar.** -/
theorem planeToAnnulus_mem_bot (ha : IsUnit a) {n : ℕ} {b : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    planeToAnnulus (FramedSkein.mk _ a z δ b hb) ∈
      (⊥ : Subalgebra R (FramedSkeinAlgebra Skein.annulusOrientation a z δ)) := by
  set A : Subalgebra R (FramedSkeinAlgebra planeProd a z δ) := Subalgebra.comap planeAlgHom ⊥
  suffices h : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hb : IsBandFamily ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun i p => planeSplit (b i p)),
      FramedSkein.mk _ a z δ _ hb ∈ A by
    set e : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[q.1.1, q.1.2, q.2]
    have he : (fun i p => planeSplit (e (b i p))) = b := by
      funext i p
      simp [planeSplit, e]
    obtain ⟨b', rfl⟩ : ∃ b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
        b = fun i p => planeSplit (b' i p) := ⟨_, he.symm⟩
    exact h n b' hb
  intro n b hb
  have hmod : IsBandFamilyMod (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin 3))) b :=
    isLatticeCover_planeSplit.isBandFamilyMod_of_isBandFamily (fun i => by
      have h := hb.1 i
      convert Skein.contDiff_vec3 (contMDiff_iff_contDiff.1 h.fst.fst)
        (contMDiff_iff_contDiff.1 h.fst.snd) (contMDiff_iff_contDiff.1 h.snd) using 1
      funext p
      ext k
      fin_cases k <;> rfl) hb
  obtain ⟨c, hc, hclass, hdiag⟩ := isLatticeCover_planeSplit.exists_isDiagram_coreShadow
    (by simp) (fun g hg => by simp [AddSubgroup.mem_bot.1 hg]) (fun x => rfl)
    (fun x y hxy => Prod.ext
      (by simpa [Diagram.vertProj, planeSplit] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hxy)
      (by simpa [Diagram.vertProj, planeSplit] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hxy))
    hmod
  rw [FramedSkein.mk_congr _ a z δ hclass]
  refine Goldman.mk_mem_of_knots ha (by simp) (fun γ h => ?_) hc hdiag
  have hd : Goldman.IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) fun i t => halfPlaneChart (γ i t) :=
    h.comp_embedding contMDiff_halfPlaneChart injective_halfPlaneChart
      fun x => injective_mfderiv_of_preserves preserves_halfPlaneChart x
  have hy : ContDiff ℝ ∞ fun t => (γ 0 t).2 := contMDiff_iff_contDiff.1 (h.contMDiff 0).snd
  obtain ⟨b₀, hb₀, hcore, he⟩ := FramedAnnulus.exists_windingCore_zero (a := a) (z := z) (δ := δ)
  obtain ⟨g, hg, r, hr, hmem⟩ := FramedAnnulus.exists_mk_liftBands_mem_of_lift
    (S := Subalgebra.toSubmodule (⊥ : Subalgebra R
      (FramedSkeinAlgebra Skein.annulusOrientation a z δ))) ha (k := 0)
    ⟨b₀, hb₀, hcore, by rw [he]; exact Submodule.smul_mem _ δ (one_mem (⊥ : Subalgebra R _))⟩ hd
    (u := fun t => arctan (γ 0 t).2 / (2 * π)) ((Real.contDiff_arctan.comp hy).div_const _)
    (fun t => by simp [h.periodic 0 t])
    (fun t => by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rfl)
  have hg' : Goldman.IsHeights γ g := ⟨hg.contDiff, hg.periodic,
    fun i t j t' he => hg.ne i t j t' (congrArg halfPlaneChart he)⟩
  have hr' : Goldman.IsGap γ g r :=
    ⟨hr.1, fun i t j t' he => hr.2 i t j t' (congrArg halfPlaneChart he)⟩
  refine ⟨g, hg', r, hr', ?_⟩
  refine (Subalgebra.mem_comap ⊥ planeAlgHom _).2 ?_
  show planeToAnnulus (FramedSkein.mk _ a z δ _ _) ∈ (⊥ : Subalgebra R _)
  rw [planeToAnnulus_mk]
  exact hmem

/-- The isotopy of three-space from the identity to the half plane wound on the tube. -/
def tubeMove (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - u) * x 0 + u * exp (x 0), ((1 - u) + u * exp (x 0)) * x 1, x 2]

/-- The isotopy is smooth. -/
theorem contDiff_tubeMove :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => tubeMove q.1 q.2 := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [tubeMove] <;> fun_prop

/-- The stages are smooth. -/
theorem contMDiff_tubeMove (u : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (tubeMove u) :=
  (contDiff_tubeMove.comp (contDiff_const.prodMk contDiff_id)).contMDiff

/-- The stretching factor is positive. -/
theorem tubeMove_factor_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    0 < (1 - u) + u * exp x := by
  rcases hu.2.eq_or_lt with rfl | h
  · simpa using exp_pos x
  · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hu.1 (exp_pos x).le)

/-- The stages are injective. -/
theorem injective_tubeMove {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : Injective (tubeMove u) := by
  intro x y h
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1, v 2)) h
  simp only [tubeMove, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Prod.mk.injEq] at hc
  have hm : StrictMono fun t : ℝ => (1 - u) * t + u * exp t := strictMono_of_deriv_pos fun t => by
    rw [(((hasDerivAt_id' t).const_mul (1 - u)).fun_add
      ((Real.hasDerivAt_exp t).const_mul u)).deriv]
    simpa using tubeMove_factor_pos hu t
  have h0 : x 0 = y 0 := hm.injective hc.1
  rw [h0] at hc
  ext i
  fin_cases i
  exacts [h0, mul_left_cancel₀ (tubeMove_factor_pos hu _).ne' hc.2.1, hc.2.2]

/-- The stages keep orientation. -/
theorem preserves_tubeMove {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (tubeMove u) := by
  refine (BallStandard.preserves_iff ((contDiff_tubeMove.comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp))).2 fun x => ?_
  refine BallStandard.det_fderiv_pos_of_family
    (G := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => tubeMove q.1 q.2)
    (contDiff_tubeMove.of_le (by simp)) (fun y => ?_) (fun v hv y => ?_) hu x
  · ext i
    fin_cases i <;> simp [tubeMove]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hd : DifferentiableAt ℝ (tubeMove v) y :=
    (contDiff_tubeMove.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  have hp : ∀ k, HasDerivAt (fun r : ℝ => y k + r * w k) (w k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w k)).const_add (y k)
  have hl : HasDerivAt (fun r : ℝ => y + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hy0 : y + (0 : ℝ) • w = y := by simp
  have hf : HasFDerivAt (tubeMove v) (fderiv ℝ (tubeMove v) y) (y + (0 : ℝ) • w) :=
    hy0.symm ▸ hd.hasFDerivAt
  have h0 : HasDerivAt (fun r : ℝ => tubeMove v (y + r • w)) 0 0 := by
    have := hf.comp_hasDerivAt 0 hl
    rwa [hw] at this
  have hk : ∀ k, HasDerivAt (fun r : ℝ => tubeMove v (y + r • w) k) 0 0 := fun k => by
    simpa [comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 h0
  have e0 := (hk 0).unique (show HasDerivAt (fun r : ℝ => tubeMove v (y + r • w) 0)
      (((1 - v) + v * exp (y 0)) * w 0) 0 by
    simpa [tubeMove, add_mul, mul_assoc] using
      ((hp 0).const_mul (1 - v)).fun_add ((hp 0).exp.const_mul v))
  have hw0 : w 0 = 0 := by
    simpa [(tubeMove_factor_pos hv (y 0)).ne'] using e0.symm
  have e1 := (hk 1).unique (show HasDerivAt (fun r : ℝ => tubeMove v (y + r • w) 1)
      (((1 - v) + v * exp (y 0)) * w 1) 0 by
    simpa [tubeMove, hw0] using (hp 1).const_mul ((1 - v) + v * exp (y 0)))
  have e2 := (hk 2).unique (show HasDerivAt (fun r : ℝ => tubeMove v (y + r • w) 2) (w 2) 0 by
    simpa [tubeMove] using hp 2)
  ext k
  fin_cases k
  exacts [hw0, by simpa [(tubeMove_factor_pos hv (y 0)).ne'] using e1.symm, e2.symm]

/-- The half plane wound on the tube is the end of the isotopy. -/
theorem unknotTube_halfPlaneChart (x : EuclideanSpace ℝ (Fin 3)) :
    unknotTube (Prod.map halfPlaneChart id (planeSplit x)) = tubeMove 1 x := by
  have h2 : (0 : ℝ) < 1 + x 1 ^ 2 := by positivity
  have hs : exp (Real.log (1 + x 1 ^ 2) / 2) = √(1 + x 1 ^ 2) := by
    rw [exp_half, exp_log h2]
  have hy : exp (-(-x 0 - Real.log (1 + x 1 ^ 2) / 2)) = exp (x 0) * √(1 + x 1 ^ 2) := by
    rw [← hs, ← exp_add]
    ring_nf
  ext i
  fin_cases i <;>
    simp only [unknotTube, planeSplit, halfPlaneChart, halfPlaneCoord, tubeMove, Prod.map, id,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hy,
      cos_arctan, sin_arctan] <;>
    (simp [(Real.sqrt_ne_zero'.2 h2)]; try field_simp)

end Homfly.PlaneSpanning

namespace Homfly.FramedSkein

open PlaneSpanning

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **The empty link spans the framed skein of three-space**, the framing parameter being a
unit. -/
theorem exists_mk_eq_smul_empty (ha : IsUnit a) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) :
    ∃ c : R, mk (Manifold.Orientation.euclidean 3) a z δ b hb =
      c • mk (Manifold.Orientation.euclidean 3) a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) := by
  have hsplit := hb.comp_of_preserves contMDiff_planeSplit injective_planeSplit
    preserves_planeSplit
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (planeToAnnulus_mem_bot (a := a) (z := z) (δ := δ) ha hsplit)
  have hc' : c • (1 : FramedSkeinAlgebra Skein.annulusOrientation a z δ) =
      planeToAnnulus (FramedSkein.mk _ a z δ _ hsplit) := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]
  refine ⟨c, ?_⟩
  have e := congrArg (FramedSkein.map (o := thickenedOrientation Skein.annulusOrientation)
    (o' := Manifold.Orientation.euclidean 3) a z δ contMDiff_unknotTube injective_unknotTube
    preserves_unknotTube) hc'
  rw [map_smul, planeToAnnulus_mk, FramedSkein.map_mk] at e
  erw [FramedSkein.map_mk] at e
  refine Eq.trans ?_ (e.symm.trans (congrArg _ (FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))))
  refine FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => tubeMove u (b i p), Equiv.refl _, fun _ => 1,
      fun i => (contDiff_tubeMove.comp (contDiff_fst.prodMk
        ((hb.contDiff i).comp contDiff_snd))).contMDiff,
      fun u hu => hb.comp_of_preserves (contMDiff_tubeMove u) (injective_tubeMove hu)
        (preserves_tubeMove hu),
      fun _ => abs_one, ?_, fun i s t => ?_⟩))
  · funext i p
    ext k
    fin_cases k <;> simp [tubeMove]
  · simp [unknotTube_halfPlaneChart]

end Homfly.FramedSkein
