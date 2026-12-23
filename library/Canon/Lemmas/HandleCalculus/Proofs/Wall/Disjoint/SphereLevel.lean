/-
A three-sphere over a surgery gluing in a manifold with several sphere tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.DualTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Disjoint.Surgeries

/-!
# The level after surgery

Let a three-manifold be surgery on a link in the three-sphere and let a map of it off the new
cores read, near each of them, the meridians of a sphere tube over its equator.  Then the map
extends over the link to an immersion of the three-sphere, which goes round the equators of the
cores of the spheres.

## Main definitions

* `HandleCalculus.Wall.planeIncl`: the horizontal plane of space.
* `HandleCalculus.Wall.equatorModel`: the equator and the fibres in the model of a sphere tube.

## Main results

* `HandleCalculus.Wall.exists_sphereLevel`,
  `HandleCalculus.Wall.IsMultiExchange.exists_sphereLevel`: the three-sphere.
-/

open Set Function Filter Topology Metric Module Canon
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private abbrev S2 := sphere (0 : R3) 1

/-- The horizontal plane of three-space. -/
def planeIncl : ℂ →L[ℝ] R3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The inclusion of the plane keeps the norm. -/
theorem norm_planeIncl (z : ℂ) : ‖planeIncl z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
  simp [planeIncl, Fin.sum_univ_three, sq]

/-- The radial maps commute with the inclusion of the plane. -/
theorem squash_planeIncl (r : ℝ) (z : ℂ) :
    squash r (planeIncl z) = planeIncl (squash r z) := by
  rw [squash, squash, norm_planeIncl, map_smul]

/-- The plane read from the first two coordinates. -/
theorem planeIncl_coords (z : ℂ) :
    ((planeIncl z 0 : ℝ) : ℂ) + ((planeIncl z 1 : ℝ) : ℂ) * Complex.I = z ∧
      planeIncl z 2 = 0 := by
  simp [planeIncl]

/-- A radial map of the plane keeps each ray. -/
theorem exists_squash_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℂ, ‖u‖ = 1 → squash r ((s : ℂ) * u) = (c : ℂ) * u := by
  refine ⟨r / √(1 + s ^ 2) * s, by positivity, fun u hu => ?_⟩
  rw [squash, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Complex.real_smul]
  push_cast
  ring

/-- The radial maps are the squeezes of tubes. -/
theorem squeeze_eq_squash {r : ℝ} (hr : 0 < r) (z : ℂ) : squeeze r z = squash r z := by
  rw [squeeze_eq hr, squash, div_eq_mul_inv]

/-- A point of the equator and of the plane from an angle and a number. -/
def equatorModel (p : ℝ × ℂ) : SphereModel :=
  (Schoenflies.sphereRetraction 2 (planeIncl (unitPoint p.1)),
    Complex.orthonormalBasisOneI.repr p.2)

/-- The equator lies off the origin. -/
theorem planeIncl_unitPoint_ne_zero (v : ℝ) : planeIncl (unitPoint v) ≠ 0 := fun h => by
  have := norm_planeIncl (unitPoint v)
  rw [h, norm_zero, unitPoint, Circle.norm_coe] at this
  exact zero_ne_one this

/-- The model of the equator is smooth. -/
theorem contMDiff_equatorModel :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ equatorModel := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro p
  refine ((Manifold.contMDiffAt_sphereRetraction (planeIncl_unitPoint_ne_zero p.1)).comp p
    (f := fun p : ℝ × ℂ => planeIncl (unitPoint p.1))
    (planeIncl.contDiff.comp (contDiff_unitPoint.comp contDiff_fst)).contMDiff.contMDiffAt).prodMk
    ?_
  exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
    contDiff_snd).contMDiff.contMDiffAt

/-- The model of the equator is an immersion. -/
private theorem injective_mfderiv_equatorModel (p : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 2).prod (𝓡 2)) equatorModel p) := by
  have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let val : SphereModel → R3 × R2 := fun q => ((q.1 : R3), q.2)
  have hval : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, R3 × R2) ∞ val :=
    ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst).prodMk_space contMDiff_snd
  have hf : val ∘ equatorModel = fun q : ℝ × ℂ =>
      (planeIncl (unitPoint q.1), Complex.orthonormalBasisOneI.repr q.2) := funext fun q => by
    refine Prod.ext ?_ rfl
    have h1 : planeIncl (unitPoint q.1) ∈ sphere (0 : R3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_planeIncl, unitPoint, Circle.norm_coe]
    exact congrArg Subtype.val (retraction_coe (⟨_, h1⟩ : S2))
  let w := planeIncl (2 * π * Complex.I * unitPoint p.1)
  have hw : w ≠ 0 := fun h => by
    have := norm_planeIncl (2 * π * Complex.I * unitPoint p.1)
    rw [show planeIncl (2 * π * Complex.I * unitPoint p.1) = 0 from h, norm_zero] at this
    simp [unitPoint, Real.pi_ne_zero] at this
  have hd : HasFDerivAt (fun q : ℝ × ℂ =>
      (planeIncl (unitPoint q.1), Complex.orthonormalBasisOneI.repr q.2))
      ((((ContinuousLinearMap.id ℝ ℝ).smulRight w).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod
        ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] R2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    ((planeIncl.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_unitPoint p.1)).hasFDerivAt.comp p
      hasFDerivAt_fst).prodMk
      ((Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv : ℂ →L[ℝ] R2).hasFDerivAt.comp p
        hasFDerivAt_snd)
  have hc := mfderiv_comp p (hval.mdifferentiableAt (by simp))
    (contMDiff_equatorModel.mdifferentiableAt (by simp))
  rw [hf, mfderiv_eq_fderiv, hd.fderiv] at hc
  refine Injective.of_comp (f := mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, R3 × R2) val (equatorModel p)) ?_
  intro u u' huu
  have := ((DFunLike.congr_fun hc u).trans huu).trans (DFunLike.congr_fun hc u').symm
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
  refine Prod.ext (smul_left_injective ℝ hw ?_)
    (Complex.orthonormalBasisOneI.repr.injective ?_)
  · exact h1
  · exact h2

/-- The map of the plane of a solid tube by a radial one is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_squash_snd {c : ℝ} (hc : 0 < c) (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℝ × ℂ => (q.1, squash c q.2)) q :=
  Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_squeeze hc q)
    (Eventually.of_forall fun q => Prod.ext rfl (squeeze_eq_squash hc q.2))

/-- The middle slice of a collar is immersed where the collar is a local diffeomorphism. -/
theorem injective_mfderiv_slice {N : BordismB.ClosedOrientedManifold 3} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    {f : ℝ × N.carrier → X} {y : N.carrier}
    (hf : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ f ((0 : ℝ), y)) :
    Injective (mfderiv (𝓡 3) I (fun x => f (0, x)) y) := by
  rw [show (fun x => f (0, x)) = f ∘ fun x : N.carrier => ((0 : ℝ), x) from rfl,
    mfderiv_comp y (hf.contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id), mfderiv_prod_right]
  intro u v huv
  have := (hf.mfderivToContinuousLinearEquiv (by simp)).injective huv
  exact (Prod.ext_iff.1 this).2

variable {N : Type} [TopologicalSpace N] [ChartedSpace R3 N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N} {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → R3}
  {ψ : SphereThree → N} {σ : Fin L.numComponents → ℝ × ℂ → N}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  {G : Fin L.numComponents → SphereModel → Y}

/-- **The three-sphere after the surgeries.**  A map `κ` of the surgery off the new cores which,
in radial coordinates `φ`, reads their meridians in the sphere tubes `G` over the equators extends
over the link to an immersion, injective where `κ` is. -/
theorem exists_sphereLevel (g : L.IsSurgeryGluing o τ ψ σ) {S : Set N} {κ : N → Y}
    (hκ : ∀ y ∈ S, y ∉ tubeCores σ →
      ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ κ y ∧ Injective (mfderiv (𝓡 3) (𝓡∂ 4) κ y))
    (hκi : InjOn κ (S \ tubeCores σ))
    (hGd : ∀ j, IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (G j))
    (hGi : ∀ j, Injective (G j))
    (hGdis : Pairwise fun i j => Disjoint (G i '' {q | q.2 = 0}) (G j '' {q | q.2 = 0}))
    (hκG : ∀ y ∈ S, y ∉ tubeCores σ → ∀ j, κ y ∉ G j '' {q | q.2 = 0})
    {φ : Fin L.numComponents → ℂ → ℂ} (hφ0 : ∀ j, φ j 0 = 0)
    (hφd : ∀ j q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × ℂ => (q.1, φ j q.2)) q)
    (hφr : ∀ j (s : ℝ), 0 < s →
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℂ, ‖u‖ = 1 → φ j ((s : ℂ) * u) = (c : ℂ) * u)
    (hmap : ∀ j (v t s : ℝ), 0 < s → κ (σ j (t, φ j ((s : ℂ) * unitPoint v))) =
      G j (equatorModel (v, (s : ℂ) * unitPoint t))) :
    ∃ J : SphereThree → Y,
      (∀ x, x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → J x = κ (ψ x)) ∧
      (∀ j v, J (toSphereThree (τ j (v, 0))) = G j (equatorModel (v, 0))) ∧
      (∀ x, (x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → ψ x ∈ S) →
        ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J x ∧ Injective (mfderiv (𝓡 3) (𝓡∂ 4) J x)) ∧
      InjOn J {x | x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → ψ x ∈ S} := by
  classical
  set τS : Fin L.numComponents → ℝ × ℂ → SphereThree := fun j p => toSphereThree (τ j p)
  have hEx := g.isSurgeryExchange
  have hsys : IsTubeSystem τS := hEx.source_tubes
  have hsysσ := hEx.target_tubes
  -- the map
  let J : SphereThree → Y := fun x =>
    if hx : ∃ p : Fin L.numComponents × ℝ, τS p.1 (p.2, 0) = x then
      G hx.choose.1 (equatorModel (hx.choose.2, 0)) else κ (ψ x)
  have hJoff : ∀ x, x ∉ tubeCores τS → J x = κ (ψ x) := fun x hx =>
    dif_neg fun ⟨p, hp⟩ => hx (mem_iUnion.2 ⟨p.1, p.2, hp⟩)
  have hJcore : ∀ j v, J (τS j (v, 0)) = G j (equatorModel (v, 0)) := fun j v => by
    have hx : ∃ p : Fin L.numComponents × ℝ, τS p.1 (p.2, 0) = τS j (v, 0) := ⟨(j, v), rfl⟩
    simp only [J, dif_pos hx]
    obtain ⟨he, -, k, hk⟩ := hsys.eq_imp _ _ _ _ hx.choose_spec
    have hu : unitPoint (hx.choose.2) = unitPoint v := by
      refine Eq.trans ?_ (congrArg unitPoint (show v = hx.choose.2 + k from hk)).symm
      refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
      push_cast
      ring
    rw [equatorModel, equatorModel, hu, he]
  -- near the cores
  let Φ : Fin L.numComponents → ℝ × ℂ → SphereThree := fun j p => τS j (p.1, φ j p.2)
  have hΦ : ∀ j p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Φ j) p := fun j p =>
    IsLocalDiffeomorphAt.comp _ _ (hφd j p) (hsys.isLocalDiffeomorph j _)
  have hΦ0 : ∀ j v, Φ j (v, 0) = τS j (v, 0) := fun j v => by simp [Φ, hφ0]
  have hJΦ : ∀ j p, J (Φ j p) = G j (equatorModel p) := by
    rintro j ⟨v, z⟩
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hΦ0, hJcore]
    obtain ⟨s, u, hs, rfl⟩ : ∃ (s : ℝ) (u : Circle), 0 < s ∧ z = (s : ℂ) * u :=
      ⟨‖z‖, Circle.exp z.arg, norm_pos_iff.2 hz, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq u
    obtain ⟨c, hc, hcu⟩ := hφr j s hs
    have hnt : ‖(Circle.exp (2 * π * t) : ℂ)‖ = 1 := Circle.norm_coe _
    have hnv : ‖unitPoint v‖ = 1 := Circle.norm_coe _
    have hx : Φ j (v, (s : ℂ) * (Circle.exp (2 * π * t) : ℂ)) = τS j (v, (c : ℂ) * unitPoint t) :=
      congrArg (fun w => τS j (v, w)) (hcu _ hnt)
    have hne : (c : ℂ) * unitPoint t ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _)
    have hoff : τS j (v, (c : ℂ) * unitPoint t) ∉ tubeCores τS := fun hm =>
      hne (hsys.mem_tubeCores_iff.1 hm)
    rw [hx, hJoff _ hoff,
      show ψ (τS j (v, (c : ℂ) * unitPoint t)) = σ j (t, (c : ℂ) * unitPoint v) from
        (g.gluing j t v c hc).symm, ← hcu _ hnv]
    exact hmap j v t s hs
  -- off the cores of the link the level misses the spheres
  have hoffJ : ∀ x, x ∉ tubeCores τS → ψ x ∈ S → ∀ j v, J x ≠ G j (equatorModel (v, 0)) := by
    intro x hx hxX j v he
    rw [hJoff x hx] at he
    exact hκG _ hxX (hEx.notMem_tubeCores hx) j (he ▸ ⟨_, by simp [equatorModel], rfl⟩)
  refine ⟨J, hJoff, hJcore, fun x hx => ?_, ?_⟩
  · by_cases hxc : x ∈ tubeCores τS
    · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hxc
      show ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J (τS j (v, 0)) ∧
        Injective (mfderiv (𝓡 3) (𝓡∂ 4) J (τS j (v, 0)))
      rw [← hΦ0]
      have hloc := hΦ j (v, 0)
      have hGE : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) ∞ (G j ∘ equatorModel) :=
        (hGd j).contMDiff.comp contMDiff_equatorModel
      have hsm : ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J (Φ j (v, 0)) := by
        refine ((hGE _).comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [hloc.localInverse_eventuallyEq_right] with w hw
        show J w = G j (equatorModel (hloc.localInverse w))
        rw [← hJΦ, show Φ j (hloc.localInverse w) = w from hw]
      refine ⟨hsm, Injective.of_comp_right ?_
        (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective⟩
      have hc := mfderiv_comp (v, (0 : ℂ)) (hsm.mdifferentiableAt (by simp))
        (hloc.mdifferentiableAt (by simp))
      rw [show J ∘ Φ j = G j ∘ equatorModel from funext (hJΦ j), mfderiv_comp (v, (0 : ℂ))
        ((hGd j).contMDiff.mdifferentiableAt (by simp))
        (contMDiff_equatorModel.mdifferentiableAt (by simp))] at hc
      intro u u' huu
      refine injective_mfderiv_equatorModel (v, 0)
        ((((hGd j) _).mfderivToContinuousLinearEquiv
          (by simp)).injective ?_)
      exact ((DFunLike.congr_fun hc u).trans huu).trans (DFunLike.congr_fun hc u').symm
    · have hev : J =ᶠ[𝓝 x] κ ∘ ψ :=
        eventually_of_mem (hsys.isOpen_compl_tubeCores.mem_nhds hxc) hJoff
      have hψ := hEx.isLocalDiffeomorphAt x hxc
      obtain ⟨hκs, hκd⟩ := hκ _ (hx hxc) (hEx.notMem_tubeCores hxc)
      refine ⟨(hκs.comp x hψ.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp x (hκs.mdifferentiableAt (by simp))
        (hψ.mdifferentiableAt (by simp))]
      exact hκd.comp (hψ.mfderivToContinuousLinearEquiv (by simp)).injective
  · intro x hx y hy hxy
    by_cases hxc : x ∈ tubeCores τS
    · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hxc
      change J (τS j (v, 0)) = J y at hxy
      rw [hJcore] at hxy
      by_cases hyc : y ∈ tubeCores τS
      · obtain ⟨l, v', rfl⟩ := mem_iUnion.1 hyc
        change _ = J (τS l (v', 0)) at hxy
        rw [hJcore] at hxy
        by_cases hjl : j = l
        · subst hjl
          have he := congrArg (fun q : SphereModel => (q.1 : R3))
            (hGi j hxy)
          have hc : ∀ v : ℝ, ((equatorModel (v, 0)).1 : R3) = planeIncl (unitPoint v) :=
            fun v => congrArg Subtype.val (retraction_coe (⟨_, by
              rw [mem_sphere_zero_iff_norm, norm_planeIncl, unitPoint, Circle.norm_coe]⟩ : S2))
          simp only [hc] at he
          have huv : unitPoint v = unitPoint v' := by
            rw [← (planeIncl_coords (unitPoint v)).1, he, (planeIncl_coords (unitPoint v')).1]
          obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext huv)
          refine hsys.congr_apply ⟨rfl, rfl, -k, ?_⟩
          have := Real.pi_ne_zero
          push_cast
          field_simp at hk
          linarith
        · exact (disjoint_left.1 (hGdis hjl)
            ⟨equatorModel (v, 0), by simp [equatorModel], rfl⟩
            ⟨equatorModel (v', 0), by simp [equatorModel], hxy.symm⟩).elim
      · exact absurd hxy.symm (hoffJ y hyc (hy hyc) j v)
    · by_cases hyc : y ∈ tubeCores τS
      · obtain ⟨l, v', rfl⟩ := mem_iUnion.1 hyc
        change J x = J (τS l (v', 0)) at hxy
        rw [hJcore] at hxy
        exact absurd hxy (hoffJ x hxc (hx hxc) l v')
      · rw [hJoff x hxc, hJoff y hyc] at hxy
        exact hEx.injOn hxc hyc (hκi ⟨hx hxc, hEx.notMem_tubeCores hxc⟩
          ⟨hy hyc, hEx.notMem_tubeCores hyc⟩ hxy)

variable {M M₁ : ClosedFour} {U : Fin L.numComponents → CircleModel → M.carrier}
  {F : Fin L.numComponents → SphereModel → M₁.carrier} {K : M.carrier → M₁.carrier}

/-- **The three-sphere after an exchange.**  Let an immersion `ι` of the surgery less some points
read, near the new cores and in radial coordinates `φ`, the horizontal planes of the circle tubes
`U`.  When these are exchanged with sphere tubes it extends over the link to an immersion of the
three-sphere less these points. -/
theorem IsMultiExchange.exists_sphereLevel (hK : IsMultiExchange M M₁ U F K)
    (g : L.IsSurgeryGluing o τ ψ σ) {S : Set N} {ι : N → M.carrier}
    (hιs : ∀ y ∈ S, ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ ι y)
    (hιd : ∀ y ∈ S, Injective (mfderiv (𝓡 3) (𝓡∂ 4) ι y)) (hιi : InjOn ι S)
    (hσS : ∀ j t, σ j (t, 0) ∈ S) {φ : Fin L.numComponents → ℂ → ℂ} (hφ0 : ∀ j, φ j 0 = 0)
    (hφd : ∀ j q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × ℂ => (q.1, φ j q.2)) q)
    (hφr : ∀ j (s : ℝ), 0 < s →
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℂ, ‖u‖ = 1 → φ j ((s : ℂ) * u) = (c : ℂ) * u)
    (hU : ∀ j z t, U j (planeIncl z, Circle.exp (2 * π * t)) = ι (σ j (t, φ j z))) :
    ∃ J : SphereThree → M₁.carrier,
      (∀ x, x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → J x = K (ι (ψ x))) ∧
      (∀ j v, J (toSphereThree (τ j (v, 0))) = F j (equatorModel (v, 0))) ∧
      (∀ x, (x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → ψ x ∈ S) →
        ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ J x ∧ Injective (mfderiv (𝓡 3) (𝓡∂ 4) J x)) ∧
      InjOn J {x | x ∉ tubeCores (fun j p => toSphereThree (τ j p)) → ψ x ∈ S} := by
  -- off the cores of the link the level misses the new cores
  have hcore : ∀ y ∈ S, y ∉ tubeCores σ → ι y ∉ ⋃ j, circleCore (U j) := by
    intro y hy hyσ hm
    obtain ⟨j, ⟨a, θ⟩, ha, he⟩ := mem_iUnion.1 hm
    obtain rfl : a = 0 := ha
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
    have h0 := hU j 0 t
    rw [map_zero, hφ0] at h0
    exact hyσ (mem_iUnion.2 ⟨j, t, hιi (hσS j t) hy (h0.symm.trans he)⟩)
  refine Wall.exists_sphereLevel g (κ := K ∘ ι) (S := S)
    (fun y hy hyσ => by
      have hKl := hK.isLocalDiffeomorphAt _ (hcore y hy hyσ)
      refine ⟨hKl.contMDiffAt.comp y (hιs y hy), ?_⟩
      rw [mfderiv_comp y (hKl.mdifferentiableAt (by simp))
        ((hιs y hy).mdifferentiableAt (by simp))]
      exact (hKl.mfderivToContinuousLinearEquiv (by simp)).injective.comp (hιd y hy))
    (fun y hy y' hy' h =>
      hιi hy.1 hy'.1 (hK.injOn (hcore _ hy.1 hy.2) (hcore _ hy'.1 hy'.2) h))
    (fun j => (hK.sphereTube j).isLocalDiffeomorph) (fun j => (hK.sphereTube j).injective)
    hK.disjoint_cores (fun y hy hyσ j => hK.apply_notMem (hcore y hy hyσ) j) hφ0 hφd hφr
    fun j v t s hs => ?_
  have hnv : ‖unitPoint v‖ = 1 := Circle.norm_coe _
  have hne : planeIncl ((s : ℂ) * unitPoint v) ≠ 0 := fun h0 => by
    have := norm_planeIncl ((s : ℂ) * unitPoint v)
    rw [h0, norm_zero, norm_mul, hnv, Complex.norm_real, mul_one,
      Real.norm_of_nonneg hs.le] at this
    exact hs.ne this
  rw [comp_apply, ← hU]
  refine (hK.map_tube j _ hne _).trans (congrArg (F j) (Prod.ext ?_ ?_))
  · show Schoenflies.sphereRetraction 2 (planeIncl ((s : ℂ) * unitPoint v)) =
      Schoenflies.sphereRetraction 2 (planeIncl (unitPoint v))
    rw [← Complex.real_smul, map_smul, retraction_smul hs (planeIncl_unitPoint_ne_zero v)]
  · show ‖planeIncl ((s : ℂ) * unitPoint v)‖ • circleVector (Circle.exp (2 * π * t)) =
      Complex.orthonormalBasisOneI.repr ((s : ℂ) * unitPoint t)
    rw [norm_planeIncl, norm_mul, hnv, Complex.norm_real, mul_one, Real.norm_of_nonneg hs.le,
      ← Complex.real_smul, map_smul]
    rfl

end HandleCalculus.Wall

end
