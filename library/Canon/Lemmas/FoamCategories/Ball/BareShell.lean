/-
The bare unit ball and the shells between concentric balls in it.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lemmas.FoamCategories.Ball.RadialCollar
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.ModelChangeEuclidean

/-!
# Bare balls and shells

The unit ball with no link, the quartering map, radial collars of the shells between concentric
spheres, and a small 2-sphere between the spheres of radius `5/8` and `7/8`.

## Main definitions

* `FoamCat.BareShell.ball`: the unit ball with no link.
* `FoamCat.BareShell.quarter`: the quartering map.
* `FoamCat.BareShell.sphereSurface`: a small sphere in the shell, as an oriented surface.

## Main results

* `FoamCat.BareShell.exists_collar`: radial collars that miss a given set.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold

noncomputable section

namespace FoamCat.BareShell

open FoamCat.UnitBall

/-- The link with no components. -/
def noLink : Knot.Link (𝓡∂ 4) Pt 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The unit ball with no link. -/
def ball : BallLink where
  space := Pt
  orientation := orientation
  exists_parametrization' :=
    ⟨retract, contMDiffOn_retract, injOn_retract, image_retract, fun _ hx =>
      exists_positive_basis (mem_closedBall_zero_iff.1 hx)⟩
  numComponents := 0
  link := noLink
  link_subset_boundary' := fun _ hx => (mem_iUnion.1 hx).elim fun i _ => i.elim0

/-- The map that quarters the radius. -/
def quarter : Pt → Pt :=
  half ∘ half

/-- The value of the quartering map. -/
theorem coe_quarter (x : Pt) :
    (quarter x : EuclideanSpace ℝ (Fin 4)) = (1 / 4 : ℝ) • (x : EuclideanSpace ℝ (Fin 4)) := by
  show (half (half x) : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_half, coe_half, smul_smul]
  norm_num

/-- Its norm. -/
theorem norm_quarter (x : Pt) :
    ‖(quarter x : EuclideanSpace ℝ (Fin 4))‖ = ‖(x : EuclideanSpace ℝ (Fin 4))‖ / 4 := by
  rw [coe_quarter, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

/-- The quartering map preserves the orientation. -/
theorem preserves_quarter : orientation.Preserves orientation quarter := fun x =>
  (preserves_half (half x)).comp (preserves_half x)
    ((contMDiff_half (half x)).mdifferentiableAt (by simp))
    ((contMDiff_half x).mdifferentiableAt (by simp))

/-- Interior points are those of norm less than one. -/
theorem mem_interior_iff (q : Pt) :
    q ∈ (𝓡∂ 4).interior Pt ↔ ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
  show ¬ (𝓡∂ 4).IsBoundaryPoint q ↔ _
  rw [isBoundaryPoint_iff]
  exact ⟨fun h => (norm_val_le q).lt_of_ne h, fun h => h.ne⟩

/-- The boundary is the unit sphere. -/
theorem boundary_eq :
    (𝓡∂ 4).boundary Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1} :=
  Set.ext fun q => isBoundaryPoint_iff q

/-- The quartering map carries the open ball onto the open ball of a quarter of the radius. -/
theorem image_quarter_interior :
    quarter '' (𝓡∂ 4).interior Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 / 4} := by
  rw [quarter, image_comp, image_half_interior]
  ext q
  constructor
  · rintro ⟨y, (hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2), rfl⟩
    show ‖(half y : EuclideanSpace ℝ (Fin 4))‖ < 1 / 4
    rw [coe_half, norm_half_smul]
    linarith
  · intro (hq : ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 / 4)
    have hq' : q ∈ half '' (𝓡∂ 4).interior Pt := by
      rw [image_half_interior]
      exact hq.trans (by norm_num)
    obtain ⟨y, -, rfl⟩ := hq'
    rw [coe_half, norm_half_smul] at hq
    exact ⟨y, show ‖(y : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2 by linarith, rfl⟩

/-- The quartering map carries the sphere onto the sphere of a quarter of the radius. -/
theorem image_quarter_boundary :
    quarter '' (𝓡∂ 4).boundary Pt = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 / 4} := by
  rw [quarter, image_comp, image_half_boundary]
  ext q
  constructor
  · rintro ⟨y, (hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2), rfl⟩
    show ‖(half y : EuclideanSpace ℝ (Fin 4))‖ = 1 / 4
    rw [coe_half, norm_half_smul, hy]
    norm_num
  · intro (hq : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 / 4)
    have hq' : q ∈ half '' (𝓡∂ 4).interior Pt := by
      rw [image_half_interior]
      show ‖(q : EuclideanSpace ℝ (Fin 4))‖ < 1 / 2
      rw [hq]
      norm_num
    obtain ⟨y, -, rfl⟩ := hq'
    rw [coe_half, norm_half_smul] at hq
    exact ⟨y, show ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2 by linarith, rfl⟩

/-- A radial collar of the sphere of radius `a`, a neighbourhood of it in `A`, missing `S`. -/
theorem exists_collar {a b : ℝ} {A S : Set Pt} (hb : b ≠ 0)
    (hJ : ∀ t ∈ Ico (0 : ℝ) 1, 0 < a + b * t ∧ a + b * t ≤ 1)
    (hA : {q : Pt | ∃ t ∈ Ico (0 : ℝ) 1, ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a + b * t} ⊆ A)
    (hn : ∀ x : Pt, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = a →
      {q : Pt | ∃ t ∈ Ico (0 : ℝ) 1, ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a + b * t} ∈ 𝓝[A] x)
    (hS : ∀ q ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≠ a + b * t) :
    ∃ (ε : ℝ) (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt), 0 < ε ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε) ∧
      InjOn c (univ ×ˢ Ico 0 ε) ∧
      (∀ q ∈ (univ ×ˢ Ico 0 ε : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)),
        Function.Bijective
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) q)) ∧
      c '' (univ ×ˢ {0}) = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = a} ∧
      c '' (univ ×ˢ Ico 0 ε) ⊆ A ∧
      (∀ x : Pt, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = a → c '' (univ ×ˢ Ico 0 ε) ∈ 𝓝[A] x) ∧
      S ∩ c '' (univ ×ˢ Ico 0 ε) = ∅ := by
  have hi := image_radialCollar hJ
  refine ⟨1, radialCollar a b, one_pos, contMDiffOn_radialCollar hJ, injOn_radialCollar hb hJ,
    fun q hq => bijective_mfderivWithin_radialCollar hb hJ (uniqueDiffOn_Ico 0 1) hq, ?_,
    hi ▸ hA, fun x hx => hi ▸ hn x hx, ?_⟩
  · rw [image_radialCollar (J := {0})
      (fun t ht => hJ t (by rw [mem_singleton_iff] at ht; simp [ht]))]
    ext q
    simp
  · rw [hi]
    exact eq_empty_of_forall_notMem fun q ⟨hq, t, ht, e⟩ => hS q hq t ht e

/-- The outer collar of thickness `1/16`, missing what has norm at most `15/16`. -/
theorem exists_outer_collar {r : ℝ} (hr : r ≤ 1 / 2) {S : Set Pt}
    (hS : ∀ q ∈ S, ‖(q : EuclideanSpace ℝ (Fin 4))‖ ≤ 15 / 16) :
    ∃ (ε : ℝ) (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt), 0 < ε ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε) ∧
      InjOn c (univ ×ˢ Ico 0 ε) ∧
      (∀ q ∈ (univ ×ˢ Ico 0 ε : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)),
        Function.Bijective
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) q)) ∧
      c '' (univ ×ˢ {0}) = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1} ∧
      c '' (univ ×ˢ Ico 0 ε) ⊆ {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r}ᶜ ∧
      (∀ x : Pt, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 →
        c '' (univ ×ˢ Ico 0 ε) ∈ 𝓝[{q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r}ᶜ] x) ∧
      S ∩ c '' (univ ×ˢ Ico 0 ε) = ∅ := by
  refine exists_collar (b := -(1 / 16)) (by norm_num)
    (fun t ht => by constructor <;> nlinarith [ht.1, ht.2]) ?_ (fun x hx => ?_) fun q hq t ht => ?_
  · rintro q ⟨t, ht, e⟩ (h : ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r)
    linarith [ht.1, ht.2]
  · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (((continuous_norm.comp contMDiff_val.continuous).isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (15 / 16 : ℝ) < ‖val x‖ by rw [hx]; norm_num)) fun q (hq : 15 / 16 < ‖val q‖) => ?_)
    have := norm_val_le q
    exact ⟨16 * (1 - ‖val q‖), ⟨by linarith, by linarith⟩, by ring⟩
  · linarith [hS q hq, ht.1, ht.2]

/-- The inner collar of thickness `1/16` of the sphere of radius `r`, missing what has norm at
least `r + 1/16`. -/
theorem exists_inner_collar {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) {S : Set Pt}
    (hS : ∀ q ∈ S, r + 1 / 16 ≤ ‖(q : EuclideanSpace ℝ (Fin 4))‖) :
    ∃ (ε : ℝ) (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt), 0 < ε ∧
      ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ c (univ ×ˢ Ico 0 ε) ∧
      InjOn c (univ ×ˢ Ico 0 ε) ∧
      (∀ q ∈ (univ ×ˢ Ico 0 ε : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)),
        Function.Bijective
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) c (univ ×ˢ Ico 0 ε) q)) ∧
      c '' (univ ×ˢ {0}) = {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ = r} ∧
      c '' (univ ×ˢ Ico 0 ε) ⊆ {q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r}ᶜ ∧
      (∀ x : Pt, ‖(x : EuclideanSpace ℝ (Fin 4))‖ = r →
        c '' (univ ×ˢ Ico 0 ε) ∈ 𝓝[{q : Pt | ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r}ᶜ] x) ∧
      S ∩ c '' (univ ×ˢ Ico 0 ε) = ∅ := by
  refine exists_collar (b := 1 / 16) (by norm_num)
    (fun t ht => by constructor <;> nlinarith [ht.1, ht.2]) ?_ (fun x hx => ?_) fun q hq t ht => ?_
  · rintro q ⟨t, ht, e⟩ (h : ‖(q : EuclideanSpace ℝ (Fin 4))‖ < r)
    linarith [ht.1, ht.2]
  · refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds
        (((continuous_norm.comp contMDiff_val.continuous).isOpen_preimage _ isOpen_Iio).mem_nhds
          (show ‖val x‖ < r + 1 / 16 by rw [hx]; norm_num))))
      fun q hq => ?_
    have h1 : r ≤ ‖val q‖ := not_lt.1 hq.1
    have h2 : ‖val q‖ < r + 1 / 16 := hq.2
    exact ⟨16 * (‖val q‖ - r), ⟨by linarith, by linarith⟩, by ring⟩
  · linarith [hS q hq, ht.1, ht.2]

/-- The linear inclusion of three-space. -/
def include3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.cons 0 x.ofLp)
      map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

/-- The inclusion keeps the norm. -/
theorem norm_include3 (x : EuclideanSpace ℝ (Fin 3)) : ‖include3 x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  simp [include3]

/-- The small sphere as a surface in the ball. -/
def sphereEmb (p : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Pt :=
  retract (EuclideanSpace.single 3 (3 / 4) + (1 / 16 : ℝ) •
    include3 (((ModelChange.equiv _ _ _).symm p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)))

/-- A point of the small sphere is at distance `1/16` from its centre. -/
theorem norm_le (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    11 / 16 ≤ ‖EuclideanSpace.single (3 : Fin 4) (3 / 4 : ℝ) + (1 / 16 : ℝ) •
        include3 (p : EuclideanSpace ℝ (Fin 3))‖ ∧
      ‖EuclideanSpace.single (3 : Fin 4) (3 / 4 : ℝ) + (1 / 16 : ℝ) •
        include3 (p : EuclideanSpace ℝ (Fin 3))‖ ≤ 13 / 16 := by
  set c : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 (3 / 4)
  set v : EuclideanSpace ℝ (Fin 4) := (1 / 16 : ℝ) • include3 (p : EuclideanSpace ℝ (Fin 3))
  have hc : ‖c‖ = 3 / 4 := by
    rw [show c = EuclideanSpace.single 3 (3 / 4) from rfl, PiLp.norm_single]
    norm_num
  have hv : ‖v‖ = 1 / 16 := by
    rw [show v = (1 / 16 : ℝ) • include3 (p : EuclideanSpace ℝ (Fin 3)) from rfl, norm_smul,
      norm_include3, mem_sphere_zero_iff_norm.1 p.2]
    norm_num
  have h1 := norm_add_le c v
  have h2 := norm_sub_norm_le c (-v)
  rw [norm_neg, sub_neg_eq_add] at h2
  constructor <;> linarith

/-- The small sphere stays in the shell. -/
theorem norm_sphereEmb (p : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    11 / 16 ≤ ‖(sphereEmb p : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖(sphereEmb p : EuclideanSpace ℝ (Fin 4))‖ ≤ 13 / 16 := by
  rw [sphereEmb, coe_retract ((norm_le _).2.trans (by norm_num))]
  exact norm_le _

/-- The embedding is smooth. -/
theorem contMDiff_sphereEmb : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ sphereEmb := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine contMDiffOn_retract.comp_contMDiff
    (((contDiff_const.add ((contDiff_const_smul (1 / 16 : ℝ)).comp include3.contDiff)).contMDiff.comp
      contMDiff_coe_sphere).comp
        (OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).symm.contMDiff)
    fun p => mem_closedBall_zero_iff.2 ((norm_le _).2.trans (by norm_num))

/-- It is injective. -/
theorem sphereEmb_injective : Function.Injective sphereEmb := fun p q h => by
  have h' := congrArg (fun z : Pt => (z : EuclideanSpace ℝ (Fin 4))) h
  simp only [sphereEmb, coe_retract ((norm_le _).2.trans (by norm_num : (13 / 16 : ℝ) ≤ 1))] at h'
  have h2 := smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (1 / 16 : ℝ) ≠ 0)
    (add_left_cancel h')
  refine (ModelChange.equiv _ _ _).symm.injective (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_)))
  rw [← norm_include3, map_sub, h2, sub_self, norm_zero]

/-- Its differential is injective. -/
theorem mfderiv_sphereEmb_injective
    (p : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) sphereEmb p) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let D := OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun y =>
    EuclideanSpace.single 3 (3 / 4) + (1 / 16 : ℝ) • include3 y
  have e : val ∘ sphereEmb = (F ∘ Subtype.val) ∘ D.symm :=
    funext fun q => coe_retract ((norm_le _).2.trans (by norm_num))
  have hF : Differentiable ℝ F := fun y => ((include3.differentiableAt.const_smul (1 / 16 : ℝ)).const_add _)
  have hFd : ∀ y, fderiv ℝ F y = (1 / 16 : ℝ) • include3 := fun y => by
    rw [fderiv_const_add, fderiv_fun_const_smul include3.differentiableAt, include3.fderiv]
  have h1 := mfderiv_comp p ((contMDiff_val (sphereEmb p)).mdifferentiableAt (by simp))
    ((contMDiff_sphereEmb p).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp p
    ((hF _).mdifferentiableAt.comp (D.symm p)
      ((contMDiff_coe_sphere (m := ∞) (n := 2) (D.symm p)).mdifferentiableAt (by simp)))
    (D.symm.mdifferentiable (by simp) p)
  have h3 := mfderiv_comp (D.symm p) (hF _).mdifferentiableAt
    ((contMDiff_coe_sphere (n := 2) (m := ∞) (D.symm p)).mdifferentiableAt (by simp))
  intro v w hvw
  have hc : mfderiv (𝓡∂ 2) (𝓡 4) (val ∘ sphereEmb) p v =
      mfderiv (𝓡∂ 2) (𝓡 4) (val ∘ sphereEmb) p w := by
    rw [h1]
    exact congrArg (mfderiv (𝓡∂ 4) (𝓡 4) val (sphereEmb p)) hvw
  rw [e, h2, h3] at hc
  let a : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) Subtype.val (D.symm p)
    (mfderiv (𝓡∂ 2) (𝓡 2) D.symm p v)
  let b : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) Subtype.val (D.symm p)
    (mfderiv (𝓡∂ 2) (𝓡 2) D.symm p w)
  have hc' : fderiv ℝ F (D.symm p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) a =
      fderiv ℝ F (D.symm p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) b := by
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  rw [hFd] at hc'
  have h' : include3 a = include3 b :=
    smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (1 / 16 : ℝ) ≠ 0) hc'
  have hab : a = b := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← norm_include3, map_sub, h', sub_self, norm_zero]
  exact (D.symm.mfderivToContinuousLinearEquiv (by simp) p).injective
    (injective_mvfderiv_subtypeVal_sphere (n := 2) (D.symm p) hab)

/-- The small sphere with its outward orientation. -/
def sphereSurface : OrientedSurface (𝓡∂ 4) Pt where
  carrier := range sphereEmb
  boundary := ∅
  frames := {p | ∃ (s : OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      ((OverHalfSpace.orientation 2 (sphereOrientation 2)).toFun s) ∧
    p = (⟨sphereEmb s, mfderiv (𝓡∂ 2) (𝓡∂ 4) sphereEmb s (b 0)⟩,
      ⟨sphereEmb s, mfderiv (𝓡∂ 2) (𝓡∂ 4) sphereEmb s (b 1)⟩)}
  exists_parametrization' := by
    refine ⟨OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, OverHalfSpace.orientation 2 (sphereOrientation 2),
      sphereEmb, contMDiff_sphereEmb, sphereEmb_injective, mfderiv_sphereEmb_injective, rfl, ?_,
      rfl⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

/-- The small sphere has points. -/
theorem nonempty_sphereSurface : sphereSurface.carrier.Nonempty :=
  ⟨_, mem_range_self ((ModelChange.equiv _ _ _)
    ⟨EuclideanSpace.single 0 1, by simp⟩)⟩

end FoamCat.BareShell

end
