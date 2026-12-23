/-
Changes of frames of product bundles with connection over open sets of Euclidean space.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Segment

/-!
# Changes of frames

A change of frames of product bundles respects the connections if it satisfies a linear equation of
first order.  So it extends smoothly from the free points of a chart of a bifold to all points.

## Main results

* `InstantonWeb.SO3Connection.pullsBackAt_chartProduct_iff_fderiv`: the equation.
* `InstantonWeb.SO3Connection.exists_contDiffOn_of_fderiv`: solutions extend.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace InstantonWeb.SO3Connection

variable {n : ℕ} {D D' : TopologicalSpace.Opens (Coord n)} {a : D → D'} {ψ : Coord n → Coord n}
  {x : D} {B B' : Coord n → Fin n → End3} {hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D}
  {hs : ∀ x μ, star (B x μ) = -B x μ} {hB' : ∀ μ, ContDiffOn ℝ ∞ (fun x => B' x μ) D'}
  {hs' : ∀ x μ, star (B' x μ) = -B' x μ}
  {G : D → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} {g : Coord n → End3}

/-- Adjoints of smooth endomorphisms are smooth. -/
theorem contDiffAt_star {k : Coord n → End3} {x : Coord n} (h : ContDiffAt ℝ ∞ k x) :
    ContDiffAt ℝ ∞ (fun y => star (k y)) x :=
  (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp x h

/-- The derivative of the adjoint. -/
theorem fderiv_star {k : Coord n → End3} {x : Coord n} (h : ContDiffAt ℝ ∞ k x) (v : Coord n) :
    fderiv ℝ (fun y => star (k y)) x v = star (fderiv ℝ k x v) :=
  DFunLike.congr_fun ((starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp x
    (h.differentiableAt (by simp)).hasFDerivAt).fderiv v

/-- The adjoint of an isometry is its inverse. -/
theorem star_apply_eq (hg : ∀ y : D, ∀ u, g y u = G y u) (y : D) (u : EuclideanSpace ℝ (Fin 3)) :
    star (g y) u = (G y).symm u := by
  have h : g y = (G y : End3) := ContinuousLinearMap.ext (hg y)
  rw [h, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

/-- The derivative of the values of endomorphisms. -/
theorem mvfderiv_apply_opens {k : Coord n → End3} (hk : ContDiffAt ℝ ∞ k x)
    (u : EuclideanSpace ℝ (Fin 3)) (v : Coord n) :
    mvfderiv 𝓘(ℝ, Coord n) (fun y : D => k y u) x v = fderiv ℝ k x v u :=
  (mvfderiv_opens (hk.clm_apply contDiffAt_const) v).trans
    (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) u).hasFDerivAt.comp
      (x : Coord n) (hk.differentiableAt (by simp)).hasFDerivAt).fderiv v)

/-- The adjoint of a difference. -/
theorem star_sub_eq (a b : End3) : star (a - b) = star a - star b :=
  map_sub (starL' ℝ : End3 ≃L[ℝ] End3) a b

/-- A change of frames of product bundles respects the connections if it satisfies an equation of
first order. -/
theorem pullsBackAt_chartProduct_iff_fderiv (ha : ∀ y : D, (a y : Coord n) = ψ y)
    (hψ : ContDiffAt ℝ ∞ ψ x) (hg : ∀ y : D, ∀ u, g y u = G y u) :
    (chartProduct D B hB hs).PullsBackAt (chartProduct D' B' hB' hs') a G x ↔
      ContDiffAt ℝ ∞ g x ∧ ∀ v, fderiv ℝ g x v =
        g x * formOf B x v - formOf B' (ψ x) (fderiv ℝ ψ x v) * g x := by
  have h0 : star (g x) * g x = 1 := ContinuousLinearMap.ext fun u =>
    (star_apply_eq hg x (g x u)).trans ((congrArg (G x).symm (hg x u)).trans
      ((G x).symm_apply_apply u))
  have h0' : g x * star (g x) = 1 := ContinuousLinearMap.ext fun u =>
    (hg x (star (g x) u)).trans ((congrArg (G x) (star_apply_eq hg x u)).trans
      ((G x).apply_symm_apply u))
  have h1 (u : EuclideanSpace ℝ (Fin 3)) :
      (fun y : D => (G y).symm u) = fun y : D => star (g y) u :=
    funext fun y => (star_apply_eq hg y u).symm
  have h2 (h : ContDiffAt ℝ ∞ (fun y => star (g y)) x) (v : Coord n) : (∀ u, G x (mvfderiv
      𝓘(ℝ, Coord n) (fun y => (G y).symm u) x v + formOf B x v ((G x).symm u)) =
        formOf B' (a x) (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) a x v) u) ↔
      g x * (fderiv ℝ (fun y => star (g y)) x v + formOf B x v * star (g x)) =
        formOf B' (ψ x) (fderiv ℝ ψ x v) := by
    rw [ContinuousLinearMap.ext_iff]
    refine forall_congr' fun u => Eq.congr ?_ ?_
    · rw [h1, mvfderiv_apply_opens h, ← star_apply_eq hg, ← hg]
      rfl
    · rw [mfderiv_opens ha hψ, ha]
  rw [pullsBackAt_chartProduct_iff (contMDiffAt_opens ha hψ)]
  constructor
  · intro h
    have h3 : ContDiffAt ℝ ∞ (fun y => star (g y)) x := by
      refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 (contMDiffAt_end fun u => ?_))
      rw [← h1]
      exact (h u).1
    have h4 : ContDiffAt ℝ ∞ g x := by
      simpa only [star_star] using contDiffAt_star h3
    refine ⟨h4, fun v => ?_⟩
    have h5 := (h2 h3 v).1 fun u => (h u).2 v
    have h6 : star (fderiv ℝ g x v) = star (g x) * formOf B' (ψ x) (fderiv ℝ ψ x v) -
        formOf B x v * star (g x) := by
      rw [← h5, ← mul_assoc, h0, one_mul, fderiv_star h4, add_sub_cancel_right]
    have h7 := congrArg star h6
    rw [star_star, star_sub_eq, star_mul, star_mul, star_star, star_formOf hs,
      star_formOf hs'] at h7
    refine h7.trans (ContinuousLinearMap.ext fun u => ?_)
    show -formOf B' (ψ x) (fderiv ℝ ψ x v) (g x u) - g x (-formOf B x v u) =
      g x (formOf B x v u) - formOf B' (ψ x) (fderiv ℝ ψ x v) (g x u)
    rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
  · rintro ⟨h3, h4⟩ u
    have h5 := contDiffAt_star h3
    refine ⟨?_, fun v => (h2 h5 v).2 ?_ u⟩
    · rw [h1]
      exact contMDiffAt_subtype_iff.2 (h5.clm_apply contDiffAt_const).contMDiffAt
    · rw [fderiv_star h3, h4, star_sub_eq, star_mul, star_mul, star_formOf hs, star_formOf hs']
      refine ContinuousLinearMap.ext fun w => ?_
      show g x (-formOf B x v (star (g x) w) - star (g x) (-formOf B' (ψ x) (fderiv ℝ ψ x v) w) +
        formOf B x v (star (g x) w)) = formOf B' (ψ x) (fderiv ℝ ψ x v) w
      rw [map_neg, sub_neg_eq_add, neg_add_cancel_comm]
      exact congrArg (fun a : End3 => a (formOf B' (ψ x) (fderiv ℝ ψ x v) w)) h0'

/-- The equation for a change of frames holds for all vectors if it does so for the coordinate
vectors. -/
theorem apply_eq_of_single {T : End3} {L b b' : Coord n →L[ℝ] End3}
    (h : ∀ μ, L (EuclideanSpace.single μ 1) =
      T * b (EuclideanSpace.single μ 1) - b' (EuclideanSpace.single μ 1) * T) (v : Coord n) :
    L v = T * b v - b' v * T := by
  let R : Coord n →ₗ[ℝ] End3 :=
    { toFun := fun v => T * b v - b' v * T
      map_add' := fun v w => by
        simp only [map_add, mul_add, add_mul]
        abel
      map_smul' := fun a v => ContinuousLinearMap.ext fun u => by
        simp only [map_smul]
        show T (a • b v u) - a • b' v (T u) = a • (T (b v u) - b' v (T u))
        rw [map_smul, smul_sub] }
  refine DFunLike.congr_fun ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    (f₁ := (L : Coord n →ₗ[ℝ] End3)) (f₂ := R) fun μ => ?_) v
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact h μ

/-- The restriction of a product bundle to a smaller open set. -/
theorem pullsBackAt_chartProduct_refl (ha : ∀ y : D, (a y : Coord n) = y)
    {hB' : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D'} :
    (chartProduct D B hB hs).PullsBackAt (chartProduct D' B hB' hs) a
      (fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) x := by
  refine (pullsBackAt_chartProduct_iff_fderiv (g := fun _ => 1) (ψ := id) ha contDiffAt_id
    fun _ _ => rfl).2 ⟨contDiffAt_const, fun v => ?_⟩
  rw [fderiv_id, fderiv_fun_const, one_mul, mul_one]
  exact (sub_self _).symm

/-- The form with smooth components is smooth. -/
theorem contDiffOn_formOf {U : Set (Coord n)} (h : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) U) :
    ContDiffOn ℝ ∞ (formOf B) U := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  simp only [formOf_apply]
  exact ContDiffOn.sum fun μ _ => (h μ).const_smul (v μ)

set_option maxSynthPendingDepth 3 in
/-- **Changes of frames extend** smoothly from the free points of a chart to all points. -/
theorem exists_contDiffOn_of_fderiv {T : Finset (Fin n)} {U : Set (Coord n)} (hU : IsOpen U)
    {b b' : Coord n → Coord n →L[ℝ] End3} (hb : ContDiffOn ℝ ∞ b U) (hb' : ContDiffOn ℝ ∞ b' U)
    (hg : ∀ r ∈ U, IsFree T r → ContDiffAt ℝ ∞ g r ∧
      ∀ v, fderiv ℝ g r v = g r * b r v - b' r v * g r) :
    ∃ h, ContDiffOn ℝ ∞ h U ∧ ∀ r ∈ U, IsFree T r → h r = g r := by
  by_cases hn : 2 ≤ n
  · have h1 : dimH {x : Coord n | ¬ IsFree T x} + 2 ≤ Module.finrank ℝ (Coord n) := by
      rw [finrank_euclideanSpace_fin]
      exact (add_le_add_left (dimH_mono (show _ ⊆ {x | ∃ T, ¬ IsFree T x} from
        fun x hx => ⟨T, hx⟩)) 2).trans
          (FurtherProofs.Orbifold.Official.dimH_setOf_not_isFree_add_two_le hn)
    let C := ContinuousLinearMap.compL ℝ (Coord n) End3 End3
    let m := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))
    let L (r : Coord n) : End3 →L[ℝ] Coord n →L[ℝ] End3 :=
      (C.flip (b r)).comp m - (C.flip (b' r)).comp m.flip
    have hLv (r : Coord n) (k : End3) (v : Coord n) : L r k v = k * b r v - b' r v * k := rfl
    have hL : ContDiffOn ℝ ∞ L U := by
      refine contDiffOn_clm_apply.2 fun k => contDiffOn_clm_apply.2 fun v => ?_
      simp only [hLv]
      exact (contDiffOn_const.clm_comp (hb.clm_apply contDiffOn_const)).sub
        ((hb'.clm_apply contDiffOn_const).clm_comp contDiffOn_const)
    obtain ⟨h, hh, hhg⟩ := FurtherProofs.Orbifold.exists_contDiffOn_of_hasFDerivAt h1 hU
      (by simpa only [sdiff_eq, compl_ofPred, not_not] using
        hU.inter (GaugeAnalysis.isOpen_setOf_isFree T)) hL (b := 0) contDiffOn_const (f := g)
        fun r hr => by
        obtain ⟨h2, h3⟩ := hg r hr.1 (not_not.1 hr.2)
        refine (h2.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun v => ?_)
        rw [h3, ← hLv]
        exact (add_zero _).symm
    exact ⟨h, hh, fun r hr hf => hhg ⟨hr, not_not.2 hf⟩⟩
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    exact ⟨g, fun r hr => (hg r hr (GaugeAnalysis.WebAtlas.isFree_iff.2 fun a _ b _ _ _ =>
      Subsingleton.elim a b)).1.contDiffWithinAt, fun _ _ _ => rfl⟩

end InstantonWeb.SO3Connection

end
