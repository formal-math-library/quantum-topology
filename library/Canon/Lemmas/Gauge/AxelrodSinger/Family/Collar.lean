/-
Coordinates near the diagonal of a closed three-manifold along a framing.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Propagator.EndField
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Collars of the diagonal

For a framing `τ` of a closed three-manifold `M` a function `c` of pairs of points with values in
three-space that vanishes on the diagonal, with differential in the second point there the inverse
of `τ`, identifies `(y, x) ↦ (y, c (y, x))` a neighbourhood of the diagonal with a ball bundle
over `M`.  Along the segments of the balls this neighbourhood contracts onto the diagonal.

## Main definitions and results

* `Gauge.AxelrodSinger.Collar τ`: the function, the neighbourhood and the inverse.
* `Gauge.AxelrodSinger.exists_leftInverse_field`: left inverses of injective maps depending
  smoothly on a point.
* `Gauge.AxelrodSinger.nonempty_collar`: collars exist.
-/

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]

/-- A **collar of the diagonal** along the framing `τ`: a map `coord` of pairs of points to
three-space, a neighbourhood of the diagonal and the inverse `tip` of `(y, x) ↦ (y, coord (y, x))`
from the vectors shorter than `radius` onto that neighbourhood. -/
structure Collar (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) where
  /-- The coordinates of the second point seen from the first. -/
  coord : M × M → E₃
  /-- The radius of the balls. -/
  radius : ℝ
  /-- The neighbourhood of the diagonal. -/
  near : Set (M × M)
  /-- The second point with given coordinates. -/
  tip : M × E₃ → M
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The coordinates are smooth. -/
  contMDiff_coord : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ coord
  /-- They vanish on the diagonal. -/
  coord_self : ∀ y, coord (y, y) = 0
  /-- Their differential on the diagonal inverts the framing. -/
  mfderiv_coord : ∀ y v, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun x => coord (y, x)) y (τ y v) = v
  /-- The neighbourhood is open. -/
  isOpen_near : IsOpen near
  /-- It contains the diagonal. -/
  mem_near_self : ∀ y, (y, y) ∈ near
  /-- The coordinates are short on it. -/
  norm_coord_lt : ∀ p ∈ near, ‖coord p‖ < radius
  /-- The tip undoes the coordinates. -/
  tip_coord : ∀ p ∈ near, tip (p.1, coord p) = p.2
  /-- The tips of short vectors lie in the neighbourhood. -/
  mem_near_tip : ∀ y v, ‖v‖ < radius → (y, tip (y, v)) ∈ near
  /-- The coordinates undo the tip. -/
  coord_tip : ∀ y v, ‖v‖ < radius → coord (y, tip (y, v)) = v
  /-- The tip is smooth. -/
  contMDiffAt_tip : ∀ y v, ‖v‖ < radius →
    ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, E₃)) (𝓡 3) ∞ tip (y, v)

namespace Collar

variable {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (C : Collar τ)

/-- The tip of the zero vector is the point. -/
theorem tip_zero (y : M) : C.tip (y, 0) = y := by
  simpa [C.coord_self] using C.tip_coord (y, y) (C.mem_near_self y)

/-- The coordinates of distinct near points are not zero. -/
theorem coord_ne_zero {p : M × M} (hp : p ∈ C.near) (hne : p.1 ≠ p.2) : C.coord p ≠ 0 := by
  intro h
  have h1 := C.tip_coord p hp
  rw [h, C.tip_zero] at h1
  exact hne h1

/-- The tips of short nonzero vectors differ from the point. -/
theorem tip_ne_self (y : M) {v : E₃} (hv : ‖v‖ < C.radius) (hv0 : v ≠ 0) : C.tip (y, v) ≠ y := by
  intro h
  have h1 := C.coord_tip y v hv
  rw [h, C.coord_self] at h1
  exact hv0 h1.symm

end Collar

/-- Injective linear maps to a Euclidean space that depend smoothly on a point have left inverses
that do. -/
theorem exists_leftInverse_field {n : ℕ} {P : M → E₃ →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hP : ContMDiff (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] EuclideanSpace ℝ (Fin n)) ∞ P)
    (hinj : ∀ x, Injective (P x)) :
    ∃ Q : M → EuclideanSpace ℝ (Fin n) →L[ℝ] E₃,
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) ∞ Q ∧
        ∀ x v, Q x (P x v) = v := by
  set A : (E₃ →L[ℝ] EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) →L[ℝ] E₃ :=
    fun T => ContinuousLinearMap.adjoint T
  have hlin : IsBoundedLinearMap ℝ A :=
    ⟨⟨fun S T => map_add _ S T, fun c T => by simp [A]⟩, 1, one_pos, fun T => by simp [A]⟩
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) ∞ fun x => A (P x) :=
    hlin.contDiff.contMDiff.comp hP
  set S : M → E₃ →L[ℝ] E₃ := fun x => (A (P x)).comp (P x)
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] E₃) ∞ S := hA.clm_comp hP
  have hker : ∀ x v, S x v = 0 → v = 0 := fun x v hv => by
    have h1 : inner ℝ (P x v) (P x v) = (0 : ℝ) := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      show inner ℝ (S x v) v = 0
      rw [hv, inner_zero_left]
    exact hinj x ((inner_self_eq_zero.1 h1).trans (map_zero (P x)).symm)
  have hu : ∀ x, IsUnit (S x) := fun x => by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hi : Injective (S x).toLinearMap := LinearMap.ker_eq_bot.1
      (LinearMap.ker_eq_bot'.2 fun v hv => hker x v hv)
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  refine ⟨fun x => (Ring.inverse (S x)).comp (A (P x)), fun x => ?_, fun x v => ?_⟩
  · obtain ⟨u, hux⟩ := hu x
    have hr : ContDiffAt ℝ ∞ (Ring.inverse : (E₃ →L[ℝ] E₃) → E₃ →L[ℝ] E₃) (S x) := by
      rw [← hux]
      exact contDiffAt_ringInverse ℝ u
    exact (hr.comp_contMDiffAt (hS x)).clm_comp (hA x)
  · exact congrArg (fun T : E₃ →L[ℝ] E₃ => T v) (Ring.inverse_mul_cancel _ (hu x))

variable [IsManifold (𝓡 3) ∞ M]

/-- The differential of a function on the fields of a framing, as a smooth map to linear maps. -/
theorem exists_framedDifferential {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ f) :
    ∃ P : M → E₃ →L[ℝ] F, ContMDiff (𝓡 3) 𝓘(ℝ, E₃ →L[ℝ] F) ∞ P ∧
      ∀ y v, P y v = (mfderiv (𝓡 3) 𝓘(ℝ, F) f y (τ y v) : F) := by
  refine ⟨fun y => ∑ i : Fin 3, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
    (mfderiv (𝓡 3) 𝓘(ℝ, F) f y (τ y (EuclideanSpace.single i 1)) : F), ?_, fun y v => ?_⟩
  · refine contMDiffOn_univ.1 (contMDiffOn_finsetSum fun i _ => ?_)
    exact (ContinuousLinearMap.smulRightL ℝ E₃ F (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff
      |>.contMDiff.comp_contMDiffOn (Manifold.contMDiffOn_mfderiv_field isOpen_univ
        (fun x _ => hf x) (hτ.contMDiffOn i))
  · let A : E₃ →ₗ[ℝ] F :=
      (show E₃ →ₗ[ℝ] F from (mfderiv (𝓡 3) 𝓘(ℝ, F) f y).toLinearMap.comp (τ y).toLinearMap)
    show _ = A v
    rw [sum_apply]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, EuclideanSpace.basisFun_apply]
    rfl

variable [T2Space M] [CompactSpace M]

/-- **Collars of the diagonal exist** along every smooth framing of a closed three-manifold. -/
theorem nonempty_collar {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ) :
    Nonempty (Collar τ) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨⟨fun p => isEmptyElim p.1, 1, univ, fun p => p.1, one_pos, fun p => isEmptyElim p.1,
      fun y => isEmptyElim y, fun y => isEmptyElim y, isOpen_univ, fun _ => mem_univ _,
      fun p => isEmptyElim p.1, fun p => isEmptyElim p.1, fun y => isEmptyElim y,
      fun y => isEmptyElim y, fun y => isEmptyElim y⟩⟩
  obtain ⟨n, ι, hι, -, hιd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨P, hPs, hP⟩ := exists_framedDifferential hτ hι
  obtain ⟨Q, hQs, hQ⟩ := exists_leftInverse_field hPs fun y a b hab => (τ y).injective (hιd y (by
    rw [hP, hP] at hab
    exact hab))
  set c : M × M → E₃ := fun p => Q p.1 (ι p.2 - ι p.1) with hc
  have hcs : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ c :=
    (hQs.comp contMDiff_fst).clm_apply ((hι.comp contMDiff_snd).sub (hι.comp contMDiff_fst))
  have hc0 : ∀ y, c (y, y) = 0 := fun y => by simp [hc]
  have hcd : ∀ y v, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun x => c (y, x)) y (τ y v) = v := by
    intro y v
    have hd := ((hι y).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const (ι y) y)
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun x => c (y, x)) y = _ from
      ((Q y).hasMFDerivAt.comp y hd).mfderiv]
    let u : EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι y (τ y v)
    show Q y (u - 0) = v
    rw [sub_zero]
    exact (congrArg (Q y) (hP y v).symm).trans (hQ y v)
  set f : M × M → M × E₃ := fun p => (p.1, c p) with hf
  have hfs : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, E₃)) ∞ f :=
    contMDiff_fst.prodMk hcs
  have hfd : ∀ y, Injective (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, E₃)) f (y, y)) := by
    intro y
    have hd := (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (y, y)).prodMk
      ((hcs (y, y)).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hd.mfderiv] at hw
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have hw2 : mfderiv ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) c (y, y) w = 0 := congrArg Prod.snd hw
    rw [mfderiv_prod_eq_add_apply ((hcs (y, y)).mdifferentiableAt (by simp))] at hw2
    obtain ⟨v, hv⟩ := (τ y).surjective w.2
    let A : E₃ →L[ℝ] E₃ := mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun z => c (z, y)) y
    have hw3 : A (w.1 : E₃) +
        (show E₃ from mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun x => c (y, x)) y w.2) = 0 := hw2
    rw [show (w.1 : E₃) = 0 from hw1, A.map_zero, zero_add, ← hv, hcd] at hw3
    rw [hw3] at hv
    exact Prod.ext hw1 (hv.symm.trans (τ y).map_zero)
  set U₀ : Set (M × M) := interior {p | IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 3))
    ((𝓡 3).prod 𝓘(ℝ, E₃)) ∞ f p}
  have hloc : ∀ y, (y, y) ∈ U₀ := fun y => by
    have hbij : Bijective (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, E₃)) f (y, y)) :=
      ⟨hfd y, by
        let A : E₃ × E₃ →ₗ[ℝ] E₃ × E₃ :=
          (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, E₃)) f (y, y)).toLinearMap
        exact LinearMap.surjective_of_injective (K := ℝ) (V := E₃ × E₃) (f := A) (hfd y)⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [Manifold.eventually_bijective_mfderiv ((hfs (y, y)).of_le (by simp)) hbij]
      with p hp
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hfs) hp
  have hΔ : IsCompact (diagonal M) := by
    rw [← range_diag]
    exact isCompact_range (continuous_id.prodMk continuous_id)
  obtain ⟨t, ht, htinj⟩ := InjOn.exists_mem_nhdsSet (f := f) (s := diagonal M)
    (fun p hp q hq h => by
      obtain ⟨a, a'⟩ := p
      obtain ⟨b, b'⟩ := q
      obtain rfl : a = a' := hp
      obtain rfl : b = b' := hq
      obtain rfl : a = b := congrArg Prod.fst h
      rfl)
    hΔ (fun p _ => hfs.continuous.continuousAt) fun p hp => by
      have h := interior_subset (hloc p.1)
      rw [show (p.1, p.1) = p from Prod.ext rfl hp] at h
      exact h.exists_injOn
  obtain ⟨O, hOo, hΔO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  set U := O ∩ U₀
  obtain ⟨e, hesrc, hetgt, hef, -, hesm⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (hOo.inter isOpen_interior) (htinj.mono (inter_subset_left.trans hOt))
    (I := (𝓡 3).prod (𝓡 3)) (J := (𝓡 3).prod 𝓘(ℝ, E₃)) (n := ∞)
    fun p hp => interior_subset (s := {p | IsLocalDiffeomorphAt _ _ ∞ f p}) hp.2
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : E₃))) e.open_target
    (by
      rintro ⟨y, w⟩ ⟨-, rfl⟩
      rw [hetgt]
      exact ⟨(y, y), ⟨hΔO rfl, hloc y⟩, Prod.ext rfl (hc0 y)⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  have htgt : ∀ y w, ‖w‖ < ε → (y, w) ∈ e.target := fun y w hw =>
    huv ⟨hu (mem_univ y), hεv (mem_ball_zero_iff.2 hw)⟩
  have hfst : ∀ q ∈ e.target, f (e.symm q) = q := fun q hq => by
    rw [← hef]
    exact e.right_inv hq
  refine ⟨⟨c, ε, U ∩ {p | ‖c p‖ < ε}, fun q => (e.symm q).2, hε, hcs, hc0, hcd,
    (hOo.inter isOpen_interior).inter (isOpen_lt hcs.continuous.norm continuous_const),
    fun y => ⟨⟨hΔO rfl, hloc y⟩, by simpa [hc0 y] using hε⟩, fun p hp => hp.2, fun p hp => ?_,
    fun y w hw => ?_, fun y w hw => ?_, fun y w hw => ?_⟩⟩
  · show (e.symm (f p)).2 = p.2
    rw [← hef, e.left_inv (hesrc.symm ▸ hp.1)]
  all_goals
    have hmem := htgt y w hw
    have he := hfst _ hmem
    have h1 : (e.symm (y, w)).1 = y := congrArg Prod.fst he
    have h2 : c (e.symm (y, w)) = w := congrArg Prod.snd he
    have hpt : ((y, (e.symm (y, w)).2) : M × M) = e.symm (y, w) := Prod.ext h1.symm rfl
  · show ((y, (e.symm (y, w)).2) : M × M) ∈ U ∩ {p | ‖c p‖ < ε}
    rw [hpt]
    refine ⟨hesrc.le (e.map_target hmem), ?_⟩
    show ‖c _‖ < ε
    rw [h2]
    exact hw
  · show c (y, (e.symm (y, w)).2) = w
    rw [hpt, h2]
  · exact contMDiffAt_snd.comp (y, w)
      ((hesm _ hmem).contMDiffAt (e.open_target.mem_nhds hmem))

end Gauge.AxelrodSinger

end
