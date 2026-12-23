/-
The shell between two spheres without sutures, with its radial field and its middle sphere.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Sutured.DiagramOfField.LevelSurface
import Canon.Manifold.Orientation.Euclidean
import Canon.Sutured.Spinc

/-!
# The shell without sutures

Let `M` be the set of the points of space whose squared distance from the origin lies between one
and three, let the outer sphere be `R₊` and the inner one `R₋`, without any annulus.  A field that
crosses the concentric spheres outwards runs from `R₋` to `R₊` without a zero, and its middle level
is a closed sphere.  This sphere, without circles, meets every condition on a balanced diagram
except that its one component does not reach the boundary, and `M` is not balanced.

## Main results

* `FurtherTheory.SuturedDiagram.exists_bareShell`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function

noncomputable section

namespace FurtherTheory.SuturedDiagram

open Sutured

/-- The squared distance from the origin less two. -/
def radialHeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖x‖ ^ 2 - 2

theorem contDiff_radialHeight : ContDiff ℝ ∞ radialHeight :=
  (contDiff_norm_sq ℝ).sub contDiff_const

theorem fderiv_radialHeight (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ radialHeight x v = 2 * ⟪x, v⟫ := by
  have h : HasFDerivAt radialHeight (2 • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sub_const 2
  rw [h.fderiv]
  simp

/-- The shell is cut out of space by a regular inequality. -/
theorem surjective_mfderiv_gauge {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 - radialHeight x ^ 2 = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => 1 - radialHeight y ^ 2) x) := by
  rw [mfderiv_eq_fderiv]
  refine LinearMap.surjective (f := (fderiv ℝ (fun y => 1 - radialHeight y ^ 2) x).toLinearMap)
    fun h => ?_
  have h1 : fderiv ℝ (fun y => 1 - radialHeight y ^ 2) x x = 0 := LinearMap.congr_fun h x
  rw [((((contDiff_radialHeight.differentiable (by simp)) x).hasFDerivAt.pow 2).const_sub 1).fderiv]
    at h1
  have h2 : radialHeight x = 0 ∨ x = 0 := by simpa [fderiv_radialHeight] using h1
  rcases h2 with h2 | rfl
  · norm_num [h2] at hx
  · norm_num [radialHeight] at hx

/-- **The shell without sutures** `(M, γ)` is not balanced, and yet it has a field `w` without
zeros that runs from `R₋` to `R₊`, with a height `f` increasing along `w`, and a Riemann surface
that is the middle level of `f` and has `w` as its positive normal. -/
theorem exists_bareShell :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o)
      (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ)
      (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (ι : S → M),
      (γ.numAnnuli = 0 ∧ γ.tori = ∅ ∧ γ.rMinus.Nonempty ∧ ¬ γ.IsBalanced) ∧
      (ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) ∧
      (∀ q, w q ≠ 0) ∧
      ((∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧ (∀ q ∈ γ.rMinus, f q = -1) ∧ ∀ q ∈ γ.rPlus, f q = 1) ∧
      (∀ q, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      Topology.IsEmbedding ι ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) ∧
      range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ f q = 0} ∧
      ∀ z, IsPositiveFrame o (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I] := by
  have hH : ContDiff ℝ ∞ fun x => 1 - radialHeight x ^ 2 :=
    contDiff_const.sub (contDiff_radialHeight.pow 2)
  set K : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 ≤ 1 - radialHeight x ^ 2}
  obtain ⟨cs, hm, hval, hbij, hbd, -⟩ := Manifold.exists_manifold_superlevel (m := 2) (K := K)
    hH.contMDiff (fun _ => Iff.rfl) fun x => surjective_mfderiv_gauge
  have hl : ∀ p : K, radialHeight p ∈ Icc (-1 : ℝ) 1 := fun p =>
    abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (sub_nonneg.1 p.2))
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hH.continuous)
      ((Metric.isBounded_closedBall (x := 0) (r := 2)).subset fun x hx => ?_)
    have h := (hl ⟨x, hx⟩).2
    rw [mem_closedBall_zero_iff]
    simp only [radialHeight] at h
    nlinarith [norm_nonneg x]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let f : K → ℝ := fun p => radialHeight p
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f := contDiff_radialHeight.contMDiff.comp hval
  have hdf : ∀ p, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p ≠ 0 := fun p h0 => by
    obtain ⟨v, hv⟩ := (hbij p).2 (p : EuclideanSpace ℝ (Fin 3))
    have h1 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p v) =
        fderiv ℝ radialHeight p (mfderiv (𝓡∂ 3) (𝓡 3) Subtype.val p v) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply (g := radialHeight) (f := Subtype.val) p
        (contDiff_radialHeight.contMDiff.mdifferentiableAt (by simp))
        (hval.mdifferentiableAt (by simp)) _
    have h2 : radialHeight p = -2 := by
      rw [h0, hv, fderiv_radialHeight, real_inner_self_eq_norm_sq] at h1
      have h3 : (0 : ℝ) = 2 * ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := h1
      rw [radialHeight]
      linarith
    linarith [(hl p).1]
  obtain ⟨w, hw, hw1⟩ := Manifold.exists_field_mfderiv_eq_one hf isClosed_univ fun x _ => hdf x
  have hw0 : ∀ p, 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p (w p)) := fun p => by
    rw [hw1 p trivial]
    exact one_pos
  have hb : ∀ p : K, p ∈ (𝓡∂ 3).boundary K ↔ f p = 1 ∨ f p = -1 := fun p => by
    rw [hbd, mem_ofPred_eq, sub_eq_zero, eq_comm, sq_eq_one_iff]
  let o : Manifold.Orientation (𝓡∂ 3) K :=
    (Manifold.Orientation.euclidean 3).comap Subtype.val (hval.of_le (by simp)) hbij
  let γ : SuturedManifold o :=
    { numAnnuli := 0
      collar := fun i => i.elim0
      collar_isEmbedding := fun i => i.elim0
      collar_subset := fun i => i.elim0
      collar_disjoint := fun i => i.elim0
      tori := ∅
      rPlus := {p | f p = 1}
      rMinus := {p | f p = -1}
      isClosed_tori := isClosed_empty
      isClosed_rPlus := isClosed_eq hf.continuous continuous_const
      isClosed_rMinus := isClosed_eq hf.continuous continuous_const
      disjoint_rPlus_rMinus := disjoint_left.2 fun p (h : f p = 1) (h' : f p = -1) => by linarith
      disjoint_tori := empty_disjoint _
      disjoint_tori_collar := fun i => i.elim0
      tori_torus := fun _ h => h.elim
      boundary_eq := by
        ext p
        simp [hb]
      mem_rPlus_iff := fun i => i.elim0
      mem_rMinus_iff := fun i => i.elim0
      positive := fun i => i.elim0 }
  have hm' : γ.rMinus.Nonempty := by
    have h : radialHeight (EuclideanSpace.single 0 1) = -1 := by
      rw [radialHeight, PiLp.norm_single]
      norm_num
    exact ⟨⟨EuclideanSpace.single 0 1, by simp [K, h]⟩, h⟩
  obtain ⟨cs', hR, hι, hdι, hfr, -⟩ :=
    exists_levelSurface (o := o) hf hw (c := 0) fun q _ _ => hw0 q
  refine ⟨K, inferInstance, cs, hm, this, inferInstance, o, γ, w, f, _, _, cs', hR, Subtype.val,
    ⟨rfl, rfl, hm', fun h => ?_⟩, ⟨hw, hf⟩, fun q h => ?_, ⟨hl, fun _ h => h, fun _ h => h⟩, hw0,
    fun q => ⟨fun hq => ?_, fun hq => ?_, fun i => i.elim0⟩, Topology.IsEmbedding.subtypeVal, hι,
    hdι, Subtype.range_coe, hfr⟩
  · obtain ⟨x, hx⟩ := hm'
    obtain ⟨y, -, hy⟩ := h.2.2 x ((hb x).2 (Or.inr hx))
    obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact i.elim0
  · have h1 := hw0 q
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  · have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (-f) q = -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q := mfderiv_neg
    refine (Manifold.isOutwardPointing_iff_mfderiv_neg ((hb q).2 (Or.inl hq.1))
      (hf.mdifferentiableAt (by simp)).neg (fun x => neg_le_neg ((hl x).2.trans_eq hq.1.symm))
      (h1 ▸ neg_ne_zero.2 (hdf q)) _).2 ?_
    rw [h1]
    exact neg_neg_of_pos (hw0 q)
  · refine (Manifold.isOutwardPointing_iff_mfderiv_neg ((hb q).2 (Or.inr hq.1))
      (hf.mdifferentiableAt (by simp)) (fun x => hq.1.trans_le (hl x).1) (hdf q) _).2 ?_
    rw [map_neg]
    exact neg_lt_zero.2 (hw0 q)

end FurtherTheory.SuturedDiagram

end
