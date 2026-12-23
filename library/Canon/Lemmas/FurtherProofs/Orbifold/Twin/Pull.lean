/-
Cylinder functions of twin traces along local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data

/-!
# Twin traces along local diffeomorphisms

A local diffeomorphism carries curves and solid tori to the target.  So the data of a cylinder
function of twin traces on the source are data on the target, and the functions correspond.

## Main definitions

* `FurtherProofs.Orbifold.pullFrame`: the frame on the source.
* `FurtherProofs.Orbifold.TwinData.map`: the data on the target.

## Main results

* `FurtherProofs.Orbifold.TwinData.eval_map`: the functions correspond.
* `FurtherProofs.Orbifold.IsSign.comp`: signs of closed curves.
-/

open scoped ContDiff Topology
open Set Manifold InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {φ : N → M}
  (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)

/-- The frame pulled back along a local diffeomorphism. -/
def pullFrame : OrientedFrame (o.comap φ (hφ.contMDiff.of_le (by simp))
    fun x => (hφ x).bijective_mfderiv (by simp)) where
  toFun i := VectorField.mpullback (𝓡 3) (𝓡 3) φ (e.toFun i)
  isFrame := isLocalFrameOn_mpullback_of_bijective e.isFrame hφ.contMDiff
    fun x => (hφ x).bijective_mfderiv (by simp)
  positive x := orientation_mpullback_eq finrank_euclideanSpace_fin
    (Orientation.preserves_comap o φ _ _ x) (e.positive (φ x))

theorem mfderiv_pullFrame (i : Fin 3) (x : N) :
    mfderiv (𝓡 3) (𝓡 3) φ x ((pullFrame e hφ).toFun i x) = e.toFun i (φ x) :=
  mfderiv_mpullback_of_bijective ((hφ x).bijective_mfderiv (by simp)) _

/-- The value of a form along a curve. -/
private theorem alongCurve_pullFrame (A : Form M) {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) :
    alongCurve (pullFrame e hφ) (fun i x => A i (φ x)) c = alongCurve e A fun t => φ (c t) := by
  classical
  funext t
  refine Finset.sum_congr rfl fun k _ => congrArg (· • A k (φ (c t))) ?_
  set b := e.isFrame.toBasisAt (mem_univ (φ (c t)))
  set b' := (pullFrame e hφ).isFrame.toBasisAt (mem_univ (c t))
  have h1 : b.coord k ∘ₗ (mfderiv (𝓡 3) (𝓡 3) φ (c t)).toLinearMap = b'.coord k :=
      b'.ext fun i => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) φ (c t) (b' i) = b i := by
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, mfderiv_pullFrame]
    simp [LinearMap.comp_apply, h1, Finsupp.single_apply]
  have h2 := LinearMap.congr_fun h1 (mfderiv 𝓘(ℝ) (𝓡 3) c t (1 : ℝ))
  have h3 := mfderiv_comp t (hφ.mdifferentiable (by simp) (c t)) (hc.mdifferentiable (by simp) t)
  have h4 : mfderiv 𝓘(ℝ) (𝓡 3) (fun t => φ (c t)) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) φ (c t) (mfderiv 𝓘(ℝ) (𝓡 3) c t (1 : ℝ)) := DFunLike.congr_fun h3 (1 : ℝ)
  rw [h4]
  simpa [IsLocalFrameOn.coeff, b, b'] using h2.symm

/-- The holonomy around a curve. -/
private theorem holonomy_pullFrame (A : Form M) {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) :
    holonomy (pullFrame e hφ) (fun i x => A i (φ x)) c = holonomy e A fun t => φ (c t) := by
  have h : IsTransport (pullFrame e hφ) (fun i x => A i (φ x)) c =
      IsTransport e A fun t => φ (c t) := by
    unfold IsTransport
    rw [alongCurve_pullFrame e hφ A hc]
  unfold holonomy
  rw [h]

variable {R : Set M} {R' : Set N} (hR : MapsTo φ R' R)

/-- The solid tori in the target. -/
def TwinData.map (D : TwinData R') : TwinData R where
  tori :=
    { D.tori with
      q := fun j τ y => φ (D.tori.q j τ y)
      contMDiff_q := fun j => hφ.contMDiff.comp (D.tori.contMDiff_q j)
      periodic_q := fun j y τ => congrArg φ (D.tori.periodic_q j y τ)
      immersion_q := fun j τ y hy => by
        have h1 := mfderiv_comp (τ, y) (hφ.mdifferentiable (by simp) _)
          ((D.tori.contMDiff_q j).mdifferentiable (by simp) (τ, y))
        refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
          Function.Injective L) h1).mpr ?_
        exact ((hφ _).bijective_mfderiv (by simp)).injective.comp (D.tori.immersion_q j τ y hy)
      base_q := D.tori.base_q.imp fun η h => ⟨h.1, fun j j' τ y hτ hy =>
        congrArg φ (h.2 j j' τ y hτ hy)⟩ }
  l := D.l
  pair := D.pair
  f := D.f
  contDiff_f := D.contDiff_f
  mem_q k τ y hy := hR (D.mem_q k τ y hy)

/-- **The functions correspond.** -/
theorem TwinData.eval_map (D : TwinData R') (χ : (ℝ → M) → ℝ) (A : Form M) :
    (D.map hφ hR).eval e χ A =
      D.eval (pullFrame e hφ) (fun c => χ fun t => φ (c t)) fun i x => A i (φ x) := by
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  have h1 (j : Fin D.tori.l) := holonomy_pullFrame e hφ A (c := fun τ => D.tori.q j τ y)
    ((D.tori.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff)
  exact congrArg (fun w => (D.cylinder fun k => χ fun τ => φ (D.tori.q (D.pair (k, 1)) τ 0)).h w *
    D.tori.μ y) (funext fun j => (h1 j).symm)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
include hφ hR in
/-- Signs of closed curves in the target are signs of closed curves in the source. -/
theorem IsSign.comp {χ : (ℝ → M) → ℝ} (hχ : IsSign R χ) :
    IsSign R' fun c => χ fun t => φ (c t) where
  eq_one_or _ := hχ.eq_one_or _
  map_composite {x y z} hy hz hyR hzR := by
    have h1 {c : ℝ → N} (hc : IsFlatPath x x c) : IsFlatPath (φ x) (φ x) fun t => φ (c t) :=
      ⟨hφ.contMDiff.comp hc.1, fun t ht => congrArg φ (hc.2.1 t ht),
        fun t ht => congrArg φ (hc.2.2 t ht)⟩
    have h2 {c : ℝ → N} (hc : range c ⊆ R') : range (fun t => φ (c t)) ⊆ R :=
      range_subset_iff.2 fun t => hR (hc ⟨t, rfl⟩)
    refine (congrArg χ (funext fun t => ?_)).trans
      (hχ.map_composite (h1 hy) (h1 hz) (h2 hyR) (h2 hzR))
    exact apply_ite φ _ _ _
  eventually_eq {y} hy h hyR := by
    have h1 := hχ.eventually_eq (y := ⟨fun t => φ (y t), hφ.contMDiff.continuous.comp y.continuous⟩)
      (hφ.contMDiff.comp hy) (congrArg φ h) (range_subset_iff.2 fun t => hR (hyR ⟨t, rfl⟩))
    have h2 := (ContinuousMap.continuous_postcomp (X := ℝ) ⟨φ, hφ.contMDiff.continuous⟩).tendsto y
    exact (h2.eventually h1).mono fun z hz hz' h => hz (hφ.contMDiff.comp hz') (congrArg φ h)

end FurtherProofs.Orbifold
