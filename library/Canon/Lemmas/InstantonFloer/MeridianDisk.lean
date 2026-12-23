/-
Meridian disks of a link: constructions in `ℝ³` and images under embeddings.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.InstantonFloer.ArcLink

/-!
# Constructions of meridian disks

* `SingularInstanton.MeridianDisk.normal_ne_smul`: a normal vector of a meridian disk is not
  tangent to the link.
* `SingularInstanton.MeridianDisk.ofContDiff`: a meridian disk of a link in `ℝ³` from a map that
  is smooth in the sense of calculus.
* `SingularInstanton.MeridianDisk.map`: the image of a meridian disk under a smooth injective
  immersion of 3-manifolds; the link with an arc that it gives is the image of the link with its
  arc.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

namespace MeridianDisk

/-- A normal vector of a meridian disk is not a multiple of the velocity of the link at the
basepoint: it is not zero and not tangent to the link. -/
theorem normal_ne_smul {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    (D : MeridianDisk K i t v) (c : ℝ) :
    v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) := by
  rw [← D.mfderiv_one]
  exact Knot.Link.apply_one_ne_smul_of_forall_ne (F := EuclideanSpace ℝ (Fin 3))
    (φ := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) (D.mfderiv_injective (w := 0) (by simp))
    (fun r => D.mfderiv_ne r) c

/-- A meridian disk of a link in `ℝ³` from a map `D : ℂ → ℝ³` that is smooth in the sense of
calculus: on the closed unit disk `D` is injective with injective derivative, `D 0` is the point
`K i t` of the link, the disk meets the link only there, the velocity of the link at that point
is not in the image of the derivative of `D` at `0`, and the derivative of `D` at `0` in the
direction `1` is the normal vector `v`. -/
def ofContDiff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ)
    (D : ℂ → EuclideanSpace ℝ (Fin 3)) (hD : ContDiff ℝ ∞ D)
    (hinj : ∀ w : ℂ, ‖w‖ ≤ 1 → Function.Injective (fderiv ℝ D w))
    (hD1 : Set.InjOn D (Metric.closedBall 0 1)) (h0 : D 0 = K i t)
    (hK : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ (j : Fin n) (s : ℝ), D w = K j s → w = 0)
    (htr : ∀ w : ℂ, fderiv ℝ D 0 w ≠ deriv (K i) t) (v : TangentSpace (𝓡 3) (K i t))
    (hv : fderiv ℝ D 0 (1 : ℂ) = v) : MeridianDisk K i t v where
  toFun := D
  contMDiff' := hD.contMDiff
  mfderiv_injective' w hw := by
    have h1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ D w :=
      mfderiv_eq_fderiv
    rw [h1]
    exact hinj w hw
  injOn' := hD1
  apply_zero' := h0
  eq_zero_of_apply_eq' := hK
  mfderiv_ne' w := by
    intro e
    have a1 : fderiv ℝ D 0 w = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 w :=
      congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ w)
        (mfderiv_eq_fderiv (f := D) (x := (0 : ℂ))).symm
    have a2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) = deriv (K i) t :=
      (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ (1 : ℝ))
        (mfderiv_eq_fderiv (f := K i) (x := t))).trans fderiv_apply_one_eq_deriv
    exact htr w (a1.trans (e.trans a2))
  mfderiv_one' := by
    have h1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ D 0 :=
      mfderiv_eq_fderiv
    exact (congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h1).trans hv

/-- The points of a meridian disk given by a map that is smooth in the sense of calculus. -/
@[simp] theorem ofContDiff_apply (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) (D : ℂ → EuclideanSpace ℝ (Fin 3)) (hD : ContDiff ℝ ∞ D)
    (hinj : ∀ w : ℂ, ‖w‖ ≤ 1 → Function.Injective (fderiv ℝ D w))
    (hD1 : Set.InjOn D (Metric.closedBall 0 1)) (h0 : D 0 = K i t)
    (hK : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ (j : Fin n) (s : ℝ), D w = K j s → w = 0)
    (htr : ∀ w : ℂ, fderiv ℝ D 0 w ≠ deriv (K i) t) (v : TangentSpace (𝓡 3) (K i t))
    (hv : fderiv ℝ D 0 (1 : ℂ) = v) (w : ℂ) :
    (ofContDiff K i t D hD hinj hD1 h0 hK htr v hv).toFun w = D w := rfl

section Map

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The differential of the image of a meridian disk under a map of 3-manifolds. -/
theorem mfderiv_comp_apply (D : MeridianDisk K i t v) {f : M → M'}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (w u : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => f (D w)) w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u =
      (mfderiv (𝓡 3) (𝓡 3) f (D w) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u) := by
  have h : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ D) w =
      (mfderiv (𝓡 3) (𝓡 3) f (D w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w) :=
    mfderiv_comp w ((hf.mdifferentiable (by simp)) _) (D.mdifferentiableAt w)
  exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h

/-- The velocity of the image of a component of a link under a map of 3-manifolds. -/
theorem mfderiv_comp_link_apply_one (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ) {f : M → M'}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (K i t)) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (mfderiv (𝓡 3) (𝓡 3) f (K i t) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) := by
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ K i) t =
      (mfderiv (𝓡 3) (𝓡 3) f (K i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t) :=
    mfderiv_comp t ((hf.mdifferentiable (by simp)) _)
      (((K.contMDiff i).mdifferentiable (by simp)) t)
  exact congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ (1 : ℝ)) h

/-- The image of a meridian disk under a smooth injective immersion `f` of 3-manifolds is a
meridian disk of the image of the link, at the image of the basepoint, with the image of the
normal vector under the differential of `f`. -/
def map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    MeridianDisk (K.map f hf hinj hd) i t (mfderiv (𝓡 3) (𝓡 3) f (K i t) v) where
  toFun w := f (D w)
  contMDiff' := hf.comp D.contMDiff
  mfderiv_injective' w hw := by
    intro u u' e
    have e' := (D.mfderiv_comp_apply hf w u).symm.trans (e.trans (D.mfderiv_comp_apply hf w u'))
    exact D.mfderiv_injective hw (hd (D w) e')
  injOn' w hw w' hw' e := D.injOn hw hw' (hinj e)
  apply_zero' := congrArg f D.apply_zero
  eq_zero_of_apply_eq' w hw j s e := D.eq_zero_of_apply_eq hw (hinj e)
  mfderiv_ne' w := by
    intro e
    have e1 := (D.mfderiv_comp_apply hf 0 w).symm.trans
      (e.trans (mfderiv_comp_link_apply_one K i t hf))
    have e2 := e1.trans (Knot.Link.mfderiv_apply_congr_point f D.apply_zero.symm _)
    exact D.mfderiv_ne w (hd (D 0) e2)
  mfderiv_one' := by
    have e1 := D.mfderiv_comp_apply hf 0 1
    rw [D.mfderiv_one] at e1
    exact e1.trans (Knot.Link.mfderiv_apply_congr_point f D.apply_zero v)

/-- The points of the image of a meridian disk. -/
@[simp] theorem map_apply [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (w : ℂ) :
    (D.map f hf hinj hd).toFun w = f (D w) := rfl

/-- The link with an arc of the image of a meridian disk under an embedding is the image of the
link with an arc of the disk: the meridian circle construction commutes with embeddings. -/
theorem arcLink_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (D.map f hf hinj hd).arcLink = D.arcLink.map f hf hinj hd := by
  refine ArcLink.ext (Knot.Link.ext fun j s => ?_) fun s => rfl
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact (congrFun (arcLink_link_last (D.map f hf hinj hd)) s).trans
      (congrArg f (congrFun (arcLink_link_last D) s)).symm
  · exact (congrFun (arcLink_link_castSucc (D.map f hf hinj hd) j) s).trans
      (congrArg f (congrFun (arcLink_link_castSucc D j) s)).symm

end Map

end MeridianDisk

end SingularInstanton
