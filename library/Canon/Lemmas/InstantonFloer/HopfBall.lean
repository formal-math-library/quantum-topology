/-
Balls away from a link: the components of the link `K ⊔ H`, and images under embeddings.
-/
import Canon.Lemmas.InstantonFloer.MeridianDisk

/-!
# Balls away from a link and embeddings

* The components and the arc of the link `K ⊔ H` of a ball away from `K`.
* `SingularInstanton.HopfBall.map`: the image of a ball away from a link under a smooth
  injective immersion of 3-manifolds; the link with an arc that it gives is the image of the link
  with its arc.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SingularInstanton

namespace HopfBall

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n}

/-- The link `K ⊔ H` of a ball contains `K`, with its labels. -/
theorem arcLink_link_castSucc_castSucc (B : HopfBall K) (j : Fin n) (s : ℝ) :
    B.arcLink.link j.castSucc.castSucc s = K j s := by
  show B.meridianDisk.arcLink.link j.castSucc.castSucc s = K j s
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_castSucc]

/-- The next component of `K ⊔ H` is the circle `U`, the image of the standard circle. -/
theorem arcLink_link_castSucc_last (B : HopfBall K) (θ : ℝ) :
    B.arcLink.link (Fin.last n).castSucc θ = B (ballCircle θ) := by
  show B.meridianDisk.arcLink.link (Fin.last n).castSucc θ = _
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_last]
  rfl

/-- The last component of `K ⊔ H` is the circle `L`, the image of the boundary of the standard
meridian disk. -/
theorem arcLink_link_last (B : HopfBall K) (θ : ℝ) :
    B.arcLink.link (Fin.last (n + 1)) θ = B (ballDisk (Complex.exp (θ * Complex.I))) := by
  show B.meridianDisk.arcLink.link (Fin.last (n + 1)) θ = _
  rw [MeridianDisk.arcLink_link_last]
  rfl

/-- The arc of `K ⊔ H` is the image of the radius of the standard meridian disk. -/
theorem arcLink_arc (B : HopfBall K) (s : ℝ) : B.arcLink.arc s = B (ballDisk (s : ℂ)) := rfl

/-- The image of a ball away from a link under a smooth injective immersion `f` of 3-manifolds
is a ball away from the image of the link. -/
def map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (B : HopfBall K) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    HopfBall (K.map f hf hinj hd) where
  toFun p := f (B p)
  contMDiff' := hf.comp B.contMDiff
  mfderiv_injective' p hp := by
    have h : mfderiv (𝓡 3) (𝓡 3) (f ∘ B) p =
        (mfderiv (𝓡 3) (𝓡 3) f (B p)).comp (mfderiv (𝓡 3) (𝓡 3) B p) :=
      mfderiv_comp p ((hf.mdifferentiable (by simp)) _) (B.mdifferentiableAt p)
    intro u u' e
    have e' : (mfderiv (𝓡 3) (𝓡 3) f (B p) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          ((mfderiv (𝓡 3) (𝓡 3) B p :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u) =
        (mfderiv (𝓡 3) (𝓡 3) f (B p) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
            ((mfderiv (𝓡 3) (𝓡 3) B p :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) u') :=
      (congrArg (fun φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u)
        h).symm.trans (e.trans (congrArg
          (fun φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u') h))
    exact B.mfderiv_injective hp (hd (B p) e')
  injOn' p hp q hq e := B.injOn hp hq (hinj e)
  apply_ne' p hp j s e := B.apply_ne hp j s (hinj e)

/-- The points of the image of a ball. -/
@[simp] theorem map_apply [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (B : HopfBall K) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (p : EuclideanSpace ℝ (Fin 3)) : (B.map f hf hinj hd).toFun p = f (B p) := rfl

/-- The link with an arc of the image of a ball under an embedding is the image of the link with
an arc of the ball: the construction `K ↦ K ⊔ H` commutes with embeddings. -/
theorem arcLink_map [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (B : HopfBall K) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    (B.map f hf hinj hd).arcLink = B.arcLink.map f hf hinj hd := by
  refine ArcLink.ext (Knot.Link.ext fun j s => ?_) fun s => rfl
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact (arcLink_link_last (B.map f hf hinj hd) s).trans
      (congrArg f (arcLink_link_last B s)).symm
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact (arcLink_link_castSucc_last (B.map f hf hinj hd) s).trans
        (congrArg f (arcLink_link_castSucc_last B s)).symm
    · exact (arcLink_link_castSucc_castSucc (B.map f hf hinj hd) j s).trans
        (congrArg f (arcLink_link_castSucc_castSucc B j s)).symm

end HopfBall

end SingularInstanton
