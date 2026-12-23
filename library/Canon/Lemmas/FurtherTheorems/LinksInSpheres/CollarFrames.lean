/-
Tangent vectors in collars and in thickened 3-spheres.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.ProductSurface

/-!
# Tangent vectors in collars

The differentials of collars in terms of the height and of the projection to the 3-sphere.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_tangent`: the height and the projection are coordinates for
  tangent vectors.
* `FurtherTheorems.LinksInSpheres.isProductInCollar_of_height`: a product surface is a product in the
  collars.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold FoamCat Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Thickened

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))

/-- A tangent vector is known from the change of the height and from its image in the 3-sphere. -/
theorem tangent_ext (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) {w : W} {u v : TangentSpace (𝓡∂ 4) w}
    (h : mvfderiv (𝓡∂ 4) (height e) w u = mvfderiv (𝓡∂ 4) (height e) w v)
    (h' : mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w u = mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w v) : u = v := by
  refine (isSpaceEmbedding_shellMap (unitSphereProduct e ν)).injective_mfderiv w
    (?_ : mvfderiv (𝓡∂ 4) (shellMap (unitSphereProduct e ν)) w u =
      mvfderiv (𝓡∂ 4) (shellMap (unitSphereProduct e ν)) w v)
  rw [mvfderiv_shellMap, mvfderiv_shellMap, h, h']

/-- The height and the projection to the 3-sphere are coordinates for tangent vectors. -/
theorem exists_tangent (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1) (w : W) (a : ℝ)
    (ξ : TangentSpace (𝓡 3) (foot e w)) : ∃ u : TangentSpace (𝓡∂ 4) w,
      mvfderiv (𝓡∂ 4) (height e) w u = a ∧ mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w u = ξ := by
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (mvfderiv (𝓡∂ 4) (height e) w).toLinearMap.prod
      (mfderiv (𝓡∂ 4) (𝓡 3) (foot e) w).toLinearMap
  have hT : Injective T := fun u v h =>
    tangent_ext e ν (w := w) (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hT (a, ξ)
  exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

end Thickened

section Collars

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × N))

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a collar that moves the height by `κ` and keeps the projection. -/
theorem mfderiv_collar {c : EuclideanHalfSpace 1 × N → W}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c) (hfoot : ∀ p, foot e (c p) = p.2)
    {κ : ℝ → ℝ} (hκ : ∀ p, height e (c p) = κ (halfLineCoord p.1))
    (p : EuclideanHalfSpace 1 × N) {κ' : ℝ} (hκ' : HasDerivAt κ κ' (halfLineCoord p.1))
    (u : TangentSpace ((𝓡∂ 1).prod (𝓡 3)) p) :
    mvfderiv (𝓡∂ 4) (height e) (c p) (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p u) =
      u.1 0 * κ' ∧
    (⟨foot e (c p), mfderiv (𝓡∂ 4) (𝓡 3) (foot e) (c p)
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c p u)⟩ : TangentBundle (𝓡 3) N) = ⟨p.2, u.2⟩ := by
  constructor
  · have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ)
        (κ ∘ fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1) p _ :=
      HasMFDerivAt.comp p hκ'.hasFDerivAt.hasMFDerivAt
        (HasMFDerivAt.comp p (hasMFDerivAt_halfLineCoord p.1) (hasMFDerivAt_fst p))
    rw [← mvfderiv_comp_vec ((contMDiff_height e _).mdifferentiableAt (by simp)) (hc p),
      show height e ∘ c = κ ∘ fun q : EuclideanHalfSpace 1 × N => halfLineCoord q.1 from funext hκ]
    exact DFunLike.congr_fun h1.mfderiv u
  · have h2 : tangentMap (𝓡∂ 4) (𝓡 3) (foot e) (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c ⟨p, u⟩) =
        tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) (foot e ∘ c) ⟨p, u⟩ :=
      (tangentMap_comp_at _ ((contMDiff_foot e _).mdifferentiableAt (by simp)) (hc p)).symm
    rw [show foot e ∘ c = Prod.snd from funext hfoot, tangentMap_prodSnd] at h2
    exact h2

/-- In the whole collar `c` of an end the surface `F` is the product over the link `K` of this end,
and (`s` times the direction into the manifold, direction of the link) is a positive basis. -/
def IsProductInCollar (K : OrientedFramedLink (𝓡 3) N) (c : EuclideanHalfSpace 1 × N → W) (s : ℝ)
    (F : OrientedSurface (𝓡∂ (3 + 1)) W) : Prop :=
  (∀ p, c p ∈ F.carrier ↔ p.2 ∈ K.carrier) ∧
  ∀ (t : EuclideanHalfSpace 1), ∀ v ∈ K.tangents,
    (tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), (EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3)))⟩,
      tangentMap ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) c
        ⟨(t, v.proj), ((0 : EuclideanSpace ℝ (Fin 1)), v.2)⟩) ∈ F.frames

/-- A surface over a link is a product in the collars of a thickened 3-sphere. -/
theorem isProductInCollar_of_height {K : OrientedFramedLink (𝓡 3) N} {P : OrientedSurface (𝓡∂ 4) W}
    (hP : IsProductSurface e K P) {c : EuclideanHalfSpace 1 × N → W}
    (hc : MDifferentiable ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) c)
    (hfoot : ∀ p, foot e (c p) = p.2) {κ κ' : ℝ → ℝ}
    (hκ : ∀ p, height e (c p) = κ (halfLineCoord p.1)) {s : ℝ}
    (hκ' : ∀ t, 0 ≤ t → HasDerivAt κ (κ' t) t ∧ 0 < s * κ' t) : IsProductInCollar K c s P := by
  refine ⟨fun p => by rw [hP.1, hfoot], fun t v hv => ?_⟩
  have h := hκ' _ (halfLineCoord_nonneg t)
  have h1 := mfderiv_collar e hc hfoot hκ (t, v.proj) h.1
    ((EuclideanSpace.single (0 : Fin 1) s, (0 : EuclideanSpace ℝ (Fin 3))))
  have h2 := mfderiv_collar e hc hfoot hκ (t, v.proj) h.1
    (((0 : EuclideanSpace ℝ (Fin 1)), v.2))
  have h0 : ∀ (x y : N) (u : TangentSpace (𝓡 3) x),
      (⟨x, u⟩ : TangentBundle (𝓡 3) N) = ⟨y, (0 : EuclideanSpace ℝ (Fin 3))⟩ → u = 0 := by
    rintro x y u h
    cases h
    rfl
  refine hP.2.2 (c (t, v.proj)) _ _ (h0 _ _ _ h1.2) (h1.1.symm ▸ ?_) (h2.1.trans ?_) (h2.2 ▸ hv)
  · simpa using h.2
  · simp

end Collars

end FurtherTheorems.LinksInSpheres

end
