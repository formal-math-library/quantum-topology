/-
The eigenvalues of the operator of the Dehn twist of the torus.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CoreFilling
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.PlaneTurn
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SkeinVectors
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SolidInside

/-!
# The eigenvalues of the Dehn twist of the torus

The Dehn twist of the torus extends over a solid torus as its full turn.  So its operator
multiplies the vector of the core coloured by the Chebyshev polynomial `S_i` by the twist of `i`.

## Main results

* `FurtherTheory.TwistEigenvalue.exists_twistedInside`: the twist inside the solid torus.
* `FurtherTheory.TwistEigenvalue.exists_apply_colouredCore`: the eigenvalues.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function Manifold.FlatTorus Polynomial Skein WRT WRT.Clifford
  WRT.PointStateSpace

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- **The Dehn twist inside the solid torus.**  The torus bounds a solid torus, identified inside
with `(S¹ × ℝ) × ℝ`, over which the Dehn twist extends as the full turn. -/
theorem exists_twistedInside :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (φ : H.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ H.carrier)
      (ι : (Circle × ℝ) × ℝ → H.carrier),
      Nonempty (H.carrier ≃ₜ Manifold3.handlebody 1) ∧
      H.orientation.Preserves H.orientation φ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
        φ (H.outCollar q) = H.outCollar (q.1, dehnTwist q.2)) ∧
      IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (thickenedOrientation annulusOrientation).Preserves H.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.carrier)ᶜ ∧ ∀ x, φ (ι x) = ι (solidTurn x) := by
  obtain ⟨H, N, j, j₂, φ, hG, hr, ⟨ε, hε, hc⟩, hφ, hjφ, hφc⟩ := exists_twistedSolidTorus
  obtain ⟨T, hT, hTi, hTo, hTr, hTt⟩ := exists_solidInside
  let J := CGP.UnitBall.s3Diffeo
  have hJ : (Manifold.sphereOrientation 3).Preserves (BordismB.sphere 2).orientation J :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hji := BordismB.IsGluing.injective_left hG
  -- the boundary is the Clifford torus
  have hb : ∀ w x, j w = J x → (w ∈ (𝓡∂ (2 + 1)).boundary H.carrier ↔
      normSq₂ (x : EuclideanSpace ℝ (Fin 4)) = 1 / 2) := fun w x hx => by
    rw [H.boundary_eq]
    constructor
    · rintro (⟨⟨t, y⟩, -, -⟩ | ⟨q, hq, rfl⟩)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
      · have hq : q.1.1 0 = 0 := hq
        rw [← J.injective ((hc q (hq.trans_lt hε)).symm.trans hx), normSq₂_bicollar, hq]
        norm_num [weight]
    · intro h
      have hs := normSq_add x
      obtain ⟨⟨u, t⟩, rfl⟩ : x ∈ range bicollar := by
        rw [range_bicollar]
        exact ⟨(normSq₁_pos_iff _).1 (by linarith), (normSq₂_pos_iff _).1 (by linarith)⟩
      obtain rfl : t = 0 := strictMono_weight.injective
        ((normSq₂_bicollar (u, t)).symm.trans (h.trans (by norm_num [weight])))
      have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
      refine Or.inr ⟨(Manifold.halfLineMk 0, crossedCircles.symm u), h0, hji ?_⟩
      rw [hc _ (by rw [h0]; exact hε), hx, h0, neg_zero]
      exact congrArg (fun u => J (Clifford.bicollar (u, 0))) (crossedCircles.apply_symm_apply u)
  have hmem : ∀ x, J (T x) ∈ range j := fun x => hr ▸ mem_image_of_mem _ fun h => by
    have h1 := (hTr _).1 (mem_range_self x)
    linarith [(mem_upper_iff _).1 h]
  choose ι hι using hmem
  have hιb : ∀ x, ι x ∉ (𝓡∂ (2 + 1)).boundary H.carrier := fun x h =>
    ((hTr _).1 (mem_range_self x)).ne ((hb _ _ (hι x)).1 h)
  have hloc : ∀ x, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j (ι x) ∧
      H.orientation.PreservesAt (BordismB.sphere 2).orientation j (ι x) := fun x =>
    hG.2.2.2.1 _ fun h => hιb x (H.boundary_eq ▸ Or.inr h)
  have hcomp : j ∘ ι = J ∘ T := funext hι
  have hιd : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι := fun x => by
    have hTx : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ T x :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hT)
        ⟨injective_mfderiv_of_preserves hTo x, surjective_mfderiv_of_preserves hTo x⟩
    have h := hTx.comp _ _ (J.isLocalDiffeomorph _)
    refine IsLocalDiffeomorphAt.of_comp_left ?_ (hloc x).1 (hcomp ▸ h)
    rw [(hG.1.1.isClosedEmbedding hji).isInducing.continuousAt_iff, hcomp]
    exact h.contMDiffAt.continuousAt
  refine ⟨H, φ, ι, ?_, hφ, hφc, hιd, fun x y h => hTi (J.injective ((hι x).symm.trans
    ((congrArg j h).trans (hι y)))), fun x => ?_, Subset.antisymm (range_subset_iff.2 hιb)
      fun w hw => ?_, fun x => hji ?_⟩
  · obtain ⟨c, hc⟩ := exists_homeomorph_sphere_complexSphere
    obtain ⟨d, -⟩ := Manifold3.exists_homeomorph_cliffordSolidTorus'_handlebody_one
    let k := J.symm.toHomeomorph.trans c
    have hk : ∀ x, x ∈ range j ↔ ‖(k x : ℂ × ℂ).2‖ ≤ ‖(k x : ℂ × ℂ).1‖ := fun x => by
      have h1 : x ∈ range j ↔ normSq₂ (J.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := by
        rw [hr, ← not_lt, ← mem_upper_iff]
        exact ⟨fun ⟨y, hy, h⟩ => h ▸ (J.symm_apply_apply y).symm ▸ hy,
          fun h => ⟨J.symm x, h, J.apply_symm_apply x⟩⟩
      rw [h1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h := normSq_add (J.symm x)
      simp only [k, Homeomorph.trans_apply, hc, normSq₂, normSq₁, Complex.sq_norm,
        Complex.normSq_mk, Diffeomorph.coe_toHomeomorph] at h ⊢
      constructor <;> intro h' <;> linarith
    exact ⟨((hG.1.1.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans (k.subtype hk)).trans d⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (hloc x).2 ?_
      ((hloc x).1.mdifferentiableAt (by simp)) ((hιd x).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hJ _).comp (hTo x) (J.contMDiff.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))
  · obtain ⟨x, hx, hxw⟩ : j w ∈ J '' (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
      hr ▸ mem_range_self w
    obtain ⟨y, rfl⟩ := (hTr x).2 ((not_lt.1 fun h => hx ((mem_upper_iff _).2 h)).lt_of_ne
      fun h => hw ((hb w x hxw.symm).2 h))
    exact ⟨y, hji ((hι y).trans hxw)⟩
  · rw [hjφ, hι, hι, Diffeomorph.symm_apply_apply, hTt]

/-- **The eigenvalues of the Dehn twist of the torus.**  The torus bounds a solid torus `H`, with
inside the plane without its origin times a line, such that the operator of the Dehn twist
multiplies the core of `H` coloured by the Chebyshev polynomial `S_i` by `(-1)^i A^(i (i + 2))`. -/
theorem exists_apply_colouredCore :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (ι : planeWithoutOrigin × ℝ → H.carrier),
      Nonempty (H.carrier ≃ₜ Manifold3.handlebody 1) ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (thickenedOrientation o).Preserves H.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.carrier)ᶜ ∧
      ∀ (p : ℕ) (A : ℂˣ) (m n : ℤ)
        (T : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty flatTorusExtended))
        (Φ Φ' : SkeinModule H.orientation ℂ A →ₗ[ℂ]
          PointStateSpace p A (BandedPoints.empty flatTorusExtended)),
        IsMappingClassOperator p A (BandedPoints.empty flatTorusExtended) dehnTwist
          preserves_dehnTwist n T →
        IsSkeinVectorMap (⟨H, m⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended) Φ →
        IsSkeinVectorMap (⟨H, m + n⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
          Φ' → ∀ i : ℕ,
        T (Φ (SkeinModule.map (thickenedOrientation o) H.orientation ℂ A ι
            (aeval (curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1}) (Chebyshev.S ℂ i)))) =
          ((twistFactor A i : ℂˣ) : ℂ) •
            Φ' (SkeinModule.map (thickenedOrientation o) H.orientation ℂ A ι
              (aeval (curveClass o ℂ A {z : planeWithoutOrigin | ‖z.1‖ = 1})
                (Chebyshev.S ℂ i))) := by
  obtain ⟨H, φ, ι, hH, hφ, hφc, h₁, h₂, h₃, h₄, h₅⟩ := exists_twistedInside
  obtain ⟨o, τ, ho, hτ, hτi, hτo, hτp, hμ⟩ := exists_planeTurn
  have hP := contMDiff_prodMap_id polar.contMDiff
  have hPd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map polar (id : ℝ → ℝ)) :=
    (polar.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
  have hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (ι ∘ Prod.map polar id) :=
    fun x => (hPd x).comp _ _ (h₁ _)
  have hi := h₂.comp (polar.injective.prodMap (injective_id (α := ℝ)))
  have ho : (thickenedOrientation o).Preserves H.orientation (ι ∘ Prod.map polar id) := fun x =>
    (h₃ _).comp (preserves_prodMap_id_of_contMDiff polar.contMDiff ho x)
      ((h₁ _).mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  refine ⟨o, H, ι ∘ Prod.map polar id, hH, hl, hi, ho,
    (Surjective.range_comp (polar.surjective.prodMap surjective_id) ι).trans h₄,
    fun p A m n T Φ Φ' hT hΦ hΦ' i => ?_⟩
  have hc : φ ∘ ι ∘ Prod.map polar id = (ι ∘ Prod.map polar id) ∘ τ :=
    funext fun x => (h₅ _).trans (congrArg ι (hτp x).symm)
  rw [apply_skeinVector (E := ExtendedSurface.empty) (S := flatTorusExtended) preserves_dehnTwist
    map_lagrangian_dehnTwist φ hφ hφc hΦ hΦ' hT, ← LinearMap.comp_apply (SkeinModule.map ..),
    ← SkeinModule.map_comp φ.contMDiff φ.injective hφ hl.contMDiff hi ho, hc,
    SkeinModule.map_comp hl.contMDiff hi ho hτ hτi hτo, LinearMap.comp_apply, hμ, map_smul,
    map_smul]

end FurtherTheory.TwistEigenvalue
