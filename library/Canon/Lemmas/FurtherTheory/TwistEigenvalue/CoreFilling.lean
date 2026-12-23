/-
The solid torus with a framed core: its mapping cylinder gluings and its values.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.CylinderGluing
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Functional
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SphereValue
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Twisted
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling

/-!
# The solid torus with a framed core

The flat torus bounds the solid torus around the great circle of the 3-sphere.  Gluing the mapping
cylinder of the Dehn twist to it gives this solid torus back and adds one turn to the band around
its core, and gluing the other solid torus gives the 3-sphere, where the core which turns `k` times
has the value `η μ^k δ`.

## Main results

* `FurtherTheory.TwistEigenvalue.torusFilling`: a framed link in a 3-manifold with boundary the
  flat torus, as a filling.
* `FurtherTheory.TwistEigenvalue.exists_coreFilling`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Metric Function Manifold.FlatTorus WRT WRT.Clifford

noncomputable section

namespace FurtherTheory.TwistEigenvalue

/-- A framed link inside the image of the points of a manifold off the boundary is the image of a
framed link of the manifold, under an injective map which is a local diffeomorphism there. -/
theorem exists_framedLink_image_eq {m : ℕ} {M X : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
    [IsManifold (𝓡∂ (m + 1)) ∞ X] {j : M → X} (hj : Injective j)
    (hloc : ∀ w, w ∉ (𝓡∂ (m + 1)).boundary M →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w)
    (L : Skein.FramedLink (𝓡∂ (m + 1)) X)
    (hL : (L : Set X) ⊆ j '' ((𝓡∂ (m + 1)).boundary M)ᶜ) :
    ∃ K : Skein.FramedLink (𝓡∂ (m + 1)) M, j '' (K : Set M) = L := by
  have hopen : IsOpen (j '' ((𝓡∂ (m + 1)).boundary M)ᶜ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨Ψ, hwΨ, hΨ⟩ := hloc w hw
    have hint : IsOpen ((𝓡∂ (m + 1)).boundary M)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact (𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)
    refine Filter.mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Ψ.open_source.inter hint) inter_subset_left).mem_nhds ⟨w, ⟨hwΨ, hw⟩, (hΨ hwΨ).symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, hΨ hy.1⟩
  obtain ⟨L', hL'⟩ := L.exists_opens (U := ⟨_, hopen⟩) hL
  obtain ⟨n, b, hb, hLb⟩ := L'.exists_bands
  have hLb : (L' : Set _) = Skein.bandSet b := hLb
  obtain ⟨K, hK⟩ := exists_framedLink_preimage hj hloc hb.subtype_val fun i q => (b i q).2
  refine ⟨K, hK.trans ?_⟩
  rw [← hL', hLb]
  exact (Skein.image_val_bandSet fun _ _ _ _ => rfl).symm

/-- The 3-manifold `H` of weight `m` with the framed link `L`, as a 3-manifold with boundary the
flat torus without banded points. -/
def torusFilling (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus) (m : ℤ)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier) :
    PointFilling (BandedPoints.empty flatTorusExtended) :=
  ⟨⟨ExtendedSurface.empty, ExtendedSurface.isEmpty_surface_empty⟩, ⟨H, m⟩, L,
    (PointStateSpace.isTangle_empty_outCollar_iff _ _).2 ⟨L, rfl⟩⟩

/-- The Dehn twist keeps the Lagrangian subspace of the flat torus. -/
theorem map_lagrangian_dehnTwist : flatTorusExtended.lagrangian.map
    (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) =
      flatTorusExtended.lagrangian :=
  (Submodule.map_span _ _).trans (congrArg (Submodule.span ℝ)
    (image_singleton.trans (congrArg singleton (map_dehnTwist_windingClassTwo ℝ))))

/-- The inverse of a diffeomorphism which keeps the Lagrangian subspace keeps it. -/
theorem map_lagrangian_symm {S : ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (h : S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = S.lagrangian) :
    S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩) =
      S.lagrangian := by
  conv_lhs => rw [← h]
  rw [← Submodule.map_comp, ← singularCohomologyB.map_comp]
  refine Eq.trans ?_ (Submodule.map_id _)
  rw [← singularCohomologyB.map_id]
  exact congrArg (fun g => S.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 g))
    (ContinuousMap.ext f.apply_symm_apply)

/-- The twist about the great circle adds one turn to the band around it. -/
theorem image_coreTwist_coreBand (k : ℤ) (r : ℝ) :
    coreTwist 1 '' coreBand k r = coreBand (k + 1) r := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, s, hs, rfl⟩, rfl⟩
    exact ⟨t, s, hs, (coreTwist_tube 1 k (t, (s : ℂ))).symm⟩
  · rintro ⟨t, s, hs, rfl⟩
    exact ⟨_, ⟨t, s, hs, rfl⟩, coreTwist_tube 1 k (t, (s : ℂ))⟩

/-- Bands with different numbers of turns are different. -/
theorem coreBand_injective {r : ℝ} (hr : 0 < r) : Injective fun k => coreBand k r := by
  intro k k' h
  by_contra hk
  have hd : ((k - k' : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hk)
  obtain ⟨t, s, -, hts⟩ : Knot.SphereTube.tubeMap k (((k - k' : ℤ) : ℝ)⁻¹, (r : ℂ)) ∈
      coreBand k' r := by
    rw [← show coreBand k r = coreBand k' r from h]
    exact ⟨_, r, (abs_of_pos hr).le, rfl⟩
  have h1 := congrArg (coreTwist (-k')) hts
  have h2 := (coreTwist_tube (-k') k' (t, (s : ℂ))).symm.trans
    (h1.trans (coreTwist_tube (-k') k _))
  have h3 : (Knot.SphereTube.tubeFun (k' + -k') (t, (s : ℂ))) 3 =
      (Knot.SphereTube.tubeFun (k + -k') (((k - k' : ℤ) : ℝ)⁻¹, (r : ℂ))) 3 :=
    congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4)) 3) h2
  have h4 : ((k : ℂ) + -k') * ((k : ℂ) - k')⁻¹ * Complex.I = ((1 : ℝ) : ℂ) * Complex.I := by
    rw [← sub_eq_add_neg, mul_inv_cancel₀ (by exact_mod_cast hd), Complex.ofReal_one]
  have h5 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, h4, hr.ne', h5.ne',
    (Knot.SphereTube.rho_pos _).ne', -Complex.ofReal_one] at h3

/-- The thin bands around the great circle lie below the Clifford torus. -/
theorem normSq₂_lt_of_mem_coreBand {k : ℤ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ coreBand k (1 / 2)) : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
  obtain ⟨t, s, hs, rfl⟩ := hx
  rw [← norm_coord₂_sq]
  show ‖Knot.SphereTube.wCoord (Knot.SphereTube.tubeFun k (t, (s : ℂ)))‖ ^ 2 < 1 / 2
  rw [Kirby.norm_wCoord_tubeFun, mul_pow, inv_pow, Knot.SphereTube.rho_sq,
    inv_mul_lt_iff₀ (by positivity), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs s, abs_nonneg s]

/-- Different weights and links give different fillings. -/
theorem torusFilling_injective (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus) :
    Injective (uncurry (torusFilling H)) := by
  rintro ⟨m, L⟩ ⟨m', L'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain rfl : m = m' := congrArg ExtendedBordismB.weight h1
  exact Prod.ext rfl (SetLike.coe_injective (congrArg Subtype.val (eq_of_heq h2)))

/-- **The solid torus with a framed core.**  The flat torus bounds a solid torus `H` with framed
links `core k` around its core such that gluing the mapping cylinder of the Dehn twist to `H` gives
`H` and `core (k + 1)` and gluing that of the inverse gives `H` and `core (k - 1)`.  A linear
functional of `V_p`, the gluing with the other solid torus of the 3-sphere, has the values `η μ^k δ`
on `core k` and `η` on the empty link, times `κ ^ m` for the weight `m`. -/
theorem exists_coreFilling :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) flatTorus)
      (core : ℤ → Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier),
      (∀ k m n : ℤ, ∃ (j₁ : H.carrier → H.carrier)
        (j₂ : (BordismB.cylinder flatTorus).carrier → H.carrier),
        (⟨H, m⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended).IsGluing
          { ExtendedBordismB.mappingCylinder (S := flatTorusExtended) (S' := flatTorusExtended)
              dehnTwist preserves_dehnTwist with weight := n } ⟨H, m + n⟩ j₁ j₂ ∧
        j₁ '' (core k : Set H.carrier) = core (k + 1)) ∧
      (∀ k m n : ℤ, ∃ (j₁ : H.carrier → H.carrier)
        (j₂ : (BordismB.cylinder flatTorus).carrier → H.carrier),
        (⟨H, m⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended).IsGluing
          { ExtendedBordismB.mappingCylinder (S := flatTorusExtended) (S' := flatTorusExtended)
              dehnTwist.symm preserves_dehnTwist.diffeomorph_symm with weight := n }
            ⟨H, m + n⟩ j₁ j₂ ∧
        j₁ '' (core k : Set H.carrier) = core (k - 1)) ∧
      ∀ (p : ℕ) (A : ℂˣ),
        ∃ ℓ : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
          (∀ m k : ℤ, ℓ (PointStateSpace.mk p A (torusFilling H m (core k))) =
            kappa p A ^ m * (eta p A * (((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
              (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)))) ∧
          ∀ m : ℤ, ℓ (PointStateSpace.mk p A (torusFilling H m ∅)) = kappa p A ^ m * eta p A := by
  obtain ⟨H, N, j₁, j₂, φ, hG, hr, ⟨ε, hε, hc⟩, hφ, hjφ, hφc⟩ := exists_twistedSolidTorus
  let J := CGP.UnitBall.s3Diffeo
  -- the bands lie inside the solid torus
  have hmem : ∀ k, J '' coreBand k (1 / 2) ⊆ j₁ '' ((𝓡∂ (2 + 1)).boundary H.carrier)ᶜ := by
    rintro k _ ⟨x, hx, rfl⟩
    have hx := normSq₂_lt_of_mem_coreBand hx
    obtain ⟨w, hw⟩ : J x ∈ range j₁ := hr ▸ mem_image_of_mem _ (fun h => by
      linarith [(mem_upper_iff _).1 h])
    refine ⟨w, fun h => ?_, hw⟩
    rw [H.boundary_eq] at h
    rcases h with ⟨⟨t, y⟩, -, -⟩ | ⟨q, hq, rfl⟩
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    · have hq : q.1.1 0 = 0 := hq
      have h := J.injective (hw.symm.trans (hc q (by rw [hq]; exact hε)))
      rw [h, normSq₂_bicollar, hq] at hx
      norm_num [weight] at hx
  have hcore : ∀ k, ∃ K : Skein.FramedLink (𝓡∂ (2 + 1)) H.carrier,
      j₁ '' (K : Set H.carrier) = J '' coreBand k (1 / 2) := fun k => by
    obtain ⟨L, hL, -⟩ := exists_isExtendedValue_coreBand 1 1 k (r := 1 / 2) (by norm_num) 0
    obtain ⟨K, hK⟩ := exists_framedLink_image_eq (BordismB.IsGluing.injective_left hG)
      (fun w hw => (hG.2.2.2.1 w fun h => hw (H.boundary_eq ▸ Or.inr h)).1) L
      (hL.trans_subset (hmem k))
    exact ⟨K, hK.trans hL⟩
  choose core hcore using hcore
  have hj := BordismB.IsGluing.injective_left hG
  have hφcore : ∀ k, φ '' (core k : Set H.carrier) = core (k + 1) := fun k => by
    refine hj.image_injective ?_
    rw [hcore, ← image_coreTwist_coreBand, image_image, image_image]
    simp only [hjφ]
    rw [← image_image (fun x => J (coreTwist 1 (J.symm x))) j₁, hcore, image_image]
    simp only [J, Diffeomorph.symm_apply_apply]
  have hoff : ∀ k, ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
      H.outCollar q ∉ (core k : Set H.carrier) := fun k => by
    obtain ⟨-, ε, hε, h⟩ := (PointStateSpace.isTangle_empty_outCollar_iff
      (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended) _).2 ⟨core k, rfl⟩
    refine ⟨ε, hε, fun q hq hq' => ?_⟩
    have h := (h q hq).1 hq'
    rw [BandedPoints.cableSet_empty] at h
    exact h
  have hφc' : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × flatTorus.carrier, q.1.1 0 < ε →
      φ.symm (H.outCollar q) = H.outCollar (q.1, dehnTwist.symm q.2) := by
    obtain ⟨ε, hε, h⟩ := hφc
    exact ⟨ε, hε, fun q hq => φ.injective ((φ.apply_symm_apply _).trans
      ((h (q.1, dehnTwist.symm q.2) hq).trans (congrArg (fun y => H.outCollar (q.1, y))
        (dehnTwist.apply_symm_apply q.2))).symm)⟩
  let μ := (periodForm ℝ).maslovIndexB (H.pushLagrangian ExtendedSurface.empty.lagrangian)
    flatTorusExtended.lagrangian (N.pullLagrangian ExtendedSurface.empty.lagrangian)
  have hglue : ∀ m : ℤ, (⟨H, m⟩ : ExtendedBordismB ExtendedSurface.empty flatTorusExtended).IsGluing
      (⟨N, μ⟩ : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
      ⟨BordismB.sphere 2, m⟩ j₁ j₂ := fun m =>
    ⟨hG, _, isIntersectionForm_flatTorus_periodForm ℝ, (add_sub_cancel_right m μ).symm⟩
  refine ⟨H, core, fun k m n => ?_, fun k m n => ?_, fun p A => ?_⟩
  · obtain ⟨i₁, i₂, hi, h⟩ := exists_isGluing_mappingCylinder (E := ExtendedSurface.empty)
      (S := flatTorusExtended) preserves_dehnTwist map_lagrangian_dehnTwist φ hφ hφc (hoff k) m n
    exact ⟨i₁, i₂, hi, h.trans (hφcore k)⟩
  · obtain ⟨i₁, i₂, hi, h⟩ := exists_isGluing_mappingCylinder (E := ExtendedSurface.empty)
      (S := flatTorusExtended) preserves_dehnTwist.diffeomorph_symm
      (map_lagrangian_symm map_lagrangian_dehnTwist) φ.symm hφ.diffeomorph_symm hφc' (hoff k) m n
    refine ⟨i₁, i₂, hi, h.trans ?_⟩
    rw [← sub_add_cancel k 1, ← hφcore, sub_add_cancel, image_image]
    simp
  -- the gluing with the other solid torus
  let F : ℤ × Option ℤ → PointFilling (BandedPoints.empty flatTorusExtended) := fun i =>
    torusFilling H i.1 (i.2.elim ∅ core)
  let v : ℤ × Option ℤ → ℂ := fun i => kappa p A ^ i.1 * (eta p A *
    i.2.elim 1 fun k => ((twistFactor A 1 ^ k : ℂˣ) : ℂ) *
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))
  have hne : ∀ k, core k ≠ ∅ := fun k h => by
    have hk := hcore k
    rw [h, Skein.FramedLink.coe_empty, image_empty] at hk
    exact (hk.symm ▸ mem_image_of_mem J ⟨0, 0, by simp, rfl⟩ :
      J (Knot.SphereTube.tubeMap k (0, ((0 : ℝ) : ℂ))) ∈ (∅ : Set (BordismB.sphere 2).carrier))
  have hF : Injective F := by
    refine (torusFilling_injective H).comp (injective_id.prodMap (g := fun o : Option ℤ =>
      o.elim ∅ core) ?_)
    rintro (_ | k) (_ | k') h
    · rfl
    · exact absurd h.symm (hne k')
    · exact absurd h (hne k)
    · have h : core k = core k' := h
      exact congrArg some (coreBand_injective (r := 1 / 2) (by norm_num)
        (J.injective.image_injective ((hcore k).symm.trans (h ▸ hcore k'))))
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_mk_eq (p := p) (A := A)
    (⟨N, μ⟩ : ExtendedBordismB flatTorusExtended ExtendedSurface.empty) (K := ∅)
    (BandedPoints.isTangle_empty _) hF (v := v) (by
      rintro ⟨m, _ | k⟩
      · refine ⟨⟨BordismB.sphere 2, m⟩, ∅, j₁, j₂, hglue m, ?_, ?_⟩
        · rw [image_empty, union_empty]
          exact (image_empty j₁).symm
        · have h := isExtendedValue_sphere_empty p A m
          rw [← mul_one (eta p A)] at h
          exact h
      · obtain ⟨L, hL, hv⟩ := exists_isExtendedValue_coreBand p A k (r := 1 / 2) (by norm_num) m
        refine ⟨⟨BordismB.sphere 2, m⟩, L, j₁, j₂, hglue m, ?_, hv⟩
        rw [hL, image_empty, union_empty]
        exact (hcore k).symm)
  exact ⟨ℓ, fun m k => hℓ (m, some k), fun m => (hℓ (m, none)).trans (by simp [v])⟩

end FurtherTheory.TwistEigenvalue
