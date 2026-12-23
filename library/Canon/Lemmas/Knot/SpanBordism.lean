/-
A two-sided spanning surface of a knot is the carrier of a bordism from the empty manifold to
the circle.
-/
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SurfaceAtlas
import Canon.Lemmas.Knot.SurfaceCollar
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Bordism.Circle
import Canon.Bordism.DisjointUnion

/-!
# A two-sided spanning surface as a bordism

A two-sided spanning surface `F` of a knot `K` of `ℝ³` (`Knot.IsOrientedSpan`) is homeomorphic
to the carrier of a two-dimensional oriented bordism from the empty manifold to the circle.

* `Knot.IsOrientedSpan.notMem_range_mfderiv`: the unit normal is not tangent to the surface.
* `Knot.IsOrientedSpan.exists_bordism_of_isSmoothDomain`: the bordism, for any structure of
  smooth surface with boundary on `F` for which the inclusion is a smooth domain with injective
  differential and the boundary is the knot; the carrier of the bordism is mapped to `ℝ³`
  smoothly, and the bottom of its collar is the knot with its own parametrisation.
* `Knot.IsOrientedSpan.exists_bordism`: the bordism, with the structure of
  `Knot.exists_chartedSpace_of_isSurfaceAt`.

The orientation is the one given by the normal field
(`Manifold.Orientation.ofTransverse`), or its opposite: the collar of the knot
(`Knot.exists_collar_of_isSmoothDomain`) has a connected domain, so it preserves one of the two,
and the bordism takes the one that the collar reverses.  The incoming end is empty.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- The unit normal of a two-sided spanning surface is not tangent to the surface: at no point
is it in the range of the differential of the inclusion, for any structure of smooth surface
with boundary for which the inclusion is a smooth domain.  The first coordinate of a flattening
chart is constant on the surface, so it has derivative zero along the surface, while the normal
pairs with a vector as a multiple of this derivative. -/
theorem IsOrientedSpan.notMem_range_mfderiv {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan L F ν)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (x : F) :
    ν x ∉ Set.range (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x) := by
  rintro ⟨v, hv⟩
  -- a chart that flattens the surface near the point
  obtain ⟨φ, hφ, hp, H, hF, hH, h1, h2⟩ : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞
      (EuclideanSpace ℝ (Fin 3)), (x : EuclideanSpace ℝ (Fin 3)) ∈ φ.source ∧
      ∃ H : Set (EuclideanSpace ℝ (Fin 3)), φ '' (φ.source ∩ F) = φ.target ∩ H ∧
        (∀ y ∈ H, y 0 = 0) ∧
        (∀ s : ℝ, 0 ≤ s → φ x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ H) ∧
        ∀ s : ℝ, 0 ≤ s → φ x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ H := by
    by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier
    · obtain ⟨φ, hφ, hp, hF, -⟩ := h.isSurfaceWithEdgeAt x hx
      have hy : φ x 0 = 0 ∧ 0 ≤ φ x 1 := chart_mem_of_mem hF hp x.2
      refine ⟨φ, hφ, hp, _, hF, fun y hy => hy.1, fun s hs => ?_, fun s _ => ?_⟩
      · have h3 : (φ x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = φ x 1 + s := by
          simp
        exact ⟨by simp [hy.1], by rw [h3]; linarith [hy.2]⟩
      · refine ⟨by simp [hy.1], ?_⟩
        simpa using hy.2
    · obtain ⟨φ, hφ, hp, hF⟩ := h.isSurfaceAt x ⟨x.2, hx⟩
      have hy : φ x 0 = 0 := chart_mem_of_mem hF hp x.2
      exact ⟨φ, hφ, hp, _, hF, fun y hy => hy, fun s _ => by simp [hy], fun s _ => by simp [hy]⟩
  have key := inner_eq_mul_of_surface_chart hφ hF hp h1 h2 (a := ν x)
    (fun γ w hγ hγ0 hw => by rw [← hγ0]; exact h.inner_eq_zero γ w hγ hw) (ν x)
  -- the first coordinate of the chart is constant on the surface
  have hφd : DifferentiableAt ℝ φ (x : EuclideanSpace ℝ (Fin 3)) := differentiableAt_chart hφ hp
  have hgd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => φ y 0)
      (x : EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
      (x : EuclideanSpace ℝ (Fin 3)) hφd
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x :=
    hsd.contMDiff.mdifferentiableAt (by simp)
  have hev : (fun y : EuclideanSpace ℝ (Fin 3) => φ y 0) ∘
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have hopen : IsOpen ((Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ⁻¹' φ.source) :=
      φ.open_source.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds hp] with y hy
    exact hH _ (chart_mem_of_mem hF hy y.2)
  have hzero : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ((fun y : EuclideanSpace ℝ (Fin 3) => φ y 0) ∘
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3))) x = 0 := by
    rw [hev.mfderiv_eq]
    exact mfderiv_const
  have hcomp := mfderiv_comp x hgd.mdifferentiableAt hval
  rw [hzero, mfderiv_eq_fderiv] at hcomp
  have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => φ y 0)
      (x : EuclideanSpace ℝ (Fin 3)) (ν x) = fderiv ℝ φ x (ν x) 0 := by
    have h3 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
      (x : EuclideanSpace ℝ (Fin 3)) hφd.hasFDerivAt).fderiv
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (ν x)) h3
  have hz : fderiv ℝ φ x (ν x) 0 = 0 := by
    rw [← hfd, ← hv]
    exact (congrArg (fun A : TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ => A v) hcomp).symm
  -- so the normal would be orthogonal to itself
  rw [hz, zero_mul, real_inner_self_eq_norm_sq, h.norm_eq_one x x.2] at key
  norm_num at key

/-- The product of the half line and the circle, the domain of a collar of a circle, is
preconnected. -/
theorem isPreconnected_univ_halfLine_prod_circle :
    IsPreconnected (univ : Set (EuclideanHalfSpace 1 × Circle)) := by
  have h1 : PreconnectedSpace (EuclideanHalfSpace 1) := by
    refine ⟨?_⟩
    have h2 := Manifold.isPreconnected_setOf_lt_halfLineCoord (-1)
    have h3 : {p : EuclideanHalfSpace 1 | (-1 : ℝ) < Manifold.halfLineCoord p} = univ :=
      Set.eq_univ_of_forall fun p =>
        lt_of_lt_of_le (by norm_num) (Manifold.halfLineCoord_nonneg p)
    rwa [h3] at h2
  exact isPreconnected_univ

/-- A two-sided spanning surface `F` of a knot of `ℝ³`, with any structure of smooth
surface with boundary for which the inclusion is a smooth domain with injective differential and
the boundary is the knot, is the carrier of a bordism from the empty 1-manifold to the circle.
More precisely, there are such a bordism `W` and a homeomorphism `e` of its carrier onto `F`
which, as a map into `ℝ³`, is a smooth domain with injective differential, and the bottom of the
collar of the circle is the knot with its own parametrisation: the point of angle `t` is mapped
to `K t`.

The surface is oriented by `Manifold.Orientation.ofTransverse` with the field `ν`, which is
nowhere tangent (`Knot.IsOrientedSpan.notMem_range_mfderiv`).  The collar
`Knot.exists_collar_of_isSmoothDomain` preserves this orientation or its opposite, the collar
being connected (`Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt`),
and the proof takes the orientation that the collar reverses.  The incoming collar is the empty
map. -/
theorem IsOrientedSpan.exists_bordism_of_isSmoothDomain
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K F ν)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    (hbd : (𝓡∂ 2).boundary F = Subtype.val ⁻¹' K.carrier) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (e : W.carrier ≃ₜ F),
      Manifold.IsSmoothDomain (𝓡∂ 2) (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x : W.carrier, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun x : W.carrier => (e x : EuclideanSpace ℝ (Fin 3))) x)) ∧
      ∀ t : ℝ, (e (W.outCollar (Manifold.halfLineMk 0, Circle.exp t)) :
        EuclideanSpace ℝ (Fin 3)) = K 0 t := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.isCompact
  -- the orientation given by the normal field
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := hsd.contMDiff.of_le (by simp)
  have hNc : Continuous fun x : F => ν x := h.continuousOn.domRestrict
  -- the collar of the knot preserves this orientation or its opposite
  obtain ⟨c, hc, hcinj, hcim, hcK⟩ := exists_collar_of_isSmoothDomain (K := K) hsd
    h.isSurfaceWithEdgeAt
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c p := fun p _ => hc p
  have hbij : Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
      (Manifold.halfLineMk 0, (1 : Circle))) :=
    ((hc (Manifold.halfLineMk 0, (1 : Circle))).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡∂ 2) F,
      (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o c := by
    rcases Manifold.Orientation.preservesAt_or_neg
      (BordismB.halfLine.prod BordismB.circle.orientation)
      (Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd)) hbij
      with h0 | h0
    · exact ⟨-Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd),
        Manifold.Orientation.reverses_neg_iff.2 fun p =>
          h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
            isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)⟩
    · exact ⟨Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd),
        fun p => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
          isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)⟩
  -- the bordism: the incoming end is empty, the collar of the knot is the outgoing collar
  have hempty : (fun p : EuclideanHalfSpace 1 ×
      (BordismB.ClosedOrientedManifold.empty 1).carrier => (isEmptyElim p.2 : F)) ''
        {p | p.1.1 0 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.2
  exact ⟨{ carrier := F
           orientation := o
           inCollar := fun p => isEmptyElim p.2
           outCollar := c
           isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
           injective_inCollar := fun p => isEmptyElim p.2
           preserves_inCollar := fun p => isEmptyElim p.2
           isLocalDiffeomorph_outCollar := hc
           injective_outCollar := hcinj
           reverses_outCollar := ho
           disjoint_range := Set.disjoint_left.2 fun x hx => by
             obtain ⟨p, -⟩ := hx
             exact isEmptyElim p.2
           boundary_eq := by rw [hempty, empty_union]; exact hbd.trans hcim.symm },
    Homeomorph.refl _, hsd, hinj, hcK⟩

/-- A two-sided spanning surface of a knot of `ℝ³` is homeomorphic to the carrier of a bordism
from the empty 1-manifold to the circle. -/
theorem IsOrientedSpan.exists_bordism {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsOrientedSpan K F ν) :
    ∃ W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle,
      Nonempty (W.carrier ≃ₜ F) := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ :=
    exists_chartedSpace_of_isSurfaceAt h.isSurfaceAt h.isSurfaceWithEdgeAt
  obtain ⟨W, e, -⟩ :=
    @IsOrientedSpan.exists_bordism_of_isSmoothDomain K F ν h cs hm hsd hinj hbd
  exact ⟨W, ⟨e⟩⟩

end Knot
