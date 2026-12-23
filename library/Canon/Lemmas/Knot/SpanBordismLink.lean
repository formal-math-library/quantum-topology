/-
A two-sided spanning surface of a link is the carrier of a bordism from the empty manifold to a
disjoint union of circles, hence a compact orientable surface of finite type.
-/
import Canon.Lemmas.Bordism.ConnectedType
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Knot.SurfaceCollarLink
import Canon.Lemmas.Manifold.SumCollar

/-!
# A two-sided spanning surface of a link as a bordism

A two-sided spanning surface `F` of a link `L` of `ℝ³` (`Knot.IsOrientedSpan`) is homeomorphic
to the carrier of a two-dimensional oriented bordism from the empty manifold to a disjoint union
of circles, one for each component of the link.  Since it is connected, it is a surface of
finite type (`Surface.IsOfType`) of some genus, with some number of boundary circles and no
puncture.  This is the case of links of `Knot.IsOrientedSpan.exists_bordism` and of the first
part of `Knot.IsOrientedSpan.exists_isOfType`.

## Main results

* `BordismB.exists_orientation_reverses_of_isLocalDiffeomorph`: a collar of a circle in an
  oriented surface reverses the orientation of the surface for one of the two orientations of
  the circle.
* `BordismB.exists_collar_of_disjoint_collars`: finitely many pairwise disjoint collars of
  circles in an oriented surface form one orientation-reversing collar of a closed oriented
  one-dimensional manifold.
* `Knot.IsOrientedSpan.exists_bordism_link`: the bordism.
* `Knot.IsOrientedSpan.exists_isOfType_of_link`: the type.

The surface is oriented by its normal field (`Manifold.Orientation.ofTransverse`).  The
components of the link have pairwise disjoint collars
(`Knot.exists_disjoint_collars_of_isSmoothDomain`); each collar has a connected domain, so it
reverses the orientation of the surface for the counterclockwise orientation of the circle or
for the clockwise one, and the outgoing end of the bordism is the disjoint union of the circles
with these orientations.  The incoming end is empty.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BordismB

section Collars

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W]

/-- A collar of a circle in an oriented surface reverses the orientation of the surface for one
of the two orientations of the circle: the domain of the collar is connected, so the collar
preserves or reverses orientation for the counterclockwise orientation of the circle, and in the
first case it reverses orientation for the clockwise one. -/
theorem exists_orientation_reverses_of_isLocalDiffeomorph (o : Manifold.Orientation (𝓡∂ 2) W)
    {c : EuclideanHalfSpace 1 × Circle → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) :
    ∃ oS : Manifold.Orientation (𝓡 1) Circle, (halfLine.prod oS).Reverses o c := by
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c p := fun p _ => hc p
  have hbij : Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
      (Manifold.halfLineMk 0, (1 : Circle))) :=
    ((hc (Manifold.halfLineMk 0, (1 : Circle))).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg (halfLine.prod Surface.circleOrientation) o hbij
    with h0 | h0
  · refine ⟨-Surface.circleOrientation, ?_⟩
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.neg_reverses_iff.2 fun p =>
      h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        Knot.isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)
  · exact ⟨Surface.circleOrientation, fun p =>
      h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        Knot.isPreconnected_univ_halfLine_prod_circle hloc (mem_univ _) (mem_univ p)⟩

/-- **Finitely many disjoint collars of circles form one collar.**  Let `c i`, `i < k`, be
injective local diffeomorphisms of `[0, ∞) × S¹` into an oriented surface `W`, with pairwise
disjoint ranges.  Then there are a closed oriented one-dimensional manifold `N`, a disjoint union
of `k` circles, and an injective local diffeomorphism `C` of `[0, ∞) × N` into `W` which reverses
orientation and which has, over every set `s` of the half line, the union of the images of the
`c i` as its image. -/
theorem exists_collar_of_disjoint_collars (o : Manifold.Orientation (𝓡∂ 2) W) :
    ∀ (k : ℕ) (c : Fin k → EuclideanHalfSpace 1 × Circle → W),
      (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c i)) →
      (∀ i, Function.Injective (c i)) →
      Pairwise (Function.onFun Disjoint fun i => range (c i)) →
      ∃ (N : ClosedOrientedManifold 1) (C : EuclideanHalfSpace 1 × N.carrier → W),
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C ∧ Function.Injective C ∧
        (halfLine.prod N.orientation).Reverses o C ∧
        ∀ s : Set (EuclideanHalfSpace 1),
          C '' {q | q.1 ∈ s} = ⋃ i, c i '' {q | q.1 ∈ s} := by
  intro k
  induction k with
  | zero =>
    intro c _ _ _
    refine ⟨ClosedOrientedManifold.empty 1, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
      fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun s => ?_⟩
    ext y
    constructor
    · rintro ⟨p, -, -⟩
      exact isEmptyElim p.2
    · intro hy
      obtain ⟨i, -⟩ := mem_iUnion.1 hy
      exact i.elim0
  | succ k ih =>
    intro c hc hinj hdisj
    obtain ⟨N', C', hC', hinj', hrev', him'⟩ := ih (fun i => c i.succ) (fun i => hc i.succ)
      (fun i => hinj i.succ) (fun i j hij => hdisj fun h => hij (Fin.succ_injective _ h))
    obtain ⟨oS, hoS⟩ := exists_orientation_reverses_of_isLocalDiffeomorph o (hc 0)
    -- the first collar does not meet the collar of the others
    have hne : ∀ (q : EuclideanHalfSpace 1 × Circle) (q' : EuclideanHalfSpace 1 × N'.carrier),
        c 0 q ≠ C' q' := by
      intro q q' hqq
      have hmem : C' q' ∈ C' '' {q | q.1 ∈ (univ : Set (EuclideanHalfSpace 1))} :=
        ⟨q', mem_univ _, rfl⟩
      rw [him' univ] at hmem
      obtain ⟨i, r, -, hr⟩ := mem_iUnion.1 hmem
      exact Set.disjoint_left.1 (hdisj (Fin.succ_ne_zero i).symm) ⟨q, rfl⟩ ⟨r, hr.trans hqq.symm⟩
    refine ⟨ClosedOrientedManifold.sum { carrier := Circle, orientation := oS } N',
      fun p => Sum.elim (fun x => c 0 (p.1, x)) (fun y => C' (p.1, y)) p.2, ?_, ?_, ?_, ?_⟩
    · rintro ⟨p, x | x⟩
      · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inl (hc 0 (p, x))
      · exact Manifold.isLocalDiffeomorphAt_of_comp_prodMap_id_inr (hC' (p, x))
    · rintro ⟨p, x | x⟩ ⟨p', x' | x'⟩ hpq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj 0 hpq)
        rfl
      · exact absurd hpq (hne _ _)
      · exact absurd hpq.symm (hne _ _)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hinj' hpq)
        rfl
    · exact (Manifold.Orientation.preserves_prod_sum_iff halfLine oS N'.orientation (-o) _).2
        ⟨hoS, hrev'⟩
    · intro s
      ext y
      constructor
      · rintro ⟨⟨p, x | x⟩, hp, rfl⟩
        · exact mem_iUnion.2 ⟨0, (p, x), hp, rfl⟩
        · have hmem : C' (p, x) ∈ C' '' {q | q.1 ∈ s} := ⟨(p, x), hp, rfl⟩
          rw [him' s] at hmem
          obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
          exact mem_iUnion.2 ⟨i.succ, hi⟩
      · intro hy
        obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact ⟨(q.1, Sum.inl q.2), hq, rfl⟩
        · have hmem : c j.succ q ∈ ⋃ i : Fin k, c i.succ '' {q | q.1 ∈ s} :=
            mem_iUnion.2 ⟨j, q, hq, rfl⟩
          rw [← him' s] at hmem
          obtain ⟨q', hq', hqq⟩ := hmem
          exact ⟨(q'.1, Sum.inr q'.2), hq', hqq⟩

end Collars

end BordismB

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A two-sided spanning surface `F` of a link of `ℝ³`, with any structure of smooth surface
with boundary for which the inclusion is a smooth domain with injective differential and the
boundary is the link, is the carrier of a bordism from the empty 1-manifold to a closed oriented
1-manifold, the disjoint union of one circle for each component of the link.

The surface is oriented by `Manifold.Orientation.ofTransverse` with the field `ν`, which is
nowhere tangent (`Knot.IsOrientedSpan.notMem_range_mfderiv`).  The pairwise disjoint collars of
the components (`Knot.exists_disjoint_collars_of_isSmoothDomain`) form the outgoing collar
(`BordismB.exists_collar_of_disjoint_collars`), each circle being oriented so that its collar
reverses orientation.  The incoming collar is the empty map. -/
theorem IsOrientedSpan.exists_bordism_link_of_isSmoothDomain (h : IsOrientedSpan L F ν)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)))
    (hinj : ∀ x : F, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x))
    (hbd : (𝓡∂ 2).boundary F = Subtype.val ⁻¹' L.carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) N), Nonempty (W.carrier ≃ₜ F) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 h.isCompact
  -- the orientation given by the normal field
  let b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  have hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) := hsd.contMDiff.of_le (by simp)
  have hNc : Continuous fun x : F => ν x := h.continuousOn.domRestrict
  -- the collars of the components of the link, as one collar
  obtain ⟨c, hc, hcinj, hcim, hcdisj⟩ := exists_disjoint_collars_of_isSmoothDomain (L := L) hsd
    h.isSurfaceWithEdgeAt
  obtain ⟨N, C, hC, hCinj, hCrev, hCim⟩ := BordismB.exists_collar_of_disjoint_collars
    (Manifold.Orientation.ofTransverse b hι hNc hinj (h.notMem_range_mfderiv hsd)) n c hc hcinj
    hcdisj
  have hCbd : C '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' L.carrier := by
    refine (hCim {t | t.1 0 = 0}).trans ?_
    ext x
    simp only [mem_iUnion, mem_preimage, Link.mem_carrier]
    constructor
    · rintro ⟨i, hx⟩
      have hx' : x ∈ c i '' {p | p.1.1 0 = 0} := hx
      rw [hcim i] at hx'
      obtain ⟨t, ht⟩ := hx'
      exact ⟨i, t, ht⟩
    · rintro ⟨i, t, ht⟩
      have hx' : x ∈ Subtype.val ⁻¹' Set.range (L i) := ⟨t, ht⟩
      rw [← hcim i] at hx'
      exact ⟨i, hx'⟩
  -- the bordism: the incoming end is empty
  have hempty : (fun p : EuclideanHalfSpace 1 ×
      (BordismB.ClosedOrientedManifold.empty 1).carrier => (isEmptyElim p.2 : F)) ''
        {p | p.1.1 0 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.2
  exact ⟨N, { carrier := F
              orientation := Manifold.Orientation.ofTransverse b hι hNc hinj
                (h.notMem_range_mfderiv hsd)
              inCollar := fun p => isEmptyElim p.2
              outCollar := C
              isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
              injective_inCollar := fun p => isEmptyElim p.2
              preserves_inCollar := fun p => isEmptyElim p.2
              isLocalDiffeomorph_outCollar := hC
              injective_outCollar := hCinj
              reverses_outCollar := hCrev
              disjoint_range := Set.disjoint_left.2 fun x hx => by
                obtain ⟨p, -⟩ := hx
                exact isEmptyElim p.2
              boundary_eq := by rw [hempty, empty_union]; exact hbd.trans hCbd.symm },
    ⟨Homeomorph.refl _⟩⟩

/-- A two-sided spanning surface of a link of `ℝ³` is homeomorphic to the carrier of a bordism
from the empty 1-manifold to a closed oriented 1-manifold. -/
theorem IsOrientedSpan.exists_bordism_link (h : IsOrientedSpan L F ν) :
    ∃ (N : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) N), Nonempty (W.carrier ≃ₜ F) := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ :=
    exists_chartedSpace_of_isSurfaceAt h.isSurfaceAt h.isSurfaceWithEdgeAt
  exact @IsOrientedSpan.exists_bordism_link_of_isSmoothDomain n L F ν h cs hm hsd hinj hbd

/-- **The type of a two-sided spanning surface of a link**: a compact orientable surface of some
genus with some number of boundary circles and no puncture. -/
theorem IsOrientedSpan.exists_isOfType_of_link (h : IsOrientedSpan L F ν) :
    ∃ g n' : ℕ, Surface.IsOfType F g n' 0 := by
  obtain ⟨N, W, ⟨e⟩⟩ := h.exists_bordism_link
  have : ConnectedSpace F := isConnected_iff_connectedSpace.1 h.isConnected
  exact W.exists_isOfType_of_connectedSpace e

end Knot
