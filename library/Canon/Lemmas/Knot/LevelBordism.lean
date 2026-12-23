/-
A level surface over a knot is an embedded bordism from the empty manifold to the circle, and a
slice surface gives one whose height is a Morse function.
-/
import Canon.Lemmas.Bordism.CollaredEmbedding
import Canon.Lemmas.Bordism.MorseSurface
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Knot.LevelAtlas
import Canon.Lemmas.Knot.LevelCollar
import Canon.Lemmas.Knot.SliceLevel
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeOrientable

/-!
# A slice surface as an embedded bordism with Morse height

A level surface `F` over a knot `k` of `ℝ³` (`Knot.IsLevelSurface`) is a compact smooth surface
in `ℝ³ × ℝ` under the level `1` which meets this level in the knot.  If its underlying space is
an orientable surface of genus `g` with one boundary circle, it is the carrier of a connected
two-dimensional oriented bordism of genus `g` from the empty manifold to the circle, embedded in
`ℝ³ × ℝ`: the out-collar is the collar of the knot on which the height is `1` minus the collar
coordinate (`Knot.exists_levelCollar`), run in the direction of the knot, and the orientation is
the one of the two orientations of the surface (`Surface.IsOfType.isOrientable`) that the collar
reverses.  A vertical move then makes the height a Morse function with pairwise different
critical values (`BordismB.IsCollaredEmbedding.exists_isMorseOn_injOn`).  With the passage from a
slice surface to a level surface (`Knot.IsSliceSurface.exists_isLevelSurface`) this presents
every slice surface of a knot as an embedded Morse surface (`BordismB.IsMorseEmbedding`).

## Main results

* `Knot.IsLevelSurface.snd_le_one`, `Knot.IsLevelSurface.mem`: the bound on the heights and the
  points of the knot.
* `Knot.exists_orientation_reverses`: a local diffeomorphism of the half-open annulus into an
  orientable surface reverses one of the orientations.
* `Knot.IsLevelSurface.exists_bordism_of_isSmoothDomain`: the bordism, for a given structure of
  smooth surface.
* `Knot.IsLevelSurface.exists_isMorseEmbedding`: the bordism with Morse height.
* `Knot.IsSliceSurface.exists_isMorseEmbedding`: a slice surface of a knot of the 3-sphere gives
  a connected bordism from the empty manifold to the circle, embedded in `ℝ³ × ℝ` with a Morse
  height, whose boundary circle is the knot.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}

/-- The heights on a level surface are at most `1`. -/
theorem IsLevelSurface.snd_le_one (hF : IsLevelSurface F k)
    {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : x ∈ F) : x.2 ≤ 1 := by
  obtain ⟨φ, hφ, hxφ⟩ := hF.chart x hx
  exact hφ.snd_le_of_mem hxφ hx

/-- The points of the knot, at the height `1`, lie on a level surface over the knot. -/
theorem IsLevelSurface.mem (hF : IsLevelSurface F k) (t : ℝ) : (k 0 t, (1 : ℝ)) ∈ F := by
  have h : (k 0 t, (1 : ℝ)) ∈ F ∩ {x | x.2 = 1} := by
    rw [hF.top]
    exact mem_range_self t
  exact h.1

/-- A local diffeomorphism of the product of the half line and the circle into an oriented
surface reverses the orientation of the surface or its opposite: the product is connected. -/
theorem exists_orientation_reverses {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o₀ : Manifold.Orientation (𝓡∂ 2) F) {c : EuclideanHalfSpace 1 × Circle → F}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) F,
      (BordismB.halfLine.prod BordismB.circle.orientation).Reverses o c := by
  have hpre : IsPreconnected (univ : Set (EuclideanHalfSpace 1 × Circle)) := by
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} := by
      intro x hx y hy a b ha hb _
      have hx' : 0 ≤ x 0 := hx
      have hy' : 0 ≤ y 0 := hy
      show 0 ≤ (a • x + b • y) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      positivity
    have h1 := Subtype.preconnectedSpace hconv.isPreconnected
    have _ : PreconnectedSpace (EuclideanHalfSpace 1) := h1
    have h2 : Function.Surjective (Circle.exp : ℝ → Circle) := fun z => ⟨_, Circle.exp_arg z⟩
    have _ : PreconnectedSpace Circle := h2.denseRange.preconnectedSpace Circle.exp.continuous
    exact isPreconnected_univ
  have hloc : ∀ p ∈ (univ : Set (EuclideanHalfSpace 1 × Circle)),
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c p := fun p _ => hc p
  have hbij : Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c
      (Manifold.halfLineMk 0, (1 : Circle))) :=
    ((hc (Manifold.halfLineMk 0, (1 : Circle))).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg
    (BordismB.halfLine.prod BordismB.circle.orientation) o₀ hbij with h0 | h0
  · exact ⟨-o₀, Manifold.Orientation.reverses_neg_iff.2 fun p =>
      h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        hpre hloc (mem_univ _) (mem_univ p)⟩
  · exact ⟨o₀, fun p => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      hpre hloc (mem_univ _) (mem_univ p)⟩

/-- **A level surface as an embedded bordism.**  A level surface `F` over the knot `k`, with a
structure of orientable smooth surface with boundary for which the inclusion into `ℝ³ × ℝ` is a
smooth domain with injective differential and the boundary is the part of `F` at the height `1`,
is the carrier of a bordism from the empty 1-manifold to the circle for which the inclusion is
an embedding with collared height between `0` and `1`, and whose boundary circle is the knot at
the height `1`, run in the direction of the knot. -/
theorem IsLevelSurface.exists_bordism_of_isSmoothDomain (hF : IsLevelSurface F k)
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (hsd : Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ))
    (hinj : ∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ) x))
    (hbd : (𝓡∂ 2).boundary F =
      Subtype.val ⁻¹' {z : EuclideanSpace ℝ (Fin 3) × ℝ | z.2 = 1})
    (ho : Manifold.IsOrientableB (𝓡∂ 2) F) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (e : W.carrier ≃ₜ F),
      W.IsCollaredEmbedding (fun x => (e x : EuclideanSpace ℝ (Fin 3) × ℝ)) 0 1 ∧
      ∀ θ : ℝ, (e (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) :
        EuclideanSpace ℝ (Fin 3) × ℝ) = (k 0 θ, 1) := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  obtain ⟨c, hc, hcinj, ⟨δ, hδ, hcδ⟩, hct, hcim⟩ := exists_levelCollar (K := k) (b := 1) hsd
    (fun x hx => hF.snd_le_one hx) hF.mem fun t => hF.chart _ (hF.mem t)
  obtain ⟨o₀⟩ := ho
  obtain ⟨o, ho⟩ := exists_orientation_reverses o₀ hc
  -- the boundary is the image of the edge of the collar
  have hbd' : (𝓡∂ 2).boundary F = c '' {p | p.1.1 0 = 0} := by
    rw [hbd, hcim, ← hF.top]
    ext x
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  have hempty : (fun p : EuclideanHalfSpace 1 ×
      (BordismB.ClosedOrientedManifold.empty 1).carrier => (isEmptyElim p.2 : F)) ''
        {p | p.1.1 0 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.2
  refine ⟨{ carrier := F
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
            boundary_eq := by rw [hempty, empty_union]; exact hbd' },
    Homeomorph.refl _, ⟨hsd.contMDiff, Subtype.val_injective, hinj, zero_lt_one,
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨δ, hδ, fun p hp => hcδ p hp⟩, fun x hx => ?_⟩,
    hct⟩
  have hx1 : (x : EuclideanSpace ℝ (Fin 3) × ℝ).2 ≠ 1 := fun h =>
    hx ((Set.ext_iff.1 hbd x).2 h)
  exact ⟨hF.pos x x.2, lt_of_le_of_ne (hF.snd_le_one x.2) hx1⟩

/-- **A level surface as an embedded Morse surface.**  Let `F` be a level surface over the knot
`k` of `ℝ³` whose underlying space is an orientable surface of genus `g` with one boundary
circle.  Then `F` is the image of a connected bordism `W` of genus `g` from the empty 1-manifold
to the circle, embedded in `ℝ³ × ℝ` by a smooth map `Φ` to `ℝ³` and a Morse function `f`,
normalised along the collar, with values in `[0, 1]` and pairwise different critical values, and
`Φ` carries the boundary circle onto `k`, in the direction of `k`. -/
theorem IsLevelSurface.exists_isMorseEmbedding (hF : IsLevelSurface F k) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (f : W.carrier → ℝ) (Φ : W.carrier → EuclideanSpace ℝ (Fin 3)),
      W.IsMorseEmbedding f Φ ∧ ConnectedSpace W.carrier ∧
      (∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) ∧
      ∀ x, BordismB.genus W (ConnectedComponents.mk x) = g := by
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := hF.exists_chartedSpace
  let _ := cs
  have _ := hm
  have ho : Manifold.IsOrientableB (𝓡∂ 2) F := hg.isOrientable
  obtain ⟨W, e, hW, hk⟩ := hF.exists_bordism_of_isSmoothDomain hsd hinj hbd ho
  obtain ⟨f', h', hx, -, hM, hcrit⟩ := hW.exists_isMorseOn_injOn
  have hconn : ConnectedSpace W.carrier := (hg.of_homeomorph e.symm).connectedSpace
  refine ⟨W, fun x => (f' x).2, fun x => (f' x).1, ⟨hM, hcrit,
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).contMDiff.comp h'.contMDiff,
    h'.injective, h'.injective_mfderiv⟩, hconn, fun θ => ?_, fun x => ?_⟩
  · show (f' (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ))).1 = k 0 θ
    rw [hx, hk θ]
  · exact (BordismB.isOfType_carrier W x).genus_unique (hg.of_homeomorph e.symm)

/-- **A slice surface as an embedded Morse surface.**  A knot `K` of the 3-sphere with a slice
surface of genus `g` is isotopic to the image of a knot `k` of `ℝ³` which is the boundary circle
of a connected bordism of genus `g` from the empty manifold to the circle, embedded in `ℝ³ × ℝ`
with a normalised Morse function as height. -/
theorem IsSliceSurface.exists_isMorseEmbedding
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (h : IsSliceSurface K S g) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle)
      (f : W.carrier → ℝ) (Φ : W.carrier → EuclideanSpace ℝ (Fin 3)),
      K.IsotopicB k.toSphere ∧ W.IsMorseEmbedding f Φ ∧ ConnectedSpace W.carrier ∧
      (∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) ∧
      ∀ x, BordismB.genus W (ConnectedComponents.mk x) = g := by
  obtain ⟨k, F, hF, hK, -, hg⟩ := h.exists_isLevelSurface
  obtain ⟨W, f, Φ, h1, h2, h3, h4⟩ := hF.exists_isMorseEmbedding hg
  exact ⟨k, W, f, Φ, hK, h1, h2, h3, h4⟩

end Knot
