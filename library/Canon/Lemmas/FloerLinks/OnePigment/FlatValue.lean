/-
The values of flat pieces of cobordisms with one pigment.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FloerLinks.OnePigment.FoamValues
import Canon.Lemmas.FloerLinks.RootValue.MoveValues
import Canon.Lemmas.FloerLinks.TraceSurfaces
import Canon.Lemmas.FoamCategories.Lasagna.ScalarHomology
import Canon.Lemmas.FurtherNotions.CobordismSign

/-!
# Flat pieces with one pigment

With one pigment a flat piece of a cobordism, with the sign of the cobordism, multiplies the
monochrome value by the power of the value of a sphere whose double is the Euler characteristic of
the cobordism with the growth of circles.  A map with a monochrome value carries the functional and
the cycle with it, so the powers add when pieces follow each other.

## Main results

* `FloerLinks.OnePigment.isRootBalanced_of_isRootNormal`: values multiply.
* `FloerLinks.OnePigment.homologyMap_eq_smul_id`: a map with the value of a power of a sphere.
* `FloerLinks.OnePigment.exists_isRootNormal_of_isFlatEvent`: **the value of a flat piece.**
-/

noncomputable section

open GlFoam hiding Space
open GlFoam.Triangulation FoamCat Knot Set AlgebraicTopology HandleCalculus
open FloerLinks.RootValue FloerLinks.Trace FloerLinks.Monochrome
open FloerLinks.TangleMaps FurtherNotions.CobordismSign

namespace FloerLinks.OnePigment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- With one pigment a map with a value carries the functional and the cycle with it. -/
theorem isRootBalanced_of_isRootNormal {D D' : DrawnDiagram} {d p : ℤ}
    {F : GradedChainMap 1 D D' d} (h : IsRootNormal p F) : IsRootBalanced p F := by
  intro hD hD' a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  have hv := h hD 0
  rw [monochromeValue] at hv
  refine ⟨CarriesFunctional.of_forall fun v => ?_, CarriesVector.of_eq ?_⟩
  · have e : v = monochromeFunctional D 0 v • monochromeCycle hD 0 :=
      monochromeFunctional_injective hD (by
        rw [map_smul, monochromeFunctional_monochromeCycle, smul_eq_mul, mul_one])
    conv_lhs => rw [e]
    rw [map_smul, map_smul, hv, smul_eq_mul, mul_comm]
  · refine monochromeFunctional_injective hD' ?_
    rw [map_smul, monochromeFunctional_monochromeCycle, hv, smul_eq_mul, mul_one]

/-- With one pigment a map with the value of a power of a sphere is the identity on homology, with
the sign that is this power of minus one. -/
theorem homologyMap_eq_smul_id (k : Type) [CommRing k] {D : DrawnDiagram} (hD : D.IsUncoloured)
    {d p : ℤ} {F : GradedChainMap 1 D D d} (h : IsRootNormal p F) :
    F.homologyMap k = p.negOnePow • LinearMap.id := by
  have hv := h hD 0
  rw [rootFactor, sphereRoot_eq, mul_assoc,
    mul_inv_cancel₀ (rootGauge_ne_zero (isFillable_monochrome (N := 1) hD 0)), mul_one] at hv
  have hone := monochromeFunctional_monochromeCycle hD (0 : Fin 1)
  rcases Int.even_or_odd p with hp | hp
  · rw [hp.neg_one_zpow] at hv
    rw [Int.negOnePow_even p hp, one_smul,
      homologyMap_eq_of_monochromeValue_eq k hD hD (G := scalarMap 1 D 1), homologyMap_scalarMap,
      one_zsmul]
    rw [hv, monochromeValue, show (scalarMap 1 D 1).toFun 0 = LinearMap.id from one_zsmul _,
      extendedMap_id, hone]
  · rw [hp.neg_one_zpow] at hv
    rw [Int.negOnePow_odd p hp, Units.neg_smul, one_smul,
      homologyMap_eq_of_monochromeValue_eq k hD hD (G := scalarMap 1 D (-1)),
      homologyMap_scalarMap, neg_one_zsmul]
    have e : extendedMap (RatFunInt 1) ((scalarMap 1 D (-1)).toFun 0) =
        -extendedMap (RatFunInt 1) LinearMap.id := by
      rw [show (scalarMap 1 D (-1)).toFun 0 = -LinearMap.id from neg_one_zsmul _]
      exact LinearMap.baseChange_neg _
    rw [hv, monochromeValue, e, LinearMap.neg_apply, extendedMap_id, map_neg, hone]

/-- Some triangles of a spatial triangulation have, as points, the counted Euler
characteristic. -/
theorem hasFiniteEuler_eulerChar {T : ℕ} {V : Fin T → Fin 3 → Space} (h : IsSpatial V)
    (A : Finset (Fin T)) :
    HasFiniteEuler ↥(⋃ t ∈ A, convexHull ℝ (range (V t))) (eulerChar V A) := by
  obtain ⟨K, hK, hs, hc⟩ := exists_complex h A
  obtain ⟨n, hn, he⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  rw [← hs]
  exact ⟨n, hn, he.trans hc⟩

variable {k : Type} [CommRing k] {X Y : DrawnLink} {E : LinkCobordism X.link Y.link}
  {f : KhR 1 k X.diagram →ₗ[k] KhR 1 k Y.diagram}

open Classical in
/-- **A flat piece, with the sign of its cobordism, has the value of its cobordism.** -/
theorem exists_isRootNormal_of_isFlatEvent (h : IsFlatEvent 1 k X Y E f) :
    ∃ (p d : ℤ) (F : GradedChainMap 1 X.diagram Y.diagram d), sign E • f = F.homologyMap k ∧
      2 * p = eulerCharacteristic E.surface +
        (Y.diagram.resolution (orientedState Y.diagram)).circlesOf Finset.univ -
          (X.diagram.resolution (orientedState X.diagram)).circlesOf Finset.univ ∧
      IsRootNormal p F := by
  obtain ⟨U, T, d, F, z₀, H, hF, rfl, -, hH, hHout, -, -, hout, hin⟩ := h
  obtain ⟨m, hag, hm, hm', -, hdots, hthin, hcomp⟩ := hF
  obtain ⟨hU, hUc, hne, hcol, hcol', ⟨-, hfit, hcr, -⟩, -, -, hcross⟩ := id hag
  have hcorn : ∀ c : Fin X.diagram.numCrossings,
      convexHull ℝ (corners X.diagram c) ∩ interior U = ∅ := fun c => hcr c (hm ▸ c.2)
  obtain ⟨W, hW, hWf⟩ :=
    (hcomp (orientedState X.diagram) (orientedState Y.diagram)).2 sameOuter_orientedState
  obtain ⟨hTc, a, fT⟩ := hW.exists_hasFiniteEuler
  have hwalls : WallsOutside U W :=
    { strictConvex := hU
      compact := hUc
      fits := fun i => by
        show (X.diagram.pieceTail (X.diagram.pieceAt _ i) ∈ U ∧
            X.diagram.pieceHead (X.diagram.pieceAt _ i) ∈ U) ∨
          segment ℝ (X.diagram.pieceTail (X.diagram.pieceAt _ i))
            (X.diagram.pieceHead (X.diagram.pieceAt _ i)) ∩ interior U = ∅
        rcases X.diagram.pieceAt (orientedState X.diagram) i with g | ⟨c, j⟩
        · exact hfit g
        · exact Or.inr (subset_eq_empty (inter_subset_inter_left _
            ((convex_convexHull ℝ _).segment_subset (X.diagram.node_mem_hull c _)
              (X.diagram.node_mem_hull c _))) (hcorn c))
      le_two := fun i => (thickness_orientedState hcol i).le.trans one_le_two
      thin := fun t ht => hthin (W.vertex t, W.thickness (W.toFoam.facet t)) (by
        rw [hW.1]
        exact ⟨t, 0, ht, by simp, rfl⟩)
      walls := hW.2.1
      covers := hW.2.2.1 }
  have hone : ∀ t, W.thickness (W.toFoam.facet t) = 1 := fun t => by
    by_cases ht : ∃ i, (W.vertex t i).1 ∉ U
    · obtain ⟨y, -, e, -, -, he⟩ := hwalls.exists_wall_point ht
        (x := comb W.vertex t fun _ => 1 / 3)
        ⟨_, fun _ => by norm_num, by norm_num, rfl⟩ isOpen_univ trivial
      rw [he, thickness_orientedState hcol e]
    · push Not at ht
      exact hwalls.thin t ht
  have hthinW : ∀ g, W.thickness g = 1 := fun g => by
    obtain ⟨t, rfl⟩ := Quot.exists_rep g
    exact hone t
  obtain ⟨p, hp, hn⟩ := exists_isRootNormal_of_component hcol hcol' F W hthinW
    (decoration_eq_one_of_hasDots hW.2.2.2.2 hdots) hWf
  have hover : ∀ g ∈ outerEdges X.diagram U,
      ∀ q ∈ segment ℝ (X.diagram.tail g) (X.diagram.head g), q ∈ U →
        ∀ t ∈ Icc (0 : ℝ) 1, (q, t) ∈ T.support := fun g hg q hq hqU t ht =>
    mem_support_of_contact X E hU hHout hout hin
      ((hfit g).resolve_left (Finset.mem_filter.1 hg).2) hq hqU ht
  have f₁ := hasFiniteEuler_segmentWalls (X.diagram.resolution (orientedState X.diagram))
    (thinOuter (X.diagram.resolution (orientedState X.diagram)) U) hU
    (fun e he => (hwalls.fits e).resolve_left (Finset.mem_filter.1 he).2.2) hTc
    (hW.support_subset hU.convex) (fun i hi q hq hqU t ht => by
      obtain ⟨g, hg, hqg⟩ := exists_outerEdge_of_mem hU hne hcorn _ hi hq hqU
      exact hover g hg q hqg hqU t ht) fT
  have hall : T.support ∪ ⋃ e ∈ thinOuter (X.diagram.resolution (orientedState X.diagram)) U,
      segment ℝ ((X.diagram.resolution (orientedState X.diagram)).tail e)
        ((X.diagram.resolution (orientedState X.diagram)).head e) ×ˢ Icc (0 : ℝ) 1 =
      ⋃ t ∈ (Finset.univ : Finset (Fin W.numTriangles)),
        convexHull ℝ (range (W.vertex t)) := by
    have e1 := hwalls.thicknessSet_one
    rw [← hW.support_eq] at e1
    simp only [thicknessSet, hone, iUnion_true] at e1
    simpa [webWalls, thinOuter] using e1.symm
  have hχ := ((hasFiniteEuler_eulerChar (IsSpatial.of_isEmbedded W.embedded)
    Finset.univ).of_homeomorph (Homeomorph.setCongr hall)).eq.symm.trans f₁.eq
  obtain ⟨_, -, hE⟩ := hasFiniteEuler_flat_surface X E hU hfit hTc (hW.support_subset hU.convex)
    hH hHout hout hin fT
  refine ⟨p, d, F, (smul_smul (sign E) (sign E) _).trans (by rw [sign_mul_self, one_smul]), ?_, hn⟩
  rw [hp, hE]
  have := wallCount_eq hU hne hcorn hcol (orientedState X.diagram)
  omega

end FloerLinks.OnePigment

end
