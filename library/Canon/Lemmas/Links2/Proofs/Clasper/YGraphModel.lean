/-
The standard handlebody of genus three with its six curves, compared with the flat Y-graph and its
six framed solid tori.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.Published2.YGraph.SurgeryLink

/-!
# The six curves of a Y-graph

`Canon.yGraphComponent` lists the six curves of the surgery link of the standard Y-graph in space,
off three skew lines, and `Published2.YGraph.standardTube` lists six solid tori around such curves
in `ℝ × ℂ`, off three parallel lines.  A diffeomorphism which preserves orientation carries the
parallel lines to the skew ones and the cores of the solid tori to the six curves.

## Main definitions and results

* `Published2.Links.Clasper.IsYGraphModel`: such diffeomorphisms.
* `Published2.Links.Clasper.exists_isYGraphModel`: there is one.
-/

open Set Function Real Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Clasper

/-- The solid tori of the standard Y-graph are those of the flat Y-clasper. -/
theorem flatYTube_eq_standardTube (c : Bool × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    flatYTube c (t, w) = YGraph.standardTube c.swap (t, w) := by
  obtain ⟨b, k⟩ := c
  rw [flatYTube_eq_placeMap _ _ hw]
  cases b
  · rfl
  · show slotRot k (stdFlip false (slotRot 0 (stdTube (t, w)))) = _
    rw [slotRot_zero]
    rfl

/-- A smooth isotopy of six loops in the handlebody is induced by an isotopy of space which keeps
the handlebody. -/
private theorem exists_ambientIsotopy {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) (2 * π))
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t →
      c = d ∧ Circle.exp s = Circle.exp t) :
    ∃ ψ : Canon.AmbientIsotopy, (∀ c t, ψ.toFun 1 (H c 0 t) = H c 1 t) ∧
      ∀ p, ψ.toFun 1 p ∈ Canon.yGraphDomain ↔ p ∈ Canon.yGraphDomain := by
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin (Bool × Fin 3)
  let G : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u t => H (η.symm i) u (2 * π * t)
  have hG : ∀ i, ContDiff ℝ ∞ (uncurry (G i)) := fun i =>
    (hH _).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  let track : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ c, (uncurry (H c)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π))
  have htrack : IsCompact track :=
    isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image (hH c).continuous
  have hmem : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ track := fun c u hu t => by
    obtain ⟨s, hs, e⟩ := (hHp c u).exists_mem_Ico₀ two_pi_pos t
    exact mem_iUnion.2 ⟨c, ⟨(u, s), ⟨hu, Ico_subset_Icc_self hs⟩, e.symm⟩⟩
  obtain ⟨ψ, hψ, hfix⟩ := Canon.Link.exists_ambientIsotopy_of_family_fixing (H := G) hG
    (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      refine ⟨⟨n, fun i => G i u, fun i => (hG i).comp (contDiff_prodMk_right u), fun i t => ?_,
        fun i t h0 => ?_, fun i j s t e => ?_⟩, Equiv.refl _, fun i => rfl⟩
      · show H _ u (2 * π * (t + 1)) = H _ u (2 * π * t)
        rw [mul_add, mul_one, hHp]
      · rw [show G i u = fun t => H (η.symm i) u (2 * π * t) from rfl, deriv_comp_mul_left] at h0
        exact hHd _ u hu _ ((smul_eq_zero.1 h0).resolve_left two_pi_pos.ne')
      · obtain ⟨h1, h2⟩ := hHi u hu _ _ _ _ e
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2.symm
        exact ⟨η.symm.injective h1, m, mul_left_cancel₀ two_pi_pos.ne' (by rw [hm]; ring)⟩)
    (F := Canon.yGraphDomainᶜ) (U := trackᶜ) Canon.isOpen_yGraphDomain.isClosed_compl
    htrack.isClosed.isOpen_compl
    (compl_subset_compl.2 fun p hp => by
      obtain ⟨c, ⟨u, t⟩, ⟨hu, -⟩, rfl⟩ := mem_iUnion.1 hp
      exact hHD c u hu t)
    (fun i u hu t h => absurd (hmem _ u (by rwa [uIcc_of_le zero_le_one] at hu) _) h)
  refine ⟨ψ, fun c t => ?_, fun p => not_iff_not.1 ⟨fun h => ?_, fun h => by rwa [hfix _ h]⟩⟩
  · have := hψ (η c) (t / (2 * π))
    simpa only [G, Equiv.symm_apply_apply, mul_div_cancel₀ _ two_pi_pos.ne'] using this
  · have e : ψ.toFun 1 p = p := by
      simpa only [ψ.left_inv] using congrArg (ψ.invFun 1) (hfix _ h)
    rwa [e] at h

/-- A diffeomorphism from `ℝ × ℂ` to space carries the flat Y-graph to the standard one: it
preserves orientation and carries the complement of three parallel lines onto the handlebody. -/
structure IsYGraphModel
    (K : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) : Prop where
  preservesAt : ∀ p, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K p
  mem_yGraphDomain_iff : ∀ p, K p ∈ Canon.yGraphDomain ↔ p ∈ flatYPunctured

/-- A diffeomorphism of space which preserves orientation and keeps the handlebody, after a model,
is a model. -/
theorem IsYGraphModel.trans {K : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hK : IsYGraphModel K)
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΦ : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) Φ p)
    (hD : ∀ p, Φ p ∈ Canon.yGraphDomain ↔ p ∈ Canon.yGraphDomain) : IsYGraphModel (K.trans Φ) :=
  ⟨fun p => Manifold.Orientation.PreservesAt.comp (g := Φ) (f := K) (hΦ _) (hK.preservesAt p)
    (Φ.contMDiff.mdifferentiableAt (by simp)) (K.contMDiff.mdifferentiableAt (by simp)),
    fun p => (hD _).trans (hK.mem_yGraphDomain_iff p)⟩

/-- The end of an ambient isotopy, as a diffeomorphism. -/
private def endDiffeomorph (ψ : Canon.AmbientIsotopy) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := ψ.toFun 1
  invFun := ψ.invFun 1
  left_inv := ψ.left_inv 1
  right_inv := ψ.right_inv 1
  contMDiff_toFun := (ψ.smooth.comp (contDiff_prodMk_right 1)).contMDiff
  contMDiff_invFun := (ψ.smooth_inv.comp (contDiff_prodMk_right 1)).contMDiff

private theorem endDiffeomorph_preservesAt (ψ : Canon.AmbientIsotopy)
    (p : EuclideanSpace ℝ (Fin 3)) : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (endDiffeomorph ψ) p :=
  (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.det_fderiv_pos 1 p)

/-- The change of coordinates from `ℝ × ℂ` to space undone. -/
private def spaceMapInv : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ :=
  heightMap (fun h => 7 / 5 * h + -(14 / 3)) ∘ yGraphStraighten

private theorem spaceMapInv_spaceMap (p : ℝ × ℂ) : spaceMapInv (spaceMap p) = p := by
  simp only [spaceMapInv, comp_apply, spaceMap_eq, yGraphStraighten_unstraighten, heightMap]
  ring_nf

private theorem spaceMap_spaceMapInv (p : EuclideanSpace ℝ (Fin 3)) :
    spaceMap (spaceMapInv p) = p := by
  have e : heightMap (fun h => 5 / 7 * h + 10 / 3) (spaceMapInv p) = yGraphStraighten p := by
    simp only [spaceMapInv, comp_apply, heightMap]
    ring_nf
  rw [spaceMap_eq, e, yGraphUnstraighten_straighten]

private theorem contDiff_spaceMap : ContDiff ℝ ∞ spaceMap := by
  rw [funext spaceMap_eq]
  exact (contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten).comp
    (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const))

private theorem contDiff_spaceMapInv : ContDiff ℝ ∞ spaceMapInv :=
  (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const)).comp
    (contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten)

private theorem spaceMap_mem_iff (p : ℝ × ℂ) :
    spaceMap p ∈ Canon.yGraphDomain ↔ p ∈ flatYPunctured := by
  rw [spaceMap_eq, ← yGraphStraighten_mem_iff, yGraphStraighten_unstraighten]
  rfl

private theorem smoothPosAt_axisTurns (p : ℝ × ℂ) :
    SmoothPosAt (axisTurns fun _ => flipAngle) p :=
  (smoothPosAt_axisTurn 2 contDiff_flipAngle _).comp
    ((smoothPosAt_axisTurn 1 contDiff_flipAngle _).comp
      (smoothPosAt_axisTurn 0 contDiff_flipAngle p))

private theorem smoothPosAt_axisTurnsInv (p : ℝ × ℂ) :
    SmoothPosAt (axisTurnsInv fun _ => flipAngle) p :=
  (smoothPosAt_axisTurn 0 contDiff_flipAngle.neg _).comp
    ((smoothPosAt_axisTurn 1 contDiff_flipAngle.neg _).comp
      (smoothPosAt_axisTurn 2 contDiff_flipAngle.neg p))

/-- Half turns of the three axes, then the change of coordinates to space. -/
private def turnedMap (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  spaceMap (axisTurns (fun _ => flipAngle) p)

/-- The inverse of `turnedMap`. -/
private def turnedMapInv (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  axisTurnsInv (fun _ => flipAngle) (spaceMapInv p)

private theorem turnedMapInv_turnedMap (p : ℝ × ℂ) : turnedMapInv (turnedMap p) = p := by
  rw [turnedMapInv, turnedMap, spaceMapInv_spaceMap]
  exact leftInverse_axisTurnsInv _ p

private theorem turnedMap_turnedMapInv (p : EuclideanSpace ℝ (Fin 3)) :
    turnedMap (turnedMapInv p) = p := by
  have h := rightInverse_axisTurnsInv (fun _ => flipAngle) (spaceMapInv p)
  rw [turnedMap, turnedMapInv, h, spaceMap_spaceMapInv]

private theorem contDiff_turnedMap : ContDiff ℝ ∞ turnedMap :=
  contDiff_spaceMap.comp (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_axisTurns p).1)

private theorem contDiff_turnedMapInv : ContDiff ℝ ∞ turnedMapInv :=
  (contDiff_iff_contDiffAt.2 fun p => (smoothPosAt_axisTurnsInv p).1).comp contDiff_spaceMapInv

/-- The first model: its cores are not yet the standard curves. -/
private def turnedModel : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := turnedMap
  invFun := turnedMapInv
  left_inv := turnedMapInv_turnedMap
  right_inv := turnedMap_turnedMapInv
  contMDiff_toFun := contDiff_turnedMap.contMDiff
  contMDiff_invFun := contDiff_turnedMapInv.contMDiff

private theorem turnedMap_mem_iff (p : ℝ × ℂ) :
    turnedMap p ∈ Canon.yGraphDomain ↔ p ∈ flatYPunctured := by
  have hs : Real.sin (flipAngle (26 / 5)) = 0 := by rw [flipAngle_hole, sin_neg, sin_pi, neg_zero]
  have hs' : Real.sin (-flipAngle (26 / 5)) = 0 := by rw [sin_neg, hs, neg_zero]
  have hf : -flipAngle (-(13 / 5)) = 0 := by rw [flipAngle_far, neg_zero]
  have h1 : ∀ k, ∀ q ∈ flatYPunctured, axisTurn k flipAngle q ∈ flatYPunctured := fun k q hq =>
    axisTurn_mem_flatYPunctured hs flipAngle_far hq
  have h2 : ∀ k, ∀ q ∈ flatYPunctured, axisTurn k (fun x => -flipAngle x) q ∈ flatYPunctured :=
    fun k q hq => axisTurn_mem_flatYPunctured (α := fun x => -flipAngle x) hs' hf hq
  refine (spaceMap_mem_iff _).trans ⟨fun h => ?_, fun h => h1 _ _ (h1 _ _ (h1 _ _ h))⟩
  rw [← leftInverse_axisTurnsInv (fun _ => flipAngle) p]
  exact h2 _ _ (h2 _ _ (h2 _ _ h))

private theorem preservesAt_turnedMap (p : ℝ × ℂ) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) turnedMap p := by
  have h := (smoothPosAt_heightMap_affine (a := 5 / 7) (by norm_num) (10 / 3) _).comp
    (smoothPosAt_axisTurns p)
  rw [show turnedMap = yGraphUnstraighten ∘ (heightMap (fun h => 5 / 7 * h + 10 / 3) ∘
    axisTurns fun _ => flipAngle) from funext fun q => spaceMap_eq _]
  exact Manifold.Orientation.PreservesAt.comp (preservesAt_yGraphUnstraighten _) h.preservesAt
    (contMDiff_yGraphUnstraighten.mdifferentiableAt (by simp))
    (h.contMDiffAt.mdifferentiableAt (by simp))

/-- The isotopy which turns the cores into the mirrored ones. -/
private theorem exists_turn : ∃ ψ : Canon.AmbientIsotopy,
    (∀ c t, ψ.toFun 1 (spaceMap (turnedFamily c 0 t)) = spaceMap (mirroredCore c t)) ∧
      ∀ p, ψ.toFun 1 p ∈ Canon.yGraphDomain ↔ p ∈ Canon.yGraphDomain := by
  simp only [← turnedFamily_one]
  refine exists_ambientIsotopy (H := fun c u t => spaceMap (turnedFamily c u t))
    (fun c => contDiff_spaceMap.comp (contDiff_turnedFamily c))
    (fun c u t => congrArg spaceMap (periodic_turnedFamily c u t))
    (fun c u _ t => (spaceMap_mem_iff _).2 (turnedFamily_mem c u t)) (fun c u _ t h0 => ?_)
    fun u _ c d s t h => eq_of_turnedFamily_eq (LeftInverse.injective spaceMapInv_spaceMap h)
  have hF : ContDiff ℝ ∞ (turnedFamily c u) :=
    (contDiff_turnedFamily c).comp (contDiff_prodMk_right u)
  have h1 := (contDiff_spaceMapInv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_spaceMap.comp hF).differentiable (by simp) t).hasDerivAt
  rw [comp_def, show deriv (spaceMap ∘ turnedFamily c u) t = 0 from h0, map_zero] at h1
  refine deriv_turnedFamily_ne_zero c u t (HasDerivAt.deriv ?_)
  simpa only [comp_apply, spaceMapInv_spaceMap] using h1

/-- The isotopy which moves the mirrored cores straight to the standard curves. -/
private theorem exists_straight : ∃ ψ : Canon.AmbientIsotopy,
    (∀ c t, ψ.toFun 1 (spaceMap (mirroredCore c t)) = targetCurve c t) ∧
      ∀ p, ψ.toFun 1 p ∈ Canon.yGraphDomain ↔ p ∈ Canon.yGraphDomain := by
  have hm : ∀ c, ContDiff ℝ ∞ (mirroredCore c) := fun c => by
    have := (contDiff_turnedFamily c).comp (contDiff_prodMk_right 1)
    simpa only [comp_def, uncurry_apply_pair, turnedFamily_one] using this
  obtain ⟨ψ, h, hD⟩ := exists_ambientIsotopy (H := straightFamily)
    (fun c => ((contDiff_const.sub contDiff_fst).smul (contDiff_spaceMap.comp
      ((hm c).comp contDiff_snd))).add (contDiff_fst.smul
        ((contDiff_targetCurve c).comp contDiff_snd)))
    (fun c u t => by
      simp only [straightFamily, ← turnedFamily_one, periodic_turnedFamily c 1 t,
        periodic_targetCurve c t])
    straightFamily_mem deriv_straightFamily_ne_zero eq_of_straightFamily_eq
  exact ⟨ψ, fun c t => by simpa [straightFamily] using h c t, hD⟩

/-- **The two standard Y-graphs agree.**  A diffeomorphism which preserves orientation carries
`ℝ × ℂ` less three parallel lines to the handlebody, and the cores of the six standard solid tori
to the six standard curves. -/
theorem exists_isYGraphModel : ∃ K, IsYGraphModel K ∧ ∀ c,
    range (fun t : ℝ => K (YGraph.standardTube c.swap (t, 0))) = Canon.yGraphComponent c := by
  obtain ⟨ψ, hψ, hψD⟩ := exists_turn
  obtain ⟨φ, hφ, hφD⟩ := exists_straight
  have h₀ : IsYGraphModel turnedModel := ⟨preservesAt_turnedMap, turnedMap_mem_iff⟩
  refine ⟨_, (h₀.trans (Φ := endDiffeomorph ψ) (endDiffeomorph_preservesAt ψ) hψD).trans
    (Φ := endDiffeomorph φ) (endDiffeomorph_preservesAt φ) hφD, fun c => ?_⟩
  rw [← range_targetCurve c]
  refine congrArg range (funext fun t => ?_)
  show φ.toFun 1 (ψ.toFun 1 (spaceMap (axisTurns (fun _ => flipAngle) _))) = _
  rw [← flatYTube_eq_standardTube c t (by simp), ← turnedFamily_zero, hψ, hφ]

end Published2.Links.Clasper

end
