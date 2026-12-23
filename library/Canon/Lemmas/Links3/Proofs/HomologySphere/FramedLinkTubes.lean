import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.InstantonFloer.PreferredReducible
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery

/-!
# Framed links given by tubes, and tubular neighbourhoods of oriented links

`Canon.IsFramedLinkTubes o τ` says that the maps `τ i : S¹ × ℂ → Y` are disjoint oriented tubes.
`InstantonFloer.LinkTube o c` is the structure of the tubular neighbourhoods, compatible with the
orientations, of the link with the components `c i`.  The first holds exactly when the second has
an element whose embedded solid tori are the maps `τ i`, the link being that of their cores.

The notion of `Canon` allows any finite set of components and any smooth 3-manifold with corners
that is modelled on a space of dimension three; the official one is for components numbered by
`Fin n` and 3-manifolds modelled on `ℝ³`, and there the two agree.

## Main results

* `Published3.Links.isFramedLinkTubes_iff_exists_linkTube`: the two notions agree.
-/

open Function Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

/-- The velocity of the circle at the point `exp (i t)` is that of `t ↦ exp (i t)` at time `t`. -/
theorem circleVelocity_exp (t : ℝ) :
    InstantonFloer.circleVelocity (Circle.exp t) = Manifold.circleExpVelocity t := by
  have h : ∀ s, Manifold.circleExpVelocity s = mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
      (fun u : ℝ => Circle.exp s * Circle.exp (1 * u)) 0 (1 : ℝ) := fun s =>
    ((Manifold.mfderiv_circleExp_mul_circleExp s 1).trans (one_smul _ _)).symm
  rw [InstantonFloer.circleVelocity, h, h t, Circle.exp_arg]

/-- The differential of the coordinates `(t, x, y) ↦ (exp (i t), x + i y)` of the solid torus. -/
theorem hasMFDerivAt_solidTorusCoord (v : EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Canon.solidTorusCoord v
      (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (v 0)).comp (EuclideanSpace.proj (0 : Fin 3))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp Knot.Tube.realComplexCoord)) := by
  have h0 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun u : EuclideanSpace ℝ (Fin 3) => u 0) v
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun u => (Knot.Tube.realComplexCoord u).2) v
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp Knot.Tube.realComplexCoord) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp Knot.Tube.realComplexCoord).hasMFDerivAt
  have e : Canon.solidTorusCoord =
      fun u => (Circle.exp (u 0), (Knot.Tube.realComplexCoord u).2) := by
    funext u
    rw [Knot.Tube.realComplexCoord_apply]
    rfl
  rw [e]
  exact ((Manifold.mdifferentiableAt_circleExp (v 0)).hasMFDerivAt.comp v h0).prodMk h2

/-- A frame is positive for the standard orientation of `ℝ³` exactly when its determinant is. -/
theorem isPositiveFrame_euclidean_iff (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) :
    Canon.IsPositiveFrame (Canon.euclideanOrientation 3) w ↔
      0 < Matrix.det (Matrix.of fun j k : Fin 3 => w (Fin.cast h.symm k) j) := by
  refine (Canon.Basis.isPositiveFrame_orientation _).trans ?_
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr h)]
  congr! 2

/-- A frame is positive for the opposite of the standard orientation of `ℝ³` exactly when its
determinant is negative. -/
theorem isPositiveFrame_neg_euclidean_iff (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    (w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) :
    Canon.IsPositiveFrame (-Canon.euclideanOrientation 3) w ↔
      Matrix.det (Matrix.of fun j k : Fin 3 => w (Fin.cast h.symm k) j) < 0 := by
  refine (Canon.isPositiveFrame_neg_rayOfNeZero _).trans ?_
  rw [Basis.det_apply, ← Matrix.det_reindex_self (finCongr h)]
  congr! 2

/-- An orientation of `ℝ³` other than the standard one is its opposite. -/
theorem eq_neg_euclidean_of_ne
    {a : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))}
    (h : a ≠ Canon.euclideanOrientation 3) : a = -Canon.euclideanOrientation 3 :=
  (Orientation.ne_iff_eq_neg _ _ (by simp)).1 h

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ}

/-- The images of the coordinate vectors of `ℝ³` under a map of the solid torus are those of the
counterclockwise vector of the circle, of `1` and of `i`. -/
theorem differential_comp_solidTorusCoord {f : Circle × ℂ → Y} {v : EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (Canon.solidTorusCoord v)) (k : Fin 3) :
    Canon.differential (𝓡 3) (𝓡 3) (f ∘ Canon.solidTorusCoord) v (EuclideanSpace.single k 1) =
      InstantonFloer.modelDifferential f (Canon.solidTorusCoord v)
        (![(InstantonFloer.circleVelocity (Canon.solidTorusCoord v).1, (0 : ℂ)), (0, 1),
          (0, Complex.I)] k) := by
  rw [Canon.differential, (hf.hasMFDerivAt.comp v (hasMFDerivAt_solidTorusCoord v)).mfderiv]
  refine congrArg (InstantonFloer.modelDifferential f (Canon.solidTorusCoord v)) ?_
  rw [show (Canon.solidTorusCoord v).1 = Circle.exp (v 0) from rfl, circleVelocity_exp]
  refine Prod.ext ?_ ?_
  · refine (Manifold.mfderiv_circleExp_apply (v 0) _).trans ?_
    generalize Manifold.circleExpVelocity (v 0) = c
    change (EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 • c = _
    fin_cases k <;> simp
  · refine (congrArg Prod.snd (Knot.Tube.realComplexCoord_apply _)).trans ?_
    fin_cases k <;> simp [Complex.ext_iff]

/-- A map of the solid torus with non-zero determinant on the frame has bijective differential. -/
theorem bijective_modelDifferential {f : Circle × ℂ → Y} {p : Circle × ℂ}
    (h : InstantonFloer.frameDet f p ≠ 0) : Bijective (InstantonFloer.modelDifferential f p) := by
  let A := InstantonFloer.modelDifferential f p
  let w : Fin 3 → EuclideanSpace ℝ (Fin 1) × ℂ :=
    ![(InstantonFloer.circleVelocity p.1, (0 : ℂ)), (0, 1), (0, Complex.I)]
  have hb := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (v := fun k => A (w k))).2 (isUnit_iff_ne_zero.2 h)
  have hs : Surjective A := LinearMap.range_eq_top (f := A.toLinearMap).1
    (top_le_iff.1 (hb.2 ▸ Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact ⟨w k, rfl⟩)))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp [finrank_prod, Complex.finrank_real_complex])).2 hs, hs⟩

variable [IsManifold (𝓡 3) ∞ Y]

/-- A map of the solid torus carries the coordinate frame of `ℝ³` to a positive frame exactly when
its determinant on the positive frame of the solid torus has the sign of the orientation. -/
theorem isPositiveFrame_iff_frameDet (o : Manifold.Orientation (𝓡 3) Y) {f : Circle × ℂ → Y}
    {v : EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (Canon.solidTorusCoord v))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) :
    Canon.IsPositiveFrame (o.toOther.orient (f (Canon.solidTorusCoord v))) (fun i =>
        Canon.differential (𝓡 3) (𝓡 3) (f ∘ Canon.solidTorusCoord) v
          (EuclideanSpace.single (Fin.cast h i) 1)) ↔
      0 < InstantonFloer.basisSign o (f (Canon.solidTorusCoord v)) *
        InstantonFloer.frameDet f (Canon.solidTorusCoord v) := by
  have hdet : InstantonFloer.frameDet f (Canon.solidTorusCoord v) =
      Matrix.det (Matrix.of fun j k : Fin 3 => Canon.differential (𝓡 3) (𝓡 3)
        (f ∘ Canon.solidTorusCoord) v (EuclideanSpace.single k 1) j) := by
    simp only [differential_comp_solidTorusCoord hf]
    rfl
  have he : (Manifold.Orientation.euclidean 3).toFun 0 = Canon.euclideanOrientation 3 :=
    congrArg (fun o => o.orient 0) (Manifold.Orientation.toOther_euclidean 3)
  rw [Manifold.Orientation.toOther_orient, InstantonFloer.basisSign, hdet]
  by_cases ho : o.toFun (f (Canon.solidTorusCoord v)) = (Manifold.Orientation.euclidean 3).toFun 0
  · rw [if_pos ho, one_mul, ho, he]
    exact isPositiveFrame_euclidean_iff h _
  · have hn : o.toFun (f (Canon.solidTorusCoord v)) = -Canon.euclideanOrientation 3 :=
      eq_neg_euclidean_of_ne fun h => ho (h.trans he.symm)
    rw [if_neg ho, hn, neg_one_mul, neg_pos]
    exact isPositiveFrame_neg_euclidean_iff h _

/-- **Framed links given by tubes are the tubular neighbourhoods of oriented links.**  The maps
`τ i` of `S¹ × ℂ` in the oriented 3-manifold `Y` are the tubes of a framed link whose cores are the
curves `c i` exactly when they are the embedded solid tori of a tubular neighbourhood, compatible
with the orientations, of the link with the components `c i`.  Every orientation in the sense of
`Canon` is `o.toOther` for some `o`, see `Manifold.Orientation.otherEquiv`. -/
theorem isFramedLinkTubes_iff_exists_linkTube (o : Manifold.Orientation (𝓡 3) Y)
    (c : Fin n → Circle → Y) (τ : Fin n → Circle × ℂ → Y) :
    (Canon.IsFramedLinkTubes o.toOther τ ∧ ∀ i s, τ i (s, 0) = c i s) ↔
      ∃ T : InstantonFloer.LinkTube o c, T.tube = τ := by
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨⟨τ, fun i => (h.tube i).isLocalDiffeomorph.contMDiff,
      fun i => (h.tube i).isOpenEmbedding, h.disjoint, hc, fun i p => ?_⟩, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, Canon.solidTorusCoord v = p :=
      ⟨!₂[Complex.arg p.1, p.2.re, p.2.im], Prod.ext (Circle.exp_arg p.1) rfl⟩
    obtain ⟨h3, hp⟩ := (h.tube i).orientation v
    exact (isPositiveFrame_iff_frameDet o
      ((h.tube i).isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)) h3).1 hp
  · rintro ⟨T, rfl⟩
    have hloc : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T.tube i) := fun i p => by
      have h0 : InstantonFloer.frameDet (T.tube i) p ≠ 0 := fun h0 => by
        have := T.frameDet_pos i p
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun y => (T.contMDiff_tube i).contMDiffAt)
        (bijective_modelDifferential h0)
    exact ⟨⟨fun i => ⟨T.isOpenEmbedding_tube i, hloc i, rfl, fun v =>
      ⟨finrank_euclideanSpace_fin, (isPositiveFrame_iff_frameDet o
        ((hloc i).contMDiff.mdifferentiableAt (by simp)) _).2 (T.frameDet_pos i _)⟩⟩,
      T.disjoint_range, inferInstance⟩, T.tube_zero⟩

end Published3.Links

end
