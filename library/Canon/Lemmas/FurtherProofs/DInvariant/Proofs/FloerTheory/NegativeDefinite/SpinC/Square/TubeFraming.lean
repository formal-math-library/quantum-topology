import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Nonpos

/-!
# The framed circle of a tube

When the framed circle is `S (u, v) = T (t, conj v)` with `u = (cos t, sin t)`, its exterior is
that of the tube and its two loops are the parallel and the reversed meridian of the tube, so a
rational framing of the tube is one of the framed circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.sphereExterior_eq_exterior`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.apply_longitude_eq_of_tube`:
  the rational framing.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare.mul_cupSquare_nonpos_of_tube`.
  -/

open Set Metric AlgebraicTopology CategoryTheory Simplicial Opposite SingularSimplex

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

open _root_.FloerTheory.NegativeDefinite.TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}
  {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K}

/-- The exterior of the framed circle of a tube is the exterior of the tube. -/
theorem sphereExterior_eq_exterior
    (hTS : ∀ (u : sphere (0 : Plane) 1) (v : closedBall (0 : Plane) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) :
    sphereExterior S = T.exterior := by
  refine congrArg compl (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨⟨u, v⟩, hv, rfl⟩
    obtain ⟨θ, rfl⟩ := Manifold.exists_anglePoint_eq u
    refine mem_iUnion.2 ⟨0, (θ 0, ⟨v.1 0, -(v.1 1)⟩), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
      (hTS _ v (θ 0) (by simp [Manifold.anglePoint]) (by simp [Manifold.anglePoint])).symm⟩
    refine lt_of_eq_of_lt ?_ (show ‖(v : Plane)‖ < 1 from hv)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  · intro hy
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    rw [Subsingleton.elim i 0]
    have hn : ‖(!₂[w.re, -w.im] : Plane)‖ = ‖w‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    refine ⟨(Manifold.anglePoint (EuclideanSpace.single 0 t),
      ⟨!₂[w.re, -w.im], mem_closedBall_zero_iff.2 (hn.le.trans (mem_ball_zero_iff.1 hw).le)⟩),
      lt_of_eq_of_lt hn (mem_ball_zero_iff.1 hw), ?_⟩
    rw [hTS _ _ t (by simp [Manifold.anglePoint]) (by simp [Manifold.anglePoint])]
    exact congrArg (fun z => T 0 (t, z)) (Complex.ext (by simp) (by simp))

/-- **The rational framing of a tube**, read on the framed circle. -/
theorem apply_longitude_eq_of_tube
    (hTS : ∀ (u : sphere (0 : Plane) 1) (v : closedBall (0 : Plane) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) {a : ℚ}
    (ha : ∀ g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
        (∀ t : unitInterval, (l t : M.carrier) = T 0 (2 * Real.pi * t, 1)) →
        (∀ t : unitInterval,
          (m t : M.carrier) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
        g (ofPath l) = a * g (ofPath m))
    {g : singularCochain ↥(sphereExterior S) ℚ 1}
    (hg : singularCoboundary ℚ ↥(sphereExterior S) ℚ 1 g = 0) :
    g (seg (longitudeLoop S) 0 1) = a * g (seg (meridianLoop S) 0 1) := by
  have e := sphereExterior_eq_exterior hTS
  let j : C(↥T.exterior, ↥(sphereExterior S)) :=
    ⟨inclusion e.symm.subset, continuous_inclusion _⟩
  have hj : singularCochainMap ℚ ℚ 1 j g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ :=
    mem_oneCocycles_comap (Z := univ) j (fun _ => mem_univ _) fun σ _ => congrFun hg σ
  have h1 : circlePoint 1 = circlePoint 0 := by rw [← circlePoint_add_one 0, zero_add]
  -- the two loops of the tube
  have hl : ∀ s : ℝ, ((longitudeLoop S s : M.carrier)) = T 0 (2 * Real.pi * s, 1) := fun s =>
    (hTS _ _ (2 * Real.pi * s) (by simp [coe_circlePoint]) (by simp [coe_circlePoint])).trans
      (congrArg (fun z => T 0 (2 * Real.pi * s, z))
        (Complex.ext (by simp [unitVector, circlePoint_zero])
          (by simp [unitVector, circlePoint_zero])))
  have hm : ∀ s : ℝ, ((meridianLoop S s : M.carrier)) =
      T 0 (0, Complex.exp (-(2 * Real.pi * s) * Complex.I)) := fun s =>
    (hTS _ _ 0 (by simp [circlePoint_zero]) (by simp [circlePoint_zero])).trans
      (congrArg (fun z => T 0 (0, z)) (Complex.ext
        (by simp [Complex.exp_re, coe_circlePoint]) (by simp [Complex.exp_im, coe_circlePoint])))
  let k : C(↥(sphereExterior S), ↥T.exterior) :=
    ⟨inclusion e.subset, continuous_inclusion _⟩
  have hkl : k (longitudeLoop S 1) = k (longitudeLoop S 0) :=
    congrArg k (Subtype.ext (by simp [longitudeLoop, h1]))
  have hkm : k (meridianLoop S 1) = k (longitudeLoop S 0) :=
    congrArg k (Subtype.ext (by simp [meridianLoop, longitudeLoop, h1, unitVector]))
  have hkm0 : k (meridianLoop S 0) = k (longitudeLoop S 0) :=
    congrArg k (Subtype.ext (by simp [meridianLoop, longitudeLoop, unitVector]))
  let l : Path (k (longitudeLoop S 0)) (k (longitudeLoop S 0)) :=
    { toFun := fun t => k (longitudeLoop S t)
      continuous_toFun := k.continuous.comp
        ((longitudeLoop S).continuous.comp continuous_subtype_val)
      source' := rfl
      target' := hkl }
  let m : Path (k (longitudeLoop S 0)) (k (longitudeLoop S 0)) :=
    { toFun := fun t => k (meridianLoop S t)
      continuous_toFun := k.continuous.comp
        ((meridianLoop S).continuous.comp continuous_subtype_val)
      source' := hkm0
      target' := hkm }
  have key := ha _ hj _ l m (fun t => hl t) (fun t => hm t)
  rw [← seg_eq_ofPath (k.comp (longitudeLoop S)) 0 1 l fun t => by simp [l],
    ← seg_eq_ofPath (k.comp (meridianLoop S)) 0 1 m fun t => by simp [m],
    singularCochainMap_apply, singularCochainMap_apply, map_seg_apply, map_seg_apply] at key
  exact key

/-- The rational framing of a tube times a square of its trace is never positive. -/
theorem mul_cupSquare_nonpos_of_tube
    (hS : S.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hTS : ∀ (u : sphere (0 : Plane) 1) (v : closedBall (0 : Plane) 1) (t : ℝ),
      u.1 0 = Real.cos t → u.1 1 = Real.sin t →
        S.toFun (u, v) = T 0 (t, ⟨v.1 0, -(v.1 1)⟩)) {a : ℚ}
    (ha : ∀ g ∈ SingularCochain.oneCocycles ↥T.exterior ℚ, ∀ (y : ↥T.exterior) (l m : Path y y),
        (∀ t : unitInterval, (l t : M.carrier) = T 0 (2 * Real.pi * t, 1)) →
        (∀ t : unitInterval,
          (m t : M.carrier) = T 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
        g (ofPath l) = a * g (ofPath m))
    (x : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) {q : ℚ}
    (hq : FloerAnalysis.IsCupSquare W.orientation x q) : a * q ≤ 0 :=
  mul_cupSquare_nonpos hS hM hN (fun _ hg => apply_longitude_eq_of_tube hTS ha hg) x hq

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.TraceSquare

end
