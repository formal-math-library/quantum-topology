/-
The map that cuts the exterior of a knot from the tubes is a local diffeomorphism.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutMap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The cut is an oriented local diffeomorphism

## Main result

* `SingularDetection.cutMap_spec`: off the two tori the map is a local diffeomorphism and preserves
  orientation.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Filter Topology Metric Real
open SingularInstanton (greatDisk)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {o : Manifold.Orientation (𝓡 3) (Closed T)} {hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)}
  {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The Hopf link of two great circles together with the closure of the knot. -/
abbrev hopfClosure (o : Manifold.Orientation (𝓡 3) (Closed T))
    (hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)) : TwistedLink :=
  greatDisk.arcLink.toTwistedLink.sum (.ofCurve o hw)

/-- Charts of the 3-sphere as charts of the union. -/
theorem IsSolidChart.inl {Ψ : Circle → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {U : Set ℂ}
    (h : IsSolidChart (Manifold.sphereOrientation 3) Ψ U) :
    IsSolidChart (Y := (hopfClosure o hw).Y) (hopfClosure o hw).orientation
      (fun p z => Sum.inl (Ψ p z)) U :=
  h.postcomp (Y' := (hopfClosure o hw).Y) (f := Sum.inl) ContMDiff.inl
    (Manifold.Orientation.preserves_inl _ _)

/-- Charts of the closure as charts of the union. -/
theorem IsSolidChart.inr {Ψ : Circle → ℂ → Closed T} {U : Set ℂ} (h : IsSolidChart o Ψ U) :
    IsSolidChart (Y := (hopfClosure o hw).Y) (hopfClosure o hw).orientation
      (fun p z => Sum.inr (Ψ p z)) U :=
  h.postcomp (Y' := (hopfClosure o hw).Y) (f := Sum.inr) ContMDiff.inr
    (Manifold.Orientation.preserves_inr _ _)

/-- The norm in the annulus on the scale of logarithms. -/
theorem abs_log_norm_lt {η : ℂ} (h : ‖η‖ ∈ Ioo (rexp (-m)) (rexp m)) : |Real.log ‖η‖| < m := by
  have h0 : 0 < ‖η‖ := (exp_pos _).trans h.1
  exact abs_lt.2 ⟨(Real.lt_log_iff_exp_lt h0).2 h.1, (Real.log_lt_iff_lt_exp h0).2 h.2⟩

/-- The part of the plane between the circles goes to places of points of the closure. -/
theorem IsPlaneMap.mapsTo (h : IsPlaneMap m δ G) : MapsTo G (cutPlane m) (planeDomain m) := by
  rintro ξ ⟨h1, h2, h3⟩
  have h4 := h.norm_mem_Ioo h2 h3
  exact mem_planeDomain_of_notMem h.pos (norm_pos_iff.1 ((exp_pos _).trans h4.1))
    ((abs_log_norm_lt h4).trans (lt_mul_of_one_lt_left h.pos (by norm_num))) fun h5 => h1.not_ge
        ((h.core ξ).2 h5)

/-- The part of the plane between the circles is open. -/
theorem isOpen_cutPlane : IsOpen (cutPlane m) :=
  (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm
    continuous_const).inter (isOpen_lt continuous_const (continuous_id.add continuous_const).norm))

/-- **Off the two tori the map is a local diffeomorphism** and preserves orientation. -/
theorem cutMap_spec (h : IsPlaneMap m δ G)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ho : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ cutTori T m) :
    IsLocalDiffeomorphAt (N := (hopfClosure o hw).Y) (𝓡 3) (𝓡 3) ∞ (cutMap T m G) y ∧
      (Manifold.sphereOrientation 3).PreservesAt (hopfClosure o hw).orientation
        (cutMap T m G) y := by
  rcases exists_of_notMem_cutTori hy with ⟨a, w, h1, rfl⟩ | ⟨p, ξ, h1, rfl⟩ |
    ⟨p, ξ, h1, rfl⟩ | h1
  · refine (isSolidChart_tubePoint hT).of_eventually_eq
      ((isSolidChart_unitPoint.neg.comp_of_hasDerivAt (V := univ)
        (fun z => (hasDerivAt_id z).const_mul (rexp m : ℂ)) (fun _ => by simp)
        (mapsTo_univ _ _)).inl (o := o) (hw := hw)) isOpen_univ (mem_univ w) ?_ a
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with v hv p
    exact cutMap_tubePoint h.pos G p hv
  · refine (isSolidChart_meridianPoint hT).of_eventually_eq
      (((isSolidChart_unitPoint'.comp_of_hasDerivAt (V := univ)
        (fun z => (((hasDerivAt_id z).add_const 1).const_mul (rexp m : ℂ)).neg) (fun _ => by simp)
        (mapsTo_univ _ _)).mono (subset_univ _)).inl (o := o) (hw := hw)) isOpen_compl_singleton
      (norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) (h.norm_mem_Ioo_of_lt h1.le).1)) ?_ p
    filter_upwards [(isOpen_lt (continuous_id.add continuous_const).norm continuous_const).mem_nhds
      h1] with ζ (hζ : ‖ζ + 1‖ < _) p
    exact cutMap_of_norm_add_one_lt h p hζ
  · refine ((isSolidChart_meridianPoint hT).mono ?_).of_eventually_eq
      (((isSolidChart_closurePlanePoint hT ho h).comp (V := cutPlane m)
        (fun z _ => G.contMDiff.contDiff.contDiffAt) (fun z _ => h.det_pos z) h.mapsTo).inr
          (hw := hw)) ?_ h1 ?_ p
    · exact fun z hz => norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) hz.1)
    · exact isOpen_cutPlane
    · filter_upwards [isOpen_cutPlane.mem_nhds h1] with ζ hζ p
      exact cutMap_of_mem_cutPlane G p hζ
  · obtain ⟨h2, h3⟩ := outerPoint_spec ho (mem_exteriorInterior_of_notMem h1)
    have h4 : Sum.inr ∘ outerPoint T =ᶠ[𝓝 y] cutMap T m G :=
      (eventually_cutMap_eq h h1).mono fun z hz => hz.symm
    have h5 : IsLocalDiffeomorphAt (M := Closed T) (N := (hopfClosure o hw).Y) (𝓡 3) (𝓡 3) ∞
      Sum.inr (outerPoint T y) := isLocalDiffeomorphAt_inr _
    have h6 : o.PreservesAt (hopfClosure o hw).orientation Sum.inr (outerPoint T y) :=
      Manifold.Orientation.preserves_inr _ _ _
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (IsLocalDiffeomorphAt.comp _ _ h2 h5)
      h4, (h6.comp h3 (h5.contMDiffAt.mdifferentiableAt (by simp))
        (h2.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq h4⟩

end FurtherProofs.SingularDetection
