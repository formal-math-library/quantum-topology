/-
The half turn of the sphere which exchanges its poles, and the glueing at the exchanged poles.
-/
import Canon.Bordism.ModularFunctor
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Exchange
import Canon.Lemmas.Surface.StandardSphereRotation

/-!
# The half turn of the sphere marked at its poles

The sphere marked at its two poles is glued there to the torus.  Followed by the half turn which
exchanges the poles, the collapse of the torus exhibits it as the glueing at the exchanged pair of
points, by the inverse glueing map.  A modular functor gives these two glueings of the torus
different components, as soon as some label is not its own dual: the glueing map alone does not
say how the two orders of the points are to be compared.

## Main results

* `FurtherNotions.HalfTurn.exists_turnedGlueing`: the glueing at the exchanged poles.
* `FurtherNotions.HalfTurn.exists_glueIso_ne_zero`: its components.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus
open ModularFunctor (LabelSet)
open Manifold hiding Orientation
open scoped Manifold ContDiff

namespace FurtherNotions.HalfTurn

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The half turn of the sphere about the first axis. -/
def turn : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 where
  toEquiv := sphereEquiv (Surface.rotAxis Real.pi)
  contMDiff_toFun := (contMDiff_sphereEquiv (n := 2) (Surface.rotAxis Real.pi)).of_le le_top
  contMDiff_invFun := (contMDiff_sphereEquiv (n := 2) (Surface.rotAxis Real.pi).symm).of_le le_top

/-- The half turn preserves the orientation of the sphere. -/
theorem preserves_turn : (sphereOrientation 2).Preserves (sphereOrientation 2) turn :=
  (preserves_sphereEquiv_iff 2 (Surface.rotAxis Real.pi)).2 (Surface.det_rotAxis_pos Real.pi)

/-- The half turn carries the coordinates at the north pole to those at the south pole. -/
theorem turn_northChart (w : EuclideanSpace ℝ (Fin 2)) : turn (northChart w) = southChart w := by
  refine Subtype.ext ?_
  change Surface.rotAxis Real.pi (northChart w).1 = (southChart w).1
  rw [Surface.rotAxis_apply]
  ext i
  fin_cases i <;> simp [northChart, southChart] <;> ring

/-- The half turn carries the coordinates at the south pole to those at the north pole. -/
theorem turn_southChart (w : EuclideanSpace ℝ (Fin 2)) : turn (southChart w) = northChart w := by
  refine Subtype.ext ?_
  change Surface.rotAxis Real.pi (southChart w).1 = (northChart w).1
  rw [Surface.rotAxis_apply]
  ext i
  fin_cases i <;> simp [northChart, southChart] <;> ring

/-- The half turn carries the north pole to the south pole. -/
theorem turn_north : turn north = south := by
  rw [← northChart_zero, turn_northChart, southChart_zero]

/-- The half turn carries the south pole to the north pole. -/
theorem turn_south : turn south = north := by
  rw [← southChart_zero, turn_southChart, northChart_zero]

/-- The differential of the half turn carries the frame at the north pole to the other frame. -/
theorem mfderiv_turn_north (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) turn north (northFrame v) = southFrame v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) northChart 0 :=
    contMDiff_northChart.mdifferentiable (by simp) 0
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) turn (northChart 0) :=
    turn.contMDiff.mdifferentiable (by simp) _
  have h3 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) h2 h1
  rw [show turn ∘ northChart = southChart from funext turn_northChart] at h3
  rw [southFrame_apply, northFrame_apply, h3, northChart_zero]
  rfl

/-- The differential of the half turn carries the frame at the south pole to the other frame. -/
theorem mfderiv_turn_south (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) turn south (southFrame v) = northFrame v := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) southChart 0 :=
    contMDiff_southChart.mdifferentiable (by simp) 0
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) turn (southChart 0) :=
    turn.contMDiff.mdifferentiable (by simp) _
  have h3 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) h2 h1
  rw [show turn ∘ southChart = northChart from funext turn_southChart] at h3
  rw [northFrame_apply, southFrame_apply, h3, southChart_zero]
  rfl

/-- Linear maps of rays compose. -/
theorem rayMap_rayMap {A B C : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : ∀ v, A (B v) = C v) (r : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    Module.Ray.map A (Module.Ray.map B r) = Module.Ray.map C r := by
  induction r using Module.Ray.ind with
  | h v hv =>
    simp only [Module.Ray.map_apply, h]

/-- The sphere marked at its two poles. -/
abbrev poleSphere : MarkedSurface :=
  markedPoleSphere 0 ∅ fun _ => planeRay 0

/-- The torus without marked points. -/
abbrev torus : MarkedSurface :=
  markedTorusWith ∅ fun _ => planeRay 0

/-- The north pole as a marked point. -/
abbrev northMark : poleSphere.points :=
  northPoint 0 ∅ fun _ => planeRay 0

/-- The south pole as a marked point. -/
abbrev southMark : poleSphere.points :=
  southPoint 0 ∅ fun _ => planeRay 0

/-- The marked points are the two poles. -/
theorem eq_north_or_south (p : poleSphere.points) : p = northMark ∨ p = southMark := by
  obtain ⟨p, hp⟩ := p
  rcases mem_poles.1 (((mem_points_markedPoleSphere 0 ∅ _).1 hp).resolve_right
    (Finset.notMem_empty _)) with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

/-- The half turn as a diffeomorphism of the marked sphere. -/
def markedTurn : Morphism.MarkedDiffeo poleSphere poleSphere :=
  ⟨turn, preserves_turn, by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rcases eq_north_or_south ⟨y, hy⟩ with h | h
      · rw [show y = north from congrArg Subtype.val h]
        exact turn_north ▸ southMark.2
      · rw [show y = south from congrArg Subtype.val h]
        exact turn_south ▸ northMark.2
    · rcases eq_north_or_south ⟨x, hx⟩ with h | h
      · exact ⟨south, southMark.2, turn_south.trans (congrArg Subtype.val h).symm⟩
      · exact ⟨north, northMark.2, turn_north.trans (congrArg Subtype.val h).symm⟩, by
    have hr : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hx : x ∈ poleSphere.points),
        (x = north → (poleSphere.ray ⟨x, hx⟩ : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) =
          Module.Ray.map northFrame (planeRay 0)) ∧
        (x = south → (poleSphere.ray ⟨x, hx⟩ : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) =
          Module.Ray.map southFrame (planeRay 0)) := fun x hx =>
      ⟨by rintro rfl; exact ray_northPoint 0 ∅ _, by rintro rfl; exact ray_southPoint 0 ∅ _⟩
    intro p hp
    rcases eq_north_or_south p with rfl | rfl
    · refine ((hr _ hp).2 turn_north).trans ?_
      refine Eq.trans ?_ (congrArg _ ((hr _ northMark.2).1 rfl).symm)
      exact (rayMap_rayMap mfderiv_turn_north _).symm
    · refine ((hr _ hp).1 turn_south).trans ?_
      refine Eq.trans ?_ (congrArg _ ((hr _ southMark.2).2 rfl).symm)
      exact (rayMap_rayMap mfderiv_turn_south _).symm⟩

/-- The torus as the glueing of the sphere at its two poles. -/
def glueing : poleSphere.Glueing northMark southMark poleGlueingMap torus :=
  torusGlueing 0 ∅ _ ∅ _ rfl (fun y => by simp) fun y hy => absurd hy (by simp)

/-- The height of the turned sphere, on the space in which the poles are one point. -/
def turnedRetract : C(Pinch south north, FlatTorus 2) where
  toFun := Quotient.lift (fun x => heightMap (turn x)) (by
    rintro x y (h | h | h)
    · rw [h]
    · rw [h.1, h.2, turn_north, turn_south]
      exact heightMap_north_eq_south
    · rw [h.1, h.2, turn_north, turn_south]
      exact heightMap_north_eq_south.symm)
  continuous_toFun := (continuous_heightMap.comp turn.continuous).quotient_lift _

/-- Two half turns are the identity. -/
theorem turn_turn (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :
    turn (turn x) = x := by
  refine Subtype.ext ?_
  change Surface.rotAxis Real.pi (Surface.rotAxis Real.pi x.1) = x.1
  rw [Surface.rotAxis_apply, Surface.rotAxis_apply]
  ext i
  fin_cases i <;> simp

/-- The seam, read from the rays at the south pole. -/
def turnedSeam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : FlatTorus 2 :=
  seam (Module.Ray.map (southFrame.symm.trans northFrame) u)

/-- The collapse followed by the half turn. -/
def turnedCollapse (y : FlatTorus 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  turn (collapse y)

/-- The seam is the same circle. -/
theorem range_turnedSeam : Set.range turnedSeam = Set.range seam :=
  (Module.Ray.map (southFrame.symm.trans northFrame)).surjective.range_comp seam

/-- The turned collapse sends the seam to the south pole. -/
theorem turnedCollapse_turnedSeam (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    turnedCollapse (turnedSeam u) = south :=
  (congrArg turn (collapse_seam _)).trans turn_north

/-- The turned collapse is a bijection off the seam. -/
theorem bijOn_turnedCollapse :
    Set.BijOn turnedCollapse (Set.range turnedSeam)ᶜ {south, north}ᶜ := by
  rw [range_turnedSeam]
  refine Set.BijOn.comp (g := turn) (t := {north, south}ᶜ) (Set.BijOn.mk ?_ turn.injective.injOn
    fun x hx => ⟨turn x, ?_, turn_turn x⟩) bijOn_collapse_compl_range_seam
  · rintro x hx (h | h)
    · exact hx (Or.inl (turn.injective (h.trans turn_north.symm)))
    · exact hx (Or.inr (turn.injective (h.trans turn_south.symm)))
  · rintro (h | h)
    · exact hx (Or.inl ((turn_turn x).symm.trans ((congrArg turn h).trans turn_north)))
    · exact hx (Or.inr ((turn_turn x).symm.trans ((congrArg turn h).trans turn_south)))

/-- The turned collapse is smooth off the seam. -/
theorem contMDiffOn_turnedCollapse :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ turnedCollapse (Set.range turnedSeam)ᶜ := by
  rw [range_turnedSeam]
  exact turn.contMDiff.comp_contMDiffOn contMDiffOn_collapse_compl_range_seam

/-- The turned collapse preserves the orientation off the seam. -/
theorem preservesAt_turnedCollapse {y : FlatTorus 2} (hy : y ∉ Set.range turnedSeam) :
    (FlatTorus.orientation 2).PreservesAt (sphereOrientation 2) turnedCollapse y := by
  rw [range_turnedSeam] at hy
  have h : MDifferentiableAt (𝓡 2) (𝓡 2) collapse y :=
    (glueing.contMDiffAt_collapse hy).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp (preserves_turn _)
    (preservesAt_collapse_of_notMem_range_seam hy) (turn.contMDiff.mdifferentiable (by simp) _) h

/-- No point off the seam is sent to a pole. -/
theorem turnedCollapse_notMem_poles {y : FlatTorus 2} (hy : y ∉ Set.range turnedSeam) :
    turnedCollapse y ∉ poles := fun h =>
  bijOn_turnedCollapse.mapsTo hy ((mem_poles.1 h).symm)

/-- Polar coordinates across the seam, for the inverse glueing map. -/
theorem exists_polar_turnedCollapse
    {c' : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) → Module.RaySpace (EuclideanSpace ℝ (Fin 2))}
    (hc : Function.LeftInverse c' poleGlueingMap) :
    ∃ (P Q : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (A B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Ψ : ℝ × ℝ → FlatTorus 2) (ε : ℝ), 0 < ε ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = south ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = north ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, c' (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    (∀ θ, Ψ (0, θ) = turnedSeam (Module.Ray.map A (planeRay θ))) ∧
    (∀ r θ, 0 < r → r < ε → turnedCollapse (Ψ (r, θ)) = P (polar r θ)) ∧
    ∀ r θ, -ε < r → r < 0 → turnedCollapse (Ψ (r, θ)) = Q (polar (-r) (-θ)) := by
  refine ⟨southChart, northChart, southFrame, northFrame, polarTorus, 1, one_pos,
    contMDiff_southChart, southChart_zero, southFrame_apply, contMDiff_northChart,
    northChart_zero, northFrame_apply, fun θ => ?_,
    fun θ => isLocalDiffeomorphAt_polarTorus (0, θ), fun θ => ?_, fun r θ hr _ => ?_,
    fun r θ _ hr => ?_⟩
  · have h := hc (Module.Ray.map northFrame (planeRay (-θ)))
    rwa [poleGlueingMap_planeRay, neg_neg] at h
  · refine (seam_rayMap_planeRay θ).symm.trans (congrArg seam ?_)
    exact (rayMap_rayMap (fun v => by simp) _).symm
  · rw [turnedCollapse, collapse_polarTorus_of_pos hr θ, ← northChart_polar r θ, turn_northChart]
  · rw [turnedCollapse, collapse_polarTorus_of_neg hr θ, ← southChart_polar (-r) θ,
      turn_southChart]

/-- The turned collapse is continuous when the two poles are made one point. -/
theorem continuous_pinchMap_turnedCollapse :
    Continuous fun y => pinchMap south north (turnedCollapse y) :=
  continuous_comp_collapse (f := fun x => pinchMap south north (turn x))
    ((map_continuous (pinchMap south north)).comp turn.continuous)
    (by rw [turn_north, turn_south]; exact pinchMap_left_eq_right south north)

/-- The induced Lagrangian subgroup is the same. -/
theorem map_comap_turned (g : C(FlatTorus 2, Pinch south north))
    (hg : ∀ y, g y = pinchMap south north (turnedCollapse y))
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1)) :
    Submodule.map (AlgebraicTopology.singularCohomologyB.map ℤ ℤ 1 g)
        (Submodule.comap (AlgebraicTopology.singularCohomologyB.map ℤ ℤ 1
          (pinchMap south north)) L) =
      Submodule.span ℤ {FlatTorus.windingClassOne ℤ} := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have h1 : Submodule.comap (AlgebraicTopology.singularCohomologyB.map ℤ ℤ 1
      (pinchMap south north)) L = ⊤ :=
    eq_top_iff.2 fun b _ => by
      rw [Submodule.mem_comap,
        Subsingleton.elim (AlgebraicTopology.singularCohomologyB.map ℤ ℤ 1 _ b) 0]
      exact Submodule.zero_mem _
  rw [h1, Submodule.map_top]
  refine range_map_eq_span_windingClassOne g turnedRetract (fun s => ?_) fun z => ?_
  · rw [hg, hg, turnedCollapse, turnedCollapse, collapse_proj, collapse_proj,
      sphPt_of_fst_eq_zero (by simp), sphPt_of_fst_eq_zero (by simp)]
  · rw [hg]
    exact (congrArg heightMap (turn_turn _)).trans (heightMap_collapse_proj z)

/-- **The torus as the glueing at the exchanged poles**: followed by the half turn, the collapse
exhibits the torus as the glueing at the exchanged pair of points, by the inverse glueing map. -/
theorem exists_turnedGlueing : ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2) (southMark :
      poleSphere.surface.carrier)) → Module.RaySpace (TangentSpace (𝓡 2) (northMark :
        poleSphere.surface.carrier))) (G' : poleSphere.Glueing southMark northMark c' torus),
    Function.LeftInverse c' poleGlueingMap ∧ ∀ y, G'.collapse y = turn (collapse y) := by
  obtain ⟨c', hc', hl, -⟩ := exists_inverse_isGlueingMap glueing.isGlueingMap
  exact ⟨c', {
    isGlueingMap := hc'
    seam := turnedSeam
    collapse := turnedCollapse
    injective_seam := injective_seam.comp (Module.Ray.map _).injective
    collapse_seam := turnedCollapse_turnedSeam
    bijOn_collapse := bijOn_turnedCollapse
    contMDiffOn_collapse := contMDiffOn_turnedCollapse
    preservesAt_collapse := fun _ hy => preservesAt_turnedCollapse hy
    exists_polar := exists_polar_turnedCollapse hl
    continuous_pinch := continuous_pinchMap_turnedCollapse
    mem_points_iff := fun y => ⟨fun hy => absurd hy (Finset.notMem_empty _), fun hy =>
      absurd (((mem_points_markedPoleSphere 0 ∅ _).1 hy.2).resolve_right (Finset.notMem_empty _))
        (turnedCollapse_notMem_poles hy.1)⟩
    ray_eq := fun y => absurd y.2 (Finset.notMem_empty _)
    lagrangian_eq := (map_comap_turned _ (fun _ => rfl) _).symm }, hl, fun _ => rfl⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- **The half turn moves the components**: for a label `μ` which is not its own dual, some vector
of the torus has a component with `μ` for the first glueing, but none with `μ̂` for the turned
one. -/
theorem exists_glueIso_ne_zero (V : BordismB.ModularFunctor Λ) {μ : Λ}
    (hμ : LabelSet.dual μ ≠ μ) :
    ∃ (c' : Module.RaySpace (TangentSpace (𝓡 2) (southMark : poleSphere.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (northMark : poleSphere.surface.carrier)))
      (G' : poleSphere.Glueing southMark northMark c' torus) (l : torus.points → Λ)
      (x : V.obj (Labeled.mk torus l)), Function.LeftInverse c' poleGlueingMap ∧
        V.glueIso glueing l x μ ≠ 0 ∧ V.glueIso G' l x (LabelSet.dual μ) = 0 := by
  classical
  obtain ⟨c', G', hc, hG⟩ := exists_turnedGlueing
  let l : torus.points → Λ := fun _ => LabelSet.one
  have hdim : Module.finrank ℂ (V.obj (Labeled.mk poleSphere (glueing.label l μ))) = 1 :=
    (V.finrank_sphere_two poleSphere.points poleSphere.ray (glueing.label l μ) northMark southMark
      (fun h => north_ne_south (congrArg Subtype.val h)) eq_north_or_south).1 (by
        rw [glueing.label_left, glueing.label_right, LabelSet.dual_dual])
  obtain ⟨v, hv⟩ : ∃ v : V.obj (Labeled.mk poleSphere (glueing.label l μ)), v ≠ 0 := by
    by_contra! h
    have : Subsingleton (V.obj (Labeled.mk poleSphere (glueing.label l μ))) :=
      ⟨fun a b => (h a).trans (h b).symm⟩
    rw [Module.finrank_zero_of_subsingleton] at hdim
    exact zero_ne_one hdim
  let f : ∀ ν, Labeled.mk poleSphere (glueing.label l ν) ⟶ Labeled.mk poleSphere (G'.label l ν) :=
    fun ν => ⟨⟨Quot.mk _ markedTurn, 0⟩, Morphism.preservesLabels_of_mk markedTurn rfl fun p => by
      rcases eq_north_or_south p with rfl | rfl
      · exact (congrArg (G'.label l ν) (Subtype.ext turn_north)).trans
          ((G'.label_left l ν).trans (glueing.label_left l ν).symm)
      · exact (congrArg (G'.label l ν) (Subtype.ext turn_south)).trans
          ((G'.label_right l ν).trans (glueing.label_right l ν).symm)⟩
  let x : V.obj (Labeled.mk torus l) := (V.glueIso glueing l).symm (DirectSum.of _ μ v)
  have hx : V.glueIso glueing l x = DirectSum.of _ μ v := LinearEquiv.apply_symm_apply _ _
  refine ⟨c', G', l, x, hc, ?_, ?_⟩
  · rwa [hx, DirectSum.of_eq_same]
  · have h := V.glueIso_map glueing G' l l (CategoryTheory.CategoryStruct.id _) f
      (fun ν => ⟨rfl, markedTurn, ⟨_, Morphism.isMarkedDiffeo_refl torus⟩, rfl, rfl, turn_north,
        turn_south, fun y _ => hG y⟩) x (LabelSet.dual μ)
    rw [hx, DirectSum.of_eq_of_ne _ _ _ hμ, map_zero, V.map_id] at h
    exact h

end FurtherNotions.HalfTurn

end
