/-
The orientation of the lifts of the tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.FurtherNotions.UnorderedGluing.FlagClass

/-!
# The lifts of the tetrahedra reverse orientation

A tetrahedron whose numbering reverses the orientation of the manifold at its barycentre lifts to
hyperbolic space with local degree minus one everywhere.

## Main results

* `FurtherNotions.UnorderedGluing.IsLifted.carries_liftCoord`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree CuspChains
  SingularSubdivision Hyperbolic Hyperbolic.CoordinateModels TuraevViro TuraevViro.GluedTetrahedra
  TuraevViro.IdealDeveloping DoubleModels
open scoped Manifold

namespace FurtherNotions.UnorderedGluing

/-- The coordinates `(x, y, t)` in terms of `(x, y, log t)` preserve orientation. -/
theorem carries_coordinates_logChart (u : E3) :
    Carries stdClass stdClass (fun x => (logChart x).coordinates) u := by
  have h0 : ∀ x : E3, (logChart x).coordinates 0 = x 0 := fun x => by
    simp [UpperHalfSpace.coordinates, logChart]
  have h1 : ∀ x : E3, (logChart x).coordinates 1 = x 1 := fun x => by
    simp [UpperHalfSpace.coordinates, logChart]
  have h2 : ∀ x : E3, (logChart x).coordinates 2 = Real.exp (x 2) := fun x => by
    simp [UpperHalfSpace.coordinates, logChart]
  have hc : Continuous fun x => (logChart x).coordinates :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact (by fun_prop : Continuous fun x : E3 => x 0).congr fun x => (h0 x).symm
      · exact (by fun_prop : Continuous fun x : E3 => x 1).congr fun x => (h1 x).symm
      · exact (by fun_prop : Continuous fun x : E3 => Real.exp (x 2)).congr fun x => (h2 x).symm)
  refine carries_stdClass isOpen_univ hc.continuousOn (fun x _ y _ h => ?_) trivial
    (isOrientationPreservingAt_of_segment one_pos hc.continuousOn fun t ht w hw h => hw.2 ?_)
  · have e : ∀ i : Fin 3, (logChart x).coordinates i = (logChart y).coordinates i := fun i =>
      congrArg (fun v : E3 => v i) h
    ext i
    fin_cases i
    · exact (h0 x).symm.trans ((e 0).trans (h0 y))
    · exact (h1 x).symm.trans ((e 1).trans (h1 y))
    · exact Real.exp_injective ((h2 x).symm.trans ((e 2).trans (h2 y)))
  · have e : ∀ i : Fin 3, (1 - t) * ((logChart w).coordinates i - (logChart u).coordinates i) +
        t * (w i - u i) = 0 := fun i => congrArg (fun v : E3 => v i) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    rw [h0, h0] at e0
    rw [h1, h1] at e1
    rw [h2, h2] at e2
    have f0 : w 0 = u 0 := by linarith
    have f1 : w 1 = u 1 := by linarith
    have f2 : w 2 = u 2 := by
      rcases lt_trichotomy (w 2) (u 2) with hlt | heq | hlt
      · have := Real.exp_lt_exp.2 hlt
        nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.2 hlt.le),
          mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 this.le)]
      · exact heq
      · have := Real.exp_lt_exp.2 hlt
        nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.2 hlt.le),
          mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 this.le)]
    ext i
    fin_cases i
    exacts [f0, f1, f2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
  {hI : ∀ t a, T.ideal t a} {str : OpenTruncated → Hyperbolic.UpperHalfSpace}

/-- A local homeomorphism of space into hyperbolic space whose projection has a local sign. -/
theorem carries_of_hasLocalSign {S : CompleteStructure M} (hS : S.IsPositive o) {U : Set E3}
    (hU : IsOpen U) {F : E3 → Hyperbolic.UpperHalfSpace} (hF : ContinuousOn F U)
    (hi : InjOn (fun w => S.proj (F w)) U) {u : E3} (hu : u ∈ U)
    (h : o.HasLocalSign (fun w => S.proj (F w)) u (-1)) :
    Carries stdClass (-stdClass) (fun w => (F w).coordinates) u := by
  set φ : E3 → M := fun x => S.proj (logChart x)
  have hφ : Continuous φ :=
    S.proj_isQuotientCoveringMap.continuous.comp logChartHomeomorph.continuous
  set G : E3 → E3 := fun w => logChartHomeomorph.symm (F w)
  have hG : ∀ w, logChart (G w) = F w := fun w => logChartHomeomorph.apply_symm_apply _
  have hGc : ContinuousOn G U := logChartHomeomorph.symm.continuous.comp_continuousOn hF
  have hGi : InjOn G U := fun a ha b hb e => hi ha hb (by
    show S.proj (F a) = S.proj (F b)
    rw [← hG a, ← hG b, e])
  have hφG : φ ∘ G = fun w => S.proj (F w) := funext fun w => congrArg S.proj (hG w)
  have hφ1 : o.HasLocalSign φ (G u) 1 := by
    refine Manifold.Orientation.HasLocalSign.comp_differentiable (f := id) continuousAt_id
      BoundarylessManifold.isInteriorPoint (mdifferentiableAt_of_euclidean_preservesAt (hS _)) ?_
      (hS _) (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ E3) _ (by simp))
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
    filter_upwards [hφ.continuousAt.preimage_mem_nhds (x := G u)
      (extChartAt_source_mem_nhds (I := 𝓡 3) _)] with w hw
    exact (continuousAt_extChartAt' hw).comp hφ.continuousAt
  have hrev : IsOrientationPreservingAt (reflect 3 ∘ G) u := by
    refine (FiniteTypeFoundations.isOrientationPreservingAt_or_reflect hU hGc hGi hu).resolve_left
      fun hT => ?_
    have h1 := hφ1.comp_isOrientationPreservingAt hT
    rw [hφG] at h1
    exact absurd (h1.unique hU (S.proj_isQuotientCoveringMap.continuous.comp_continuousOn hF) hi hu
      h) (by norm_num)
  exact ((carries_stdClass_neg hU hGc hGi hu hrev).comp
    (carries_coordinates_logChart (G u)).neg).congr
    (Filter.Eventually.of_forall fun w => congrArg UpperHalfSpace.coordinates (hG w))

/-- The weights of the barycentre. -/
theorem bary_barycentre (k : Fin 4) :
    Hyperbolic.bary (WithLp.toLp 2 fun _ => 1 / 4 : E3) k = 1 / 4 := by
  refine Fin.cases ?_ (fun i => rfl) k
  simp [Hyperbolic.bary]
  norm_num

/-- **The lifts of the tetrahedra have degree minus one** when the tetrahedra are numbered against
the orientation of the manifold. -/
theorem carries_liftCoord {S : CompleteStructure M} (hS : S.IsPositive o)
    {e : InteriorSpace T ≃ₜ M} {t : T.Tet} (hc : Continuous str)
    (hp : ∀ x, S.proj (str x) = e (interiorPoint hI t x))
    (ho : ∃ g : E3 → M, (∀ (y : E3) (x : truncatedTetrahedron (T.ideal t))
        (hx : T.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, T.cuspTorus h)ᶜ),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = e ⟨_, hx⟩) ∧
      o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) (-1)) {u : E3}
    (hu : u ∈ Hyperbolic.openSimplex) :
    Carries stdClass (-stdClass) (liftCoord str) u := by
  classical
  obtain ⟨g, hg, hs⟩ := ho
  let F : E3 → Hyperbolic.UpperHalfSpace := fun w => if hw : w ∈ Hyperbolic.openSimplex then
    str (toOpen (simplexRetract w) (simplexRetract_ne_one hw))
    else Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have hF : ∀ w (hw : w ∈ Hyperbolic.openSimplex),
      F w = str (toOpen (simplexRetract w) (simplexRetract_ne_one hw)) := fun w hw => dif_pos hw
  have hFc : ContinuousOn F Hyperbolic.openSimplex := by
    refine continuousOn_iff_continuous_domRestrict.2 ((hc.comp (continuous_toOpen.comp
      ((simplexRetract.continuous.comp continuous_subtype_val).subtype_mk
        fun w => simplexRetract_ne_one w.2))).congr fun w => ?_)
    exact (hF w.1 w.2).symm
  have hFi : InjOn (fun w => S.proj (F w)) Hyperbolic.openSimplex := fun w hw w' hw' h => by
    dsimp only at h
    rw [hF w hw, hF w' hw', hp, hp] at h
    obtain ⟨-, h⟩ := eq_of_interiorPoint_eq hI
      (fun a => toOpen_pos _ (simplexRetract_pos' hw a).ne') (e.injective h)
    by_contra hne
    exact mapsTo_simplexRetract hw' hne (toOpen_injective _ _ h)
  have hmem : (WithLp.toLp 2 fun _ => 1 / 4 : E3) ∈ Hyperbolic.openSimplex :=
    mem_openSimplex_iff.2 fun k => by rw [bary_barycentre]; norm_num
  have hsF : o.HasLocalSign (fun w => S.proj (F w)) (WithLp.toLp 2 fun _ => 1 / 4) (-1) := by
    refine hs.congr ?_
    have hb : ∀ᶠ w : E3 in 𝓝 (WithLp.toLp 2 fun _ => 1 / 4), ∀ k, Hyperbolic.bary w k < 1 / 2 := by
      refine Filter.eventually_all.2 fun k => ?_
      have hk : Continuous fun w : E3 => Hyperbolic.bary w k := by
        refine Fin.cases ?_ (fun i => ?_) k
        · show Continuous fun w : E3 => 1 - ∑ i, w i
          fun_prop
        · show Continuous fun w : E3 => w i
          fun_prop
      exact hk.continuousAt.eventually (gt_mem_nhds (by
        show Hyperbolic.bary (WithLp.toLp 2 fun _ => 1 / 4 : E3) k < 1 / 2
        rw [bary_barycentre]
        norm_num))
    filter_upwards [hb, isOpen_openSimplex.mem_nhds hmem] with w hw hw'
    rw [hF w hw', hp]
    refine hg w (toTruncated t _) (spacePoint_notMem hI t _) fun i => ?_
    show FurtherTheory.slide _ (simplexRetract w : Fin 4 → ℝ) i.succ = w i
    rw [FurtherTheory.slide_of_le fun j => by
      rw [simplexRetract_eq_bary hw']
      exact (hw j).le, simplexRetract_eq_bary hw']
    rfl
  refine (carries_of_hasLocalSign hS isOpen_openSimplex hFc hFi hu
    (hsF.of_isPreconnected (by norm_num) isOpen_openSimplex
      (S.proj_isQuotientCoveringMap.continuous.comp_continuousOn hFc) hFi
      convex_openSimplex.isPreconnected subset_rfl hmem hu)).congr ?_
  filter_upwards [isOpen_openSimplex.mem_nhds hu] with w hw
  rw [hF w hw, liftCoord_apply _ hw]

end FurtherNotions.UnorderedGluing
