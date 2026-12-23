/-
A second class of the trace of a two-handle on a rational homology sphere.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Handle
import Canon.Lemmas.NegativeDefiniteFilling.BordismSquare
import Canon.Lemmas.NegativeDefiniteFilling.RelativeRestriction
import Canon.Lemmas.SingularCohomology.Connecting
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.SphereFactor

/-!
# The class of a two-handle

The trace of a two-handle is covered by the open handle and the complement of its cocore, and an
angle retracts their intersection on a circle.  In the second set this circle is homotopic to the
attaching circle, on which every rational class of degree one of a rational homology sphere
vanishes, so the angle connects to a class of degree two which is not zero.

## Main results

* `FloerTheory.NegativeDefinite.exists_relativeClass_ne_zero`: the class relative to the boundary.
* `FloerTheory.NegativeDefinite.nonneg_of_forall_mul_square_nonpos`: the sign of the framing of a
  negative definite trace.
-/

open Set Metric Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite

open TraceSquare

/-- The plane as the complex line. -/
abbrev planeOfComplex : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

theorem norm_smul_planeOfComplex {r : ℝ} (hr : 0 ≤ r) (u : Circle) :
    ‖r • planeOfComplex (u : ℂ)‖ = r := by
  rw [norm_smul, planeOfComplex.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

theorem continuous_planeOfComplex : Continuous fun u : Circle => planeOfComplex (u : ℂ) :=
  planeOfComplex.continuous.comp continuous_subtype_val

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The complement of the cocore of the handle. -/
abbrev cocoreCompl (h : Plane × Plane → W.carrier) : Set W.carrier :=
  (h '' ({0} ×ˢ closedBall 0 1))ᶜ

theorem cocore_subset_openHandle : ({0} ×ˢ closedBall 0 1 : Set (Plane × Plane)) ⊆ openHandle :=
  prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos)) subset_rfl

/-- The circle of radius `r` in the core disc misses the cocore. -/
theorem mem_cocoreCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (u : Circle) :
    h (r • planeOfComplex (u : ℂ), 0) ∈ cocoreCompl h := fun ⟨q, hq, hqh⟩ => by
  have hq' := hS.2.2.1 (openHandle_subset (cocore_subset_openHandle hq))
    (show (r • planeOfComplex (u : ℂ), (0 : Plane)) ∈ fullHandle from
      ⟨mem_closedBall_zero_iff.2 ((norm_smul_planeOfComplex hr.le u).le.trans hr1),
        mem_closedBall_self zero_le_one⟩) hqh
  have h1 := norm_smul_planeOfComplex hr.le u
  rw [show r • planeOfComplex (u : ℂ) = 0 from (congrArg Prod.fst hq').symm.trans hq.1,
    norm_zero] at h1
  exact hr.ne h1

/-- The open handle is contractible. -/
theorem contractibleSpace_handle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : ContractibleSpace ↥(range (handleMap hS)) := by
  have hconv : Convex ℝ openHandle := (convex_ball (0 : Plane) 1).prod (convex_closedBall 0 1)
  have : ContractibleSpace ↥openHandle :=
    hconv.contractibleSpace ⟨0, mem_ball_self one_pos, mem_closedBall_self zero_le_one⟩
  exact (isOpenEmbedding_handle hS).isEmbedding.toHomeomorph.symm.contractibleSpace

/-- The complement of the cocore is open. -/
theorem isOpen_cocoreCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : IsOpen (cocoreCompl h) :=
  ((isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (hS.2.1.mono (cocore_subset_openHandle.trans openHandle_subset))).isClosed.isOpen_compl

/-- The open handle and the complement of the cocore cover the trace. -/
theorem union_cocoreCompl (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : range (handleMap hS) ∪ cocoreCompl h = univ := by
  refine eq_univ_iff_forall.2 fun x => (em (x ∈ range c)).elim (fun hx => Or.inr ?_) fun hx => ?_
  · rintro ⟨q, hq, rfl⟩
    exact handle_notMem_range hS (cocore_subset_openHandle hq) hx
  · obtain ⟨q, hq, rfl⟩ := (image_openHandle hS).superset hx
    exact Or.inl ⟨⟨q, hq⟩, rfl⟩

/-- An angle retracts the open handle less the cocore on the circle of radius one half. -/
theorem exists_angle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ (ρ : C(↥(range (handleMap hS) ∩ cocoreCompl h), Circle))
      (l : C(Circle, ↥(range (handleMap hS) ∩ cocoreCompl h))),
      ρ.comp l = ContinuousMap.id Circle ∧
        ∀ u, (l u : W.carrier) = h ((1 / 2 : ℝ) • planeOfComplex (u : ℂ), 0) := by
  let e := (isOpenEmbedding_handle hS).isEmbedding.toHomeomorph
  have hne : ∀ q : ↥(range (handleMap hS) ∩ cocoreCompl h), (e.symm ⟨q, q.2.1⟩).1.1 ≠ 0 :=
    fun q h0 => q.2.2 ⟨(e.symm ⟨q, q.2.1⟩).1, ⟨h0, (e.symm ⟨q, q.2.1⟩).2.2⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨q, q.2.1⟩)⟩
  have hx : Continuous fun q : ↥(range (handleMap hS) ∩ cocoreCompl h) =>
      (e.symm ⟨q, q.2.1⟩).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  let f : C(↥(range (handleMap hS) ∩ cocoreCompl h), Circle) :=
    ⟨fun q => ⟨planeOfComplex.symm (‖(e.symm ⟨q, q.2.1⟩).1.1‖⁻¹ • (e.symm ⟨q, q.2.1⟩).1.1),
      mem_sphere_zero_iff_norm.2 (by
        rw [planeOfComplex.symm.norm_map, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q))])⟩,
      Continuous.subtype_mk (planeOfComplex.symm.continuous.comp
        ((hx.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne q)).smul hx)) _⟩
  have hmem : ∀ u : Circle, ((1 / 2 : ℝ) • planeOfComplex (u : ℂ), (0 : Plane)) ∈ openHandle :=
    fun u => ⟨mem_ball_zero_iff.2 (by rw [norm_smul_planeOfComplex (by norm_num) u]; norm_num),
      mem_closedBall_self zero_le_one⟩
  let l : C(Circle, ↥(range (handleMap hS) ∩ cocoreCompl h)) :=
    ⟨fun u => ⟨(e ⟨_, hmem u⟩ : W.carrier), (e ⟨_, hmem u⟩).2,
        mem_cocoreCompl hS (by norm_num) (by norm_num) u⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (e.continuous.comp
        (Continuous.subtype_mk ((continuous_planeOfComplex.const_smul (1 / 2 : ℝ)).prodMk
          continuous_const) _))) _⟩
  refine ⟨f, l, ?_, fun u => rfl⟩
  ext u
  have he : (e.symm ⟨l u, (l u).2.1⟩).1.1 = (1 / 2 : ℝ) • planeOfComplex (u : ℂ) :=
    congrArg (fun q : ↥openHandle => q.1.1) (e.symm_apply_apply ⟨_, hmem u⟩)
  show planeOfComplex.symm (‖(e.symm ⟨l u, (l u).2.1⟩).1.1‖⁻¹ • (e.symm ⟨l u, (l u).2.1⟩).1.1) = u
  rw [he, norm_smul_planeOfComplex (by norm_num) u, smul_smul, inv_mul_cancel₀ (by norm_num),
    one_smul, planeOfComplex.symm_apply_apply]

/-- Off the cocore the circle of radius one half is homotopic to the attaching circle. -/
theorem exists_homotopic_attaching (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {m : C(Circle, ↥(cocoreCompl h))}
    (hm : ∀ u, (m u : W.carrier) = h ((1 / 2 : ℝ) • planeOfComplex (u : ℂ), 0)) :
    ∃ (j : C(Circle, M.carrier)) (i : C(M.carrier, ↥(cocoreCompl h))), m.Homotopic (i.comp j) := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  have hScont : Continuous S.toFun :=
    (hF.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).congr
      hFS
  let j : C(Circle, M.carrier) :=
    ⟨fun u => S.toFun (⟨planeOfComplex (u : ℂ), mem_sphere_zero_iff_norm.2
        ((planeOfComplex.norm_map _).trans (Circle.norm_coe u))⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
      hScont.comp ((continuous_planeOfComplex.subtype_mk _).prodMk continuous_const)⟩
  let i : C(M.carrier, ↥(cocoreCompl h)) :=
    ⟨fun x => ⟨c (x, 1), fun ⟨q, hq, hqx⟩ =>
      handle_notMem_range hS (cocore_subset_openHandle hq) ⟨_, hqx.symm⟩⟩,
      Continuous.subtype_mk (hS.1.continuous.comp (continuous_id.prodMk continuous_const)) _⟩
  have hr : ∀ s : unitInterval, 0 < (1 + (s : ℝ)) / 2 ∧ (1 + (s : ℝ)) / 2 ≤ 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hscale : Continuous fun p : unitInterval × Circle =>
      (((1 + (p.1 : ℝ)) / 2) • planeOfComplex (p.2 : ℂ), (0 : Plane)) :=
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2).smul
      (continuous_planeOfComplex.comp continuous_snd)).prodMk continuous_const
  let H : C(unitInterval × Circle, ↥(cocoreCompl h)) :=
    ⟨fun p => ⟨h (((1 + (p.1 : ℝ)) / 2) • planeOfComplex (p.2 : ℂ), 0),
        mem_cocoreCompl hS (hr p.1).1 (hr p.1).2 p.2⟩,
      Continuous.subtype_mk (hS.2.1.comp_continuous hscale fun p =>
        ⟨mem_closedBall_zero_iff.2
          ((norm_smul_planeOfComplex (hr p.1).1.le p.2).le.trans (hr p.1).2),
          mem_closedBall_self zero_le_one⟩) _⟩
  refine ⟨j, i, ⟨⟨H, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩⟩
  · show h (((1 + ((0 : unitInterval) : ℝ)) / 2) • planeOfComplex (u : ℂ), 0) = _
    rw [hm, Set.Icc.coe_zero, add_zero]
  · show h (((1 + ((1 : unitInterval) : ℝ)) / 2) • planeOfComplex (u : ℂ), 0) = c (j u, 1)
    rw [Set.Icc.coe_one, add_self_div_two, one_smul]
    exact apply_attach hS ⟨planeOfComplex (u : ℂ), mem_sphere_zero_iff_norm.2
      ((planeOfComplex.norm_map _).trans (Circle.norm_coe u))⟩
      ⟨0, mem_closedBall_self zero_le_one⟩

/-- The trace of a two-handle on a rational homology sphere has a rational class of degree two
which is not zero. -/
theorem exists_class_ne_zero (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃ γ : singularCohomologyB ℚ W.carrier ℚ (1 + 1), γ ≠ 0 := by
  obtain ⟨ρ, l, hρl, hl⟩ := exists_angle hS
  obtain ⟨γ, hγ⟩ := IsMayerVietorisLift.exists_left (isOpenEmbedding_handle hS).isOpen_range
    (isOpen_cocoreCompl hS) (union_cocoreCompl hS)
    (singularCohomologyB.map ℚ ℚ 1 ρ ((singularCohomologyOneCircle ℚ ℚ).symm 1))
  refine ⟨γ, fun h0 => ?_⟩
  subst h0
  obtain ⟨α, β, hαβ⟩ := hγ.exists_of_eq_zero
  obtain ⟨j, i, hH⟩ := exists_homotopic_attaching hS
    (m := (inclusionMap inter_subset_right).comp l) hl
  have := contractibleSpace_handle hS
  have := subsingleton_singularCohomology_one ℚ ↥(range (handleMap hS)) ℚ
  have := hM.subsingleton_singularCohomologyB_one
  have key := congrArg (singularCohomologyB.map ℚ ℚ 1 l) hαβ
  rw [map_add, singularCohomologyB.map_map, singularCohomologyB.map_map,
    singularCohomologyB.map_map, hρl, singularCohomologyB.map_id, LinearMap.id_apply,
    Subsingleton.elim α 0, map_zero, zero_add, singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hH,
    ← singularCohomologyB.map_map, Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 i β) 0,
    map_zero, eq_comm, LinearEquiv.map_eq_zero_iff] at key
  exact one_ne_zero key

/-- **The class of a two-handle.**  The trace of a two-handle between rational homology spheres
has a rational class of degree two relative to its boundary which is not zero. -/
theorem exists_relativeClass_ne_zero (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) :
    ∃ a : relativeCohomology ℚ W.carrier ℚ ((𝓡∂ 4).boundary W.carrier) 2, a ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_class_ne_zero hS hM
  obtain ⟨a, ha⟩ := (FloerAnalysis.isRelativeRestrictionBijective_bordism W hM hN).2 γ
  exact ⟨a, fun h0 => hγ (by rw [← ha, h0, map_zero])⟩

/-- **The sign of the framing.**  A number whose products with the squares of a negative definite
trace between rational homology spheres are not positive is not negative. -/
theorem nonneg_of_forall_mul_square_nonpos (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hneg : FloerAnalysis.IsNegativeDefinite W.orientation) {a : ℚ}
    (hsq : ∀ (x : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) (q : ℚ),
      FloerAnalysis.IsCupSquare W.orientation x q → a * q ≤ 0) :
    0 ≤ a := by
  obtain ⟨x, hx⟩ := exists_relativeClass_ne_zero hS hM hN
  obtain ⟨z, hz⟩ := hneg.1
  obtain ⟨q, hq, -⟩ := FloerAnalysis.existsUnique_isCupSquare
    (FloerAnalysis.isRelativeRestrictionBijective_bordism W hM hN) hz
    (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id W.carrier) (mapsTo_empty _ _) x)
  exact nonneg_of_mul_nonpos_left (hsq _ q hq) (hneg.2 x hx q hq)

end FloerTheory.NegativeDefinite
