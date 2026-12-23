/-
Instanton homology of the quotient of the three-torus by a half turn.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.OtherFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Copy
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.ParallelForm
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Descent
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ParallelForm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detects
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusSlice

/-!
# Instanton homology of the slice

The quotient of the flat three-torus by a half turn, with a flat bundle, needs no perturbation.  All
generators have the same degree, since there is a parallel one-form.  So the differential is zero.

## Main definition

* `FurtherProofs.SkeinTriangle.torusFloer`: the slice with data of its instanton homology.

## Main results

* `FurtherProofs.SkeinTriangle.isOddTorus_torusSlice`: the bundle is odd over some tori.
* `FurtherProofs.SkeinTriangle.degree_torusFloer`: all generators have the same degree.
* `FurtherProofs.SkeinTriangle.differential_torusFloer`: the differential is zero.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonKnot Orbifold OrbifoldSpace

instance : ConnectedSpace torusSlice.Slice :=
  have : ConnectedSpace (FlatTorus 3) :=
    FlatTorus.proj_surjective.connectedSpace FlatTorus.continuous_proj
  surjective_torusFold.connectedSpace contMDiff_torusFold.continuous

/-- The bundle of the slice over the torus is that of the holonomy. -/
private theorem exists_isCovered_torusSlice : ∃ U : FlatTorus 3 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, U x (p * q) = U x p * U x q) ∧
      isHolonomy_torusHolonomy.bundle.IsCovered
        torusSlice.bundle.onCover.toMetricBundle (.refl (FlatTorus 3)) U := by
  let _ := torusInvolution.mulAction
  refine ⟨fun y => (signTurn (isFiniteQuotient_torusFold.base y) 1).symm, fun _ p q =>
    signTurn_map_mul _ 1 p q, InstantonKnot.MetricBundle.isCovered_of_forall fun φ z _ hφ => ?_⟩
  exact (IsFiniteQuotient.IsAction.isSmoothAt_coverBundle (hU := isAction_torusHolonomy)).1 hφ

/-- The bundle has a frame over Euclidean space. -/
theorem exists_isFrameAlong_torusSlice :
    ∃ V, torusSlice.bundle.onCover.IsFrameAlong FlatTorus.proj V := by
  obtain ⟨U, hU, hc⟩ := exists_isCovered_torusSlice
  exact ⟨_, isHolonomy_torusHolonomy.isFrameAlong.of_isCovered (FlatTorus.contMDiff_proj ∞)
    (fun _ => mem_univ _) hU hc⟩

/-- **The bundle is odd** over the tori in the first two directions. -/
theorem isOddTorus_torusSlice (x : FlatTorus 3) :
    torusSlice.bundle.onCover.IsOddTorus fun z => FlatTorus.proj
      (z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1) + x := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
  obtain ⟨U, hU, hc⟩ := exists_isCovered_torusSlice
  exact (isOddTorus_torusHolonomy y).of_isCovered (fun _ => mem_univ _) contMDiff_id.contMDiffOn hU
    hc

/-- **Flat connections over the torus** are non-degenerate. -/
theorem isRegular_onCover_torusSlice : torusSlice.onCover.term.IsRegular := by
  have h (N : Orbifold.SliceDatum (𝓡 3)) [CompactSpace (Cover (𝓡 3) N.Slice)]
      (h : (0 : InstantonKnot.SliceTerm N.bundle.onCover).IsRegular) : N.onCover.term.IsRegular := h
  exact h _ (MetricFrame.IsTorusFlow.isRegular (T := torusSlice.frame.cover)
    (F := torusSlice.bundle.onCover) (isTorusFlow_flatTorus (d := 3) 0 1) (isParallel_flatTorus 3)
    isIsometry_torusSlice rfl rfl isOddTorus_torusSlice)

/-- The flat connections of the slice are non-degenerate. -/
private theorem isRegular_torusSlice : torusSlice.term.IsRegular :=
  Orbifold.SliceDatum.isRegular_of_onCover rfl isRegular_onCover_torusSlice

/-- Solutions over the cylinder are regular. -/
private theorem isRegularTo_torusSlice
    (K : Set (Unit × (ℝ × torusSlice.Slice → PropertyP.FormSpace))) (d : ℤ) :
    torusSlice.perturbation.problem.IsRegularTo K d := by
  obtain ⟨s, m, hs, -⟩ := exists_isInvolution_torusSlice
  have : ConnectedSpace (Cover (𝓡 3) torusSlice.Slice) :=
    FlatTorus.proj_surjective.connectedSpace FlatTorus.continuous_proj
  exact Orbifold.SliceDatum.isRegularTo_of_isFlat hs
    (isIsometry_torusSlice.isFlat rfl (isParallel_flatTorus 3).isFlat).cylinder rfl K d

/-- There is a parallel one-form on the slice. -/
private theorem exists_unitForm_torusSlice : ∃ v : torusSlice.UnitForm, v.IsSmooth ∧
    (Orbifold.MetricBundle.trivial torusSlice.frame ℝ).forms.gradient v.toFun = 0 := by
  obtain ⟨s, m, hs, hm⟩ := exists_isInvolution_torusSlice
  obtain ⟨w, hw, h0, h1⟩ := hs.exists_parallelForm isIsometry_torusSlice rfl rfl
    (isParallel_flatTorus 3) (torusInvolution.contMDiff.mdifferentiable (by simp)) hm
    mfderiv_torusTurn
  obtain ⟨v, rfl⟩ := Orbifold.SliceDatum.exists_unitForm_of_isSmooth hw h1
  exact ⟨v, hw, h0⟩

private theorem form_torusSlice (k : torusSlice.frame.cover.Index) (i : Fin 3)
    (y : Cover (𝓡 3) torusSlice.Slice) : torusSlice.bundle.onCover.form k i y = 0 := by
  let _ := torusInvolution.mulAction
  show ∑ j, (IsFiniteQuotient.spin isIsometry_torusTurn (isFiniteQuotient_torusFold.base y) y *
    (IsFiniteQuotient.spin isIsometry_torusTurn k.2 y).transpose) i j •
      isHolonomy_torusHolonomy.bundle.form k.1 j (isFiniteQuotient_torusFold.move k.2⁻¹ y) = 0
  exact Finset.sum_eq_zero fun _ _ => smul_zero _

/-- The connection of the slice is flat. -/
private theorem isCritical_torusSlice : torusSlice.term.IsCritical 0 :=
  ⟨Orbifold.QuaternionBundle.isConnection_zero, fun i x => (congrArg (· + (0 : ℍ[ℝ]))
    (InstantonKnot.QuaternionBundle.curvature_zero_of_form_eq_zero form_torusSlice (i + 1) (i + 2)
      (lift x))).trans (add_zero 0)⟩

/-- The fixed points of the half turn have codimension two. -/
theorem isSlight_torusSlice :
    IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) torusSlice.Slice))ᶜ := by
  have h1 {x : FlatTorus 3} (hx : x ∉ (regular : Set (Cover (𝓡 3) torusSlice.Slice))) :
      torusTurn x = x := by
    by_contra h
    refine hx fun g hg => (Int.units_eq_one_or g).resolve_right fun h1 => h ?_
    subst h1
    exact hg
  refine ⟨isOpen_regular.isClosed_compl, dimH_image_add_two_le (by simp) fun x _ => ?_⟩
  refine ⟨univ, Filter.univ_mem, univ, ⋃ m : ℤ × ℤ, range fun t : ℝ => !₂[t, m.1 / 2, m.2 / 2],
    FlatTorus.proj, isOpen_univ, subset_univ _, (FlatTorus.contMDiff_proj 1).contMDiffOn, ?_, ?_⟩
  · rintro y ⟨-, hy⟩
    obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective y
    obtain ⟨⟨m, hm⟩, n, hn⟩ := torusTurn_proj_eq_iff.1 (h1 hy)
    refine ⟨z, mem_iUnion.2 ⟨(m, n), z 0, ?_⟩, rfl⟩
    ext i
    fin_cases i <;> simp [← hm, ← hn]
  · rw [dimH_iUnion, ENNReal.iSup_add]
    refine iSup_le fun m => ?_
    have h2 : ContDiff ℝ 1 fun t : ℝ => !₂[t, (m.1 : ℝ) / 2, m.2 / 2] := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact contDiff_id
      · exact contDiff_const
      · exact contDiff_const
    refine (add_le_add_left h2.dimH_range_le 2).trans ?_
    rw [finrank_self, finrank_euclideanSpace_fin]
    norm_num

private theorem exists_detects : ∃ 𝓣 : Set (Orbifold.SliceTerm torusSlice.bundle), 𝓣.Countable ∧
    (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧ Orbifold.SliceTerm.Detects 𝓣 := by
  obtain ⟨𝓣, h1, h2, h3⟩ := Orbifold.SliceDatum.exists_keeps_detectsAt isSlight_torusSlice
    (Γ := Empty) (u := fun g => g.elim) (c := fun g => g.elim) (fun g => g.elim) fun g => g.elim
  exact ⟨𝓣, h1, fun S hS => (h2 S hS).1, fun a ha h0 => h3 a ha h0 fun g => g.elim⟩

private theorem exists_isClock (s : torusSlice.CriticalClass) :
    ∃ S : Orbifold.SliceTerm torusSlice.bundle, S.IsSmoothTerm ∧ torusSlice.IsClock S s := by
  have := torusSlice.term.finite_criticalClass isRegular_torusSlice
  obtain ⟨U, o, e, hU, hV⟩ := exists_trivialization isSlight_torusSlice
    fun _ : Unit => torusSlice.bundle
  obtain ⟨V⟩ := hV ()
  obtain ⟨D, ε, hε, hD⟩ := (V.isWide hU).exists_eval_separating s.out.2.1 (fun f hf hr h1 =>
    isRegular_torusSlice.eq_zero_of_covForm s.out.2 ⟨hf, .of_compactSpace _, hr⟩ h1)
    (Γ := (fun t : torusSlice.CriticalClass => t.out.1) '' {s}ᶜ) (toFinite _) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t.out.2.1, fun h1 => ht ?_⟩
      rw [mem_singleton_iff, ← Quotient.out_eq s, ← Quotient.out_eq t]
      exact (Quotient.sound h1).symm)
  obtain ⟨S, ⟨hS, -⟩, hSD⟩ := V.exists_sliceTerm D
  refine ⟨S, hS, ε, hε, fun A hA => ⟨fun h1 => ?_, fun t ht h1 => ?_⟩⟩ <;>
    obtain ⟨u, hu, h2⟩ := h1.exists_gaugeTransform (Quotient.out_eq _) <;>
    rw [← S.function_gaugeTransform hA hu, hSD _ (hA.gaugeTransform hu)]
  · exact (hD _ (hA.gaugeTransform hu)).1 h2
  · exact (hD _ (hA.gaugeTransform hu)).2 _ ⟨t, ht, rfl⟩ h2

private theorem exists_floerSlice : ∃ M : Orbifold.FloerSlice, torusSlice = M.datum := by
  obtain ⟨v, hv, -⟩ := exists_unitForm_torusSlice
  have h : (0 : Orbifold.SliceTerm torusSlice.bundle).IsSmoothTerm :=
    Orbifold.SliceTerm.isSmoothTerm_ofField .zero
  obtain ⟨M, hM⟩ := Orbifold.SliceDatum.exists_floerSlice_of_isRegularTo
    IsInvolutive.isLocallyDouble h isRegular_torusSlice (fun _ => isRegularTo_torusSlice _ 2)
    exists_detects exists_isClock hv
  exact ⟨M, (congrArg Sigma.fst hM).symm⟩

/-- **The slice with data of its instanton homology.** -/
def torusFloer : Orbifold.FloerSlice :=
  exists_floerSlice.choose.copy torusSlice exists_floerSlice.choose_spec

instance : Nonempty torusFloer.Generator := ⟨⟦⟨0, isCritical_torusSlice⟩⟧⟩

/-- **All generators have the same degree.** -/
theorem degree_torusFloer (s t : torusFloer.Generator) :
    torusFloer.degree s = torusFloer.degree t := by
  obtain ⟨v, hv, h0⟩ := exists_unitForm_torusSlice
  exact Orbifold.SliceDatum.degree_eq (N := torusSlice) rfl torusFloer.isRegular hv h0
    torusFloer.hasParity_cylinder s t

/-- **The differential is zero.** -/
theorem differential_torusFloer : torusFloer.differential = 0 := by
  obtain ⟨v, hv, h0⟩ := exists_unitForm_torusSlice
  exact Orbifold.FloerSlice.differential_eq_zero (N := torusFloer) rfl hv h0

end FurtherProofs.SkeinTriangle
