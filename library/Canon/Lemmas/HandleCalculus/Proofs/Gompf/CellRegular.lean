/-
Maps of closed four-manifolds made regular over cells.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ConePush
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SmoothHomotopy

/-!
# Maps made regular over cells

A smooth map to a four-manifold is regular over a cell if its normal coordinate, in the tube of the
cell, is a submersion at the points over the cell.  A map which is standard over the boundaries of
finitely many cells is made regular over the cells by a small change near their interiors.

## Main results

* `Manifold.exists_regularValue_of_isOpen`: Sard's theorem on an open set.
* `HandleCalculus.Gompf.exists_contMDiff_eventuallyEq`: smooth maps with given germs.
* `HandleCalculus.Gompf.exists_regular_cells`: regular over finitely many cells.
-/

open Set Function Filter Topology Module Metric MeasureTheory
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Sard's theorem** on an open set of interior points of a manifold. -/
theorem exists_regularValue_of_isOpen [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [FiniteDimensional ℝ V] {U : Set M} (hU : IsOpen U)
    (hi : ∀ x ∈ U, I.IsInteriorPoint x) {u : M → V} (hu : ContMDiffOn I 𝓘(ℝ, V) ∞ u U) {W : Set V}
    (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ v ∈ W, ∀ x ∈ U, u x = v → Surjective (mfderiv I 𝓘(ℝ, V) u x) := by
  borelize V
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_of_sigmaCompact
    (f := fun x : M => (chartAt H x).source) fun x => chart_source_mem_nhds H x
  let D : M → Set E := fun x₀ =>
    interior (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' U
  let C : M → Set V := fun x₀ => (u ∘ (extChartAt I x₀).symm) ''
    {z | z ∈ D x₀ ∧ ¬ Surjective (fderiv ℝ (u ∘ (extChartAt I x₀).symm) z)}
  have hnull : (Measure.addHaar (G := V)) (⋃ x₀ ∈ s, C x₀) = 0 :=
    (measure_biUnion_null_iff hs).2 fun x₀ _ =>
      FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero _
        (r := finrank ℝ E + 1) (by omega) (by omega)
        (((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
          isOpen_interior hU)
        ((contMDiffOn_iff_contDiffOn.1 (hu.comp ((contMDiffOn_extChartAt_symm x₀).mono
          fun z hz => interior_subset hz.1) fun z hz => hz.2)).of_le (by exact_mod_cast le_top))
  obtain ⟨v, hvW, hv⟩ : ∃ v ∈ W, v ∉ ⋃ x₀ ∈ s, C x₀ := by
    by_contra! h
    exact (hW.measure_pos _ hne).ne' (measure_mono_null h hnull)
  refine ⟨v, hvW, fun x hxU hx w => ?_⟩
  obtain ⟨x₀, hx₀, hxs⟩ := mem_iUnion₂.1 (hcov ▸ mem_univ x : x ∈ ⋃ x ∈ s, (chartAt H x).source)
  have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hxs).1 (hi x hxU)
  have hleft : (extChartAt I x₀).symm (extChartAt I x₀ x) = x := (extChartAt I x₀).left_inv hx'
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz)).mdifferentiableAt (by simp)
  have hsur : Surjective (fderiv ℝ (u ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)) := by
    by_contra h
    exact hv (mem_iUnion₂.2 ⟨x₀, hx₀, _, ⟨⟨hz, by rwa [mem_preimage, hleft]⟩, h⟩,
      (congrArg u hleft).trans hx⟩)
  obtain ⟨a, ha⟩ := hsur w
  have hux : MDifferentiableAt I 𝓘(ℝ, V) u ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    rw [hleft]
    exact (hu.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ hux hsymm, hleft] at ha
  exact ⟨_, ha⟩

/-- The differential of a product with a function that vanishes at the point. -/
theorem hasMFDerivAt_smul_of_eq_zero {c : M → ℝ} {u : M → V} {y : M}
    (hc : MDifferentiableAt I 𝓘(ℝ, ℝ) c y) (hu : MDifferentiableAt I 𝓘(ℝ, V) u y) (h0 : u y = 0) :
    HasMFDerivAt I 𝓘(ℝ, V) (fun z => c z • u z) y
      (c y • (mfderiv I 𝓘(ℝ, V) u y : TangentSpace I y →L[ℝ] V)) := by
  have hΦ : HasFDerivAt (fun p : ℝ × V => p.1 • p.2)
      (c y • ContinuousLinearMap.snd ℝ ℝ V + (ContinuousLinearMap.fst ℝ ℝ V).smulRight (u y))
      (c y, u y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (c y, u y))).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (c y, u y)))
  have hp : HasMFDerivAt I 𝓘(ℝ, ℝ × V) (fun z => (c z, u z)) y
      ((mfderiv I 𝓘(ℝ) c y).prod (mfderiv I 𝓘(ℝ, V) u y)) :=
    ⟨hc.continuousAt.prodMk hu.continuousAt, hc.hasMFDerivAt.2.prodMk hu.hasMFDerivAt.2⟩
  refine (hΦ.hasMFDerivAt.comp y hp).congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
  show c y • id (α := V) (mfderiv I 𝓘(ℝ, V) u y v) + id (α := ℝ) (mfderiv I 𝓘(ℝ) c y v) • u y = _
  rw [h0, smul_zero, add_zero]
  rfl

end Manifold

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ} {φ : CellModel k l → N.carrier}

/-- A map whose values are close to those of `f` has its graph in a given neighbourhood of that of
`f`. -/
theorem exists_isOpen_forall_mem (f : C(M.carrier, N.carrier)) {P : Set (M.carrier × N.carrier)}
    (hP : IsOpen P) (hfP : ∀ y, (y, f y) ∈ P) :
    ∃ O : Set (N.carrier × N.carrier), IsOpen O ∧ (∀ q, (q, q) ∈ O) ∧
      ∀ y q, (f y, q) ∈ O → (y, q) ∈ P := by
  refine ⟨((fun p : M.carrier × N.carrier => (f p.1, p.2)) '' Pᶜ)ᶜ,
    (hP.isClosed_compl.isCompact.image (by fun_prop)).isClosed.isOpen_compl,
    fun q ⟨p, hp, he⟩ => ?_, fun y q h => by_contra fun hn => h ⟨(y, q), hn, rfl⟩⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  exact hp (show (p.1, p.2) ∈ P from (h2.trans h1.symm : p.2 = f p.1) ▸ hfP p.1)

/-- A map with the same germs over a set is standard over it if the first one is so. -/
theorem IsStandardOver.of_eventuallyEq {f g : M.carrier → N.carrier} {B : Set N.carrier}
    (hf : IsStandardOver f B) (h : ∀ y, f y ∈ B ∨ g y ∈ B → g =ᶠ[𝓝 y] f) : IsStandardOver g B :=
  fun q hq => (hf q hq).congr (fun y hy => h y (.inl (hy ▸ hq)))
    fun y hy => (h y (.inr (hy ▸ hq))).eq_of_nhds ▸ hy

/-- **A map is made smooth.**  A map which is smooth near the part over a closed set is homotopic to
a smooth map with the same germs there, the graph of which is in a given neighbourhood of its
graph. -/
theorem exists_contMDiff_eventuallyEq {f : C(M.carrier, N.carrier)} {B : Set N.carrier}
    (hB : IsClosed B) (hf : ∀ y, f y ∈ B → ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z)
    {P : Set (M.carrier × N.carrier)} (hP : IsOpen P) (hfP : ∀ y, (y, f y) ∈ P) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧
      (∀ y, (y, g y) ∈ P) ∧ ∀ y, f y ∈ B ∨ g y ∈ B → g =ᶠ[𝓝 y] f := by
  set U : Set M.carrier := {y | ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z} with hU
  have hUo : IsOpen U := isOpen_setOfPred_eventually_nhds
  obtain ⟨V, hV, hBV, hVU⟩ := normal_exists_closure_subset (hB.preimage f.continuous) hUo hf
  obtain ⟨O, hO, hOd, hOP⟩ := exists_isOpen_forall_mem f
    (hP.inter (hV.isClosed_compl.prod hB).isOpen_compl)
    fun y => ⟨hfP y, fun h => h.1 (hBV h.2)⟩
  let e := Manifold.OverEuclidean.diffeomorph 4 N.carrier ∞
  have hes := e.symm.continuous
  let f' : C(M.carrier, Manifold.OverEuclidean 4 N.carrier) :=
    ⟨e ∘ f, e.continuous.comp f.continuous⟩
  obtain ⟨g, F, hg, hgO⟩ := Manifold.exists_contMDiff_homotopy (I := 𝓡∂ 4) (n := 4) f'
    (O := (fun p => (e.symm p.1, e.symm p.2)) ⁻¹' O) (hO.preimage (by fun_prop))
    (fun q => hOd (e.symm q)) (S := closure V) (U := U) isClosed_closure (hUo.mem_nhdsSet.2 hVU)
    fun y hy => (e.contMDiff.contMDiffAt.comp y
      (show ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y from hy.self_of_nhds)).contMDiffWithinAt
  have hgO' : ∀ y, (f y, e.symm (g y)) ∈ O := fun y => by
    have h1 := hgO (1, y)
    rw [F.apply_one, mem_preimage] at h1
    exact (e.symm_apply_apply (f y)) ▸ h1
  have hgV : ∀ y ∈ V, (fun y => e.symm (g y)) =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [hV.mem_nhds hy] with z hz
    have h1 := F.eq_fst 1 (subset_closure hz)
    rw [F.apply_one] at h1
    rw [h1]
    exact e.symm_apply_apply (f z)
  refine ⟨⟨fun y => e.symm (g y), hes.comp g.continuous⟩, ?_, e.symm.contMDiff.comp hg,
    fun y => (hOP y _ (hgO' y)).1, fun y hy => hgV y ?_⟩
  · have h1 := (ContinuousMap.Homotopic.refl (⟨e.symm, hes⟩ :
      C(Manifold.OverEuclidean 4 N.carrier, N.carrier))).comp ⟨F.toHomotopy⟩
    rwa [show (⟨e.symm, hes⟩ : C(Manifold.OverEuclidean 4 N.carrier, N.carrier)).comp f' = f from
      ContinuousMap.ext fun y => e.symm_apply_apply (f y)] at h1
  · exact hy.elim (fun h => hBV h) fun h =>
      by_contra fun hn => (hOP y _ (hgO' y)).2 ⟨hn, h⟩

/-- **A map is made regular over a part of a cell.**  A smooth map is homotopic to a smooth map
with its graph in a given neighbourhood of that of the first one, which agrees with it outside an
open part `U` of the tube of a cell, and is regular over the cell wherever this holds before or the
compact set `K ⊆ U` is concerned. -/
theorem IsCellTube.exists_regular (hφ : IsCellTube N φ) {f : C(M.carrier, N.carrier)}
    (hf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f) {K U : Set (CellModel k l)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {P' : Set (M.carrier × N.carrier)} (hP' : IsOpen P')
    (hfP : ∀ y, (y, f y) ∈ P') :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧
      (∀ y, (y, g y) ∈ P') ∧ (∀ y, g =ᶠ[𝓝 y] f ∨ f y ∈ φ '' U ∧ g y ∈ φ '' U) ∧
      ∀ y, g y ∈ φ '' {p | p.2 = 0} →
        (g y = f y → f y ∉ φ '' K →
          Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) y)) →
        Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (g y)).2) y) := by
  obtain ⟨O, hO, hOd, hOP⟩ := exists_isOpen_forall_mem f hP' hfP
  have hinv := leftInverse_invFun hφ.injective
  have hφs := hφ.isLocalDiffeomorph.contMDiff
  set P : M.carrier → CellModel k l := fun y => invFun φ (f y) with hP
  have hφP : ∀ y, f y ∈ range φ → φ (P y) = f y := fun y hy => invFun_eq hy
  have hR : IsOpen (f ⁻¹' range φ) := hφ.isOpen_range.preimage f.continuous
  have hPs : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞ P y := fun y hy =>
    hφ.contMDiffAt_invFun_comp (hf y) hy
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK hU hKU
  -- a cut-off function
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    ((𝓡 k).prod (𝓡 l)) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 hKC)
  have hρC : ∀ p ∉ C, ρ p = 0 := fun p hp =>
    hρ0.self_of_nhdsSet p fun h => hp (interior_subset h)
  -- small vectors
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ v : EuclideanSpace ℝ (Fin l), ‖v‖ < ε → ∀ p ∈ C,
      (φ p, φ (p.1, p.2 - v)) ∈ O ∧ (p.1, p.2 - v) ∈ U := by
    have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin l)), ∀ p ∈ C,
        (φ p, φ (p.1, p.2 - v)) ∈ O ∧ (p.1, p.2 - v) ∈ U := by
      refine hC.eventually_forall_of_forall_eventually fun p hp => ?_
      have h2 : Continuous fun z : EuclideanSpace ℝ (Fin l) × CellModel k l =>
          (φ z.2, φ (z.2.1, z.2.2 - z.1)) :=
        (hφs.continuous.comp continuous_snd).prodMk (hφs.continuous.comp (by fun_prop))
      have h3 : Continuous fun z : EuclideanSpace ℝ (Fin l) × CellModel k l =>
          (z.2.1, z.2.2 - z.1) := by fun_prop
      exact (h2.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hOd _))).and
        (h3.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hCU hp)))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun v hv => h2 (by simpa using hv)⟩
  -- a regular value
  set c : M.carrier → ℝ := fun y => ρ (P y) ^ 2 with hc
  have hρs : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fun y => ρ (P y)) y := fun y hy =>
    (ContMDiffMap.contMDiff ρ).contMDiffAt.comp y (hPs y hy)
  have hcs : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ c y := fun y hy => (hρs y hy).pow 2
  have hws : ∀ y, f y ∈ range φ → ContMDiffAt (𝓡∂ 4) (𝓡 l) ∞ (fun y => (P y).2) y := fun y hy =>
    contMDiffAt_snd.comp y (hPs y hy)
  have hU₁ : IsOpen (f ⁻¹' range φ ∩ c ⁻¹' {0}ᶜ) := ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hcs y hy).continuousAt.continuousWithinAt) hR isOpen_compl_singleton
  obtain ⟨v, hv, hvr⟩ := Manifold.exists_regularValue_of_isOpen (I := 𝓡∂ 4) hU₁
    (fun y _ => BoundarylessManifold.isInteriorPoint) (u := fun y => (c y)⁻¹ • (P y).2)
    (fun y hy => (((hcs y hy.1).inv₀ hy.2).smul (hws y hy.1)).contMDiffWithinAt)
    (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin l))) (ε := ε)) ⟨0, mem_ball_self hε⟩
  -- the homotopy
  let Q : unitInterval × M.carrier → CellModel k l := fun p =>
    ((P p.2).1, (P p.2).2 - ((p.1 : ℝ) * c p.2) • v)
  have hA : IsClosed (f ⁻¹' (φ '' C)) := (hC.image hφs.continuous).isClosed.preimage f.continuous
  have hPc : ContinuousOn (fun p : unitInterval × M.carrier => P p.2) {p | f p.2 ∈ range φ} :=
    hφ.continuousOn_invFun.comp (by fun_prop) fun p hp => hp
  have hcA : ∀ y, f y ∈ range φ → f y ∉ φ '' C → c y = 0 := fun y hy hyC => by
    simp only [hc, hρC (P y) fun h => hyC ⟨_, h, hφP y hy⟩, zero_pow two_ne_zero]
  obtain ⟨g, F, hF, hFA⟩ := hφ.exists_homotopy f hA (fun y ⟨p, _, hp⟩ => ⟨p, hp⟩) (Q := Q)
    (hPc.fst.prodMk (hPc.snd.sub (((continuous_subtype_val.comp continuous_fst).continuousOn.mul
      (((ContMDiffMap.contMDiff ρ).continuous.comp_continuousOn hPc).pow 2)).smul
        continuousOn_const)))
    (fun y hy => by simp [Q, hφP y hy]) fun t y hyA hy => by simp [Q, hcA y hy hyA, hφP y hy]
  have hg : ∀ y, g y = F (1, y) := fun y => (F.apply_one y).symm
  have hgA : ∀ y, f y ∉ φ '' C → g =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [hA.isOpen_compl.mem_nhds hy] with z hz
    rw [hg, hFA 1 z hz]
  have hgQ : ∀ y, f y ∈ range φ → g y = φ ((P y).1, (P y).2 - c y • v) := fun y hy => by
    rw [hg, hF 1 y hy]
    simp [Q]
  have hcv : ∀ y, ‖c y • v‖ < ε := fun y => by
    have h1 := hρ (P y)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg v) (pow_le_one₀ h1.1 h1.2)).trans_lt
      (mem_ball_zero_iff.1 hv)
  have hgC : ∀ y, f y ∈ φ '' C → (f y, g y) ∈ O ∧ f y ∈ φ '' U ∧ g y ∈ φ '' U := by
    rintro y ⟨p, hp, hpy⟩
    have h1 : P y = p := by simp only [hP, ← hpy, hinv p]
    have h2 := hεC _ (hcv y) p hp
    rw [hgQ y ⟨p, hpy⟩, h1, ← hpy]
    exact ⟨h2.1, ⟨p, hCU hp, rfl⟩, _, h2.2, rfl⟩
  refine ⟨g, ⟨F⟩, fun y => ?_, fun y => hOP y _ ?_, fun y => ?_, ?_⟩
  · by_cases hy : f y ∈ range φ
    · have h1 : ContMDiffAt (𝓡∂ 4) ((𝓡 k).prod (𝓡 l)) ∞
          (fun y => ((P y).1, (P y).2 - c y • v)) y :=
        (contMDiffAt_fst.comp y (hPs y hy)).prodMk
          ((hws y hy).sub ((hcs y hy).smul contMDiffAt_const))
      exact (hφs.contMDiffAt.comp y h1).congr_of_eventuallyEq
        (eventually_of_mem (hR.mem_nhds hy) hgQ)
    · exact (hf y).congr_of_eventuallyEq (hgA y fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩)
  · by_cases hy : f y ∈ φ '' C
    · exact (hgC y hy).1
    · rw [(hgA y hy).eq_of_nhds]
      exact hOd _
  · by_cases hy : f y ∈ φ '' C
    · exact .inr (hgC y hy).2
    · exact .inl (hgA y hy)
  · rintro y ⟨p, hp, hpy⟩ h
    have hy : f y ∈ range φ := by_contra fun hn =>
      hn ((hgA y fun ⟨q, _, hq⟩ => hn ⟨q, hq⟩).eq_of_nhds ▸ ⟨p, hpy⟩)
    have h0 : (P y).2 - c y • v = 0 := by
      rw [← show p.2 = 0 from hp, hφ.injective (hpy.trans (hgQ y hy))]
    have hn : (fun z => (invFun φ (g z)).2) =ᶠ[𝓝 y] fun z => (P z).2 - c z • v := by
      filter_upwards [hR.mem_nhds hy] with z hz
      rw [hgQ z hz, hinv]
    rw [hn.mfderiv_eq]
    have hwd := (hws y hy).mdifferentiableAt (by simp)
    have hcd := (hcs y hy).mdifferentiableAt (by simp)
    by_cases hcy : c y = 0
    · have hρy : ρ (P y) = 0 := (pow_eq_zero_iff two_ne_zero).1 hcy
      have h1 := (hρs y hy).mdifferentiableAt (by simp)
      have h2 := (Manifold.hasMFDerivAt_smul_of_eq_zero (u := fun z => ρ (P z) • v) h1
        (h1.fun_smul mdifferentiableAt_const) (by simp only [hρy, zero_smul])).congr_mfderiv
        (by rw [hρy]; exact zero_smul ℝ _)
      have h3 := (hwd.hasMFDerivAt.sub h2).congr_mfderiv (sub_zero _)
      have h4 : (fun z => (P z).2 - c z • v) =
          (fun z => (P z).2) - fun z => ρ (P z) • ρ (P z) • v := funext fun z => by
        simp only [hc, pow_two, mul_smul, Pi.sub_apply]
      rw [h4, h3.mfderiv]
      refine h (by rw [hgQ y hy, hcy, zero_smul, sub_zero, hφP y hy]) fun ⟨q, hq, hqy⟩ => ?_
      have h5 : P y = q := by simp only [hP, ← hqy, hinv q]
      exact one_ne_zero ((hρ1.self_of_nhdsSet q hq).symm.trans (h5 ▸ hρy))
    · have h1 := hvr y ⟨hy, hcy⟩ (by rw [sub_eq_zero.1 h0, inv_smul_smul₀ hcy])
      have h2 : (fun z => (c z)⁻¹ • (P z).2) =ᶠ[𝓝 y]
          (fun z => (c z)⁻¹ • ((P z).2 - c z • v)) + fun _ => v := by
        filter_upwards [hU₁.mem_nhds ⟨hy, hcy⟩] with z hz
        simp only [Pi.add_apply, smul_sub, inv_smul_smul₀ hz.2, sub_add_cancel]
      have h3 := (Manifold.hasMFDerivAt_smul_of_eq_zero (u := fun z => (P z).2 - c z • v)
        (((hcs y hy).inv₀ hcy).mdifferentiableAt (by simp))
        (hwd.sub (hcd.fun_smul mdifferentiableAt_const)) h0).add (hasMFDerivAt_const v y)
      rw [h2.mfderiv_eq, h3.mfderiv] at h1
      let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
        mfderiv (𝓡∂ 4) (𝓡 l) (fun z => (P z).2 - c z • v) y
      intro a
      obtain ⟨b, hb⟩ := h1 a
      have h4 : (c y)⁻¹ • D b + 0 = a := hb
      exact ⟨(c y)⁻¹ • b, (D.map_smul _ _).trans (by rwa [add_zero] at h4)⟩

/-- A map is regular over a cell where it is a local diffeomorphism. -/
theorem IsCellTube.surjective_mfderiv (hφ : IsCellTube N φ) {f : M.carrier → N.carrier}
    {y : M.carrier} (hf : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f y) (hy : f y ∈ range φ) :
    Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun φ (f y)).2) y) := by
  obtain ⟨p, hp⟩ := hy
  have h := hf.comp _ _ (hp ▸ hφ.isLocalDiffeomorphAt_invFun p)
  rw [show (fun y => (invFun φ (f y)).2) = Prod.snd ∘ (invFun φ ∘ f) from rfl,
    mfderiv_comp y mdifferentiableAt_snd (h.mdifferentiableAt (by simp)), mfderiv_snd]
  exact Prod.snd_surjective.comp (h.mfderivToContinuousLinearEquiv (by simp)).surjective

/-- A map is smooth near the points over a set over which it is standard. -/
theorem IsStandardOver.eventually_contMDiffAt {f : C(M.carrier, N.carrier)} {B : Set N.carrier}
    (hf : IsStandardOver f B) {y : M.carrier} (hy : f y ∈ B) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z := by
  obtain ⟨W, hW, hBW, hfW⟩ := hf.exists_isOpen f.continuous
  filter_upwards [(hW.preimage f.continuous).mem_nhds (hBW hy)] with z hz
  exact (hfW.isLocalDiffeomorphAt hz).contMDiffAt

/-- **A map is made regular over finitely many cells**, the boundaries of which lie in a closed set
`B` over which the map is standard.  It stays so over `B`, which may contain points of the cells. -/
theorem exists_regular_cells {ι : Type*} [Finite ι] {φ : ι → CellModel k l → N.carrier}
    (hφ : ∀ i, IsCellTube N (φ i)) {B : Set N.carrier} (hB : IsClosed B)
    (hr : ∀ i x, ‖x‖ = 1 → φ i (x, 0) ∈ B)
    (hd : ∀ i j x x', i ≠ j → ‖x‖ < 1 → ‖x'‖ < 1 → φ i (x, 0) ≠ φ j (x', 0))
    {f : C(M.carrier, N.carrier)} (hf : IsStandardOver f B) {P : Set (M.carrier × N.carrier)}
    (hP : IsOpen P) (hfP : ∀ y, (y, f y) ∈ P) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧
      (∀ y, (y, g y) ∈ P) ∧ IsStandardOver g B ∧ ∀ i y x, ‖x‖ ≤ 1 → g y = φ i (x, 0) →
        Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun (φ i) (g y)).2) y) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨f', hff', hf's, hf'P, hf'B⟩ := exists_contMDiff_eventuallyEq hB
    (fun y hy => hf.eventually_contMDiffAt hy) hP hfP
  have key : ∀ s : Finset ι, ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ g ∧ (∀ y, (y, g y) ∈ P) ∧ IsStandardOver g B ∧
      ∀ i ∈ s, ∀ y x, ‖x‖ ≤ 1 → g y = φ i (x, 0) →
        Surjective (mfderiv (𝓡∂ 4) (𝓡 l) (fun y => (invFun (φ i) (g y)).2) y) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨f', hff', hf's, hf'P, hf.of_eventuallyEq hf'B, by simp⟩
    | insert a s ha ih =>
      obtain ⟨g, hfg, hgs, hgP, hgB, hg⟩ := ih
      obtain ⟨W, hW, hBW, hgW⟩ := hgB.exists_isOpen g.continuous
      have hc := (hφ a).isLocalDiffeomorph.contMDiff.continuous
      -- the part of the cell where something is to be done, and a neighbourhood
      set C : Set N.carrier := B ∪ ⋃ j : {j // j ≠ a}, φ j '' (closedBall 0 1 ×ˢ {0}) with hC
      have hCc : IsClosed C := hB.union (isClosed_iUnion_of_finite fun j =>
        (((isCompact_closedBall 0 1).prod isCompact_singleton).image
          (hφ j).isLocalDiffeomorph.contMDiff.continuous).isClosed)
      have hK : IsCompact ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
          {(0 : EuclideanSpace ℝ (Fin l))}) \ φ a ⁻¹' W) :=
        ((isCompact_closedBall 0 1).prod isCompact_singleton).diff (hW.preimage hc)
      have hKC : (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ {(0 : EuclideanSpace ℝ (Fin l))}) \
          φ a ⁻¹' W ⊆ φ a ⁻¹' Cᶜ := by
        rintro ⟨x, _⟩ ⟨⟨hx, rfl⟩, hxW⟩ hxC
        have hx1 : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 hx).lt_of_ne fun h => hxW (hBW (hr a x h))
        rcases hxC with hxB | hxC
        · exact hxW (hBW hxB)
        · obtain ⟨⟨j, hj⟩, ⟨x', _⟩, ⟨hx', rfl⟩, h⟩ := mem_iUnion.1 hxC
          rcases (mem_closedBall_zero_iff.1 hx').lt_or_eq with h1 | h1
          · exact hd j a x' x hj h1 hx1 h
          · exact hxW (hBW (h ▸ hr j x' h1))
      obtain ⟨g', hgg', hg's, hg'P, hg'U, hg'⟩ := (hφ a).exists_regular hgs hK
        (hCc.isOpen_compl.preimage hc) hKC hP hgP
      -- nothing changes over the rest
      have hg'C : ∀ y, g y ∈ C ∨ g' y ∈ C → g' =ᶠ[𝓝 y] g := fun y hy =>
        (hg'U y).resolve_right fun ⟨⟨p, hp, hpy⟩, ⟨p', hp', hpy'⟩⟩ =>
          hy.elim (fun h => hp (hpy ▸ h)) fun h => hp' (hpy' ▸ h)
      refine ⟨g', hfg.trans hgg', hg's, hg'P, hgB.of_eventuallyEq fun y hy =>
        hg'C y (hy.imp .inl .inl), fun i hi y x hx hy => ?_⟩
      rcases eq_or_ne i a with rfl | hia
      · refine hg' y ⟨(x, 0), rfl, hy.symm⟩ fun h1 h2 => ?_
        have h3 : g y ∈ W := by_contra fun h => h2 ⟨(x, 0), ⟨⟨mem_closedBall_zero_iff.2 hx, rfl⟩,
          fun h' => h (h1 ▸ hy ▸ h')⟩, (h1 ▸ hy).symm⟩
        exact (hφ i).surjective_mfderiv (hgW.isLocalDiffeomorphAt h3) ⟨(x, 0), (h1 ▸ hy).symm⟩
      · have h1 := hg'C y (.inr (.inr (mem_iUnion.2
          ⟨⟨i, hia⟩, (x, 0), ⟨mem_closedBall_zero_iff.2 hx, rfl⟩, hy.symm⟩)))
        have h2 : (fun y => (invFun (φ i) (g' y)).2) =ᶠ[𝓝 y] fun y => (invFun (φ i) (g y)).2 :=
          h1.fun_comp fun q => (invFun (φ i) q).2
        rw [h2.mfderiv_eq]
        exact hg i ((Finset.mem_insert.1 hi).resolve_left hia) y x hx (h1.eq_of_nhds ▸ hy)
  obtain ⟨g, hfg, hgs, hgP, hgB, hg⟩ := key Finset.univ
  exact ⟨g, hfg, hgs, hgP, hgB, fun i => hg i (Finset.mem_univ i)⟩

end HandleCalculus.Gompf

end
