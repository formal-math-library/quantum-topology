/-
A bundle over a closed three-manifold has finitely many markings by a closed curve.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.GaugeAnalysis.Marking.CurveComplement
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Markings by a closed curve

A finite family of disjoint smoothly embedded circles with non-zero velocity is a straight line
near each of its points.  So over a closed three-manifold each bundle has finitely many lifts off
such a curve up to compatibility for the identity, in particular finitely many markings.

## Main results

* `GaugeAnalysis.Marking.isLocallyStraight_of_circles`: embedded circles are locally straight.
* `GaugeAnalysis.Marking.exists_finite_lifts`: finitely many lifts of each bundle off a curve.
* `GaugeAnalysis.Marking.exists_finite_markings`: finitely many markings of each bundle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A curve with non-zero velocity has non-zero derivative read in the chart at the point. -/
theorem fderiv_extChartAt_comp_injective [BoundarylessManifold I M] {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (h : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) :
    Function.Injective (fderiv ℝ (extChartAt I (γ t) ∘ γ) t) := by
  have e : (mfderiv 𝓘(ℝ, ℝ) I γ t : ℝ →L[ℝ] E) = fderiv ℝ (extChartAt I (γ t) ∘ γ) t := by
    rw [hγ.mfderiv]
    simp [writtenInExtChartAt]
    rfl
  have h1 : fderiv ℝ (extChartAt I (γ t) ∘ γ) t 1 ≠ 0 := e ▸ h
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  rw [show a = a • (1 : ℝ) by simp, map_smul] at ha
  exact (smul_eq_zero.1 ha).resolve_right h1

/-- An immersed curve in a three-manifold reads as a straight line in a chart near each of its
points. -/
theorem exists_straight_chart_of_velocity [BoundarylessManifold I M] (hE : finrank ℝ E = 3)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph M LineModel) (V : Set ℝ), IsOpen V ∧ t ∈ V ∧
      ∀ u ∈ V, γ u ∈ φ.source ∧ φ (γ u) = (u - t, 0) := by
  set ch := extChartAt I (γ t) with hch
  let e : OpenPartialHomeomorph M E :=
    { toFun := ch
      invFun := ch.symm
      source := ch.source ∩ ch ⁻¹' interior ch.target
      target := interior ch.target
      map_source' := fun z hz => hz.2
      map_target' := fun z hz => ⟨ch.map_target (interior_subset hz),
        show ch (ch.symm z) ∈ interior ch.target by rwa [ch.right_inv (interior_subset hz)]⟩
      left_inv' := fun z hz => ch.left_inv hz.1
      right_inv' := fun z hz => ch.right_inv (interior_subset hz)
      open_source := (continuousOn_extChartAt (γ t)).isOpen_inter_preimage
        (isOpen_extChartAt_source (γ t)) isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt (γ t)).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm (γ t)).mono interior_subset }
  have htU : t ∈ γ ⁻¹' e.source :=
    ⟨mem_extChartAt_source (γ t),
      ModelWithCorners.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint⟩
  have hU : IsOpen (γ ⁻¹' e.source) := e.open_source.preimage hγ.continuous
  have hg : ContDiffOn ℝ ∞ (e ∘ γ) (γ ⁻¹' e.source) := fun s hs => by
    refine ((contMDiffAt_extChartAt' (I := I) ?_).comp s
      hγ.contMDiffAt).contDiffAt.contDiffWithinAt
    simpa [ch, extChartAt_source] using hs.1
  obtain ⟨q, hq, L, Θ, V, hVo, htV, hVU, -, -, hΘ⟩ :=
    Manifold.exists_straightening (by simp) hU htU hg
      (fderiv_extChartAt_comp_injective ((hγ t).mdifferentiableAt (by simp)) h)
  have hq2 : finrank ℝ q = finrank ℝ (ℝ × ℝ) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hq
    have h2 : finrank ℝ (LinearMap.range (fderiv ℝ (e ∘ γ) t : ℝ →ₗ[ℝ] E)) = finrank ℝ ℝ :=
      LinearMap.finrank_range_of_inj
        (fderiv_extChartAt_comp_injective ((hγ t).mdifferentiableAt (by simp)) h)
    rw [h2, hE] at h1
    simp at h1 ⊢
    omega
  let Q : E ≃L[ℝ] LineModel :=
    L.symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.ofFinrankEq hq2))
  let φ : OpenPartialHomeomorph M LineModel := (e.trans Θ).trans
    (Q.toHomeomorph.trans (Homeomorph.addRight ((-t, 0) : LineModel))).toOpenPartialHomeomorph
  refine ⟨φ, V, hVo, htV, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hΘ u hu
  refine ⟨by simp [φ]; exact ⟨hVU hu, h1⟩, ?_⟩
  have hQ : Q (L (u, 0)) = (u, 0) := by simp [Q]
  show Q (Θ ((e ∘ γ) u)) + (-t, 0) = _
  rw [h2, hQ]
  simp [sub_eq_add_neg]

/-- Disjoint embedded circles with non-zero velocity are locally straight. -/
theorem isLocallyStraight_of_circles [BoundarylessManifold I M] [T2Space M]
    (hE : finrank ℝ E = 3) {k : ℕ} (c : Fin k → Circle → M)
    (hc : ∀ a, ContMDiff (𝓡 1) I ∞ (c a)) (hemb : ∀ a, Topology.IsEmbedding (c a))
    (hdisj : Pairwise fun a b => Disjoint (range (c a)) (range (c b)))
    (hv : ∀ a (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c a (Circle.exp s)) t (1 : ℝ) ≠ 0) :
    IsClosed (⋃ a, range (c a)) ∧ IsLocallyStraight (⋃ a, range (c a)) := by
  have hcl : ∀ a, IsClosed (range (c a)) := fun a =>
    (isCompact_range (hemb a).continuous).isClosed
  refine ⟨isClosed_iUnion_of_finite hcl, fun m hm => ?_⟩
  obtain ⟨a, ζ, rfl⟩ := mem_iUnion.1 hm
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = ζ := ⟨Complex.arg ζ, Circle.exp_arg ζ⟩
  obtain ⟨φ, V, hVo, htV, hφ⟩ := exists_straight_chart_of_velocity hE
    ((hc a).comp contMDiff_circleExp) (hv a t)
  simp only [Function.comp_apply] at hφ
  obtain ⟨Z, hZ, hZe⟩ := (hemb a).isOpen_iff.1 (isLocalHomeomorph_circleExp.isOpenMap V hVo)
  set X := ⋃ b, if b = a then (∅ : Set M) else range (c b) with hX
  have hXc : IsClosed X := isClosed_iUnion_of_finite fun b => by
    split_ifs <;> [exact isClosed_empty; exact hcl b]
  refine ⟨φ.restrOpen ((Z ∩ Xᶜ) ∩ (φ.source ∩ φ ⁻¹' {p | p.1 + t ∈ V})) ((hZ.inter
    hXc.isOpen_compl).inter (φ.isOpen_inter_preimage (hVo.preimage (by fun_prop)))), ?_, ?_, ?_⟩
  · refine ⟨(hφ t htV).1, ⟨⟨?_, ?_⟩, (hφ t htV).1, ?_⟩⟩
    · exact (Set.ext_iff.1 hZe (Circle.exp t)).2 ⟨t, htV, rfl⟩
    · rw [hX]
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro b hb
      split_ifs at hb with hba
      · exact hb
      · exact (hdisj hba).le_bot ⟨hb, mem_range_self _⟩
    · rw [mem_preimage, mem_ofPred_eq, (hφ t htV).2]; simpa using htV
  · show φ (c a (Circle.exp t)) = 0
    rw [(hφ t htV).2]; simp
  · rintro z ⟨hzs, ⟨⟨hzZ, hzX⟩, -, hzV⟩⟩
    show z ∈ _ ↔ (φ z).2 = 0
    constructor
    · intro hz
      obtain ⟨b, ζ, rfl⟩ := mem_iUnion.1 hz
      have hba : b = a := by
        by_contra hba
        exact hzX (mem_iUnion.2 ⟨b, by rw [if_neg hba]; exact mem_range_self ζ⟩)
      subst hba
      obtain ⟨u, hu, rfl⟩ := (Set.ext_iff.1 hZe ζ).1 hzZ
      rw [(hφ u hu).2]
    · intro h0
      obtain ⟨hs, he⟩ := hφ _ hzV
      have : φ (c a (Circle.exp ((φ z).1 + t))) = φ z := by
        rw [he]
        exact Prod.ext (add_sub_cancel_right _ _) h0.symm
      exact mem_iUnion.2 ⟨a, _, φ.injOn hs hzs this⟩

variable [BoundarylessManifold I M] [CompactSpace M] [T2Space M] {n : ℕ}
  {A : BifoldAtlas n I M (∅ : Set M)}

/-- **Finitely many lifts.**  Over a closed three-manifold each bundle has finitely many lifts
off a closed curve up to compatibility for the identity, and those with any given property, for
instance that of being a marking, are represented by finitely many with the property. -/
theorem exists_finite_lifts (hE : finrank ℝ E = 3) (P : BifoldBundle A) {k : ℕ}
    (c : Fin k → Circle → M) (hc : ∀ a, ContMDiff (𝓡 1) I ∞ (c a))
    (hemb : ∀ a, Topology.IsEmbedding (c a))
    (hdisj : Pairwise fun a b => Disjoint (range (c a)) (range (c b)))
    (hv : ∀ a (t : ℝ), mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c a (Circle.exp s)) t (1 : ℝ) ≠ 0)
    {w : Set M} (hw : w = ⋃ a, range (c a))
    (Q : SpinLift P (univ \ (∅ ∪ w)) → Prop) :
    ∃ s : Set (SpinLift P (univ \ (∅ ∪ w))), s.Finite ∧ (∀ L ∈ s, Q L) ∧
      ∀ L, Q L → ∃ L₀ ∈ s,
        SpinLift.IsCompatible L L₀ (univ \ (∅ ∪ w)) fun _ _ => 1 := by
  classical
  obtain ⟨hcl, hstr⟩ := isLocallyStraight_of_circles hE c hc hemb hdisj hv
  subst hw
  obtain ⟨s, hs, hsel⟩ := finitelyManyClasses_compl (P := P) hcl hstr
    (R := univ \ (∅ ∪ ⋃ a, range (c a))) (by simp [compl_eq_univ_sdiff])
  choose f hf u hu using hsel
  have : Finite (f '' {L | Q L}) := (hs.subset (image_subset_iff.2 fun L _ => hf L)).to_subtype
  choose g hg hgf using fun d : f '' {L | Q L} => d.2
  refine ⟨range g, finite_range g, by rintro _ ⟨d, rfl⟩; exact hg d, fun L hL => ?_⟩
  set d : f '' {L | Q L} := ⟨f L, mem_image_of_mem f hL⟩
  obtain ⟨v, hv, -⟩ := (hu L).exists_comp
    (hgf d ▸ hu (g d) : IsComparison (g d) (f L) _ _).symm subset_rfl
  exact ⟨g d, mem_range_self d, isCompatible_one_iff.2 ⟨v, hv⟩⟩

/-- **Finitely many markings.**  By a closed curve transverse to a fibre each bundle over a closed
three-manifold has finitely many markings up to compatibility for the identity. -/
theorem exists_finite_markings {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y] [CompactSpace Y] [BoundarylessManifold J Y]
    {A' : BifoldAtlas 3 J Y (∅ : Set Y)} {θ : Y → ℂ} {w : Set Y}
    (hw : InstantonFloer.Admissible.IsTransverseCurve J θ w) (P : BifoldBundle A') :
    ∃ s : Set (SpinLift P (univ \ (∅ ∪ w))), s.Finite ∧ (∀ L ∈ s, L.IsMarking univ w) ∧
      ∀ L : SpinLift P (univ \ (∅ ∪ w)), L.IsMarking univ w → ∃ L₀ ∈ s,
        L.IsCompatible L₀ (univ \ (∅ ∪ w)) fun _ _ => 1 := by
  obtain ⟨k, c, hemb, hdisj, hwe, hv⟩ := hw
  exact exists_finite_lifts finrank_euclideanSpace_fin P (fun a => c a) (fun a => (c a).contMDiff)
    hemb hdisj (fun a t => (hv a t).1) hwe _

end GaugeAnalysis.Marking
