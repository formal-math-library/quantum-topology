/-
Covariant derivatives of one-forms which isomorphisms of bundles carry.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentityLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Covariant derivatives and isomorphisms of bundles

An isomorphism of two bundles over an orbifold carries one-forms to one-forms. Over compact sets
this changes the covariant derivatives of all orders by at most a factor. Over the cylinder on a
compact orbifold the factor is the same for all times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_orderSize_le`: one-forms over a compact
  set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_orderSize_values_le`: pairs of a section
  and a self-dual two-form over a compact set.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_orderSize_cylinder_le`: one-forms over a
  cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_orderSize_path_le`: paths of one-forms.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot
  (formMap formMap_one_apply headForm norm_headForm norm_tailForm_le tailForm tailForm_apply
  translate valueTurn_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {F F' : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

section Copies

variable {r : ℕ} {Q : T.cover.Index → Cover I X → Matrix (Fin r) (Fin r) ℝ}
  {G G' : MetricBundle T (PiLp 2 fun _ : Fin r => ℍ[ℝ])}
  (hG : ∀ k y a i, G.cover.turn k y a i = ∑ l, Q k y i l • F.cover.turn k y (a l))
  (hG' : ∀ k y a i, G'.cover.turn k y a i = ∑ l, Q k y i l • F'.cover.turn k y (a l))
include hG hG'

omit [I.Boundaryless] in
/-- Copies of sections are carried to smooth ones where sections are. -/
private theorem isSmoothAt_formMap {W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {y : Cover I X}
    (h : ∀ s, F.cover.IsSmoothAt s y → F'.cover.IsSmoothAt (fun z => W z (s z)) y)
    {u : Cover I X → PiLp 2 fun _ : Fin r => ℍ[ℝ]} (hu : G.cover.IsSmoothAt u y) :
    G'.cover.IsSmoothAt (fun z => formMap 1 (W z : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u z)) y := by
  refine (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y
    (contMDiffAt_pi_space.2 fun i => ?_)
  have h1 : F.cover.IsSmoothAt (fun z => ∑ l, Q (T.cover.index y) z i l • u z l) y := by
    refine ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℍ[ℝ]) i).contDiff.contMDiff.contMDiffAt.comp y
      hu).congr_of_eventuallyEq (.of_forall fun z => ?_)
    refine Eq.trans ?_ (hG _ z _ i).symm
    simp [InstantonKnot.MetricBundle.read]
  refine ContMDiffAt.congr_of_eventuallyEq (h _ h1) (.of_forall fun z => ?_)
  refine (hG' _ z _ i).trans ?_
  simp [InstantonKnot.MetricBundle.read, formMap_one_apply]

/-- Near the chosen point over `x` copies of sections are carried by a smooth field on the
manifold. -/
private theorem IsTurn.exists_field (h : F'.IsTurn F U b) (x : X) :
    ∃ Y : Cover I X → (PiLp 2 fun _ : Fin r => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin r => ℍ[ℝ],
      (∀ u, G.cover.IsSmooth u → G'.cover.IsSmooth fun y => Y y (u y)) ∧
        ∀ᶠ y in 𝓝 (lift x), y ∈ regular →
          Y y = formMap 1 ((U (proj y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := by
  obtain ⟨e, W, C, c, he⟩ := h.isBundleMap.exists_lift (mem_univ x)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1
    ((he.toIsLift.eventuallyEq_id he.derivMatrix_eq).and
      (e.open_source.mem_nhds he.lift_mem_source))
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (lift x)).mem_iff.1
    (hOo.mem_nhds hxO)
  refine ⟨fun y => χ y • formMap 1 ((W y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]), fun u hu => ?_, ?_⟩
  · refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · refine .smul χ.contMDiff.contMDiffAt (isSmoothAt_formMap hG hG' (fun s hs => ?_)
        (hu.isSmoothAt y))
      refine (he.isBundleMap.isSmoothAt_comp (φ := s) (hO y (hχ hy)).2
        (by rwa [(hO y (hχ hy)).1])).congr_of_eventuallyEq ?_
      filter_upwards [hOo.mem_nhds (hχ hy)] with z hz
      exact congrArg (fun w => (W z).symm (s w)) (hO z hz).1.symm
    · refine (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  · filter_upwards [χ.eventuallyEq_one, hOo.mem_nhds hxO] with y hy hyO hr
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hy, (he.apply_eq (hO y hyO).2 (.inr hr)).1, Pi.one_apply]
    exact one_smul ℝ _

/-- Covariant derivatives of copies of sections which an isomorphism of the bundles carries. -/
private theorem IsTurn.exists_orderSize_copies_le (h : F'.IsTurn F U b)
    (hs : ∀ a, G.IsSmooth a →
      G'.IsSmooth fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y))
    {K : Set X} (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ a, G.IsSmooth a → ∀ x ∈ K,
      G'.orderSize m (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x ≤
        C * G.orderSize m a x := by
  have h1 {C C' : ℝ≥0} (h : C ≤ C') {r s : ℝ≥0∞} (h' : r ≤ C * s) : r ≤ C' * s :=
    h'.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h) _)
  refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ a, G.IsSmooth a → ∀ x ∈ K,
      G'.orderSize m (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x ≤
        C * G.orderSize m a x)
    ⟨0, fun _ _ _ hx => hx.elim⟩ (fun s t h ⟨C, hC⟩ => ⟨C, fun u hu x hx => hC u hu x (h hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun u hu x hx => hx.elim
      (fun h => h1 (le_max_left _ _) (hC u hu x h))
      fun h => h1 (le_max_right _ _) (hC' u hu x h)⟩) fun x _ => ?_
  obtain ⟨Y, hY, hYU⟩ := h.exists_field hG hG' x
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hLx, hLc⟩ := local_compact_nhds hYU
  obtain ⟨C, hC⟩ := InstantonKnot.MetricBundle.exists_orderSize_field_le hY hLc m
  have h2 := (isOpenMap_proj (I := I)).image_mem_nhds (interior_mem_nhds.2 hL)
  rw [proj_lift] at h2
  refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, C, ?_⟩
  rintro a ha _ ⟨y, hy, rfl⟩
  have h3 := hs a ha
  -- it is enough to look at the regular points
  have key : interior L ∩ regular ⊆ {y | G'.orderSize m
      (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) (proj y) ≤
        C * G.orderSize m a (proj y)} := fun z ⟨hz, hr⟩ => by
    rw [mem_ofPred, h3.orderSize_proj, ha.orderSize_proj]
    refine (InstantonKnot.MetricBundle.orderSize_congr_of_eventuallyEq m ?_).trans_le
      (hC _ ha z (interior_subset hz))
    filter_upwards [isOpen_interior.mem_nhds hz, isOpen_regular.mem_nhds hr] with w hw hw'
    exact congrArg (fun A : (PiLp 2 fun _ : Fin r => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin r => ℍ[ℝ] =>
      A (a (proj w))) (hLx (interior_subset hw) hw').symm
  exact closure_minimal key (isClosed_le ((h3.continuous_orderSize m).comp continuous_proj)
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ((ha.continuous_orderSize m).comp continuous_proj)))
        (dense_regular.open_subset_closure_inter isOpen_interior hy)

end Copies

/-- **Covariant derivatives** of one-forms which an isomorphism of the bundles carries. -/
theorem IsTurn.exists_orderSize_le (h : F'.IsTurn F U b) {K : Set X} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.forms.IsSmooth a → ∀ x ∈ K,
      F'.forms.orderSize m (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x ≤
        C * F.forms.orderSize m a x :=
  h.exists_orderSize_copies_le F.cover.forms_turn_apply F'.cover.forms_turn_apply
    (fun _ ha => MetricBundle.isSmooth_iff.2 fun x =>
      h.isBundleMap.isSmoothAt_form trivial (ha.isSmoothAt x)) hK m

/-- Values of the deformation operator are carried to smooth values. -/
theorem IsTurn.isSmooth_values {T : MetricFrame I X 4} {F F' : QuaternionBundle T}
    {b : X → FormSpace} (h : F'.IsTurn F U b) {a : X → FormSpace} (ha : F.values.IsSmooth a) :
    F'.values.IsSmooth fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y) := by
  have h1 := h.isBundleMap.isFibreMap_values fun _ _ => one_mem _
  simp only [valueTurn_one] at h1
  exact MetricBundle.isSmooth_iff.2 fun x => h1.isSmoothAt trivial (ha.isSmoothAt x)

/-- **Covariant derivatives** of values of the deformation operator. -/
theorem IsTurn.exists_orderSize_values_le {T : MetricFrame I X 4} {F F' : QuaternionBundle T}
    {b : X → FormSpace} (h : F'.IsTurn F U b) {K : Set X} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.values.IsSmooth a → ∀ x ∈ K,
      F'.values.orderSize m (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x ≤
        C * F.values.orderSize m a x :=
  h.exists_orderSize_copies_le F.cover.values_turn_apply F'.cover.values_turn_apply
    (fun _ => h.isSmooth_values) hK m

variable [CompactSpace X]

/-- **Covariant derivatives** over a cylinder. -/
theorem IsTurn.exists_orderSize_cylinder_le (h : F'.IsTurn F U b) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.cylinder.forms.IsSmooth a → ∀ p, F'.cylinder.forms.orderSize m
      (fun p => formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) p ≤
        C * F.cylinder.forms.orderSize m a p := by
  obtain ⟨C, hC⟩ := h.cylinder.exists_orderSize_le
    (isCompact_singleton.prod isCompact_univ : IsCompact (({0} : Set ℝ) ×ˢ (univ : Set X))) m
  refine ⟨C, fun a ha p => ?_⟩
  have h0 : translate X p.1 (0, p.2) = p := Prod.ext (zero_add _) rfl
  have h1 : F.cylinder.forms.IsIdentification F.cylinder.forms (translate X p.1) :=
    (F.toMetricBundle.isIdentification_translate p.1).forms
  have h2 : F'.cylinder.forms.IsIdentification F'.cylinder.forms (translate X p.1) :=
    (F'.toMetricBundle.isIdentification_translate p.1).forms
  have h3 : F'.cylinder.forms.IsSmooth fun p => formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p) :=
    MetricBundle.isSmooth_iff.2 fun x =>
      h.cylinder.isBundleMap.isSmoothAt_form trivial (ha.isSmoothAt x)
  rw [← h0, ← h1.orderSize_comp m (mem_univ _) (ha.isSmoothAt _),
    ← h2.orderSize_comp m (mem_univ _) (h3.isSmoothAt _)]
  exact hC _ (MetricBundle.isSmooth_iff.2 fun q =>
    (h1.isSmoothAt_comp_iff (mem_univ q)).2 (ha.isSmoothAt _)) (0, p.2)
      (mk_mem_prod rfl (mem_univ _))

/-- **Covariant derivatives** of paths of one-forms. -/
theorem IsTurn.exists_orderSize_path_le (h : F'.IsTurn F U b) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.forms.cylinder.IsSmooth a → ∀ p, ∀ i ≤ m, F'.forms.cylinder.orderSize i
      (fun p => formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) p ≤
        C * F.forms.cylinder.orderSize i a p := by
  choose C hC using h.exists_orderSize_cylinder_le
  refine ⟨∑ i ∈ Finset.range (m + 1), C i, fun a ha p i hi => ?_⟩
  have h0 : IsParallel F.forms.cylinder F.cylinder.forms (headForm n ℍ[ℝ]) :=
    F.toMetricBundle.isParallel_headForm
  have h0' : IsParallel F'.cylinder.forms F'.forms.cylinder (tailForm n ℍ[ℝ]) :=
    F'.toMetricBundle.isParallel_tailForm
  have h1 : F.cylinder.forms.IsSmooth fun p => headForm n ℍ[ℝ] (a p) := h0.isSmooth ha
  have h2 : F'.cylinder.forms.IsSmooth fun p =>
      formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (headForm n ℍ[ℝ] (a p)) :=
    MetricBundle.isSmooth_iff.2 fun x =>
      h.cylinder.isBundleMap.isSmoothAt_form (A := fun p => headForm n ℍ[ℝ] (a p)) trivial
        (h1.isSmoothAt x)
  have h3 := h0'.orderSize_le norm_tailForm_le i h2 p
  have h4 := h0.orderSize_le (fun v => (norm_headForm v).le) i ha p
  have h5 : (fun p : ℝ × X => formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a p)) = fun p =>
      tailForm n ℍ[ℝ] (formMap 1 ((U p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (headForm n ℍ[ℝ] (a p))) :=
    funext fun q => PiLp.ext fun i => by
      rw [formMap_one_apply, tailForm_apply, formMap_one_apply]
      rfl
  have h6 : ((C i : ℝ≥0) : ℝ≥0∞) ≤ (∑ i ∈ Finset.range (m + 1), C i : ℝ≥0) :=
    ENNReal.coe_le_coe.2 (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  rw [h5]
  exact h3.trans ((hC i _ h1 p).trans (mul_le_mul' h6 h4))

end FurtherProofs.Orbifold.QuaternionBundle
