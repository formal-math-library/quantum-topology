/-
Changes of bundles over four-orbifolds which are carried along conformal maps.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConformalMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EqualFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces

/-!
# Changes of bundles along conformal maps

Let a four-orbifold with a bundle be a part of another one, up to a conformal change of the metric
and an isomorphism of the bundles.  If the bundle is changed in a compact set, then the same change
is possible over the other orbifold.  Where the metrics, the bundles and the connections were the
same they remain so.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isRelative_of_isIdentification`: a bundle which
  is put into a part of another orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isRelative`: changes along conformal
  maps.
-/

open scoped Quaternion Matrix
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_id)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X X' : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [TopologicalSpace X'] [OrbifoldSpace I X']
  {T : MetricFrame I X 4} {T' T₁' : MetricFrame I X' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin 4) (Fin 4) ℝ} {b : X' → FormSpace}
  {c : X' → ℝ}

/-- **A bundle which is put into a part of another orbifold**, where it agrees with a given bundle
off a compact set. -/
theorem exists_isRelative_of_isIdentification (F : QuaternionBundle T) {L : Set X'}
    (hL : IsCompact L) (hLj : L ⊆ j.source) {hO : IsOpen (j '' L)ᶜ}
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet _ hO)))
    (h' : ∀ y ∈ j.source, ∃ (P : Set X') (hP : IsOpen P) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : X' → FormSpace), y ∈ P ∧ F'.IsBundleMap F (j.restrOpen P hP) U (fun _ => 1) b) :
    ∃ (T₁ : MetricFrame I X 4) (F₁ : QuaternionBundle T₁), F₁.IsRelative F (j '' L)ᶜ ∧
      F'.toMetricBundle.IsIdentification F₁.toMetricBundle j := by
  have hT : T'.IsPositive T j := .of_forall fun y hy => by
    obtain ⟨P, hP, U, b, hyP, hU⟩ := h' y hy
    exact ⟨j.restrOpen P hP, ⟨hy, hyP⟩, .rfl,
      (hU.isIdentification_frame fun _ _ => rfl).isPositive⟩
  have hcov : (j '' L)ᶜ ∪ j.target = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ j '' L
    · obtain ⟨y, hy, rfl⟩ := hx
      exact .inr (j.map_source (hLj hy))
    · exact .inl hx
  obtain ⟨T₀, F₀, -, hF, hF'⟩ := F.exists_glued F' hO hT hcov
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  obtain ⟨T₁, F₁, -, h1, h2⟩ := exists_isIdentification_pair hF'.isPositive hF'.isCovered
    hF.isPositive hF.isCovered (union_comm _ _ ▸ hcov) h
  -- maps near each point
  have h3 (x : X) : ∃ (P : Set X) (hP : IsOpen P) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : X → FormSpace),
      x ∈ P ∧ F₁.IsBundleMap F (.ofSet P hP) U (fun _ => 1) b := by
    by_cases hx : x ∈ j '' L
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨P, hP, U, b, hyP, hU⟩ := h' y (hLj hy)
      exact ⟨_, (j.restrOpen P hP).open_target, _, _, (j.restrOpen P hP).map_source ⟨hLj hy, hyP⟩,
        (hU.comp_isIdentification h1.symm).of_eqOnSource ⟨ext fun x =>
          ⟨fun hx => ⟨hx.1, j.map_target hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩,
            fun x hx => (j.right_inv hx.1).symm⟩⟩
    · exact ⟨_, hO, _, _, hx, isBundleMap_of_isIdentification h2.symm⟩
  refine ⟨T₁, F₁, ⟨fun x _ => ?_, ⟨j '' L, isOpen_compl_iff.1 hO, hL.image_of_continuousOn
    (j.continuousOn.mono hLj), disjoint_compl_right, h2.symm⟩, h3⟩, h1⟩
  obtain ⟨P, hP, U, b, hxP, hU⟩ := h3 x
  obtain ⟨e, he⟩ := hU.isIdentification_frame (fun _ _ => rfl) x hxP
  exact ⟨e, he.toIsLift.congr fun _ _ => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩

private theorem formMap_refl (v : FormSpace) :
    formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v :=
  congrArg (fun L : _ →L[ℝ] _ => L v) formMap_one_id

variable [T2Space X']

/-- **Changes of a bundle in a compact set** are carried along conformal maps. -/
theorem IsBundleMap.exists_isRelative (h : F'.IsBundleMap F j U B b) (hs : j.source = univ)
    (hT : T'.IsPositive T j) (hc : ∀ y, 0 < c y) (hB : ∀ y, B y * (B y)ᵀ = c y ^ 2 • 1) {N : Set X}
    (hN : IsOpen N) (hUN : ∀ y, j y ∈ N → U y = .refl ℝ ℍ[ℝ] ∧ B y = 1 ∧ b y = 0) {C : Set X'}
    (hC : IsClosed C) (h' : F₁'.IsRelative F' C) :
    ∃ (T₁ : MetricFrame I X 4) (F₁ : QuaternionBundle T₁) (U₁ : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B₁ : X' → Matrix (Fin 4) (Fin 4) ℝ) (b₁ : X' → FormSpace) (L : Set X'),
      IsCompact L ∧ Disjoint L C ∧ F₁.IsRelative F (j '' L)ᶜ ∧ F₁'.IsBundleMap F₁ j U₁ B₁ b₁ ∧
        (∀ y, B₁ y * (B₁ y)ᵀ = c y ^ 2 • 1) ∧
        (∀ y, j y ∈ N → U₁ y = .refl ℝ ℍ[ℝ] ∧ B₁ y = 1 ∧ b₁ y = 0) ∧
        ∀ y, lift y ∈ (regular : Set (Cover I X')) → U₁ y = U y := by
  have hx (y : X') : y ∈ j.source := hs ▸ mem_univ y
  obtain ⟨G, hG⟩ := h.exists_stretch hs hc hB
  have hSO (y : X') := h.smul_mem_specialOrthogonalGroup hT (hx y) (hc y) (hB y)
  -- the isometric map
  have h1 := (F'.isBundleMap_stretch G).trans h
  simp only [OpenPartialHomeomorph.refl_trans, LinearIsometryEquiv.refl_trans, Pi.zero_apply,
    zero_add, hG, Matrix.smul_mul, one_mul, OpenPartialHomeomorph.refl_apply] at h1
  have hT₀ := (h1.isIsometry fun y _ => hSO y).isPositive
  have hDo : IsOpen (j ⁻¹' N) := hN.preimage (continuousOn_univ.1 (hs ▸ j.continuousOn))
  have hcN {y : X'} (hy : j y ∈ N) : c y = 1 := by
    have h2 := congrFun (congrFun (hB y) 0) 0
    rw [(hUN y hy).2.1, Matrix.transpose_one, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h2
    exact (pow_eq_one_iff_of_nonneg (hc y).le two_ne_zero).1 h2.symm
  have hj (y : X') : j.symm (j y) = y := j.left_inv (hx y)
  obtain ⟨S, R, a, hS, hSm, hRm, hRmul, h2, hRU, hSR, ha⟩ :=
    (h1.symm hT₀).exists_measurable (fun x _ => inv_mem_specialOrthogonalGroup (hSO _)) hDo
      fun x hx hxN => by
        obtain ⟨h3, h4, h5⟩ := hUN _ hxN
        simp only [id, h3, h4, h5, hcN hxN]
        exact ⟨rfl, by simp, by simp⟩
  have hR' (y : X') (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hRmul])
  -- the second bundle becomes the given one off a compact set
  have : LocallyCompactSpace X' := locallyCompactSpace_quotient I X'
  obtain ⟨K, hK, hKc, hKC, hF⟩ := h'.exists_isIdentification
  obtain ⟨L, hL, hKL, hLC⟩ := exists_compact_between hKc hC.isOpen_compl hKC.subset_compl_right
  obtain ⟨χ, hχ, h0, h3, -⟩ := exists_isSmoothFunction_zero_one_nhds I hK
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : T₁'.Stretch, G₁.toFun = G.toFun :=
    ⟨h'.isIdentification_frame.carryMetric G, rfl⟩
  have hid : (F'.stretch G).toMetricBundle.IsIdentification (F₁'.stretch G₁).toMetricBundle
      (.ofSet Kᶜ hK.isOpen_compl) :=
    ((isBundleMap_of_isIdentification hF.symm).stretch G G₁ (R := fun _ => 1) fun _ _ => by
      rw [mul_one, one_mul, hG₁]; rfl).isIdentification fun x _ => ⟨rfl, rfl, by
        ext i : 1
        simp [MetricFrame.Stretch.components_apply]⟩
  have hRm' (k : (T₁'.stretch G₁).cover.Index) (p : ℍ[ℝ]) :
      @Measurable (Cover I X') ℍ[ℝ] (borel _) (borel ℍ[ℝ])
        fun y => (F₁'.stretch G₁).cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X' (Cover I X') ℍ[ℝ]
    exact ((F₁'.stretch G₁).cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hSS (y : X') : S y * (S y)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hS y)).1
  set F₂ := (F₁'.stretch G₁).regauge hS hSm (fun y => (R y).symm) hRm' hR'
  set i := j.symm.trans (OpenPartialHomeomorph.ofSet Kᶜ hK.isOpen_compl)
  have h4 : F.IsBundleMap F₂ i (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1) a := by
    have h5 := (h2.trans_isIdentification hid).regauge (R := fun y => (R y).symm) hS hSm hRm' hR'
    have h6 (x : X) : S (j.symm x) * (S (i x))ᵀ = 1 := hSS _
    have h7 (x : X) : (R (j.symm x)).trans (R (i x)).symm = .refl ℝ ℍ[ℝ] :=
      LinearIsometryEquiv.self_trans_symm _
    exact h5.congr (fun x _ => ⟨(h7 x).symm, (h6 x).symm⟩) fun _ _ _ => rfl
  have hA : F₂.IsConnection fun y => χ y • -a (j y) := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => by simp [h4.re_eq_zero]⟩
    by_cases hy : y ∈ tsupport χ
    · have hyK : y ∉ K := fun h => notMem_tsupport_iff_eventuallyEq.2
        (eventually_nhdsSet_iff_forall.1 h0 y h) hy
      have h5 := (h4.symm (h4.isIdentification_frame fun _ _ => rfl).isPositive).isSmoothAt_shift
        (x := y) ⟨hyK, hx y⟩
      simp only [inv_one, formMap_refl] at h5
      exact h5.smul (hχ.isSmoothFunctionAt y)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  set F₃ := F₂.recentre hA.1
  have h5 := h4.recentre hA
  -- near each point the bundles are isomorphic
  have h6 (y : X') : ∃ (P : Set X') (hP : IsOpen P) (V : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (v : X' → FormSpace), y ∈ P ∧ F₃.IsBundleMap F (j.restrOpen P hP) V (fun _ => 1) v := by
    obtain ⟨P, hP, V, v, hyP, hV⟩ := h'.exists_isBundleMap y
    have h7 := hV.stretch G₁ G (R := fun _ => 1) fun _ _ => by rw [mul_one, one_mul, hG₁]; rfl
    have h8 := (((F₂.isBundleMap_recentre hA).trans
      ((F₁'.stretch G₁).isBundleMap_regauge hS hSm (R := fun y => (R y).symm) hRm' hR')).trans
        h7).trans (h2.symm hT₀.symm)
    have h9 (x : X') : 1 * S x * 1 * (S (j.symm (j x)))⁻¹ = 1 := by
      rw [hj, one_mul, mul_one, Matrix.mul_nonsing_inv _
        ((Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2 ▸ isUnit_one)]
    exact ⟨P, hP, _, _, hyP, (h8.of_eqOnSource (i := j.restrOpen P hP) ⟨ext fun x => ⟨fun hx =>
      ⟨⟨⟨mem_univ _, mem_univ _⟩, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩, fun _ _ => rfl⟩).congr
        (fun x _ => ⟨rfl, (h9 x).symm⟩) h8.map_mul⟩
  have hO : IsOpen (j '' L)ᶜ := (hL.image (continuousOn_univ.1
    (hs ▸ j.continuousOn))).isClosed.isOpen_compl
  have h7 : F₃.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet _ hO)) := by
    refine ((h5.restrOpen hO).isIdentification fun x hx => ⟨rfl, rfl, ?_⟩).symm.of_eqOnSource
      ⟨ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun _ _ => rfl⟩
    · have h8 : j (j.symm x) = x := j.right_inv hx.1.1
      have h9 : χ (j.symm x) = 1 := (eventually_nhdsSet_iff_forall.1 h3 _ fun h =>
        hx.2 ⟨_, interior_subset h, h8⟩).self_of_nhds
      show a x + formMap 1 _ (χ (j.symm x) • -a (j (j.symm x))) = 0
      rw [h8, h9, one_smul]
      exact (congrArg (a x + ·) (formMap_refl _)).trans (add_neg_cancel _)
    · exact ⟨⟨fun h => hy.2 ⟨_, interior_subset (hKL h), rfl⟩, hx y⟩, hy.2⟩
    · exact ⟨hx y, hy.2⟩
  obtain ⟨T₁, F₁, h8, h9⟩ := exists_isRelative_of_isIdentification F hL (fun y _ => hx y) h7
    fun y _ => h6 y
  have h10 := (((isBundleMap_of_isIdentification F₁'.isIdentification_refl).trans_stretch
    G₁).regauge (R := fun y => (R y).symm) hS hSm hRm' hR').recentre hA
  have hB₁ (y : X') : 1 * (G₁.toFun y)⁻¹ * (S y)ᵀ = c y • (S y)ᵀ := by
    rw [one_mul, hG₁, hG, Matrix.inv_eq_right_inv (B := c y • 1), Matrix.smul_mul, one_mul]
    rw [Matrix.smul_mul, one_mul, smul_smul, inv_mul_cancel₀ (hc y).ne', one_smul]
  refine ⟨T₁, F₁, _, _, _, L, hL, disjoint_left.2 fun y hy => hLC hy, h8,
    (h10.trans_isIdentification h9).of_eqOnSource (by rw [OpenPartialHomeomorph.refl_trans]),
      fun y => ?_, fun y hy => ?_, fun y hr => ?_⟩
  · refine (congrArg (fun A => A * Aᵀ) (hB₁ y)).trans ?_
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      mul_eq_one_comm.1 (hSS y), smul_smul, ← sq]
  · obtain ⟨h11, h12⟩ := hSR y hy
    refine ⟨congrArg LinearIsometryEquiv.symm h12, (hB₁ y).trans (by
      rw [hcN hy, h11, one_smul, Matrix.transpose_one]), ?_⟩
    show 0 + formMap _ _ (χ y • -a (j y)) = 0
    rw [ha _ (j.map_source (hx y)) (by rwa [hj]), neg_zero, smul_zero, map_zero, zero_add]
  · obtain ⟨e, W, D, d, he⟩ := h.exists_lift (hx y)
    have h11 := hRU _ (j.map_source (hx y))
      (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hr)
    rw [hj] at h11
    exact congrArg LinearIsometryEquiv.symm h11

end FurtherProofs.Orbifold.QuaternionBundle
