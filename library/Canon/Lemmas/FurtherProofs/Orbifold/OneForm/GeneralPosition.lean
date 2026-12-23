/-
Sections with finitely many non-degenerate zeros.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition

/-!
# Sections of bundles whose rank is the dimension

A section of a bundle whose rank is the dimension of the manifold has a change in a compact set
after which its zeros are finitely many and not degenerate.  This is done here for all values, not
only for quaternions.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsSimpleAt`: the point is no degenerate zero.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_forall_isSimpleAt`: general position.
-/

open scoped ContDiff Topology
open Set Manifold Module Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {v w : M → V} {x : M}

variable (F) in
/-- The point `x` is not a degenerate zero of the section `v`. -/
def IsSimpleAt (v : M → V) (x : M) : Prop :=
  v x = 0 → LinearIndependent ℝ fun i => F.deriv i v x

/-- Non-degenerate zeros in a gauge. -/
theorem isSimpleAt_iff {k : T.Index} (hk : x ∈ T.source k) (hv : F.IsDiffAt v x) :
    F.IsSimpleAt v x ↔
      (F.read k v x = 0 → Function.Injective (mfderiv I 𝓘(ℝ, V) (F.read k v) x)) := by
  have hr : F.read k v x = 0 ↔ v x = 0 := by simp [read]
  rw [IsSimpleAt, hr]
  refine imp_congr_right fun h0 => ?_
  have h1 : (fun i => mfderiv I 𝓘(ℝ, V) (F.read k v) x (T.frame i x)) =
      (F.turn k x).toLinearEquiv.toLinearMap ∘ fun i => F.deriv i v x := funext fun i => by
    have h2 := turn_deriv hk hv i
    rw [hr.2 h0, map_zero, add_zero] at h2
    exact h2.symm
  rw [← LinearMap.linearIndependent_iff _ (LinearEquiv.ker (F.turn k x).toLinearEquiv), ← h1]
  obtain ⟨b, hb⟩ := T.exists_basis_eq_frame x
  simp only [← hb]
  refine ⟨fun h => (injective_iff_map_eq_zero _).2 fun u hu => ?_, fun h => ?_⟩
  · rw [← b.sum_repr u, map_sum] at hu
    simp only [map_smul] at hu
    refine b.ext_elem_iff.2 fun i => ?_
    rw [Fintype.linearIndependent_iff.1 h _ hu i, map_zero, Finsupp.zero_apply]
  · exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
/-- The derivative of a multiple of a function at a zero. -/
private theorem mfderiv_smul_of_eq_zero {φ : M → ℝ} (hφ : MDifferentiableAt I 𝓘(ℝ) φ x)
    (hv : MDifferentiableAt I 𝓘(ℝ, V) v x) (h0 : v x = 0) (u : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, V) (fun z => φ z • v z) x u = φ x • mfderiv I 𝓘(ℝ, V) v x u := by
  have h := frameDeriv_fun_smul (fun (_ : Unit) (_ : M) => (u : E)) () hφ hv
  rw [h0, smul_zero, add_zero] at h
  exact h

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **Sard's theorem** for functions on the small open sets about a point. -/
private theorem exists_mem_nhds_regular_value (hE : finrank ℝ V = finrank ℝ E) (x₀ : M) :
    ∃ O ∈ 𝓝 x₀, ∀ W ⊆ O, IsOpen W → ∀ f : M → V, (∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, V) ∞ f x) →
      ∃ y, ∀ x ∈ W, f x = y → Function.Injective (mfderiv I 𝓘(ℝ, V) f x) := by
  borelize E
  let L : V ≃L[ℝ] E := .ofFinrankEq hE
  set φ := extChartAt I x₀
  have h1 : φ.target ∈ 𝓝 (φ x₀) := by
    have h2 := extChartAt_target_mem_nhdsWithin (I := I) x₀
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint
      BoundarylessManifold.isInteriorPoint)] at h2
  refine ⟨φ.source ∩ φ ⁻¹' interior φ.target, inter_mem (extChartAt_source_mem_nhds x₀)
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (interior_mem_nhds.2 h1)),
      fun W hWO hW f hf => ?_⟩
  have hs {z : E} (hz : z ∈ interior φ.target) : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt (mem_interior_iff_mem_nhds.1 hz)
  have hg (z) (hz : z ∈ interior φ.target ∩ φ.symm ⁻¹' W) : ContDiffAt ℝ ∞ (f ∘ φ.symm) z :=
    contMDiffAt_iff_contDiffAt.1 ((hf _ hz.2).comp z (hs hz.1))
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (Measure.addHaar : Measure E)
    (f := L ∘ f ∘ φ.symm) (s := {z ∈ interior φ.target ∩ φ.symm ⁻¹' W |
      (fderiv ℝ (L ∘ f ∘ φ.symm) z).det = 0}) (fun z hz => ((L.contDiff.contDiffAt.comp z
        (hg z hz.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  obtain ⟨y, hy⟩ := (Set.nonempty_compl (s := _ '' _)).2 fun h =>
    (isOpen_univ.measure_pos (Measure.addHaar : Measure E) univ_nonempty).ne' (h ▸ hnull)
  refine ⟨L.symm y, fun x hx hxy => ?_⟩
  obtain ⟨hxs, hxt⟩ := hWO hx
  have hinv : φ.symm (φ x) = x := φ.left_inv hxs
  have hx' : φ x ∈ interior φ.target ∩ φ.symm ⁻¹' W := ⟨hxt, by rwa [mem_preimage, hinv]⟩
  have h2 : f =ᶠ[𝓝 x] (f ∘ φ.symm) ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs] with z hz
    exact congrArg f (φ.left_inv hz).symm
  have h3 := (hg _ hx').differentiableAt (by simp)
  rw [h2.mfderiv_eq, mfderiv_comp x h3.mdifferentiableAt
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])), mfderiv_eq_fderiv]
  have h4 : (fderiv ℝ (L ∘ f ∘ φ.symm) (φ x)).det ≠ 0 := fun h0 => hy ⟨φ x, ⟨hx', h0⟩, by
    simp [hinv, hxy]⟩
  have h5 : Function.Injective (fderiv ℝ (L ∘ f ∘ φ.symm) (φ x)) :=
    ((fderiv ℝ (L ∘ f ∘ φ.symm) (φ x)).toContinuousLinearEquivOfDetNeZero h4).injective
  rw [L.comp_fderiv] at h5
  have h6 : Function.Injective (fderiv ℝ (f ∘ φ.symm) (φ x)) := fun u v huv => h5 (congrArg L huv)
  exact h6.comp (isInvertible_mfderiv_extChartAt hxs).injective

variable [T2Space M]

variable (F) in
/-- **Sections get non-degenerate zeros near a point** by a change near it. -/
theorem exists_isSimpleAt_near (hE : finrank ℝ V = finrank ℝ E) {O : Set M} {x₀ : M}
    (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ v : M → V, F.IsSmooth v → ∃ w : M → V, F.IsSmooth w ∧
      (∀ x ∉ O, w x = v x) ∧ (∀ x ∈ N, F.IsSimpleAt w x) ∧
        ∀ x, F.IsSimpleAt v x → F.IsSimpleAt w x := by
  set k := T.index x₀
  obtain ⟨O', hO', hreg⟩ := exists_mem_nhds_regular_value (I := I) hE x₀
  obtain ⟨β, -, hβV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
    (inter_mem ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀)) (inter_mem hO hO'))
  refine ⟨Function.support β, β.support_mem_nhds, fun v hv => ?_⟩
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β := β.contMDiff
  have hβk : ∀ x, β x ≠ 0 → x ∈ T.source k := fun x hx => (hβV (subset_tsupport _ hx)).1
  -- a regular value of the quotient by the square of the bump function
  let f : M → V := fun x => (β x)⁻¹ • (β x)⁻¹ • F.read k v x
  have hf : ∀ x ∈ Function.support β, ContMDiffAt I 𝓘(ℝ, V) ∞ f x := fun x hx =>
    ((hβ x).inv₀ hx).smul (((hβ x).inv₀ hx).smul (hv.contMDiffAt (hβk x hx)))
  obtain ⟨y, hy⟩ := hreg _ (fun x hx => (hβV (subset_tsupport _ hx)).2.2) β.isOpen_support f hf
  -- the change
  let s : M → V := fun x => β x • (F.turn k x).symm y
  have hs : F.IsSmooth s := isSmooth_of_forall fun x => by
    by_cases hx : x ∈ tsupport β
    · refine ⟨k, (hβV hx).1, ((hβ x).smul (contMDiffAt_const (c := y))).congr_of_eventuallyEq
        (.of_forall fun z => ?_)⟩
      simp [read, s]
    · refine ⟨T.index x, T.mem_source_index x,
        (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
      simp [read, s, hz]
  let w : M → V := fun x => v x + -β x • s x
  have hw : F.IsSmooth w := hv.add (hs.smul hβ.neg)
  have h1 : ∀ x, β x ≠ 0 → F.IsSimpleAt w x := fun x hx => by
    refine (isSimpleAt_iff (hβk x hx) (hw.isDiffAt x)).2 fun h0 => ?_
    have hr : F.read k w = fun z => F.read k v z - β z • β z • y := funext fun z => by
      simp [read, w, s, sub_eq_add_neg]
    have hfd : MDifferentiableAt I 𝓘(ℝ, V) (fun z => f z - y) x :=
      ((hf x hx).sub contMDiffAt_const).mdifferentiableAt (by simp)
    have hβd : MDifferentiableAt I 𝓘(ℝ) β x := hβ.mdifferentiableAt (by simp)
    have hfy : f x = y := by
      rw [hr, sub_eq_zero] at h0
      simp only [f, h0, inv_smul_smul₀ hx]
    have h3 : F.read k w =ᶠ[𝓝 x] fun z => β z • β z • (f z - y) := by
      filter_upwards [β.isOpen_support.mem_nhds hx] with z hz
      simp only [hr, f, smul_sub, smul_inv_smul₀ (show β z ≠ 0 from hz)]
    have h4 : mfderiv I 𝓘(ℝ, V) (fun z => f z - y) x = mfderiv I 𝓘(ℝ, V) f x :=
      (((hf x hx).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const y x)).mfderiv.trans (sub_zero (mfderiv I 𝓘(ℝ, V) f x : E →L[ℝ] V))
    rw [h3.mfderiv_eq]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h5 : β x • β x • (mfderiv I 𝓘(ℝ, V) (fun z => f z - y) x u : V) = 0 :=
      ((mfderiv_smul_of_eq_zero (v := fun z => β z • (f z - y)) hβd (hβd.smul hfd)
        (by simp [hfy]) u).trans (congrArg (β x • ·) (mfderiv_smul_of_eq_zero hβd hfd
          (by simp [hfy]) u))).symm.trans hu
    have h6 := (smul_eq_zero_iff_right hx).1 ((smul_eq_zero_iff_right hx).1 h5)
    exact (injective_iff_map_eq_zero _).1 (hy x hx hfy) u (h4 ▸ h6)
  have h2 : ∀ x, β x = 0 → F.IsSimpleAt v x → F.IsSimpleAt w x := fun x hx hr h0 => by
    have h3 : s x = 0 := by simp [s, hx]
    have h4 : ∀ i, F.deriv i w x = F.deriv i v x := fun i => by
      rw [deriv_add (hv.isDiffAt x) ((hs.smul hβ.neg).isDiffAt x),
        deriv_smul (hβ.neg.mdifferentiableAt (by simp)) (hs.isDiffAt x)]
      simp [h3, hx]
    simp only [h4]
    exact hr (by simpa [w, h3] using h0)
  refine ⟨w, hw, fun x hx => ?_, fun x hx => h1 x hx, fun x hr => ?_⟩
  · simp [w, image_eq_zero_of_notMem_tsupport fun h => hx (hβV h).2.1]
  · by_cases hx : β x = 0
    · exact h2 x hx hr
    · exact h1 x hx

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ V] in
/-- A function with an injective derivative takes its value at no other point nearby. -/
private theorem eventually_ne_of_injective_mfderiv {f : M → V}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (h : Function.Injective (mfderiv I 𝓘(ℝ, V) f x)) : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x := by
  let L : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f x
  have h1 : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, V) x f) L (range I)
    (extChartAt I x x) := hf.hasMFDerivAt.2
  have h2 := h1.eventually_ne (c := f x) ((L.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 h)).imp fun C hC => hC.2)
  rw [eventually_nhdsWithin_iff] at h2 ⊢
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually h2,
    (isOpen_extChartAt_source (I := I) x).eventually_mem (mem_extChartAt_source x)]
    with z hz hzs hzx
  have h3 := hz ⟨⟨_, rfl⟩, fun h5 => hzx ((extChartAt I x).injOn hzs (mem_extChartAt_source x) h5)⟩
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.comp_apply, id_eq, (extChartAt I x).left_inv hzs] using h3

omit [BoundarylessManifold I M] [T2Space M] in
/-- **Non-degenerate zeros are isolated.** -/
theorem IsSimpleAt.eventually_ne (hr : F.IsSimpleAt v x) (hv : F.IsDiffAt v x) :
    ∀ᶠ z in 𝓝[≠] x, v z ≠ 0 := by
  have hk := T.mem_source_index x
  have h1 : ∀ z, F.read (T.index x) v z = 0 ↔ v z = 0 := fun z => by simp [read]
  by_cases h0 : v x = 0
  · filter_upwards [eventually_ne_of_injective_mfderiv hv ((isSimpleAt_iff hk hv).1 hr
      ((h1 x).2 h0))] with z hz hz0
    exact hz (((h1 z).2 hz0).trans ((h1 x).2 h0).symm)
  · filter_upwards [(hv.continuousAt.eventually_ne (mt (h1 x).1 h0)).filter_mono nhdsWithin_le_nhds]
      with z hz using mt (h1 z).2 hz

/-- **General position in an open set** `O`: let the rank of a bundle be the dimension.  A section
without zeros in `O` outside a compact set has a change in a compact set with finitely many zeros in
`O`, none of them degenerate. -/
theorem exists_forall_isSimpleAt (hE : finrank ℝ V = finrank ℝ E) (hv : F.IsSmooth v) {O K : Set M}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) (hv0 : ∀ x ∈ O, x ∉ K → v x ≠ 0) :
    ∃ (w : M → V) (L : Set M), F.IsSmooth w ∧ IsCompact L ∧ K ⊆ L ∧ L ⊆ O ∧
      (∀ x ∉ L, w x = v x) ∧ (∀ x ∈ O, F.IsSimpleAt w x) ∧ {x ∈ O | w x = 0}.Finite := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  choose! N hN hw using fun x (hx : x ∈ K) =>
    F.exists_isSimpleAt_near hE (mem_interior_iff_mem_nhds.1 (hKL hx))
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover N hN
  have key : ∀ s : Finset M, (∀ x ∈ s, x ∈ K) → ∃ w : M → V, F.IsSmooth w ∧
      (∀ x ∉ L, w x = v x) ∧ (∀ y ∈ s, ∀ x ∈ N y, F.IsSimpleAt w x) ∧
        ∀ x, F.IsSimpleAt v x → F.IsSimpleAt w x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨v, hv, fun _ _ => rfl, by simp, fun _ => id⟩
    | insert a s _ ih =>
      intro hs
      obtain ⟨w, h1, h3, h4, h5⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨w', h1', h3', h4', h5'⟩ := hw a (hs a (Finset.mem_insert_self a s)) w h1
      refine ⟨w', h1', fun x hx => (h3' x hx).trans (h3 x hx), fun y hy x hx => ?_,
        fun x hx => h5' x (h5 x hx)⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h4' x hx
      · exact h5' x (h4 y hy x hx)
  obtain ⟨w, h1, h3, h4, h5⟩ := key t htK
  have h6 : ∀ x ∈ O, F.IsSimpleAt w x := fun x hxO => by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
      exact h4 y hy x hxy
    · exact h5 x fun h0 => (hv0 x hxO hx h0).elim
  have hKL' : K ⊆ L := hKL.trans interior_subset
  refine ⟨w, L, h1, hL, hKL', hLO, h3, h6, ?_⟩
  by_contra hinf
  obtain ⟨x, hxL, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hL
    fun x hx => by_contra fun h => hv0 x hx.1 (fun h7 => h (hKL' h7)) (h3 x h ▸ hx.2)
  exact accPt_iff_frequently_nhdsNE.1 hx (((h6 x (hLO hxL)).eventually_ne (h1.isDiffAt x)).mono
    fun y hy h => hy h.2)

end FurtherProofs.InstantonKnot.MetricBundle
