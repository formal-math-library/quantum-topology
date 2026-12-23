/-
Sections of class `L²_2` over manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckHessian

/-!
# Cutting sections of class `L²_2` in a long neck

A perturbation may be differentiable only on sections of class `L²_2`, with values of class `L²_1`.
So these are cut in a long neck, and glued.  As the neck grows, the place of the cut moves away:
sections with compact support do not change when they are glued and cut.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.secondPieces`: cutting and glueing.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isExhausting_secondPieces`: the places of the cuts move
  away.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Bounded operators converge on a closed set. -/
private theorem isClosed_setOf_tendsto {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {A : ι → X →L[ℝ] Y} {c : ℝ}
    (h : ∀ᶠ i in l, ‖A i‖ ≤ c) (A₀ : X →L[ℝ] Y) :
    IsClosed {x | Tendsto (fun i => A i x) l (𝓝 (A₀ x))} := by
  have h1 : (∃ C, ∀ i : {i // ‖A i‖ ≤ c}, ‖A i‖ ≤ C) ↔
      Equicontinuous fun (i : {i // ‖A i‖ ≤ c}) x => A i x :=
    (NormedSpace.equicontinuous_TFAE fun i : {i // ‖A i‖ ≤ c} => A i.1).out 5 1
  have h2 : range (Subtype.val : {i // ‖A i‖ ≤ c} → ι) ∈ l :=
    Subtype.range_coe_subtype.symm ▸ h
  exact (congrArg IsClosed (Set.ext fun x => tendsto_comap'_iff h2)).mp
    ((h1.1 ⟨c, fun i => i.2⟩).isClosed_setOfPred_tendsto (l := comap Subtype.val l) A₀.continuous)

section Dense

variable {X X' ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup X'] {l : Filter ι} {c : ℝ}

/-- Bounded operators tend to the identity if they fix the elements of a dense set in the end. -/
private theorem tendsto_of_dense [NormedSpace ℝ X] {A : ι → X →L[ℝ] X} (hA : ∀ᶠ i in l, ‖A i‖ ≤ c)
    {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ᶠ i in l, A i x = x) (x : X) :
    Tendsto (fun i => A i x) l (𝓝 x) :=
  closure_minimal (t := {x | Tendsto (fun i => A i x) l (𝓝 x)})
    (fun _ hx => tendsto_const_nhds.congr' ((h _ hx).mono fun _ hi => hi.symm))
    (isClosed_setOf_tendsto hA (.id ℝ X)) (hD x)

/-- Bounded operators tend to the identity on linear forms if these are fixed in the end. -/
private theorem tendsto_comp_of_dense [NormedSpace ℝ X] {A : ι → X →L[ℝ] X}
    (hA : ∀ᶠ i in l, ‖A i‖ ≤ c) {D : Set (X →L[ℝ] ℝ)} (hD : Dense D)
    (h : ∀ φ ∈ D, ∀ᶠ i in l, φ ∘L A i = φ) (φ : X →L[ℝ] ℝ) :
    Tendsto (fun i => φ ∘L A i) l (𝓝 φ) := by
  have h1 : ∀ᶠ i in l, ‖(ContinuousLinearMap.compL ℝ X X ℝ).flip (A i)‖ ≤ c :=
    hA.mono fun i hi => ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (A i)).trans hi)
      fun φ => (φ.opNorm_comp_le _).trans ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right hi (norm_nonneg φ)))
  exact tendsto_of_dense h1 hD h φ

/-- Inner products with elements of dense sets are dense in the linear forms. -/
private theorem dense_inner [InnerProductSpace ℝ X] [CompleteSpace X] [InnerProductSpace ℝ X']
    [CompleteSpace X'] {D : Set X} {D' : Set X'} (hD : Dense D) (hD' : Dense D') :
    Dense {φ : X × X' →L[ℝ] ℝ | ∃ x ∈ D, ∃ x' ∈ D', ∀ v, φ v = ⟪x, v.1⟫ + ⟪x', v.2⟫} := by
  intro φ
  have h1 : innerSL ℝ ((InnerProductSpace.toDual ℝ X).symm (φ ∘L .inl ℝ _ _)) ∘L .fst ℝ X X' +
      innerSL ℝ ((InnerProductSpace.toDual ℝ X').symm (φ ∘L .inr ℝ _ _)) ∘L .snd ℝ X X' = φ := by
    ext K <;> simp
  rw [← h1]
  exact map_mem_closure₂ (f := fun (x : X) (x' : X') =>
    innerSL ℝ x ∘L .fst ℝ X X' + innerSL ℝ x' ∘L .snd ℝ X X') (by fun_prop) (hD _) (hD' _)
    fun x hx x' hx' => ⟨x, hx, x', hx', fun v => rfl⟩

/-- To glue and to cut is bounded. -/
private theorem norm_comp_le [NormedSpace ℝ X] [NormedSpace ℝ X'] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Pieces E F X X'} (hP : P.IsBoundedBy c) :
    ‖P.cut ∘L P.glue‖ ≤ |c| * |c| ∧ ‖P.cutF ∘L P.glueF‖ ≤ |c| * |c| := by
  have h := hP.mono (le_abs_self c)
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => (h.norm_cut _).trans
      ((mul_le_mul_of_nonneg_left (h.norm_glue w) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => (h.norm_cutF _).trans
      ((mul_le_mul_of_nonneg_left (h.norm_glueF w) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm)⟩

end Dense

/-- Inner products with a function only see the places where it lives. -/
private theorem inner_eq_of_ae {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {f g g' : Lp W 2 μ}
    (h : ∀ᵐ x ∂μ, f x = 0 ∨ g x = g' x) : ⟪f, g⟫ = ⟪f, g'⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae (h.mono fun x hx => ?_)
  rcases hx with hx | hx <;> simp [hx]

/-- A compact set lies before the cut in the end. -/
private theorem eventually_subset {X ι : Type*} [TopologicalSpace X] {s : X → ℝ} {l : Filter ι}
    {r : ι → ℝ} (hs : ι → Continuous s) (hr : Tendsto r l atTop) {K : Set X} (hK : IsCompact K) :
    ∀ᶠ i in l, K ⊆ {x | s x < r i / 2} := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact Eventually.of_forall hι.elim
  · obtain ⟨a, ha⟩ := (hK.image (hs i₀)).bddAbove
    filter_upwards [hr.eventually_gt_atTop (2 * a)] with i hi x hx
    have h1 := ha (mem_image_of_mem s hx)
    show s x < r i / 2
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] {n : ℕ} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {c c' : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {G' : MetricBundle T' W}
  {G'' : MetricBundle T'' W}

namespace MetricBundle

omit [FiniteDimensional ℝ V] in
/-- Inner products with a section of class `L²_1` only see the places where it lives. -/
private theorem IsJet.inner_eq {J K K' : JetSpace T' V} {w v v' : L → V} (hJ : F'.IsJet J w)
    (hK : F'.IsJet K v) (hK' : F'.IsJet K' v') (h : ∀ x ∈ tsupport w, v =ᶠ[𝓝 x] v') :
    ⟪J, K⟫ = ⟪J, K'⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  refine congrArg₂ _ (inner_eq_of_ae ?_) (inner_eq_of_ae ?_)
  · filter_upwards [hJ.fst_ae_eq, hK.fst_ae_eq, hK'.fst_ae_eq] with x h1 h2 h3
    by_cases hx : x ∈ tsupport w
    · exact .inr (h2.trans ((h x hx).self_of_nhds.trans h3.symm))
    · exact .inl (h1.trans (image_eq_zero_of_notMem_tsupport hx))
  · filter_upwards [hJ.snd_ae_eq, hK.snd_ae_eq, hK'.snd_ae_eq] with x h1 h2 h3
    by_cases hx : x ∈ tsupport w
    · exact .inr (h2.trans ((gradient_congr (h x hx)).trans h3.symm))
    · exact .inl (h1.trans (gradient_eq_zero_of_notMem_tsupport hx))

/-- Inner products with a section of class `L²_2` only see the places where it lives. -/
private theorem IsSecondJet.inner_eq {J K K' : SecondJetSpace T' V} {w v v' : L → V}
    (hJ : F'.IsSecondJet J w) (hK : F'.IsSecondJet K v) (hK' : F'.IsSecondJet K' v')
    (h : ∀ x ∈ tsupport w, v =ᶠ[𝓝 x] v') : ⟪J, K⟫ = ⟪J, K'⟫ := by
  have h1 : tsupport (F'.gradient w) ⊆ tsupport w :=
    closure_minimal (fun y hy => by_contra fun h2 =>
      hy (gradient_eq_zero_of_notMem_tsupport h2)) (isClosed_tsupport w)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ _ (hJ.fst.inner_eq hK.fst hK'.fst h) (hJ.snd.inner_eq hK.snd hK'.snd
    fun x hx => (h x (h1 hx)).eventuallyEq_nhds.mono fun y hy => gradient_congr hy)

variable (F') in
/-- The smooth sections with compact support are dense in those of class `L²_2`. -/
private theorem dense_secondJets :
    Dense {J : F'.secondJets | ∃ w, HasCompactSupport w ∧ F'.IsSecondJet J.1 w} := by
  set D := {J : F'.secondJets | ∃ w, HasCompactSupport w ∧ F'.IsSecondJet J.1 w}
  exact secondJets_induction (P := (· ∈ closure D)) (isClosed_closure (s := D))
    fun _ w hw hJ => subset_closure ⟨w, hw, hJ⟩

variable (F' F'') in
/-- Inner products with smooth sections with compact support are dense in the linear forms. -/
private theorem dense_linearForms : Dense {φ : F'.secondJets × F''.secondJets →L[ℝ] ℝ |
    ∃ J ∈ {J : F'.secondJets | ∃ w, HasCompactSupport w ∧ F'.IsSecondJet J.1 w},
      ∃ J' ∈ {J : F''.secondJets | ∃ w, HasCompactSupport w ∧ F''.IsSecondJet J.1 w},
        ∀ K, φ K = ⟪J, K.1⟫ + ⟪J', K.2⟫} :=
  dense_inner F'.dense_secondJets F''.dense_secondJets

variable (F') in
/-- The smooth sections with compact support are dense in those of class `L²_1`. -/
private theorem dense_jets :
    Dense {J : F'.jets | ∃ w, HasCompactSupport w ∧ F'.IsJet J.1 w} := by
  set D := {J : F'.jets | ∃ w, HasCompactSupport w ∧ F'.IsJet J.1 w}
  exact jets_induction (P := (· ∈ closure D)) (isClosed_closure (s := D))
    fun _ w hw hJ => subset_closure ⟨w, hw, hJ⟩

end MetricBundle

variable [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

namespace MetricFrame.IsSharedCutoff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {G : MetricBundle T W}
  {j : OpenPartialHomeomorph L M} {δ : ℝ} {χ : L → ℝ} {χ' : M → ℝ}
  {j₂ : OpenPartialHomeomorph R M} {δ₂ : ℝ} {χ₂ : R → ℝ} {χ₂' : M → ℝ} {U : Set L}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ V] in
/-- Cutting off and going back multiplies with the square of the cut-off. -/
private theorem smul_smul_symm (h : T'.IsSharedCutoff T j δ χ χ') (w : M → V) (y : M) :
    χ' y • (χ (j.symm y) • w (j (j.symm y))) = χ' y ^ 2 • w y := by
  by_cases hy : y ∈ j.target
  · rw [j.right_inv hy, ← h.apply_eq _ (j.map_target hy), j.right_inv hy, smul_smul, sq]
  · rw [h.symm.eq_zero hy, zero_smul, sq, zero_mul, zero_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] [FiniteDimensional ℝ V] in
/-- Where one cut-off is one, the other one vanishes. -/
private theorem smul_smul_eq_zero (h : T'.IsSharedCutoff T j δ χ χ')
    (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1) {x : L} (hx : χ x = 1) (p : V) :
    χ₂' (j x) • p = 0 := by
  have hxj : x ∈ j.source := by
    by_contra hxj
    exact one_ne_zero (hx.symm.trans (h.eq_zero hxj))
  have h1 := hsum (j x)
  rw [h.apply_eq x hxj, hx, one_pow, add_eq_left, sq_eq_zero_iff] at h1
  rw [h1, zero_smul]

section Second

variable (h : T'.IsSharedCutoff T j δ χ χ') (hc : T.HasHessianBound χ' c)
  (hF' : F'.IsIdentification F j) (h₂ : T''.IsSharedCutoff T j₂ δ₂ χ₂ χ₂')
  (hc₂ : T.HasHessianBound χ₂' c') (hF'' : F''.IsIdentification F j₂)
  (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1)

include hsum in
/-- **A section of class `L²_2` is glued from its two parts** if the squares of the cut-offs have
the sum one. -/
theorem cutSecondJets_symm_cutSecondJets_add (J : F.secondJets) :
    h.symm.cutSecondJets (h.hasHessianBound hc) hF'.symm (h.cutSecondJets hc hF' J) +
      h₂.symm.cutSecondJets (h₂.hasHessianBound hc₂) hF''.symm (h₂.cutSecondJets hc₂ hF'' J) =
        J := by
  refine MetricBundle.secondJets_induction (P := fun J =>
    (h.symm.cutSecondJets (h.hasHessianBound hc) hF'.symm ∘L h.cutSecondJets hc hF' +
      h₂.symm.cutSecondJets (h₂.hasHessianBound hc₂) hF''.symm ∘L h₂.cutSecondJets hc₂ hF'') J = J)
    (isClosed_eq (ContinuousLinearMap.continuous _) continuous_id) (fun J w _ hJ => ?_) J
  have h3 := (h.symm.isSecondJet_cutSecondJets (h.hasHessianBound hc) hF'.symm
    (h.isSecondJet_cutSecondJets hc hF' hJ)).add (h₂.symm.isSecondJet_cutSecondJets
      (h₂.hasHessianBound hc₂) hF''.symm (h₂.isSecondJet_cutSecondJets hc₂ hF'' hJ))
  simp only [h.smul_smul_symm, h₂.smul_smul_symm, ← add_smul, hsum, one_smul] at h3
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (h3.fst.eq hJ.fst) (h3.snd.eq hJ.snd)))

omit [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
include hsum in
/-- A section which lives where the cut-off is one only sees sections over the same half. -/
private theorem inner_cut_glue {J : F'.secondJets} {w : L → V} (hJ : F'.IsSecondJet J.1 w)
    (hU : IsOpen U) (hw : tsupport w ⊆ U) (h1 : ∀ x ∈ U, χ x = 1) (K : F'.secondJets)
    (K₂ : F''.secondJets) :
    ⟪J, h.cutSecondJets hc hF' (h.symm.cutSecondJets (h.hasHessianBound hc) hF'.symm K +
      h₂.symm.cutSecondJets (h₂.hasHessianBound hc₂) hF''.symm K₂)⟫ = ⟪J, K⟫ := by
  have e1 : ⟪J, h.cutSecondJets hc hF' (h.symm.cutSecondJets (h.hasHessianBound hc) hF'.symm K)⟫ =
      ⟪J, K⟫ := by
    refine MetricBundle.secondJets_induction (P := fun K => ⟪J, h.cutSecondJets hc hF'
      (h.symm.cutSecondJets (h.hasHessianBound hc) hF'.symm K)⟫ = ⟪J, K⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => ?_) K
    refine hJ.inner_eq (h.isSecondJet_cutSecondJets hc hF'
      (h.symm.isSecondJet_cutSecondJets (h.hasHessianBound hc) hF'.symm hK)) hK fun x hx => ?_
    filter_upwards [hU.mem_nhds (hw hx)] with y hy
    exact (h.symm.smul_smul_symm v y).trans (by rw [h1 y hy, one_pow, one_smul])
  have e2 : ⟪J, h.cutSecondJets hc hF' (h₂.symm.cutSecondJets (h₂.hasHessianBound hc₂) hF''.symm
      K₂)⟫ = 0 := by
    refine MetricBundle.secondJets_induction (P := fun K => ⟪J, h.cutSecondJets hc hF'
      (h₂.symm.cutSecondJets (h₂.hasHessianBound hc₂) hF''.symm K)⟫ = 0)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => ?_) K₂
    refine (hJ.inner_eq (h.isSecondJet_cutSecondJets hc hF' (h₂.symm.isSecondJet_cutSecondJets
      (h₂.hasHessianBound hc₂) hF''.symm hK)) .zero fun x hx => ?_).trans (inner_zero_right _)
    filter_upwards [hU.mem_nhds (hw hx)] with y hy
    rw [h.smul_smul_eq_zero hsum (h1 y hy), smul_zero]
    rfl
  rw [map_add, inner_add_right, e1, e2, add_zero]

end Second

section First

variable (h : T'.IsSharedCutoff T j δ χ χ') (hG' : G'.IsIdentification G j) {J : G'.jets}
  {w : L → W}

/-- A section which lives where the cut-off is one does not change when it is glued and cut. -/
private theorem cut_glue_eq (hJ : G'.IsJet J.1 w) (h1 : ∀ x, w x ≠ 0 → χ x = 1) :
    h.cutJets hG' (h.symm.cutJets hG'.symm J) = J := by
  refine Subtype.ext (MetricBundle.IsJet.eq ((congrArg (G'.IsJet _) (funext fun x => ?_)).mp
    (h.isJet_cutJets hG' (h.symm.isJet_cutJets hG'.symm hJ))) hJ)
  refine (h.symm.smul_smul_symm w x).trans ?_
  by_cases hx : w x = 0
  · rw [hx, smul_zero]
  · rw [h1 x hx, one_pow, one_smul]

omit [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] in
/-- A section which lives where one cut-off is one vanishes in the other half. -/
private theorem cut_glue_eq_zero (h₂ : T''.IsSharedCutoff T j₂ δ₂ χ₂ χ₂')
    (hG'' : G''.IsIdentification G j₂) (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1)
    (hJ : G'.IsJet J.1 w) (h1 : ∀ x, w x ≠ 0 → χ x = 1) :
    h₂.cutJets hG'' (h.symm.cutJets hG'.symm J) = 0 := by
  refine Subtype.ext (MetricBundle.IsJet.eq ((congrArg (G''.IsJet _) (funext fun x => ?_)).mp
    (h₂.isJet_cutJets hG'' (h.symm.isJet_cutJets hG'.symm hJ))) .zero)
  by_cases hx : w (j.symm (j₂ x)) = 0
  · rw [hx, smul_zero, smul_zero]
    rfl
  by_cases hx₂ : x ∈ j₂.source
  · by_cases hy : j₂ x ∈ j.target
    · have h2 := h.smul_smul_eq_zero hsum (h1 _ hx) (w (j.symm (j₂ x)))
      rw [j.right_inv hy, h₂.apply_eq x hx₂] at h2
      rw [smul_comm, h2, smul_zero]
      rfl
    · rw [h.symm.eq_zero hy, zero_smul, smul_zero]
      rfl
  · rw [h₂.eq_zero hx₂, zero_smul]
    rfl

end First

end MetricFrame.IsSharedCutoff

namespace LongNeck

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {G : MetricBundle T W} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) (hc : T.HasHessianBound X.time c)
  (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
  (hG' : G'.IsIdentification G X.left) (hG'' : G''.IsIdentification G X.right)

/-- **Sections of class `L²_2` are cut in the neck**, and so are the values of an operator of first
order. -/
def secondPieces : Pieces F.secondJets G.jets (F'.secondJets × F''.secondJets)
    (G'.jets × G''.jets) where
  cut := (X.isSharedCutoff.cutSecondJets (X.hasHessianBound hc) hF').prod
    (X.swap.isSharedCutoff.cutSecondJets (X.swap.hasHessianBound hc.neg) hF'')
  cutF := (X.isSharedCutoff.cutJets hG').prod (X.swap.isSharedCutoff.cutJets hG'')
  glue := (X.isSharedCutoff.symm.cutSecondJets
      (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) hF'.symm).coprod
    (X.swap.isSharedCutoff.symm.cutSecondJets
      (X.swap.isSharedCutoff.hasHessianBound (X.swap.hasHessianBound hc.neg)) hF''.symm)
  glueF := (X.isSharedCutoff.symm.cutJets hG'.symm).coprod
    (X.swap.isSharedCutoff.symm.cutJets hG''.symm)
  glue_cut := X.isSharedCutoff.cutSecondJets_symm_cutSecondJets_add (X.hasHessianBound hc) hF'
    X.swap.isSharedCutoff (X.swap.hasHessianBound hc.neg) hF'' X.neckLeft_sq_add
  glueF_cutF := X.isSharedCutoff.cutJets_symm_cutJets_add hG' X.swap.isSharedCutoff hG''
    X.neckLeft_sq_add

/-- Cutting and glueing are bounded for long necks. -/
theorem isBoundedBy_secondPieces (hr : max neckSlope 1 ≤ r) :
    (X.secondPieces hc hF' hF'' hG' hG'').IsBoundedBy
      (4 * (3 + neckBend + neckSlope * c)) := by
  have h0 : 0 ≤ neckBend := Real.iSup_nonneg fun t => abs_nonneg _
  have h1 : 0 ≤ neckSlope * c := mul_nonneg neckSlope_nonneg hc.nonneg
  have h2 : neckSlope / r ≤ 1 := (div_le_one X.pos).2 ((le_max_left _ _).trans hr)
  have h3 : 1 ≤ r := (le_max_right _ _).trans hr
  have h4 := div_le_self h0 (one_le_pow₀ h3 (n := 2))
  have h5 := div_le_self h1 h3
  have h6 : 2 * (1 + 2 * (neckSlope / r) + (neckBend / r ^ 2 + neckSlope * c / r)) ≤
      2 * (3 + neckBend + neckSlope * c) := by linarith
  have h7 : 1 + neckSlope / r ≤ 2 * (3 + neckBend + neckSlope * c) := by linarith
  have h8 : 2 * (3 + neckBend + neckSlope * c) ≤ 4 * (3 + neckBend + neckSlope * c) := by linarith
  refine ⟨fun J => ?_, fun w => ?_, fun J => ?_, fun w => ?_⟩
  · exact (Prod.norm_def _).trans_le (max_le
      ((X.isSharedCutoff.norm_cutSecondJets_le (X.hasHessianBound hc) hF' J).trans
        (mul_le_mul_of_nonneg_right (h6.trans h8) (norm_nonneg J)))
      ((X.swap.isSharedCutoff.norm_cutSecondJets_le (X.swap.hasHessianBound hc.neg) hF'' J).trans
        (mul_le_mul_of_nonneg_right (h6.trans h8) (norm_nonneg J))))
  · exact (Prod.norm_def _).trans_le (max_le ((X.isSharedCutoff.norm_cutJets_le hG' w).trans
        (mul_le_mul_of_nonneg_right (h7.trans h8) (norm_nonneg w)))
      ((X.swap.isSharedCutoff.norm_cutJets_le hG'' w).trans
        (mul_le_mul_of_nonneg_right (h7.trans h8) (norm_nonneg w))))
  · have h9 := (X.isSharedCutoff.symm.norm_cutSecondJets_le
      (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) hF'.symm J.1).trans
        (mul_le_mul h6 (norm_fst_le J) (norm_nonneg _) (by linarith))
    have h10 := (X.swap.isSharedCutoff.symm.norm_cutSecondJets_le
      (X.swap.isSharedCutoff.hasHessianBound (X.swap.hasHessianBound hc.neg)) hF''.symm J.2).trans
        (mul_le_mul h6 (norm_snd_le J) (norm_nonneg _) (by linarith))
    exact (norm_add_le _ _).trans ((add_le_add h9 h10).trans_eq (by ring))
  · have h9 := (X.isSharedCutoff.symm.norm_cutJets_le hG'.symm w.1).trans
        (mul_le_mul h7 (norm_fst_le w) (norm_nonneg _) (by linarith))
    have h10 := (X.swap.isSharedCutoff.symm.norm_cutJets_le hG''.symm w.2).trans
        (mul_le_mul h7 (norm_snd_le w) (norm_nonneg _) (by linarith))
    exact (norm_add_le _ _).trans ((add_le_add h9 h10).trans_eq (by ring))

/-- Sections which live before the cut do not change when they are glued and cut. -/
private theorem cutF_glueF_eq {K : G'.jets × G''.jets} {w : L → W} {w' : R → W}
    (hK : G'.IsJet K.1.1 w) (hK' : G''.IsJet K.2.1 w') (hw : tsupport w ⊆ {x | s x < r / 2})
    (hw' : tsupport w' ⊆ {x | s' x < r / 2}) :
    (X.secondPieces hc hF' hF'' hG' hG'').cutF
      ((X.secondPieces hc hF' hF'' hG' hG'').glueF K) = K := by
  have h1 (x : L) (hx : w x ≠ 0) : PropertyP.neckLeft (s x / r - 1) = 1 :=
    (X.eventuallyEq_one (hw (subset_tsupport w hx))).self_of_nhds
  have h2 (x : R) (hx : w' x ≠ 0) : PropertyP.neckLeft (s' x / r - 1) = 1 :=
    (X.swap.eventuallyEq_one (hw' (subset_tsupport w' hx))).self_of_nhds
  refine Prod.ext ((map_add (X.isSharedCutoff.cutJets hG') _ _).trans ?_)
    ((map_add (X.swap.isSharedCutoff.cutJets hG'') _ _).trans ?_)
  · exact (congrArg₂ (· + ·) (X.isSharedCutoff.cut_glue_eq hG' hK h1)
      (X.swap.isSharedCutoff.cut_glue_eq_zero hG'' X.isSharedCutoff hG'
        (fun y => (add_comm _ _).trans (X.neckLeft_sq_add y)) hK' h2)).trans (add_zero _)
  · exact (congrArg₂ (· + ·) (X.isSharedCutoff.cut_glue_eq_zero hG' X.swap.isSharedCutoff hG''
      X.neckLeft_sq_add hK h1) (X.swap.isSharedCutoff.cut_glue_eq hG'' hK' h2)).trans (zero_add _)

/-- Linear forms given by sections which live before the cut do not see the change. -/
private theorem comp_cut_glue_eq {φ : F'.secondJets × F''.secondJets →L[ℝ] ℝ} {J : F'.secondJets}
    {J' : F''.secondJets} (hφ : ∀ K, φ K = ⟪J, K.1⟫ + ⟪J', K.2⟫) {w : L → V} {w' : R → V}
    (hJ : F'.IsSecondJet J.1 w) (hJ' : F''.IsSecondJet J'.1 w')
    (hw : tsupport w ⊆ {x | s x < r / 2}) (hw' : tsupport w' ⊆ {x | s' x < r / 2}) :
    φ ∘L (X.secondPieces hc hF' hF'' hG' hG'').cut ∘L (X.secondPieces hc hF' hF'' hG' hG'').glue =
      φ := by
  refine ContinuousLinearMap.ext fun K => (hφ _).trans ((congrArg₂ (· + ·) ?_ ?_).trans (hφ K).symm)
  · exact X.isSharedCutoff.inner_cut_glue (X.hasHessianBound hc) hF' X.swap.isSharedCutoff
      (X.swap.hasHessianBound hc.neg) hF'' X.neckLeft_sq_add hJ
        (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const) hw
          (fun _ hx => (X.eventuallyEq_one hx).self_of_nhds) K.1 K.2
  · exact (congrArg (fun u => ⟪J', X.swap.isSharedCutoff.cutSecondJets
      (X.swap.hasHessianBound hc.neg) hF'' u⟫) (add_comm _ _)).trans
        (X.swap.isSharedCutoff.inner_cut_glue (X.swap.hasHessianBound hc.neg) hF'' X.isSharedCutoff
          (X.hasHessianBound hc) hF' (fun y => (add_comm _ _).trans (X.neckLeft_sq_add y)) hJ'
            (isOpen_lt X.isNeckTime_right.contMDiff.continuous continuous_const) hw'
              (fun _ hx => (X.swap.eventuallyEq_one hx).self_of_nhds) K.2 K.1)

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {G : ∀ i, MetricBundle (T i) W} {r : ι → ℝ}

variable (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (hr : Tendsto r l atTop)
  (hc : ∀ i, (T i).HasHessianBound (X i).time c) (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
  (hF'' : ∀ i, F''.IsIdentification (F i) (X i).right)
  (hG' : ∀ i, G'.IsIdentification (G i) (X i).left)
  (hG'' : ∀ i, G''.IsIdentification (G i) (X i).right)

include hr

/-- Glueing and cutting tends to the identity. -/
private theorem tendsto_glueF (K : G'.jets × G''.jets) :
    Tendsto (fun i => ((X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i)).cutF
      (((X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i)).glueF K)) l (𝓝 K) := by
  refine tendsto_of_dense ((hr.eventually_ge_atTop _).mono fun i hi => (norm_comp_le
    ((X i).isBoundedBy_secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) hi)).2)
      (G'.dense_jets.prod G''.dense_jets) (fun K hK => ?_) K
  obtain ⟨⟨w, hw, hJ⟩, w', hw', hJ'⟩ := hK
  filter_upwards [eventually_subset (fun i => (X i).isNeckTime_left.contMDiff.continuous) hr hw,
    eventually_subset (fun i => (X i).isNeckTime_right.contMDiff.continuous) hr hw'] with i hi hi'
  exact (X i).cutF_glueF_eq (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) hJ hJ' hi hi'

/-- Glueing and cutting tends to the identity on linear forms. -/
private theorem tendsto_comp (φ : F'.secondJets × F''.secondJets →L[ℝ] ℝ) :
    Tendsto (fun i => φ ∘L ((X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i)).cut ∘L
      ((X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i)).glue) l (𝓝 φ) := by
  refine tendsto_comp_of_dense ((hr.eventually_ge_atTop _).mono fun i hi => (norm_comp_le
    ((X i).isBoundedBy_secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) hi)).1)
      (MetricBundle.dense_linearForms F' F'') (fun φ hφ => ?_) φ
  obtain ⟨J, ⟨w, hw, hJ⟩, J', ⟨w', hw', hJ'⟩, hφ⟩ := hφ
  filter_upwards [eventually_subset (fun i => (X i).isNeckTime_left.contMDiff.continuous) hr hw,
    eventually_subset (fun i => (X i).isNeckTime_right.contMDiff.continuous) hr hw'] with i hi hi'
  exact (X i).comp_cut_glue_eq (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) hφ hJ hJ' hi hi'

/-- **The places of the cuts move away** as the necks grow. -/
theorem isExhausting_secondPieces :
    IsExhausting l fun i => (X i).secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) :=
  ⟨⟨_, (hr.eventually_ge_atTop _).mono fun i hi =>
    (X i).isBoundedBy_secondPieces (hc i) (hF' i) (hF'' i) (hG' i) (hG'' i) hi⟩,
    tendsto_glueF X hr hc hF' hF'' hG' hG'', tendsto_comp X hr hc hF' hF'' hG' hG''⟩

end LongNeck

end FurtherProofs.InstantonKnot
