/-
The orientations of the linearised monopole equations on composites of bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.FormFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.GluedSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GivenSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SplitFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.RegularParity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedOrientations

/-!
# Orientations of composites

A bordism is composed of two others.  Then the orientation of the linearised monopole equations on
it is the product of those on the parts, up to one sign for all spin-c structures, metrics and
perturbations.  For limits which act on forms and on spinors this sign is that of the operators on
forms, and for all other limits it is the same.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsComposite.exists_hasGluedSigns_signs`
-/

open scoped Manifold ContDiff
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε}

/-- At limits which act on forms and on spinors the parity is that of the operators on forms. -/
private theorem parity_splitLimit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    [Fintype κ] [DecidableEq κ] {r : κ → ℕ} {p : ∀ k, (N k).CriticalClass → ZMod 2}
    {s : ∀ k, (N k).NormalSigns} {ρ : ∀ k, (N k).metric.FormTerm} {o : FormSigns T}
    (σ : W.NormalSigns r p s ρ o) {e : ZMod 2} (he : HasParity (o.operators 1) e)
    (c : ∀ k, (N k).SpinorTerm) :
    σ.parity (fun k => .inr (SliceDatum.splitLimit (ρ k) (c k))) = e := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := (o.orientsMoving.isOperatorClass 1).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ :=
    ((W.hasEnds_isMoving_spinors.2 c).isOperatorClass 1).exists_isInvertible
  have h1 := σ.hasParity _ 1 (corner_carried_symm_mem ((σ.isSum c 1).corner_mem hS₁ hS₂))
    (isInvertible_carried (isInvertible_together i₁ i₂))
  have h2 := hasParity_of_isAlmostComplex S.jetsI_comp_jetsI (spinorI_comp_spinorI _)
    (fun _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass) hS₂ i₂
  rw [← h1, ← he hS₁ i₁]
  push_cast at h2 ⊢
  linear_combination h2

/-- Signs depend only on the limits. -/
private theorem sgn_congr {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
    {P : S.Family Λ} (o : ∀ x, P.Signs (withLimits W.toEnd x)) {x y : ∀ k, (N k).CriticalClass}
    (h : ∀ k, x k = y k) (z : Λ × (M → PairSpace))
    (L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ) : (o x).sgn z L = (o y).sgn z L := by
  obtain rfl := funext h
  rfl

end Limits

namespace Bordism

variable {l m n : ℕ} {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
  {Y'' : Fin n → FramedSlice} {X : Bordism Y Y''} {L : Bordism Y Y'} {R : Bordism Y' Y''}

section Factor

variable {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} {N'' : ∀ i, (Y'' i).FloerData}
  {M₁ : L.Model N N'} {M₂ : R.Model N' N''} {X₁ : ℕ → Bordism Y Y''}
  {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space} {M : ∀ n, (X₁ n).Model N N''}
  {s : L.Space → ℝ} {s' : R.Space → ℝ} {r : ℕ → ℝ}
  {Z : ∀ n, LongNeck M₁.frame s M₂.frame s' (M n).frame (r n)}
  (hL : L.IsDiffeomorphism L (.refl L.Space)) (hR : R.IsDiffeomorphism R (.refl R.Space))
  (hi : ∀ n, (X₁ n).IsDiffeomorphism X (i n)) (hr : Tendsto r atTop atTop)
  (hX : ∀ n, IsNeckOf (Z n) (M n).bundle M₁.ends.swap M₂.ends)
  (hW : ∀ n, HasOuterEnds (Z n) M₁.ends.swap M₂.ends (M n).ends)
include hr hX hW

/-- The operators on forms are glued. -/
private theorem isGlueingAlong_modelForms : IsGlueingAlong atTop (fun n => (Z n).formPieces)
    (fun n => (modelForms (hi n) (M n)).operators 1) ((modelForms hL M₁).operators 1)
    ((modelForms hR M₂).operators 1) := by
  simp only [operators_modelForms]
  rw [← SpincBundle.Ends.formClass_reorder (W' := M₁.ends.swap) (f := Sum.swap)
    (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl) rfl
    (x := Sum.rec (fun k => formLimits N N' (.inr k)) fun k => formLimits N N' (.inl k))
    (by rintro (k | k) <;> exact .rfl)]
  exact MetricSlice.isGlueingAlong_forms (A := SliceDatum.toMetricSlice) hr
    (fun n => isUnion (hX n) (hW n)) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The factors of the signs** are those of the operators on forms, up to a sign which belongs to
their parities. -/
private theorem multipliesAlong_modelSigns {χ : ℕ → ℤ}
    (h : MultipliesAlong atTop (fun n => (Z n).formPieces) χ
      (fun n => (modelForms (hi n) (M n)).operators 1) (fun n => (modelForms (hi n) (M n)).sign 1)
      ((modelForms hL M₁).operators 1) ((modelForms hL M₁).sign 1)
      ((modelForms hR M₂).operators 1) ((modelForms hR M₂).sign 1)) {e e' : ZMod 2}
    (he : HasParity (L.forms.operators 1) e) (he' : HasParity (R.forms.operators 1) e') {x y w}
    (hxy : ∀ k, x (.inr k) = y (.inl k)) (hx : ∀ k, w (.inl k) = x (.inl k))
    (hy : ∀ k, w (.inr k) = y (.inr k)) (h0 : (modelSigns hL M₁).parity x = 0) :
    MultipliesAlong atTop (fun n => (Z n).pieces PairSpace
        (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_right))
      (fun n => χ n * (-1) ^ (e * e').val) (fun n => (M n).ends.operators w 1)
      (fun n => (modelSigns (hi n) (M n)).sign w 1) (M₁.ends.operators x 1)
      ((modelSigns hL M₁).sign x 1) (M₂.ends.operators y 1) ((modelSigns hR M₂).sign y 1) := by
  obtain ⟨c, -, h1⟩ := exists_multipliesAlong_composite hr hX hW (modelSigns hL M₁)
    (modelSigns hR M₂) fun n => modelSigns (hi n) (M n)
  have h2 : IsGlueingAlong atTop (fun n => (hX n).spinorPieces)
      (fun n => (M n).ends.spinorClass (fun k => Classical.arbitrary _) 1)
      (M₁.ends.spinorClass (fun k => Classical.arbitrary _) 1)
      (M₂.ends.spinorClass (fun k => Classical.arbitrary _) 1) := by
    rw [← SpincBundle.Ends.spinorClass_reorder (W' := M₁.ends.swap) (f := Sum.swap)
      (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl) rfl
      (x := fun k => Classical.arbitrary _) (by rintro (k | k) <;> exact .rfl)]
    exact isGlueingAlong_spinors hr hX hW ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h3 := eventuallyEq_of_isSum h2 (h1
      (fun k => .inr (SliceDatum.splitLimit (formLimits N N' k) (Classical.arbitrary _)))
      (fun k => .inr (SliceDatum.splitLimit (formLimits N' N'' k) (Classical.arbitrary _)))
      (fun k => .inr (SliceDatum.splitLimit (formLimits N N'' k) (Classical.arbitrary _)))
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl) h (fun n => (modelSigns (hi n) (M n)).isSum _ 1)
    ((modelSigns hL M₁).isSum _ 1) ((modelSigns hR M₂).isSum _ 1)
  rw [parity_splitLimit _ ((agreesAlong_modelForms hL M₁).hasParity M₁.isIdentification he),
    parity_splitLimit _ ((agreesAlong_modelForms hR M₂).hasParity M₂.isIdentification he')] at h3
  refine (h1 x y w hxy hx hy).congr (h3.mono fun n hn => ?_)
  beta_reduce at hn ⊢
  rw [h0, zero_mul, ZMod.val_zero, pow_zero, mul_one, ← hn, mul_assoc, neg_one_pow_mul_self,
    mul_one]

end Factor

variable {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **The orientation of a composite** is the product of those of its parts, up to one sign. -/
theorem IsComposite.exists_hasGluedSigns_signs (h : X.IsComposite L R j j') :
    ∃ ε : ℤˣ, h.HasGluedSigns X.signs L.signs R.signs ε := by
  refine h.exists_hasGluedSigns fun {s s' X₁ i} hi Z₀ => ?_
  have hL := L.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  have hR := R.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  obtain ⟨ρ, hρ, key⟩ := exists_forall_multipliesAlong_forms (fun n => (hi n).toIsDiffeomorphism) Z₀
  obtain ⟨e, he⟩ := (L.forms.orientsMoving.isOperatorClass 1).exists_hasParity
  obtain ⟨e', he'⟩ := (R.forms.orientsMoving.isOperatorClass 1).exists_hasParity
  refine ⟨fun n => ρ n * (-1) ^ (e * e').val, fun n => ?_, ?_⟩
  · rw [mul_mul_mul_comm, hρ, one_mul, neg_one_pow_mul_self]
  intro ψ hψ N N' N'' M₁ M₂ P₁ P₂ h₁ h₂ hm₁ hm₂ M Z P hP hZ hX x u y z z' hz hr hr' hu hu' v hv hvz
  have hi' (n) := (hi (ψ n)).toIsDiffeomorphism
  have h3 := key hψ hZ (isGlueingAlong_modelForms hL hR hi' hX.tendsto hX.isNeckOf hX.hasOuterEnds)
  have q₁ := (modelSigns hL M₁).areClassSigns isRegular_slices orientations degree_eq
  have q₂ := (modelSigns hR M₂).areClassSigns isRegular_slices orientations degree_eq
  have q n := (modelSigns (hi' n) (M n)).areClassSigns isRegular_slices orientations degree_eq
  have m₁ (l) : h₁.isCylindrical.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm₁
  have m₂ (l) : h₂.isCylindrical.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm₂
  have m₀ (n l) : (hP n).isCylindrical.metricAt l = 1 :=
    (MetricFrame.Metric.mk.injEq ..).mpr (hX.metric_eq_one (fun _ => hm₁) (fun _ => hm₂) n l)
  obtain ⟨o', g, ho, hg, hB⟩ := SpincBundle.Ends.exists_isGivenBy_reorder (W := M₁.ends)
    (W' := M₁.ends.swap) (f := Sum.swap) (Equiv.sumComm _ _).bijective
    (by rintro (k | k) <;> rfl) (o := q₁.signs isRegular_slices h₁.isCylindrical)
    (𝒟 := fun B => M₁.ends.operators (fun k => .inl (B k)) 1)
    (σ := fun B => (modelSigns hL M₁).sign (fun k => .inl (B k)) 1)
    (fun B => by simpa only [m₁] using q₁.isGivenBy isRegular_slices h₁.isCylindrical univ B)
  have h4 := hX.eventually_sgn_eq_of_isGivenBy (t := u)
    (o := fun n => (q n).signs isRegular_slices (hP n).isCylindrical) (o' := o')
    (o'' := q₂.signs isRegular_slices h₂.isCylindrical)
    (𝒟 := fun n B => (M n).ends.operators (fun k => .inl (B k)) 1)
    (σ := fun n B => (modelSigns (hi' n) (M n)).sign (fun k => .inl (B k)) 1)
    (𝒟'' := fun B => M₂.ends.operators (fun k => .inl (B k)) 1)
    (σ'' := fun B => (modelSigns hR M₂).sign (fun k => .inl (B k)) 1)
    (χ := fun n => ρ (ψ n) * (-1) ^ (e * e').val)
    (fun n B => by
      simpa only [m₀] using (q n).isGivenBy isRegular_slices (hP n).isCylindrical univ B) hB
    (fun B => by simpa only [m₂] using q₂.isGivenBy isRegular_slices h₂.isCylindrical univ B)
    hz hr hr' ?_ ?_ ?_ (hv.mono fun n hn => ⟨hn.1.1, hn.2.1, hn.2.2⟩) hvz
  · filter_upwards [h4] with n hn
    exact (sgn_congr ((q n).signs isRegular_slices (hP n).isCylindrical)
      (by rintro (k | k) <;> rfl) _ _).trans (hn.trans (congrArg _ (congrArg₂ _
        (ho _ _ (by rintro (k | k) <;> exact .rfl) _ _)
          (sgn_congr (q₂.signs isRegular_slices h₂.isCylindrical)
            (by rintro (k | k) <;> rfl) _ _))))
  · exact (SpincBundle.withLimits_reorder (W := M₁.ends) (f := Sum.swap)
      (Equiv.sumComm _ _).bijective (by rintro (k | k) <;> rfl)
      (by rintro (k | k) <;> exact .rfl)).ge hu
  · exact (SpincBundle.withLimits_reorder (W := M₂.ends) (f := id) Function.bijective_id
      (fun _ => rfl) (by rintro (k | k) <;> exact .rfl)).ge hu'
  · intro B B' b b₁ b₂ b₃
    have g₁ (k) : B (.inl k) = g B (.inr k) := eq_of_heq (hg B (.inl k))
    have g₂ (k) : B (.inr k) = g B (.inl k) := eq_of_heq (hg B (.inr k))
    refine multipliesAlong_modelSigns hL hR hi' hX.tendsto hX.isNeckOf hX.hasOuterEnds h3 he he'
      (fun k => congrArg Sum.inl ((g₁ k).symm.trans (b k))) (fun k => congrArg Sum.inl (g₂ k))
      (fun _ => rfl) ((modelSigns hL M₁).parity_eq_zero isRegular_slices orientations degree_eq
        h₁.isCylindrical hz.left hr ?_)
    refine (SpincBundle.withLimits_reorder (W := M₁.ends) (f := id) Function.bijective_id
      (fun _ => rfl) (y := limits x u) ?_).ge hu
    rintro (k | k)
    exacts [heq_of_eq (g₂ k ▸ b₂ k), heq_of_eq (g₁ k ▸ b₁ k)]

end Bordism

end FurtherProofs.MonopoleKnot
