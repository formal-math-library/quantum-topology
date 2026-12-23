/-
The orientations of the linearised monopole equations on bordisms with joined ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.FormFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.GluedSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GivenSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SplitFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.RegularParity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReorderedOrientations

/-!
# Orientations and joined ends

Two ends of a bordism are joined by another bordism, and the slice between them has one generator.
Then the orientation of the linearised monopole equations on the result is the product of those on
the parts, up to one sign for all spin-c structures, metrics and perturbations.  This sign is that
of the operators on forms and one which belongs to the degree of the generator.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsClosure.exists_hasGluedSigns_signs`
-/

open scoped Manifold ContDiff
open Set Manifold Filter Function MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
  {X : Bordism Y Y'} {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
  {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {D : K.FloerData}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}

private theorem bijective_right : Bijective (Sum.elim (fun b => bif b then .inl 0 else .inr 0)
    Empty.elim : Bool ⊕ Empty → Fin 1 ⊕ Fin 1) := by decide

private theorem bijective_whole :
    Bijective (Sum.elim id Empty.elim : (Fin m ⊕ Fin n) ⊕ Empty → Fin m ⊕ Fin n) :=
  ⟨by
    rintro (j | ⟨⟨⟩⟩) (k | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl h, fun k => ⟨.inl k, rfl⟩⟩

/-- The limits `F (x k)` at the ends. -/
private def labels {A : SliceDatum → Type*} (F : ∀ N : SliceDatum, A N → N.Label) {m n : ℕ}
    {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {N : ∀ i, (Y i).FloerData}
    {N' : ∀ i, (Y' i).FloerData} (x : ∀ k, A (slices N N' k)) (k : Fin m ⊕ Fin n) :
    (slices N N' k).Label := F _ (x k)

private theorem heq_labels {A : SliceDatum → Type*} {F : ∀ N : SliceDatum, A N → N.Label}
    {m' n' : ℕ} {Z : Fin m' → FramedSlice} {Z' : Fin n' → FramedSlice} {P : ∀ i, (Z i).FloerData}
    {P' : ∀ i, (Z' i).FloerData} {x : ∀ k, A (slices N N' k)} {y : ∀ k, A (slices P P' k)}
    {k : Fin m ⊕ Fin n} {k' : Fin m' ⊕ Fin n'} (h : slices N N' k = slices P P' k')
    (hxy : HEq (x k) (y k')) : HEq (labels F x k) (labels F y k') := by
  have key {B B' : SliceDatum} (hB : B = B') {a : A B} {b : A B'} (hab : HEq a b) :
      HEq (F B a) (F B' b) := by
    subst hB
    rw [eq_of_heq hab]
  exact key h hxy

section Factor

variable {M₁ : L.Model (consData D N) (consData D N')} {M₂ : R.Model (fun _ => D) fun _ => D}
  {X₁ : ℕ → Bordism Y Y'} {i : ∀ n, OpenPartialHomeomorph (X₁ n).Space X.Space}
  {M : ∀ n, (X₁ n).Model N N'} {t : L.Space → ℝ} {t' : R.Space → ℝ} {r : ℕ → ℝ}
  {Z : ∀ n, LongNeck M₁.frame t M₂.frame t' (M n).frame (r n)}
  {W' : M₁.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) (slices N N'))
    (Sum.elim (fun b => bif b then 1 else -1) (Sum.elim (fun _ => -1) fun _ => 1))}
  {W'' : M₂.bundle.Ends (Sum.elim (fun b => (bif b then D else D).toSliceDatum) Empty.elim)
    (Sum.elim (fun b => bif b then -1 else 1) Empty.elim)}
  {W : ∀ n, (M n).bundle.Ends (Sum.elim (slices N N') Empty.elim)
    (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim)}
  (hL : L.IsDiffeomorphism L (.refl L.Space)) (hR : R.IsDiffeomorphism R (.refl R.Space))
  (hi : ∀ n, (X₁ n).IsDiffeomorphism X (i n)) (hr : Tendsto r atTop atTop)
  (hW' : ∀ k, W'.toEnd k = M₁.ends.toEnd (closureEnd k)) (ht' : W'.time = M₁.ends.time)
  (hW'' : ∀ b, W''.toEnd (.inl b) = M₂.ends.toEnd (bif b then .inl 0 else .inr 0))
  (ht'' : W''.time = M₂.ends.time) (hW : ∀ n k, (W n).toEnd (.inl k) = (M n).ends.toEnd k)
  (ht : ∀ n, (W n).time = (M n).ends.time) (hX : ∀ n, IsNeckOf (Z n) (M n).bundle W' W'')
  (hZ : ∀ n, HasOuterEnds (Z n) W' W'' (W n))
include hr hW' ht' hW'' ht'' hW ht hX hZ

/-- The operators on forms are glued. -/
private theorem isGlueingAlong_modelForms : IsGlueingAlong atTop (fun n => (Z n).formPieces)
    (fun n => (modelForms (hi n) (M n)).operators 1) ((modelForms hL M₁).operators 1)
    ((modelForms hR M₂).operators 1) := by
  let x : ∀ k, (Sum.elim (fun b => (bif b then D else D).toSliceDatum) (slices N N')
      k).metric.FormTerm :=
    Sum.rec (fun b => formLimits (fun _ : Fin 1 => bif b then D else D) (fun _ : Fin 1 => D)
      (.inl 0)) (formLimits N N')
  have h1 := MetricSlice.isGlueingAlong_forms (A := SliceDatum.toMetricSlice) hr
    (fun n => isUnion (hX n) (hZ n)) (x := x) (y := Sum.rec (fun b => x (.inl b)) fun k => k.elim)
    (w := Sum.rec (formLimits N N') fun k => k.elim) ⟨fun _ => rfl, fun _ => rfl, fun k => k.elim⟩
  simp only [operators_modelForms]
  rw [← SpincBundle.Ends.formClass_reorder bijective_closureEnd hW' ht' (x := x)
      (by rintro ((_ | _) | i | i) <;> exact .rfl),
    ← SpincBundle.Ends.formClass_reorder bijective_right (Sum.rec hW'' fun k => k.elim) ht''
      (x := Sum.rec (fun b => x (.inl b)) fun k => k.elim)
      (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl)]
  simp only [← fun n => SpincBundle.Ends.formClass_reorder bijective_whole
    (Sum.rec (hW n) fun k => k.elim) (ht n) (x := Sum.rec (formLimits N N') fun k => k.elim)
    (y := formLimits N N') (by rintro (k | ⟨⟨⟩⟩); exact .rfl)]
  exact h1

/-- The operators on spinors are glued. -/
private theorem isGlueingAlong_spinors_of_ends (a : ∀ N : SliceDatum, N.SpinorTerm) :
    IsGlueingAlong atTop (fun n => (hX n).spinorPieces)
      (fun n => (M n).ends.spinorClass (fun _ => a _) 1)
      (M₁.ends.spinorClass (fun _ => a _) 1) (M₂.ends.spinorClass (fun _ => a _) 1) := by
  have h1 := isGlueingAlong_spinors hr hX hZ (x := fun _ => a _) (y := fun _ => a _)
    (w := fun _ => a _) ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rw [← SpincBundle.Ends.spinorClass_reorder bijective_closureEnd hW' ht' (x := fun _ => a _)
      (by rintro ((_ | _) | i | i) <;> exact .rfl),
    ← SpincBundle.Ends.spinorClass_reorder bijective_right (Sum.rec hW'' fun k => k.elim) ht''
      (x := fun _ => a _) (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl)]
  simp only [← fun n => SpincBundle.Ends.spinorClass_reorder bijective_whole
    (Sum.rec (hW n) fun k => k.elim) (ht n) (x := fun _ => a _) (y := fun _ => a _)
    (by rintro (k | ⟨⟨⟩⟩); exact .rfl)]
  exact h1

/-- **The factors of the signs** at monopoles are those of the operators on forms, up to a sign
which belongs to the degrees on the joined ends. -/
private theorem multipliesAlong_modelSigns {χ : ℕ → ℤ}
    (hχ : MultipliesAlong atTop (fun n => (Z n).formPieces) χ
      (fun n => (modelForms (hi n) (M n)).operators 1) (fun n => (modelForms (hi n) (M n)).sign 1)
      ((modelForms hL M₁).operators 1) ((modelForms hL M₁).sign 1)
      ((modelForms hR M₂).operators 1) ((modelForms hR M₂).sign 1))
    {x : ∀ k, (slices (consData D N) (consData D N') k).Monopole}
    {y : ∀ k, (slices (fun _ : Fin 1 => D) (fun _ : Fin 1 => D) k).Monopole}
    {w : ∀ k, (slices N N' k).Monopole} (h0 : HEq (x (.inl 0)) (y (.inr 0)))
    (h0' : HEq (x (.inr 0)) (y (.inl 0))) (h1 : ∀ i, HEq (w (.inl i)) (x (.inl i.succ)))
    (h1' : ∀ i, HEq (w (.inr i)) (x (.inr i.succ)))
    (hx : (modelSigns hL M₁).parity (fun k => .inl (x k)) = 0)
    (hy : (modelSigns hR M₂).parity (fun k => .inl (y k)) = 0) {e : ZMod 2}
    (he : D.parity (y (.inl 0)).toClass = e) (he' : D.parity (y (.inr 0)).toClass = e) :
    MultipliesAlong atTop (fun n => (Z n).pieces PairSpace
        (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (hX n).isIdentification_plus_right))
      (fun n => χ n * (-1) ^ e.val) (fun n => (M n).ends.operators (fun k => .inl (w k)) 1)
      (fun n => (modelSigns (hi n) (M n)).sign (fun k => .inl (w k)) 1)
      (M₁.ends.operators (fun k => .inl (x k)) 1)
      ((modelSigns hL M₁).sign (fun k => .inl (x k)) 1)
      (M₂.ends.operators (fun k => .inl (y k)) 1)
      ((modelSigns hR M₂).sign (fun k => .inl (y k)) 1) := by
  obtain ⟨c, -, h⟩ := exists_multipliesAlong_closure hr hW' ht' hW'' ht'' hW ht hX hZ
    (modelSigns hL M₁) (modelSigns hR M₂) fun n => modelSigns (hi n) (M n)
  let a (N : SliceDatum) : N.SpinorTerm := Classical.arbitrary _
  let F (N : SliceDatum) (b : N.metric.FormTerm) : N.Label := .inr (SliceDatum.splitLimit b (a N))
  have h2 := h (labels F (formLimits _ _)) (labels F (formLimits _ _)) (labels F (formLimits _ _))
    (heq_labels rfl .rfl) (heq_labels rfl .rfl) (fun _ => heq_labels rfl .rfl)
    fun _ => heq_labels rfl .rfl
  have h3 := eventuallyEq_of_isSum
    (isGlueingAlong_spinors_of_ends hr hW' ht' hW'' ht'' hW ht hX hZ a) h2 hχ
    (fun n => (modelSigns (hi n) (M n)).isSum _ 1) ((modelSigns hL M₁).isSum _ 1)
    ((modelSigns hR M₂).isSum _ 1)
  have h4 := h (labels (fun _ => .inl) x) (labels (fun _ => .inl) y) (labels (fun _ => .inl) w)
    (heq_labels rfl h0) (heq_labels rfl h0') (fun i => heq_labels rfl (h1 i))
    fun i => heq_labels rfl (h1' i)
  refine h4.congr (h3.mono fun n hn => ?_)
  have e1 : (labels F (formLimits (fun _ : Fin 1 => D) fun _ : Fin 1 => D) (.inl 0)).degree
    D.parity = 0 := rfl
  have e2 (k) : (labels F (formLimits N N') (.inl k)).degree (N k).parity = 0 := rfl
  have e3 : (modelSigns hL M₁).parity (labels (fun _ => .inl) x) = 0 := hx
  have e4 : (modelSigns hR M₂).parity (labels (fun _ => .inl) y) = 0 := hy
  have e5 : (labels (fun _ => .inl) y (.inl 0)).degree D.parity = e := he
  have e6 : (labels (fun _ => .inl) y (.inr 0)).degree D.parity = e := he'
  simp only [e1, e2, Finset.sum_const_zero, mul_zero, zero_mul, add_zero, ZMod.val_zero, pow_zero,
    mul_one] at hn
  simp only [hn, e3, e4, e5, e6, zero_add, mul_one, CharTwo.add_self_eq_zero, zero_mul, add_zero]

end Factor

variable {j : OpenPartialHomeomorph L.Space X.Space} {j' : OpenPartialHomeomorph R.Space X.Space}

/-- **The orientation of a bordism with joined ends** is the product of those of its parts, up to
one sign, if the slice between them has one generator. -/
theorem IsClosure.exists_hasGluedSigns_signs (h : X.IsClosure L R j j') (s : D.CriticalClass)
    (hs : ∀ a, a = s) : ∃ ε : ℤˣ, h.HasGluedSigns X.signs L.signs R.signs s ε := by
  refine h.exists_hasGluedSigns fun {t t' X₁ i} hi Z₀ => ?_
  have hL := L.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  have hR := R.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  obtain ⟨ρ, hρ, key⟩ := exists_forall_multipliesAlong_forms (fun n => (hi n).toIsDiffeomorphism) Z₀
  refine ⟨fun n => ρ n * (-1) ^ (D.parity s).val, fun n => ?_, ?_⟩
  · rw [mul_mul_mul_comm, hρ, one_mul, neg_one_pow_mul_self]
  intro ψ hψ N N' M₁ M₂ W' W'' hW' ht' hW'' ht'' P₁ P₂ h₁ h₂ hm₁ hm₂ M Z W P hP hW ht hP' hZ hX x y
    z z' hz hr hr' hu hu' v hv hvz
  have hi' (n) := (hi (ψ n)).toIsDiffeomorphism
  have h3 := key hψ hZ (isGlueingAlong_modelForms hL hR hi' hX.tendsto hW' ht' hW'' ht'' hW ht
    hX.isNeckOf hX.hasOuterEnds)
  have q₁ := (modelSigns hL M₁).areClassSigns isRegular_slices orientations degree_eq
  have q₂ := (modelSigns hR M₂).areClassSigns isRegular_slices orientations degree_eq
  have q n := (modelSigns (hi' n) (M n)).areClassSigns isRegular_slices orientations degree_eq
  have m₁ (l) : h₁.isCylindrical.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm₁
  have m₂ (l) : h₂.isCylindrical.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hm₂
  have m₀ (n l) : (hP n).isCylindrical.metricAt l = 1 :=
    (MetricFrame.Metric.mk.injEq ..).mpr (hX.metric_eq_one (fun _ => hm₁) (fun _ => hm₂) n l)
  obtain ⟨o', g', ho', hg', hB'⟩ := SpincBundle.Ends.exists_isGivenBy_reorder (W := M₁.ends)
    (W' := W') bijective_closureEnd hW' (o := q₁.signs isRegular_slices h₁.isCylindrical)
    (𝒟 := fun B => M₁.ends.operators (fun k => .inl (B k)) 1)
    (σ := fun B => (modelSigns hL M₁).sign (fun k => .inl (B k)) 1)
    (fun B => by simpa only [m₁] using q₁.isGivenBy isRegular_slices h₁.isCylindrical univ B)
  obtain ⟨o'', g'', ho'', hg'', hB''⟩ := SpincBundle.Ends.exists_isGivenBy_reorder (W := M₂.ends)
    (W' := W'') bijective_right (Sum.rec hW'' fun k => k.elim)
    (o := q₂.signs isRegular_slices h₂.isCylindrical)
    (𝒟 := fun B => M₂.ends.operators (fun k => .inl (B k)) 1)
    (σ := fun B => (modelSigns hR M₂).sign (fun k => .inl (B k)) 1)
    (fun B => by simpa only [m₂] using q₂.isGivenBy isRegular_slices h₂.isCylindrical univ B)
  have h4 (n) := SpincBundle.Ends.exists_isGivenBy_reorder (W := (M n).ends) (W' := W n)
    bijective_whole (Sum.rec (hW n) fun k => k.elim)
    (o := (q n).signs isRegular_slices (hP n).isCylindrical)
    (𝒟 := fun B => (M n).ends.operators (fun k => .inl (B k)) 1)
    (σ := fun B => (modelSigns (hi' n) (M n)).sign (fun k => .inl (B k)) 1)
    (fun B => by simpa only [m₀] using (q n).isGivenBy isRegular_slices (hP n).isCylindrical univ B)
  choose o g ho hg hB using h4
  have h5 := hX.eventually_sgn_eq_of_isGivenBy (t := Bool.rec s s) (o := o) (o' := o') (o'' := o'')
    (χ := fun n => ρ (ψ n) * (-1) ^ (D.parity s).val) hB hB' hB'' hz hr hr' ?_ ?_ ?_
    (hv.mono fun n hn => ⟨hn.1.1, hn.2.1, hn.2.2⟩) hvz
  · filter_upwards [h5] with n hn
    exact (ho n _ _ (by rintro (k | ⟨⟨⟩⟩); exact .rfl) _ _).symm.trans (hn.trans (congrArg _
      (congrArg₂ _ (ho' _ _ (by rintro ((_ | _) | k | k) <;> exact .rfl) _ _)
        (ho'' _ _ (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl) _ _))))
  · exact (SpincBundle.withLimits_reorder (W := M₁.ends) bijective_closureEnd hW'
      (by rintro ((_ | _) | k | k) <;> exact .rfl)).ge hu
  · exact (SpincBundle.withLimits_reorder (W := M₂.ends) bijective_right
      (Sum.rec hW'' fun k => k.elim) (by rintro ((_ | _) | ⟨⟨⟩⟩) <;> exact .rfl)).ge hu'
  · intro B B' b b₁ b₂ b₃
    have e (n) : g n (Sum.rec (fun k => B (.inr k)) fun k => B' (.inr k)) = fun k => B (.inr k) :=
      funext fun k => (eq_of_heq (hg n _ (.inl k))).symm
    have e₁ : (fun k => (g' B k).toClass) = consLimits s x y := by
      refine funext ?_
      rintro (k | k)
      · refine Fin.cases (hs _) (fun k => ?_) k
        exact (congrArg _ (eq_of_heq (hg' B (.inr (.inl k)))).symm).trans (b₂ (.inl k))
      · refine Fin.cases (hs _) (fun k => ?_) k
        exact (congrArg _ (eq_of_heq (hg' B (.inr (.inr k)))).symm).trans (b₂ (.inr k))
    have e₂ : (fun k => (g'' B' k).toClass) = limits (fun _ => s) fun _ => s :=
      funext (by rintro (k | k) <;> exact hs _)
    simp only [e]
    exact multipliesAlong_modelSigns hL hR hi' hX.tendsto hW' ht' hW'' ht'' hW ht hX.isNeckOf
      hX.hasOuterEnds h3
      ((hg' B (.inl false)).symm.trans ((heq_of_eq (b false)).trans (hg'' B' (.inl false))))
      ((hg' B (.inl true)).symm.trans ((heq_of_eq (b true)).trans (hg'' B' (.inl true))))
      (fun k => hg' B (.inr (.inl k))) (fun k => hg' B (.inr (.inr k)))
      ((modelSigns hL M₁).parity_eq_zero isRegular_slices orientations degree_eq h₁.isCylindrical
        hz.left hr (e₁ ▸ hu))
      ((modelSigns hR M₂).parity_eq_zero isRegular_slices orientations degree_eq h₂.isCylindrical
        hz.right hr' (e₂ ▸ hu')) (congrArg _ (hs _)) (congrArg _ (hs _))

end FurtherProofs.MonopoleKnot.Bordism
