/-
Orientations which belong to a two-form, for families which correspond.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalDegrees
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OneFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UniqueFamilySigns

/-!
# Two-forms and families which correspond

Two families of equations over four-orbifolds with ends correspond, and on the ends they do so by
isomorphisms of the slices.  Let the isomorphisms of the forms commute with the complex structures
of two self-dual two-forms, and let the signs of all limits at the ends correspond.  Then the
orientations which belong to the second two-form are carried back to those which belong to the first
one: for complex linear limits both are complex orientations, and the other limits follow.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.isMultiple_carried`: **the signs** at
  the metric of the frames.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsCoherent.isOrientedBy`: one parameter shows that
  coherent orientations belong to a two-form.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsMatching.isOrientedBy`: **the orientations**.
-/

open scoped Manifold Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple Orientation carried
  comp_comp_mem_endClass complexSigns core corner_carried endSigns isInvertible_carried
  isMultiple_complexSigns)
open PropertyP (FormSpace approximable)

/-- **Coherent orientations belong to a two-form** if they do so for one parameter. -/
theorem QuaternionBundle.Ends.IsCoherent.isOrientedBy {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
    [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns}
    {r : κ → ℕ} {w : F.TwoForm} {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ}
    {o : ∀ x, P.Signs (W.withLimits x)} (hc : W.IsCoherent r d o₀ P o) (hP : P.IsCylindrical W)
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w) (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hD : ∀ k, (D k).Gives (d k) (o₀ k))
    {σ : (∀ k, SliceDatum.Label (D k).unitForm) → T.Metric →
      BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (hσ : W.AreFormSigns D r w σ) {l : Λ}
    (h : ∀ B, W.AreSigns o l B (σ (fun k => .inl (B k)) (hP.metricAt l))) :
    W.IsOrientedBy D r w o := by
  obtain ⟨o', hc', ho'⟩ := hw.exists_isOrientedBy hN hr hP (fun k => (hD k).degree_inl)
    fun k => (hD k).isNormal.isGivenBy (hN k)
  by_cases hB : Nonempty (∀ k, {B // (N k).term.IsCritical B})
  · obtain ⟨B⟩ := hB
    obtain ⟨e, he⟩ := hc'.exists_isMultiple_family hc hP hN
    obtain ⟨σ', hσ', h'⟩ := ho'
    obtain ⟨A, hA⟩ := W.exists_mem_constant B
    have hB := constant_subset_near hA
    have hF := isField_of_mem_constant hA
    have h1 := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := l) hF hB
    obtain ⟨p, q, S, hS, i⟩ := ((hσ.areLabelSigns.orientsMoving fun k => .inl (B k)).isOperatorClass
      (hP.metricAt l)).exists_corner_eq h1
    have h2 := h B hF hB S hS i
    have h3 := h' l (hP.metricAt l) rfl B hF hB S hS i
    have h4 := hσ.isMultiple hσ' hN (fun k => .inl (B k)) (hP.metricAt l) S (hS ▸ h1) i
    have h5 := he (fun k => ⟦B k⟧) ⟨(l, A), W.near_subset B hB⟩ hS i
    have h6 := (o' fun k => ⟦B k⟧).sign_eq_one_or (z := ⟨(l, A), W.near_subset B hB⟩) hS i
    have h7 := h2.symm.trans ((h4.trans (one_mul _)).symm.trans (h3.trans (one_mul _).symm))
    obtain rfl : e = 1 :=
      Units.ext (mul_right_cancel₀ (Int.isUnit_iff.2 h6).ne_zero (h5.symm.trans h7))
    exact IsOrientedBy.of_isMultiple ⟨σ', hσ', h'⟩ he
  · exact ⟨σ, hσ, fun _ _ _ B => (hB ⟨B⟩).elim⟩

/-- At ends of either sign the signs of the limits correspond. -/
private theorem isMultiple_endSigns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N N' : SliceDatum I} {Ψ : N.Isomorphism N'}
    {D : N.NormalSigns} {D' : N'.NormalSigns} {ε : ℝ} (hε : ε * ε = 1)
    (h : Ψ.CarriesNormalSigns D D') (s t : SliceDatum.Label D.unitForm) :
    IsMultiple 1 (N.lines ε s.term t.term) (endSigns ε D.signs s t)
      ((endSigns ε D'.signs (h.carries.label s) (h.carries.label t)).carried Ψ.jets.symm
        Ψ.values.symm) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [InstantonKnot.endSigns_one, InstantonKnot.endSigns_one, ← SliceDatum.lines_neg]
    exact h.isMultiple t s
  · rw [InstantonKnot.endSigns_neg_one, InstantonKnot.endSigns_neg_one]
    exact h.isMultiple s t

namespace QuaternionBundle.Ends.IsMatching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] [T2Space N] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless]
  {κ : Type*} [Fintype κ] {S S' : κ → SliceDatum J} {ε : κ → ℝ} {Λ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {W : F.Ends S ε} {W' : F'.Ends S' ε} {P : Family F Λ}
  {P' : Family F' Λ} {φ : (M → FormSpace) → N → FormSpace}
  {a : F.imaginaryForms.jets ≃L[ℝ] F'.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume}
  {c : ∀ k, (S k).CriticalClass → (S' k).CriticalClass} {Ψ : ∀ k, (S k).Isomorphism (S' k)}
  (h : IsMatching W W' P P' φ a b c (fun k => (Ψ k).critical) (fun k => (Ψ k).jets)
    fun k => (Ψ k).values)
  (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W') {l : Λ}
  {B : ∀ k, {B // (S k).term.IsCritical B}} {A : M → FormSpace} (hA : F.theory.IsField A)
  (hB : A ∈ W.near B)
include h hA hB

/-- Operators with given limits correspond. -/
theorem comp_comp_mem_labelClass {v : ∀ k, (S k).UnitForm} {v' : ∀ k, (S' k).UnitForm}
    (hv : ∀ k, (Ψ k).Carries (v k) (v' k)) {x : ∀ k, SliceDatum.Label (v k)}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hL : L ∈ W.labelClass x (hP.metricAt l)) :
    b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈
      W'.labelClass (fun k => (hv k).label (x k)) (hP'.metricAt l) := by
  have h1 := hP.operator_mem_labelClass (v := v) (l := l) hA hB
  have h2 := hP'.operator_mem_labelClass (v := v') (l := l) (h.isField hA) (h.mem_near hB)
  have h3 : b.toContinuousLinearMap ∘L P.operator l A ∘L a.symm.toContinuousLinearMap =
      P'.operator l (φ A) := ContinuousLinearMap.ext fun K => by
    have h4 := h.fieldOperator_apply (l, A) (a.symm K)
    rw [a.apply_symm_apply] at h4
    exact h4.symm
  have h4 := comp_comp_mem_endClass (D' := P'.operator l (φ A))
    (mem_endClass_of_mem (D' := P.operator l A) hL (h1.1.mono fun i hi => ?_))
    h.eventually_isCarried (.of_forall fun i => ?_)
  · have h5 (k : κ) : ((Ψ k).values.toContinuousLinearMap ∘L
        (S k).line (.const ℝ (x k).term) ∘L (Ψ k).jets.symm.toContinuousLinearMap) =
          (S' k).line (.const ℝ ((hv k).label (x k)).term) := ContinuousLinearMap.ext fun K => by
      have h6 := (Ψ k).line_jets (β := .const ℝ (x k).term)
        (β' := .const ℝ ((hv k).label (x k)).term) (fun _ => (hv k).term_label (x k))
        ((Ψ k).jets.symm K)
      rw [(Ψ k).jets.apply_symm_apply] at h6
      exact h6.symm
    have h7 := mem_endClass_of_mem h4 h2.1
    rw [funext h5] at h7
    exact h7
  · have h5 := neg_mem hi
    rwa [← ContinuousLinearMap.neg_comp, neg_sub] at h5
  · refine (congrArg (· ∈ approximable _ _) ?_).mpr (zero_mem _)
    exact (congrArg (· ∘L core W'.pieces i) (sub_eq_zero.2 h3)).trans
      (ContinuousLinearMap.zero_comp _)

variable [DecidableEq κ] {D : ∀ k, (S k).NormalSigns} {D' : ∀ k, (S' k).NormalSigns}
  (hD : ∀ k, (Ψ k).CarriesNormalSigns (D k) (D' k)) {r : κ → ℕ} {w : F.TwoForm} {w' : F'.TwoForm}
  {σ : (∀ k, SliceDatum.Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
  {σ' : (∀ k, SliceDatum.Label (D' k).unitForm) → T'.Metric →
    BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}

include hP hP' in
/-- **Signs which belong to two-forms** correspond, if the complex structures do so. -/
theorem isMultiple_carried (hS : ∀ k, (S k).term.IsRegular)
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (ha : ∀ L, a (w.jetStructure L) = w'.jetStructure (a L))
    (hb : ∀ f, b (w.lpStructure f) = w'.lpStructure (b f))
    (hσ : W.AreFormSigns D r w σ) (hσ' : W'.AreFormSigns D' r w' σ')
    (hl : ∀ x, (P.metric l).toFun x = 1) (hl' : ∀ x, (P'.metric l).toFun x = 1)
    (x : ∀ k, SliceDatum.Label (D k).unitForm) :
    IsMultiple 1 (W.labelClass x 1) (σ x 1)
      ((σ' (fun k => (hD k).carries.label (x k)) 1).carried a.symm b.symm) := by
  have hl₁ : hP.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr
    (MetricFrame.Stretch.ext (funext hl))
  have hl₂ : hP'.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr
    (MetricFrame.Stretch.ext (funext hl'))
  have h1 := hσ.areLabelSigns
  have h2 := hσ'.areLabelSigns
  have hm (x : ∀ k, SliceDatum.Label (D k).unitForm) (L) (hL : L ∈ W.labelClass x 1) :
      b.toContinuousLinearMap ∘L L ∘L a.symm.toContinuousLinearMap ∈
        W'.labelClass (fun k => (hD k).carries.label (x k)) 1 :=
    hl₂ ▸ h.comp_comp_mem_labelClass hP hP' hA hB (fun k => (hD k).carries) (hl₁.symm ▸ hL)
  obtain ⟨c, hc, h3⟩ := ((W.hasEnds_isMoving (v := fun k => (D k).unitForm) hS).1
    1).exists_isMultiple_carried (g := fun k => (hD k).carries.label)
    (𝒟' := fun x => W'.labelClass x 1) (σ' := fun x => σ' x 1)
    (𝒟₀' := fun k s t => (S' k).lines (ε k) s.term t.term)
    (σ₀' := fun k => endSigns (ε k) (D' k).signs) h1.orients h1.mul_self
    (fun x => (h1.orientsMoving x).orients _) (fun x k t => h1.multiplies x k t _)
    (fun x => (h2.orientsMoving x).isOperatorClass 1)
    (fun x => (h2.orientsMoving x).orients _) (fun x k t => h2.multiplies x k t _)
    h.eventually_isCarried hm (fun k s t L hL => (hD k).carries.comp_comp_mem_lines hL)
    (fun k s t => isMultiple_endSigns (W.sign_mul_self k) (hD k) s t)
    fun x k t => by simp only [labelSign, InstantonKnot.endSign, (hD _).degree_eq]
  · obtain ⟨C⟩ : Nonempty (∀ k, SliceDatum.ComplexTerm (D k).unitForm) := inferInstance
    obtain ⟨p, q, K, hK, i⟩ := ((h1.orientsMoving fun k => .inr (C k)).isOperatorClass
      1).exists_isInvertible
    have h4 := ((h1.orientsMoving fun k => .inr (C k)).orients 1).mul_self hK i
    have hK' := hK
    rw [labelClass_one] at hK'
    have h5 := isMultiple_complexSigns (𝒟 := W.operators fun k => (C k).1) w.jetStructure_comp_self
      w.lpStructure_comp_self ha hb (fun T hT => hw.isAlmostComplex hT fun k => (C k).2.2) K hK' i
    have h6 := hσ.isMultiple_complexSigns C K hK i
    obtain ⟨C', hC'⟩ : ∃ C' : ∀ k, SliceDatum.ComplexTerm (D' k).unitForm,
        (fun k => (hD k).carries.label (.inr (C k))) = fun k => .inr (C' k) := ⟨_, rfl⟩
    have h7 := hm (fun k => .inr (C k)) _ hK
    have h8 := h3 (fun k => .inr (C k)) K hK i
    rw [hC'] at h7 h8
    have h9 := hσ'.isMultiple_complexSigns C' (carried a b K)
      (corner_carried (a := a) (b := b) K ▸ h7) (isInvertible_carried i)
    have h10 : c = 1 := by
      have h11 : (σ' (fun k => .inr (C' k)) 1).carried a.symm b.symm K =
        σ' (fun k => .inr (C' k)) 1 (carried a b K) := rfl
      have h12 : (complexSigns w'.jetStructure w'.lpStructure).carried a.symm b.symm K =
        complexSigns w'.jetStructure w'.lpStructure (carried a b K) := rfl
      rw [h11] at h8
      rw [h12] at h5
      linear_combination σ (fun k => .inr (C k)) 1 K * (h5 - h9 + h6 - h8) - (c - 1) * h4
    exact h10 ▸ h3 x

omit hA hB in
include hP hP' hD in
/-- **Signs which belong to two-forms** are carried back, at a parameter with the metric of the
frames. -/
theorem areSigns_signs (hS : ∀ k, (S k).term.IsRegular)
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (ha : ∀ L, a (w.jetStructure L) = w'.jetStructure (a L))
    (hb : ∀ f, b (w.lpStructure f) = w'.lpStructure (b f))
    (hσ : W.AreFormSigns D r w σ) (hσ' : W'.AreFormSigns D' r w' σ')
    (hl : ∀ x, (P.metric l).toFun x = 1) (hl' : ∀ x, (P'.metric l).toFun x = 1)
    {o : ∀ x, P'.Signs (W'.withLimits x)}
    (ho : ∀ B, W'.AreSigns o l B (σ' (fun k => .inl (B k)) 1))
    (B : ∀ k, {B // (S k).term.IsCritical B}) :
    W.AreSigns (h.signs o) l B (σ (fun k => .inl (B k)) 1) := fun A hA hB p q R hR hi => by
  have hl₁ : hP.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr
    (MetricFrame.Stretch.ext (funext hl))
  have h1 := h.isMultiple_carried hP hP' hA hB hD hS hw ha hb hσ hσ' hl hl' (fun k => .inl (B k)) R
    (hR ▸ hl₁ ▸ hP.operator_mem_labelClass hA hB) hi
  have h2 := ho (fun k => (Ψ k).critical (B k)) (h.isField hA) (h.mem_near hB) (carried a b R)
    (Orientation.corner_carried_eq (h.fieldOperator_apply (l, A)) hR) (isInvertible_carried hi)
  have key {x y : ∀ k, (S' k).CriticalClass} (hxy : x = y) (hx : φ A ∈ W'.withLimits x)
      (hy : φ A ∈ W'.withLimits y) :
      (o x).sign ⟨(l, φ A), hx⟩ (carried a b R) = (o y).sign ⟨(l, φ A), hy⟩ (carried a b R) := by
    subst hxy
    rfl
  exact (one_mul _).symm.trans (h1.symm.trans (h2.trans
    (key (funext fun k => h.mk_apply k (B k)) _ (h.mem_withLimits (W.near_subset B hB)))))

omit hA hB in
include hP hP' hD in
/-- **Orientations which belong to a two-form** are carried back to those which belong to the
two-form which corresponds. -/
theorem isOrientedBy (hS : ∀ k, (S k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hw : W.IsAtEnds (fun k => (D k).unitForm) w)
    (ha : ∀ L, a (w.jetStructure L) = w'.jetStructure (a L))
    (hb : ∀ f, b (w.lpStructure f) = w'.lpStructure (b f))
    (hl : ∀ x, (P.metric l).toFun x = 1) (hl' : ∀ x, (P'.metric l).toFun x = 1)
    {o : ∀ x, P'.Signs (W'.withLimits x)} {d : ∀ k, (S k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (S k).Signs} (hc : W.IsCoherent r d o₀ P (h.signs o))
    (hD₀ : ∀ k, (D k).Gives (d k) (o₀ k)) (ho : W'.IsOrientedBy D' r w' o) :
    W.IsOrientedBy D r w (h.signs o) := by
  obtain ⟨σ', hσ', h1⟩ := ho
  obtain ⟨σ, hσ⟩ := hw.exists_areFormSigns (r := r) hS hr
  have h2 : hP.metricAt l = 1 := (MetricFrame.Metric.mk.injEq ..).mpr
    (MetricFrame.Stretch.ext (funext hl))
  exact hc.isOrientedBy hP hw hS hr hD₀ hσ (l := l) fun B => h2 ▸
    h.areSigns_signs hP hP' hD hS hw ha hb hσ hσ' hl hl' (h1 l 1 (MetricFrame.Stretch.ext
      (funext hl'))) B

end QuaternionBundle.Ends.IsMatching

end FurtherProofs.Orbifold
