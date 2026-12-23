/-
Signs of complex linear operators over four-orbifolds whose limits are critical connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OwnLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoEnds

/-!
# Signs of complex linear operators

The signs of operators over a four-orbifold with ends may belong to a two-form.  A complex linear
isomorphism has the sign one if its limits are taken as complex linear operators.  If they are taken
as critical connections, then its sign is a product of relative signs, which only depend on the
limits.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.relativeSign D C B`: the relative sign of a
  critical connection and a complex linear operator which are one limit.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.eq_prod`: **the sign of a complex
  linear isomorphism**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.exists_sgn_eq`: the sign of a regular
  solution is that of its linearised operator.
-/

open scoped Manifold
open Set Function Filter Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The sign of a complex linear isomorphism. -/
private theorem complexSigns_eq_one [CompleteSpace E] [CompleteSpace F] {J : E →L[ℝ] E}
    {J' : F →L[ℝ] F} {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)} (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (i : S.IsInvertible) (h : corner S ∘L J = J' ∘L corner S) :
    complexSigns J J' S = 1 := by
  have h1 : PropertyP.IsAlmostComplex J J' (corner S) := by
    rw [PropertyP.IsAlmostComplex, h, sub_self]
    exact zero_mem _
  exact complexOrientation_sign_eq_one hJ hJ' (fun _ => h1) (by simp) (by simp) i
    (eq_of_corner_eq (ContinuousLinearMap.ext fun u => by
      simpa [Subsingleton.elim (pairI 0 ![]) ![]] using DFunLike.congr_fun h u)) ()

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm complexSigns corner corner_bordered endSigns
  eq_of_corner_eq isInvertible_bordered)
open SliceDatum (ComplexTerm Label)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

section

variable {N : SliceDatum J}

/-- The operator over the cylinder which does not depend on the time. -/
private def static (N : SliceDatum J) (β : N.ZeroTerm) :
    N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 0 → ℝ) :=
  (N.line (.const ℝ β)).prodMap (.id ℝ (Fin 0 → ℝ))

private theorem corner_static (β : N.ZeroTerm) : corner (static N β) = N.line (.const ℝ β) := by
  ext u : 1
  simp [static]

variable {D : N.NormalSigns}

/-- The signs of operators which do not depend on the time. -/
private theorem static_mul (s t u : Label D.unitForm) (h : s.term = t.term) (h' : t.term = u.term)
    (i : (static N t.term).IsInvertible) : D.signs s u (static N t.term) =
      D.signs s t (static N t.term) * D.signs t u (static N t.term) := by
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  have h1 := corner_static t.term
  have h2 {β β' : N.ZeroTerm} (h : β = t.term) (h' : β' = t.term) :
      corner (static N t.term) ∈ N.lines (-1) β β' :=
    ⟨.const ℝ t.term, h ▸ tendsto_const_nhds, h' ▸ tendsto_const_nhds, h1⟩
  obtain ⟨a, h3⟩ := ((D.areNormalSigns.isNormalLine h0).multiplies s t u).exists
  have h4 := h3.eq_of_isSplitting (h2 h h'.symm) (h2 h rfl) (h2 rfl h'.symm) i i
    (h1 ▸ isSplitting_cuts h0 a (h1 ▸ h2 rfl rfl) rfl)
  rwa [one_mul] at h4

private theorem static_mul_self (s t : Label D.unitForm) (h : s.term = t.term)
    (i : (static N t.term).IsInvertible) :
    D.signs s t (static N t.term) * D.signs s t (static N t.term) = 1 :=
  ((D.areNormalSigns.isNormalLine (by norm_num)).orients s t).mul_self
    ⟨.const ℝ t.term, h ▸ tendsto_const_nhds, tendsto_const_nhds, corner_static _⟩ i

private theorem static_comm (s t : Label D.unitForm) (h : s.term = t.term)
    (i : (static N t.term).IsInvertible) :
    D.signs s t (static N t.term) = D.signs t s (static N t.term) := by
  have h1 := static_mul s t s h h.symm i
  have h2 := static_mul s s s rfl rfl (h ▸ i)
  have h3 := static_mul_self s t h i
  have h4 := static_mul_self s s rfl (h ▸ i)
  rw [h] at h2 h4
  rw [h4] at h2
  linear_combination D.signs t s (static N t.term) * h3 + D.signs s t (static N t.term) * (h1 - h2)

private theorem isInvertible_static {v : N.UnitForm} (C : ComplexTerm v) :
    (static N C.1).IsInvertible :=
  C.2.1.prodMap ⟨.refl ℝ _, rfl⟩

/-- The relative sign of the critical connection `B` and the complex linear operator `C`, which are
the same limit. -/
def NormalSigns.relativeSign (D : N.NormalSigns) (C : ComplexTerm D.unitForm)
    (B : {B // N.term.IsCritical B}) : ℤ :=
  D.signs (.inr C) (.inl B) (static N C.1)

variable {C : ComplexTerm D.unitForm} {B : {B // N.term.IsCritical B}}

theorem NormalSigns.relativeSign_mul_self (hB : C.1 = N.term.limitTerm B.2.1) :
    D.relativeSign C B * D.relativeSign C B = 1 := by
  have h1 : C.1 = Label.term (v := D.unitForm) (.inl B) := hB
  have h2 := static_mul_self (D := D) (.inr C) (.inl B) h1 (h1 ▸ isInvertible_static C)
  rwa [← h1] at h2

/-- The relative sign is that of the operator which does not depend on the time. -/
theorem NormalSigns.relativeSign_eq {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 0 → ℝ)}
    (hS : corner S = N.line (.const ℝ C.1)) :
    D.relativeSign C B = D.signs (.inr C) (.inl B) S :=
  congrArg _ (eq_of_corner_eq ((corner_static _).trans hS.symm))

end

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm}
  {σ : (∀ k, Label (D k).unitForm) → T.Metric →
    BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}

/-- A limit is changed to another one with the same term. -/
private theorem AreFormSigns.update_eq (h : W.AreFormSigns D r w σ)
    {x : ∀ k, Label (D k).unitForm} {k : κ} {t : Label (D k).unitForm} (ht : t.term = (x k).term)
    {S : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ)}
    (hS : corner S ∈ W.labelClass x 1) (i : S.IsInvertible)
    {S₀ : (N k).bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume × (Fin 0 → ℝ)}
    (hS₀ : corner S₀ = (N k).line (.const ℝ (x k).term)) (i₀ : S₀.IsInvertible) :
    σ (update x k t) 1 S = σ x 1 S * endSigns (ε k) (D k).signs (x k) t S₀ := by
  have h1 := h.areLabelSigns.multiplies x k t 1
  have h2 : W.labelClass (update x k t) 1 = W.labelClass x 1 := by
    rw [labelClass_one, labelClass_one]
    refine congrArg W.operators (funext fun j => ?_)
    obtain rfl | hj := eq_or_ne j k
    · rw [update_self, ht]
    · rw [update_of_ne hj]
  have h3 (a : ℝ) : corner S₀ ∈ (N k).lines a (x k).term t.term :=
    ⟨.const ℝ (x k).term, tendsto_const_nhds, ht ▸ tendsto_const_nhds, hS₀⟩
  have h4 := labelClass_one (W := W) x ▸ hS
  have h5 := h1.eq_of_isSplitting (h2 ▸ hS) hS (h3 _) i i₀ (hS₀ ▸ h4.2 k)
  have h6 : (D k).degree (x k) + (D k).degree t = 0 :=
    ((D k).areNormalSigns.hasParity (x k) t (h3 1) i₀).symm
  rw [h5, labelSign, InstantonKnot.endSign, h6]
  simp

/-- **The sign of a complex linear isomorphism** whose limits are critical connections. -/
theorem AreFormSigns.eq_prod (h : W.AreFormSigns D r w σ) {C : ∀ k, ComplexTerm (D k).unitForm}
    {B : ∀ k, {B // (N k).term.IsCritical B}}
    (hB : ∀ k, (C k).1 = (N k).term.limitTerm (B k).2.1) {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S ∈ W.operators fun k => (C k).1) (i : S.IsInvertible) (hp : p = 0) (hq : q = 0)
    (hw : corner S ∘L w.jetStructure = w.lpStructure ∘L corner S) :
    σ (fun k => .inl (B k)) 1 S = ∏ k, (D k).relativeSign (C k) (B k) := by
  subst hp hq
  let x (s : Finset κ) (k : κ) : Label (D k).unitForm := if k ∈ s then .inl (B k) else .inr (C k)
  have hx (s : Finset κ) (k : κ) : (x s k).term = (C k).1 := by
    simp only [x]
    split_ifs
    · exact (hB k).symm
    · rfl
  have h1 (s : Finset κ) : σ (x s) 1 S = ∏ k ∈ s, (D k).relativeSign (C k) (B k) := by
    induction s using Finset.induction_on with
    | empty =>
      have h2 := h.isMultiple_complexSigns C S
        (labelClass_one (W := W) (fun k => .inr (C k)) ▸ hS) i
      rw [InstantonKnot.complexSigns_eq_one w.jetStructure_comp_self w.lpStructure_comp_self i hw,
        one_mul] at h2
      simpa [x] using h2.symm
    | insert k s hk ih =>
      have h2 : x (insert k s) = update (x s) k (.inl (B k)) := by
        funext j
        obtain rfl | hj := eq_or_ne j k
        · simp [x]
        · simp [x, hj]
      have h3 : x s k = .inr (C k) := if_neg hk
      have h4 := SliceDatum.isInvertible_static (C k)
      have h5 : corner S ∈ W.labelClass (x s) 1 := by
        rwa [labelClass_one, funext (hx s)]
      rw [h2, h.update_eq (t := .inl (B k)) ((hB k).symm.trans (hx s k).symm) h5 i
        (by rw [hx, SliceDatum.corner_static]) h4, ih, Finset.prod_insert hk, mul_comm, h3,
        endSigns]
      congr 1
      split_ifs
      · exact SliceDatum.static_comm (.inl (B k)) (.inr (C k)) (hB k).symm h4
      · rfl
  simpa [x] using h1 Finset.univ

variable {P : Family F Unit} {o : ∀ x, P.Signs (W.withLimits x)} {A : M → PropertyP.FormSpace}
  {B : ∀ k, {B // (N k).term.IsCritical B}}

/-- **The sign of a regular solution** is that of its linearised operator. -/
theorem IsOrientedBy.exists_sgn_eq (ho : W.IsOrientedBy D r w o) (hP : P.metric () = 1)
    (hA : F.theory.IsField A) (hB : A ∈ W.near B)
    (hR : (P.problem fun _ _ => ()).IsRegular ((), A)) : ∃ σ, W.AreFormSigns D r w σ ∧
      ∃ S : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ), corner S = P.operator () A ∧ S.IsInvertible ∧
          (o fun k => ⟦B k⟧).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)) =
            σ (fun k => .inl (B k)) 1 S := by
  obtain ⟨σ, hσ, h1⟩ := ho
  obtain ⟨L, hL, i⟩ := hR
  have key {p q : ℕ} (hp : p = 0) (hq : q = 0) {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (i : S.IsInvertible)
      (hS : corner S = P.operator () A) : ∃ S' : F.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 T.volume × (Fin 0 → ℝ), corner S' = P.operator () A ∧
          S'.IsInvertible ∧ (o fun k => ⟦B k⟧).sign (⟨((), A), W.near_subset B hB⟩ :
            T.FieldSpace {z | z.2 ∈ W.withLimits fun k => ⟦B k⟧}) S =
              σ (fun k => .inl (B k)) 1 S' := by
    subst hp hq
    exact ⟨S, hS, i, (h1 () 1 hP B hA hB S hS i).symm⟩
  rw [hL.linearization_eq]
  obtain ⟨S, hS, hS', h2⟩ := key Module.finrank_zero_of_subsingleton
    Module.finrank_zero_of_subsingleton (isInvertible_bordered i)
      ((corner_bordered L).trans (hL.fieldOperator_eq hA).symm)
  exact ⟨σ, hσ, S, hS, hS', (dif_pos (W.near_subset B hB)).trans h2⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
