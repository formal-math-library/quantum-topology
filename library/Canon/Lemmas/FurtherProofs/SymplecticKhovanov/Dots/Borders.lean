/-
The borders given by a condition on the centre and a form at a point.
-/
import Canon.Lemmas.FloerApplications.Signs.GluedCutSign
import Canon.Lemmas.FloerApplications.Signs.KernelDeterminant
import Canon.Lemmas.FloerApplications.Signs.MemberSign
import Canon.Lemmas.FloerApplications.Signs.PointReading
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Charts

/-!
# Borders of a condition on the centre

The derivative of the function of a condition, read in a chart family, is a complex form at a point
of the strip.  Its real and imaginary part are the two equations of the border of the condition; a
form at a further point gives a third one.  Such a border frames the linearised equation exactly
when the equation together with the forms is bijective.  Two borders of three equations that share
the condition and orient the equation alike have third values of one sign on the vectors of the
kernel that satisfy the condition.

## Main definitions

* `SeidelSmith.PointCondition.inFrame`: the derivative of the function along the sections of a
  representative.
* `SeidelSmith.complexBorder q L`: the border of the complex form `L` at the point `q`.
* `SeidelSmith.dotBorder q L p₀ ℓ`: the same with the form `ℓ` at the point `p₀` as third equation.

## Main results

* `SeidelSmith.isFraming_complexBorder_iff`, `SeidelSmith.isFraming_dotBorder_iff`: framings.
* `SeidelSmith.familySign_dotBorder_mul_sign`: the third values on the kernel compare signs.
* `SeidelSmith.PointCondition.IsStraightenedAt.form_comp_eq`: in a chart family where the function
  is affine its derivative is constant.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation (fieldOperator evalForm sectionSubmodule targetSubmodule)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open FloerAnalysis.Continuation (equation memberRep evalBorder)

noncomputable section

namespace SeidelSmith

variable {d : ℕ}

/-- The border of the complex form `L` at the point `q`: its real and its imaginary part. -/
def complexBorder (q : ℝ × ℝ) (L : (Fin d → ℂ) →L[ℝ] ℂ) : StripBorder d :=
  ⟨0, 2, Fin.elim0, fun ξ => ![(L (ξ q)).re, (L (ξ q)).im], 0⟩

/-- The border of the complex form `L` at the point `q` and of the real form `ℓ` at `p₀`. -/
def dotBorder (q : ℝ × ℝ) (L : (Fin d → ℂ) →L[ℝ] ℂ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    StripBorder d :=
  ⟨0, 3, Fin.elim0, fun ξ => ![(L (ξ q)).re, (L (ξ q)).im, ℓ (ξ p₀)], 0⟩

/-- The border of a complex form followed by that of a real form. -/
theorem append_complexBorder_evalBorder (q : ℝ × ℝ) (L : (Fin d → ℂ) →L[ℝ] ℂ) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    (complexBorder q L).append (evalBorder p₀ ℓ) = dotBorder q L p₀ ℓ := by
  refine FarFloer.Signs.border_ext (n := 3) (funext fun ξ => funext fun i => ?_)
  fin_cases i <;> rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}
  {r : StripRep d X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Framing

variable {x y : X} {φ : WhitneyClass Tα Tβ x y} (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
  (hK : Orientation.IsTamedJoining Tα Tβ K S) (hr : r.IsOver φ)
include hp hp' hF hK hr

/-- Forms at points frame the operator of a representative exactly when its completion by them is
bijective. -/
theorem isFraming_pointForms_iff {n : ℕ} {q : Fin n → ℝ × ℝ}
    (hq : ∀ i, q i ∈ HeegaardFloer.strip) {ℓ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    {ψ : Fin 0 → ℝ × ℝ → Fin d → ℂ} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ}
    {M : Matrix (Fin n) (Fin 0) ℝ} (hQ : ∀ ξ i, Q ξ i = ℓ i (ξ (q i))) :
    Border.IsFraming (⟨0, n, ψ, Q, M⟩ : StripBorder d)
        (fieldOperator (Orientation.familyLead r K) r.potential) (stripSections d) (stripTargets d)
        (stripForms d) ↔
      Function.Bijective fun w : StripSections d p =>
        (TR.linOperator (Orientation.familyLead r K) r.potential w,
          fun i => ℓ i (CR.rep w (q i))) := by
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  refine ((Orientation.stripRealisation hp hp').isFraming_iff (hK.realises hp hp' hF hr)
    (hK.isFredholm hp hp' hF hr) (⟨0, n, ψ, Q, M⟩ : StripBorder d) (fun j => j.elim0)
    (fun i => ⟨q i, ℓ i, hq i, funext fun ξ => hQ ξ i⟩) (fun i => evalForm hp hp' ⟨q i, hq i⟩ (ℓ i))
    fun i u => ?_).trans (FarFloer.Signs.bijective_bordered_iff _ _ _)
  show Q u i = ℓ i (CR.rep (Orientation.sectionEmb hp' u) (q i))
  rw [Orientation.rep_sectionEmb, hQ]

/-- The border of a complex form frames exactly when the operator is bijective with the form. -/
theorem isFraming_complexBorder_iff {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    {L : (Fin d → ℂ) →L[ℝ] ℂ} :
    (complexBorder q L).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
        (stripSections d) (stripTargets d) (stripForms d) ↔
      Function.Bijective fun w : StripSections d p =>
        (TR.linOperator (Orientation.familyLead r K) r.potential w, L (CR.rep w q)) := by
  refine (isFraming_pointForms_iff hp hp' hF hK hr (q := fun _ => q) (fun _ => hq)
    (ℓ := ![Complex.reCLM.comp L, Complex.imCLM.comp L])
    fun ξ i => by fin_cases i <;> rfl).trans ?_
  rw [← ((Equiv.refl _).prodCongr
    Complex.basisOneI.equivFun.toEquiv).bijective.of_comp_iff']
  refine iff_of_eq (congrArg Function.Bijective (funext fun w => Prod.ext rfl (funext fun i => ?_)))
  fin_cases i <;> simp [Complex.coe_basisOneI_repr]

/-- The border of a complex and a real form frames exactly when the operator is bijective with the
forms. -/
theorem isFraming_dotBorder_iff {q p₀ : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} :
    (dotBorder q L p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
        (stripSections d) (stripTargets d) (stripForms d) ↔
      Function.Bijective fun w : StripSections d p =>
        (TR.linOperator (Orientation.familyLead r K) r.potential w, L (CR.rep w q),
          ℓ (CR.rep w p₀)) := by
  refine (isFraming_pointForms_iff hp hp' hF hK hr (q := ![q, q, p₀])
    (fun i => by fin_cases i; exacts [hq, hq, hp₀])
    (ℓ := ![Complex.reCLM.comp L, Complex.imCLM.comp L, ℓ])
    fun ξ i => by fin_cases i <;> rfl).trans ?_
  let e : ℂ × ℝ ≃ (Fin 3 → ℝ) :=
    { toFun := fun z => ![z.1.re, z.1.im, z.2]
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      left_inv := fun z => rfl
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl }
  rw [← ((Equiv.refl _).prodCongr e).bijective.of_comp_iff']
  refine iff_of_eq (congrArg Function.Bijective (funext fun w => Prod.ext rfl (funext fun i => ?_)))
  fin_cases i <;> rfl

end Framing

section Member

variable {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  (hK : Continuation.IsStraightJoining Tα Tβ K S) (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
  (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
  (hw : IsWhitneyDisk Tα Tβ x y u) {ξ : StripSections d p}
  (hf : Continuation.IsDecayingSection ρ (CR.rep ξ))
  (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) {q p₀ : ℝ × ℝ}
  (hq : q ∈ HeegaardFloer.strip) {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
include hK hp hp' hF hc hw hf hu hq

/-- Where the derivative of the equation is bijective with a complex form, that frames. -/
theorem isFraming_memberRep_complexBorder
    (h : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ K) ξ w, L (CR.rep w q))) :
    (complexBorder q L).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
        (memberRep Φ K (CR.rep ξ)).potential) (stripSections d) (stripTargets d) (stripForms d) :=
  (isFraming_complexBorder_iff hp hp' hF hK.toIsTamedJoining (hK.isOver hc hf hw hu) hq).2
    (by rwa [hK.fderiv_eq hp hp' hc hw hf hu] at h)

/-- Where the derivative of the equation is bijective with a complex and a real form, they frame. -/
theorem isFraming_memberRep_dotBorder (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (h : Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ K) ξ w, L (CR.rep w q), ℓ (CR.rep w p₀))) :
    (dotBorder q L p₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
        (memberRep Φ K (CR.rep ξ)).potential) (stripSections d) (stripTargets d) (stripForms d) :=
  (isFraming_dotBorder_iff hp hp' hF hK.toIsTamedJoining (hK.isOver hc hf hw hu) hq hp₀).2
    (by rwa [hK.fderiv_eq hp hp' hc hw hf hu] at h)

end Member

/-- Two borders of three equations that frame one operator and have the same first two equations
differ by the signs of their third values on a vector of the kernel where these vanish. -/
theorem relSign_mul_sign_of_kernel {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {ψ ψ' : Fin 0 → T} {Q Q' : U → Fin 3 → ℝ}
    {M M' : Matrix (Fin 3) (Fin 0) ℝ}
    (hf : Border.IsFraming (⟨0, 3, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨0, 3, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0)
    (h₀ : ∀ u, Q u 0 = Q' u 0) (h₁ : ∀ u, Q u 1 = Q' u 1) {v : U} (hv : v ∈ U0) (hDv : D v = 0)
    (hv₀ : Q v 0 = 0) (hv₁ : Q v 1 = 0) :
    relSign D (U0 : Set U) T0 Q0 (⟨0, 3, ψ, Q, M⟩ : Border U T) ⟨0, 3, ψ', Q', M'⟩ *
        (SignType.sign (Q' v 2) : ℤ) = (SignType.sign (Q v 2) : ℤ) := by
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff ψ Q M).1 hf
  have hk : ∀ i, ∃ k ∈ U0, D k = 0 ∧ Q k = Pi.single i 1 := fun i => by
    obtain ⟨⟨k, z⟩, hk, he⟩ := (hsol 0 T0.zero_mem (Pi.single i 1)).exists
    exact ⟨k, hk, by simpa [Border.extend] using congrArg Prod.fst he,
      by simpa [Border.extend] using congrArg Prod.snd he⟩
  obtain ⟨k₀, hk₀, hD₀, hQ₀⟩ := hk 0
  obtain ⟨k₁, hk₁, hD₁, hQ₁⟩ := hk 1
  have key := FarFloer.Signs.relSign_mul_sign_det hD hf hg (k := ![k₀, k₁, v])
    (fun j => by fin_cases j; exacts [hk₀, hk₁, hv]) fun j => by fin_cases j; exacts [hD₀, hD₁, hDv]
  have e : (FarFloer.Signs.valueMatrix Q ![k₀, k₁, v]).det = Q v 2 := by
    simp [FarFloer.Signs.valueMatrix, Matrix.det_fin_three, hQ₀, hQ₁, hv₀, hv₁]
  have e' : (FarFloer.Signs.valueMatrix Q' ![k₀, k₁, v]).det = Q' v 2 := by
    simp [FarFloer.Signs.valueMatrix, Matrix.det_fin_three, ← h₀, ← h₁, hQ₀, hQ₁, hv₀, hv₁]
  rwa [e, e'] at key

section Kernel

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'} {q p₀ p₁ : ℝ × ℝ}
  {L : (Fin d → ℂ) →L[ℝ] ℂ} {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ} {v : ℝ × ℝ → Fin d → ℂ}

/-- **The signs of two borders with one complex form** are compared by the values of their real
forms on a vector of the kernel on which the complex form vanishes. -/
theorem familySign_dotBorder_mul_sign (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K S) (hr : r.IsOver φ)
    (hb : (dotBorder q L p₀ ℓ).IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (hb' : (dotBorder q L p₁ ℓ').IsFraming (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d))
    (hv : v ∈ stripSections d)
    (hDv : fieldOperator (Orientation.familyLead r K) r.potential v = 0) (hLv : L (v q) = 0) :
    Orientation.familySign o φ r K (dotBorder q L p₁ ℓ') * (SignType.sign (ℓ' (v p₁)) : ℤ) =
      Orientation.familySign o φ r K (dotBorder q L p₀ ℓ) * (SignType.sign (ℓ (v p₀)) : ℤ) := by
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d =>
      fieldOperator (Orientation.familyLead r K) r.potential u :=
    (hK.realises (p := 4) Orientation.two_lt_four Orientation.four_ne_top hF hr).isLinearMap
  rw [Orientation.familySign_mul_relSign (o := o) hI hF hK hr hb hb', mul_assoc]
  exact congrArg (_ * ·) (relSign_mul_sign_of_kernel (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hlin hb hb' (fun _ => rfl) (fun _ => rfl) hv hDv (by simp [hLv])
    (by simp [hLv]))

/-- **A complex form that varies.**  If a form frames with each complex form of a segment, its
border has one sign along the segment. -/
theorem familySign_dotBorder_eq_of_segment (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : Orientation.IsTamedJoining Tα Tβ K S) (hr : r.IsOver φ)
    {L' : (Fin d → ℂ) →L[ℝ] ℂ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (dotBorder q (L + s • (L' - L)) p₀ ℓ).IsFraming
      (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    Orientation.familySign o φ r K (dotBorder q L' p₀ ℓ) =
      Orientation.familySign o φ r K (dotBorder q L p₀ ℓ) := by
  have hlin : IsLinearMap ℝ fun u : sectionSubmodule d =>
      fieldOperator (Orientation.familyLead r K) r.potential u :=
    (hK.realises (p := 4) Orientation.two_lt_four Orientation.four_ne_top hF hr).isLinearMap
  have h₀ := hb 0 (left_mem_Icc.2 zero_le_one)
  have h₁ := hb 1 (right_mem_Icc.2 zero_le_one)
  have e₀ : L + (0 : ℝ) • (L' - L) = L := by ext v; simp
  have e₁ : L + (1 : ℝ) • (L' - L) = L' := by ext v; simp
  rw [e₀] at h₀
  rw [e₁] at h₁
  -- vectors of the kernel dual to the first border
  obtain ⟨-, -, -, -, hsol⟩ := (Border.isFraming_mk_iff _ _ _).1 h₀
  have hk : ∀ i : Fin 3, ∃ k ∈ stripSections d,
      fieldOperator (Orientation.familyLead r K) r.potential k = 0 ∧
        ![(L (k q)).re, (L (k q)).im, ℓ (k p₀)] = Pi.single i 1 := fun i => by
    obtain ⟨⟨k, z⟩, hk, he⟩ := (hsol 0 (targetSubmodule d).zero_mem (Pi.single i 1)).exists
    exact ⟨k, hk, by simpa [Border.extend] using congrArg Prod.fst he,
      by simpa [Border.extend] using congrArg Prod.snd he⟩
  choose k hks hDk hQk using hk
  set G : ℝ → ℝ := fun s => (FarFloer.Signs.valueMatrix (fun ξ : ℝ × ℝ → Fin d → ℂ =>
    ![((L + s • (L' - L)) (ξ q)).re, ((L + s • (L' - L)) (ξ q)).im, ℓ (ξ p₀)]) k).det with hG
  have hV : FarFloer.Signs.valueMatrix (fun ξ : ℝ × ℝ → Fin d → ℂ =>
      ![(L (ξ q)).re, (L (ξ q)).im, ℓ (ξ p₀)]) k = 1 := by
    ext i j
    simp [FarFloer.Signs.valueMatrix, hQk, Matrix.one_apply, Pi.single_apply]
  have hG₀ : G 0 = 1 := by simp only [hG, e₀, hV, Matrix.det_one]
  have hsgn : ∀ s ∈ Icc (0 : ℝ) 1, relSign (fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d) (dotBorder q L p₀ ℓ)
        (dotBorder q (L + s • (L' - L)) p₀ ℓ) * (SignType.sign (G s) : ℤ) = 1 := fun s hs => by
    refine (FarFloer.Signs.relSign_mul_sign_det (U0 := sectionSubmodule d)
      (T0 := targetSubmodule d) hlin h₀ (hb s hs) hks hDk).trans ?_
    rw [hV, Matrix.det_one, sign_one]
    rfl
  have hGc : Continuous G := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    fin_cases i <;> simp [FarFloer.Signs.valueMatrix] <;> fun_prop
  have hG₁ : 0 < G 1 := by
    by_contra! hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hGc.continuousOn
      (show (0 : ℝ) ∈ Icc (G 1) (G 0) from ⟨hle, hG₀ ▸ zero_le_one⟩)
    have := hsgn s hs
    rw [hs0, sign_zero] at this
    simp at this
  have key := hsgn 1 (right_mem_Icc.2 zero_le_one)
  rw [sign_pos hG₁, e₁] at key
  rw [Orientation.familySign_mul_relSign (o := o) hI hF hK hr h₀ h₁]
  simpa using congrArg (Orientation.familySign o φ r K (dotBorder q L p₀ ℓ) * ·) key

end Kernel

namespace PointCondition

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The derivative of the function along the sections of the representative `r`, at the point `q` of
the strip. -/
def inFrame (h : PointCondition d X) (r : StripRep d X) (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] ℂ :=
  (h.form (r.map q)).comp (r.frame q)

variable (h : PointCondition d X) {x y : X} {φ : WhitneyClass Tα Tβ x y} {r' : StripRep d X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {q : ℝ × ℝ} {v : Fin d → ℂ} {c : ℂ} {L : (Fin d → ℂ) →L[ℝ] ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The border of the condition is that of the derivative of the function. -/
theorem border_eq (r : StripRep d X) (q : ℝ × ℝ) :
    h.border r q = complexBorder q (h.inFrame r q) := rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Read in a chart family the function has as derivative its own after that of the family. -/
theorem hasStrictFDerivAt_comp_chart (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hv : (q, v) ∈ V)
    (hs : Φ (q, v) ∈ h.source) :
    HasStrictFDerivAt (fun v' => h.toFun (Φ (q, v')))
      ((h.form (Φ (q, v))).comp (GLUB.fibreDeriv Φ (q, v))) v := by
  have hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun v => Φ (q, v)) v :=
    (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hv)).comp v
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  have hh := h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hs)
  have hd : ContDiffAt ℝ ∞ (fun v' => h.toFun (Φ (q, v'))) v :=
    contMDiffAt_iff_contDiffAt.1 (hh.comp v hΦ)
  have e := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, ℂ)) v
    (g := h.toFun) (f := fun v' => Φ (q, v')) (hh.mdifferentiableAt (by simp))
    (hΦ.mdifferentiableAt (by simp))
  rw [FarFloer.Signs.mfderiv_fibre hc hv, show h.toFun ∘ (fun v' => Φ (q, v')) =
    fun v' => h.toFun (Φ (q, v')) from rfl, mfderiv_eq_fderiv] at e
  have := hd.hasStrictFDerivAt (by simp)
  rwa [e] at this

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
variable {h} in
/-- In a chart family in which the function is affine its derivative is constant. -/
theorem IsStraightenedAt.form_comp_eq (hL : h.IsStraightenedAt c Φ ρ q L)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hq : q ∈ HeegaardFloer.strip)
    (hv : v ∈ ball (0 : Fin d → ℂ) ρ) :
    (h.form (Φ (q, v))).comp (GLUB.fibreDeriv Φ (q, v)) = L := by
  have h₁ := (h.hasStrictFDerivAt_comp_chart hc (hc.subset_source ⟨hq, hv⟩) (hL v hv).1).hasFDerivAt
  refine h₁.unique ((L.hasFDerivAt.const_add c).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_ball.mem_nhds hv] with v' hv' using (hL v' hv').2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **A change of frame** carries the border of the condition and of a form to that of the condition
and of the carried form. -/
theorem transport_dotBorder (hr : r.IsOver φ) {c : ℝ} {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hm : r'.map (q.1, q.2 - -c) = r.map q) :
    (dotBorder q (h.inFrame r q) p₀ ℓ).transport (r.reframe r' c) (r'.reframe r (-c)) =
      dotBorder (q.1, q.2 - -c) (h.inFrame r' (q.1, q.2 - -c)) (p₀.1, p₀.2 - -c)
        (ℓ.comp (Orientation.frameChange r' r (-c) p₀)) := by
  refine FarFloer.Signs.border_ext (n := 3) (funext fun ξ => ?_)
  have e : h.inFrame r q (r'.reframe r (-c) ξ q) =
      h.inFrame r' (q.1, q.2 - -c) (ξ (q.1, q.2 - -c)) := by
    have h₁ := DFunLike.congr_fun (hr.2.1 q hq).1
      (r'.frame (q.1, q.2 - -c) (ξ (q.1, q.2 - -c)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h₁
    simp only [inFrame, StripRep.reframe, ContinuousLinearMap.comp_apply, h₁, hm]
  show ![(h.inFrame r q (r'.reframe r (-c) ξ q)).re, (h.inFrame r q (r'.reframe r (-c) ξ q)).im,
    ℓ (r'.reframe r (-c) ξ p₀)] = _
  rw [e]
  rfl

end PointCondition

end SeidelSmith
