/-
Systems of signs over two four-orbifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedOrientations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedFrames

/-!
# Systems of signs which correspond

Sections over one four-orbifold with ends are carried to another one, and so are the linearised
equations of a family.  The signs of these equations may be the same, or they may all be changed.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.AreCarried`: **signs which correspond**
  up to one common sign.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.AreCarried.comp`: other parameters.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.SignSystem.AreCarried.reindex`: the ends in
  another order.
-/

open scoped ContDiff
open Set
open FurtherProofs.InstantonKnot (ImaginaryForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {W₁ : F₁.Ends N ε} {Q : Perturbation F}
  {Q₁ : Perturbation F₁} {r r₁ : κ → ℕ} {d d₁ : ∀ k, (N k).CriticalClass → ZMod 2}
  {o o₁ : ∀ k, (N k).Signs} {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  {P : Family F Λ} {P₁ : Family F₁ Λ}

/-- **Signs which correspond.**  Sections over the second orbifold are sections over the first one,
carried along the map `φ`, and the fibres by `A` and `B`.  The linearised equations of the family
`P₁` are those of `P`, and the signs `σ₁` are the signs `σ`, multiplied by `e`. -/
def SignSystem.AreCarried (σ₁ : W₁.SignSystem Q₁ r₁ d₁ o₁) (hP₁ : P₁.IsOver W₁ Q₁)
    (σ : W.SignSystem Q r d o) (hP : P.IsOver W Q) (φ : M₁ → M)
    (A B : M₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4) (e : ℤˣ) : Prop :=
  ∃ a b, IsCarriedAlong (ContinuousLinearEquiv.symm a) (ContinuousLinearEquiv.symm b) φ A B ∧
    ∀ U C, (W₁.nearSigns (σ₁.signs hP₁) U C).IsCarried (e • W.nearSigns (σ.signs hP) U C) a b

omit [J.Boundaryless] [I.Boundaryless] [T2Space M] in
/-- The connections near given ones, for the ends in another order. -/
private theorem near_comp {κ' : Type} {ι : κ' ≃ κ} {C : ∀ k, {B // (N k).term.IsCritical B}} :
    (W.comp ι).near (fun k => C (ι k)) = W.near C := by
  ext A
  refine exists_congr fun A₀ => exists_congr fun R => and_congr_right fun _ => and_congr_right
    fun _ => ⟨fun h k => ?_, fun h k => h (ι k)⟩
  obtain ⟨k, rfl⟩ := ι.surjective k
  exact h k

omit [T2Space M] [FiniteDimensional ℝ Λ] in
private theorem sign_congr {o : ∀ x, P.Signs (W.withLimits x)} {x y : ∀ k, (N k).CriticalClass}
    (h : x = y) {z : Λ × (M → PropertyP.FormSpace)} (hx : z.2 ∈ W.withLimits x)
    (hy : z.2 ∈ W.withLimits y) {p q : ℕ} (S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      MeasureTheory.Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)) :
    (o x).sign ⟨z, hx⟩ S = (o y).sign ⟨z, hy⟩ S := by
  subst h
  rfl

namespace SignSystem.AreCarried

variable {σ : W.SignSystem Q r d o} {σ₁ : W₁.SignSystem Q₁ r₁ d₁ o₁} {hP : P.IsOver W Q}
  {hP₁ : P₁.IsOver W₁ Q₁} {φ : M₁ → M} {A B : M₁ → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4} {e : ℤˣ}
  (h : σ₁.AreCarried hP₁ σ hP φ A B e)
include h

/-- **Other parameters.** -/
theorem comp [Finite κ] {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) :
    σ₁.AreCarried (hP₁.comp hf) σ (hP.comp hf) φ A B e := by
  obtain ⟨a, b, h1, h2⟩ := h
  obtain ⟨D, hD⟩ := W.exists_isEmbedded
  obtain ⟨D₁, hD₁⟩ := W₁.exists_isEmbedded
  refine ⟨a, b, h1, fun U C z => ?_⟩
  obtain ⟨⟨⟨l, A⟩, rfl : l = f z.1.1, hA⟩, h3, h4⟩ := h2 {f z.1.1} C ⟨(f z.1.1, z.1.2), rfl, z.2.2⟩
  have k := P.agreesAt_comp hf z.1.1
  have k₁ := P₁.agreesAt_comp hf z.1.1
  refine ⟨⟨(z.1.1, A), z.2.1, hA⟩, fun u => ?_, fun p q S hS hi => ?_⟩
  · exact (DFunLike.congr_fun (k.coincidesAt.operator_eq hD A) _).trans ((h3 u).trans
      (congrArg b (DFunLike.congr_fun (k₁.coincidesAt.operator_eq hD₁ z.1.2) u).symm))
  · refine (σ₁.sign_eq (hP₁.comp hf) hP₁ k₁ _ (W₁.near_subset C z.2.2) S).trans
      ((h4 (hS.trans (k₁.coincidesAt.operator_eq hD₁ z.1.2)) hi).trans ?_)
    exact congrArg ((e : ℤ) * ·) (σ.sign_eq (hP.comp hf) hP k _ (W.near_subset C hA) _).symm

/-- **The ends in another order.** -/
theorem reindex {κ' : Type} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ} {V : F.Ends N' ε'}
    {V₁ : F₁.Ends N' ε'} {ι : κ' ≃ κ} (hV : V.IsReindexed W ι) (hV₁ : V₁.IsReindexed W₁ ι)
    {r' r₁' : κ' → ℕ} {d' d₁' : ∀ k, (N' k).CriticalClass → ZMod 2} {o' o₁' : ∀ k, (N' k).Signs}
    {hr hd ho hr₁ hd₁ ho₁} :
    (hV₁.signSystem (r' := r₁') (d' := d₁') (o₀' := o₁') hr₁ hd₁ ho₁ σ₁).AreCarried
      (hV₁.isOver_iff.2 hP₁) (hV.signSystem (r' := r') (d' := d') (o₀' := o') hr hd ho σ)
        (hV.isOver_iff.2 hP) φ A B e := by
  obtain rfl : N' = fun k => N (ι k) := funext hV.slice_eq
  obtain rfl : ε' = fun k => ε (ι k) := funext hV.sign_eq
  obtain rfl := hV.unique (W.isReindexed_comp ι)
  obtain rfl := hV₁.unique (W₁.isReindexed_comp ι)
  obtain ⟨a, b, h1, h2⟩ := h
  refine ⟨a, b, h1, fun U C' z => ?_⟩
  obtain ⟨C, rfl⟩ : ∃ C : ∀ k, {B // (N k).term.IsCritical B}, (fun k => C (ι k)) = C' :=
    ⟨Equiv.piCongrLeft (fun k => {B // (N k).term.IsCritical B}) ι C',
      funext fun k => Equiv.piCongrLeft_apply_apply
        (fun k => {B // (N k).term.IsCritical B}) ι C' k⟩
  obtain ⟨z', h3, h4⟩ := h2 U C ⟨z.1, z.2.1, near_comp.subset z.2.2⟩
  refine ⟨⟨z'.1, z'.2.1, near_comp.superset z'.2.2⟩, h3, fun p q S hS hi => ?_⟩
  refine Eq.trans ?_ ((h4 hS hi).trans (congrArg ((e : ℤ) * ·) ?_))
  · exact sign_congr (o := σ₁.signs hP₁) (hV₁.limits_eq (x := fun k => ⟦C k⟧) fun _ => .rfl) _ _ S
  · exact sign_congr (hV.limits_eq fun _ => .rfl).symm _ _ _

end SignSystem.AreCarried

end FurtherProofs.Orbifold.QuaternionBundle.Ends
