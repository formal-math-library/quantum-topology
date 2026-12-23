/-
The signs of the linearised equations at near connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldFamily

/-!
# The signs at near connections

Near connections are joined by a line, and the linearised equations along this line differ by limits
of operators of finite rank.  So the orientations of the equations at these connections are signs
of one class of operators.

## Main result

* `FurtherProofs.Orbifold.Family.Signs.exists_orients`: **the signs of a class**.
-/

open scoped Manifold ContDiff NNReal
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsOperatorClass)

open FurtherProofs.InstantonKnot (Orients comparable corner)

open FurtherProofs.InstantonKnot (mem_comparable)

open FurtherProofs.InstantonKnot (self_mem_comparable sign sub_mem_of_mem_comparable)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

omit [I.Boundaryless] in
/-- The line through two near sections is continuous. -/
private theorem continuous_line {V Λ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Λ] {K : Set (Λ × (M → V))} {l : Λ} {A a : M → V} (h2 : MemLp a 2 T.volume)
    (h4 : MemLp a 4 T.volume) {f : ℝ → T.FieldSpace K} (hf : ∀ t, (f t).1 = (l, A + t • a)) :
    Continuous f := by
  have h1 : LipschitzWith (max (eLpNorm a 2 T.volume) (eLpNorm a 4 T.volume)).toNNReal f := by
    intro t s
    have e1 : (fun x => (A + t • a) x - (A + s • a) x) = (t - s) • a := funext fun x => by
      simp [sub_smul]
    change max (edist (f t).1.1 (f s).1.1) (T.sectionDist (f t).1.2 (f s).1.2) ≤ _
    rw [hf, hf, edist_self, MetricFrame.sectionDist_eq (e1 ▸ (h2.const_smul _).1), e1,
      eLpNorm_const_smul, eLpNorm_const_smul, ← mul_max, max_eq_right zero_le,
      ENNReal.coe_toNNReal (max_lt h2.2 h4.2).ne, edist_eq_enorm_sub, mul_comm]
  exact h1.continuous

variable [SigmaCompactSpace M] [T2Space M] {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {C : ℝ≥0}

/-- **The orientations at near connections** are signs of each class of operators which contains one
of the linearised equations. -/
theorem Family.Signs.exists_orients {S S' : Set (M → FormSpace)} (o : P.Signs S) (l : Λ)
    (hS : S' ⊆ S) (hC : F.imaginaryForms.IsEmbedded C)
    (hS' : ∀ A ∈ S', ∀ B ∈ S', T.IsNear B A ∧ ∀ t : ℝ, A + t • (B - A) ∈ S')
    {𝒟 : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    (h𝒟 : IsOperatorClass 𝒟) {A₀ : M → FormSpace} (hA₀ : F.theory.IsField A₀) (hA₀' : A₀ ∈ S')
    (hmem : P.operator l A₀ ∈ 𝒟) :
    ∃ σ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume), Orients 𝒟 σ ∧
      ∀ {A : M → FormSpace} (_ : F.theory.IsField A) (hA' : A ∈ S') {p q : ℕ}
        (R : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
          Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)), corner R = P.operator l A →
        R.IsInvertible → σ R = o.sign (⟨(l, A), hS hA'⟩ : T.FieldSpace {z | z.2 ∈ S}) R := by
  obtain ⟨p₀, q₀, S₀, hS₀, i₀⟩ := h𝒟.exists_corner_eq hmem
  have h0 : corner S₀ ∈ comparable (P.operator l A₀) := hS₀ ▸ self_mem_comparable _
  let z₀ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} := ⟨(l, A₀), hS hA₀'⟩
  obtain ⟨σ, hσ, hσ₀⟩ := IsOperatorClass.exists_orients
    ⟨sub_mem_of_mem_comparable, p₀, q₀, S₀, h0, i₀⟩ h0 i₀ (o.sign_mul_self (z := z₀) hS₀ i₀)
  refine ⟨σ, ⟨fun h h' => hσ.mul_eq_sign (h𝒟.sub_mem hmem h) (h𝒟.sub_mem hmem h')⟩,
    fun {A} hA hA' p q R hR i => ?_⟩
  obtain ⟨hn, ht⟩ := hS' A₀ hA₀' A hA'
  have h4 : MemLp (A - A₀) 4 T.volume := hn.memLp_four
  let f (t : ℝ) : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} :=
    ⟨(l, A₀ + t • (A - A₀)), hS (ht t)⟩
  have hf : Continuous f := continuous_line hn.memLp_two h4 fun _ => rfl
  have hsub (s t : ℝ) : P.operator l (A₀ + t • (A - A₀)) - P.operator l (A₀ + s • (A - A₀)) ∈
      PropertyP.approximable _ _ := by
    have e : (fun x => (A₀ + t • (A - A₀)) x - (A₀ + s • (A - A₀)) x) = (t - s) • (A - A₀) :=
      funext fun x => by simp [sub_smul]
    exact P.operator_sub_mem l (isField_line hA₀ hA s) (isField_line hA₀ hA t)
      (e ▸ h4.const_smul (t - s)) hC
  have e0 : A₀ + (0 : ℝ) • (A - A₀) = A₀ := by rw [zero_smul, add_zero]
  have e1 : A₀ + (1 : ℝ) • (A - A₀) = A := by rw [one_smul, add_sub_cancel]
  have h5 := (o.comap hf).sign_eq_mul_sign (P.continuous_operator_line l hA₀ hA h4 hC) hsub
    (z := 0) (z' := 1) (S := S₀) (S' := R) (hS₀.trans (congrArg (P.operator l) e0.symm))
      (hR.trans (congrArg (P.operator l) e1.symm)) i₀ i
  have f0 : f 0 = z₀ := Subtype.ext (congrArg (Prod.mk l) e0)
  have f1 : f 1 = ⟨(l, A), hS hA'⟩ := Subtype.ext (congrArg (Prod.mk l) e1)
  rw [hσ.eq_mul_sign h0 ?_ i₀ i, hσ₀, ← f0, ← f1]
  · exact h5.symm
  · rw [hR, mem_comparable]
    simpa only [e0, e1] using hsub 0 1

end FurtherProofs.Orbifold
