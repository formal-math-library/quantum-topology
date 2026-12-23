/-
Systems of signs on bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Comparison
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LabelParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineParities
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoEnds

/-!
# Systems of signs on bordisms

The signs over the cylinders of the ends are in normal form.  So every bordism has coherent signs
for all metrics and perturbations.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.exists_areNormalSigns`: all limits have degrees.
* `FurtherProofs.Orbifold.SliceDatum.IsNormal.isGivenBy`: the signs of the linearised equations
  are those of the operators with the same limits.
* `FurtherProofs.Orbifold.Bordism.nonempty_signSystem`: **systems of signs exist.**
-/

open scoped Manifold ContDiff
open Set Function Manifold MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm Orients endSign hull)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open SliceDatum (Label)

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {o : N.Signs}

private theorem sign_congr {x x' : ∀ k, (Sum.elim (fun _ : Fin 1 => N)
      (fun _ : Fin 1 => N) k).CriticalClass} (hx : x = x')
    {z : Unit × (ℝ × N.Slice → FormSpace)} (hz : z.2 ∈ N.cylinder.withLimits x)
    (hz' : z.2 ∈ N.cylinder.withLimits x') {p q : ℕ}
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
    (o x).sign ⟨z, hz⟩ S = (o x').sign ⟨z, hz'⟩ S := by
  subst hx
  rfl

/-- **The signs at trajectories** are those of the operators with these limits. -/
theorem IsNormal.isGivenBy {v : N.UnitForm} {σ : Label v → Label v →
      BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h : N.IsNormal v o σ) (hN : N.term.IsRegular) (x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
      (fun _ : Fin 1 => N) j).term.IsCritical B}) :
    ((N.cylinder.nearSigns o univ x).comap (continuous_subtype_val
      (p := fun y => N.bundle.cylinder.theory.IsField y.1.2))).IsGivenBy
        (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
          (N.term.limitTerm (x (.inr 0)).2.1)))
        fun _ => σ (.inl (x (.inr 0))) (.inl (x (.inl 0))) := by
  have hP := N.isCylindrical_family Unit
  refine ⟨fun y => ?_, fun {y p q S} hS hi => ?_⟩
  · have h1 : (fun k => (.inl (x k) : Label (v.atEnds k))) =
        Label.atEnds (.inl (x (.inl 0))) (.inl (x (.inr 0))) :=
      funext (Sum.rec (Fin.forall_fin_one.2 rfl) (Fin.forall_fin_one.2 rfl))
    have h2 : hP.metricAt () = 1 := rfl
    have h3 := (congrArg₂ (fun s G => N.cylinder.labelClass (v := v.atEnds) s G) h1
      h2).trans (labelClass_atEnds hN _ _)
    exact (Set.ext_iff.1 h3 _).1 (hP.operator_mem_labelClass y.2 y.1.2.2)
  · have h1 : x = fun | .inl _ => x (.inl 0) | .inr _ => x (.inr 0) :=
      funext (Sum.rec (Fin.forall_fin_one.2 rfl) (Fin.forall_fin_one.2 rfl))
    have h2 : (fun k => ⟦x k⟧) = limits ⟦x (.inl 0)⟧ ⟦x (.inr 0)⟧ :=
      funext (Sum.rec (Fin.forall_fin_one.2 rfl) (Fin.forall_fin_one.2 rfl))
    have h3 := N.cylinder.near_subset x y.1.2.2
    have h4 := (congrArg N.cylinder.withLimits h2).subset h3
    exact (sign_congr h2 h3 h4 S).trans (h.sign_eq (x (.inl 0)) (x (.inr 0)) h4
      ((congrArg N.cylinder.near h1).subset y.1.2.2) hS hi)

end SliceDatum

namespace FloerSlice

variable {N : FloerSlice} {v : N.datum.UnitForm} {σ : Label v → Label v →
    BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)}
  (h : N.datum.IsNormal v N.signs σ)
include h

/-- **The degrees of the limits.** -/
theorem exists_areNormalSigns : ∃ d : Label v → ZMod 2, (∀ B, d (.inl B) = N.degree ⟦B⟧) ∧
    SliceDatum.AreNormalSigns d σ := by
  have h1 := SliceDatum.exists_labelDegree N.isRegular v (d₀ := N.degree)
    (SliceDatum.hasParity_limitLines N.isRegular N.hasParity_cylinder)
  exact h1.imp fun d hd => ⟨hd.1, fun _ => h.isNormalLine, fun s t =>
    (congrArg (fun 𝒟 => Orients (hull 𝒟) (σ t s)) SliceDatum.lines_neg).mp (h.orients t s),
      hd.2.2, hd.2.1⟩

end FloerSlice

variable {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **Systems of signs exist** on every bordism. -/
theorem Bordism.nonempty_signSystem (W : F.Ends (slice N N') (endSign ι κ)) (Q : Perturbation F)
    {r : ι → ℕ} {r' : κ → ℕ} (hr : Injective r) (hr' : Injective r') :
    Nonempty (SignSystem W Q r r') := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  choose σ hσ using FloerSlice.isNormal
  choose d hd hdσ using fun N => FloerSlice.exists_areNormalSigns (hσ N)
  refine QuaternionBundle.Ends.nonempty_signSystem (W := W)
    (v := fun k => (Sum.elim N N' k).unitForm) (fun k => (Sum.elim N N' k).isRegular)
    (fun k => hdσ (Sum.elim N N' k)) (fun k => hd (Sum.elim N N' k))
    (fun k => (hσ (Sum.elim N N' k)).isGivenBy (Sum.elim N N' k).isRegular)
    (W.hasComplexSigns fun k => (Sum.elim N N' k).isSmooth_unitForm) ?_ Q
  rintro (j | j) (k | k) e e'
  · exact congrArg _ (hr e')
  · norm_num [endSign] at e
  · norm_num [endSign] at e
  · exact congrArg _ (hr' e')

end FurtherProofs.Orbifold
