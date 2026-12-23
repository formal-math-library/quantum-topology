import Canon.Lemmas.KTheory.KaroubiInverse
import Canon.Lemmas.KTheory.OddInvolution

/-!
# Odd automorphisms of graded twisted bundles

The trivial bundle of algebras acts on a graded twisted bundle by scalars, so that it adds nothing
to direct sums and to odd automorphisms.  An odd automorphism of square one is a gradation that
anticommutes with the given one.  Composed with the given gradation it commutes with the action and
has square `-1`, and such a map gives an odd automorphism back
(`KTheory.GradedTwistedBundle.hasOddInvolution_iff_commute`).

## Main results

* `Supplements.isDirectSum_iff`, `Supplements.hasOddInvolution_iff`: the two notions for the
  trivial bundle of algebras.
* `Supplements.hasOddInvolution_of_gradation`: an anticommuting gradation is an odd
  automorphism.
-/

noncomputable section

open Bundle KTheory

variable {τ : EquivariantTwist}

namespace Supplements

/-- The trivial bundle of algebras acts by scalars. -/
theorem smul_trivial {E : TwistedBundle τ} {γ : E.Gradation}
    (M : (AlgebraTwist.trivial τ).ModuleStructure γ) {x : τ.space}
    (a : ((AlgebraTwist.trivial τ).fiber x).carrier) (v : E.bundle.E x) :
    M.smul x a v = (show ℂ from a) • v := by
  have h : (show ℂ →ₐ[ℂ] Module.End ℂ (E.bundle.E x) from M.smul x) = Algebra.ofId ℂ _ :=
    Subsingleton.elim _ _
  exact LinearMap.congr_fun (DFunLike.congr_fun h a) v

variable {P Q R : GradedTwistedBundle τ (.trivial τ)}

/-- For the trivial bundle of algebras a direct sum is one of bundles with gradations. -/
theorem isDirectSum_iff : P.IsDirectSum Q R ↔ ∃ f : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ]
      Q.toTwistedBundle.bundle.E x × R.toTwistedBundle.bundle.E x,
    P.toTwistedBundle.IsSumMap Q.toTwistedBundle R.toTwistedBundle f ∧
    ∀ x v, f x (P.grading.toFun x v) =
      (Q.grading.toFun x (f x v).1, R.grading.toFun x (f x v).2) := by
  refine ⟨fun ⟨f, hf, hg, _⟩ => ⟨f, hf, hg⟩, fun ⟨f, hf, hg⟩ => ⟨f, hf, hg, fun x a v => ?_⟩⟩
  rw [smul_trivial, smul_trivial, smul_trivial, map_smul]
  rfl

/-- **Odd automorphisms are gradations**: for the trivial bundle of algebras an odd automorphism of
square one is a gradation that anticommutes with the given one. -/
theorem hasOddInvolution_iff : P.HasOddInvolution ↔ ∃ q : P.toTwistedBundle.Gradation,
    ∀ x v, q.toFun x (P.grading.toFun x v) = -P.grading.toFun x (q.toFun x v) := by
  refine ⟨fun ⟨q, hc, _, hs, hg, ho, _⟩ => ⟨⟨fun x => (q x).toLinearMap, hs, hc, ho⟩, hg⟩,
    fun ⟨q, hg⟩ => ⟨fun x => .ofInvolutive (q.toFun x) (q.toFun_toFun x), q.continuous_toFun,
      q.continuous_toFun, q.toFun_toFun, hg, q.op_toFun, fun x i a ha v => ?_⟩⟩
  rw [smul_trivial, smul_trivial, map_smul]
  by_cases hi : i = 0
  · simp [hi]
  · have h : a ∈ TenfoldWay.pureEvenGrading ℂ ℂ i := ha
    rw [TenfoldWay.pureEvenGrading, if_neg hi] at h
    rw [show (show ℂ from a) = 0 from (Submodule.mem_bot ℂ).1 h]
    simp

/-- A gradation that anticommutes with the given one is an odd automorphism. -/
theorem hasOddInvolution_of_gradation (q : P.toTwistedBundle.Gradation)
    (h : ∀ x v, q.toFun x (P.grading.toFun x v) = -P.grading.toFun x (q.toFun x v)) :
    P.HasOddInvolution :=
  hasOddInvolution_iff.2 ⟨q, h⟩

end Supplements

namespace KTheory.GradedTwistedBundle

open Supplements

variable {P : GradedTwistedBundle τ (.trivial τ)}

/-- **Two forms of the condition.** A graded twisted bundle has an odd automorphism of square one
exactly if it has an odd linear automorphism of square `-1` that commutes with the action. -/
theorem hasOddInvolution_iff_commute : P.HasOddInvolution ↔
    ∃ u : ∀ x, P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x,
      Continuous (fun p : TotalSpace ℂ P.toTwistedBundle.bundle.E =>
        (⟨p.proj, u p.proj p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      Continuous (fun p : TotalSpace ℂ P.toTwistedBundle.bundle.E =>
        (⟨p.proj, (u p.proj).symm p.snd⟩ : TotalSpace ℂ P.toTwistedBundle.bundle.E)) ∧
      (∀ x v, u x (u x v) = -v) ∧
      (∀ x v, u x (P.grading.toFun x v) = -P.grading.toFun x (u x v)) ∧
      ∀ (e : τ.extension.carrier) {x y : τ.space}
        (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : P.toTwistedBundle.bundle.E x),
        P.toTwistedBundle.op e h (u x v) = u y (P.toTwistedBundle.op e h v) := by
  have hs : ∀ g, ((τ.paritySign g : ℤ) : ℂ) * ((τ.paritySign g : ℤ) : ℂ) = 1 := fun g => by
    rcases Int.units_eq_one_or (τ.paritySign g) with h | h <;> simp [h]
  let F : P.toTwistedBundle.Gradation → ∀ x,
      P.toTwistedBundle.bundle.E x ≃ₗ[ℂ] P.toTwistedBundle.bundle.E x := fun q x =>
    .ofInvolutive (q.toFun x) (q.toFun_toFun x)
  have hF : ∀ q x v, F q x v = q.toFun x v := fun _ _ _ => rfl
  rw [hasOddInvolution_iff]
  constructor
  · rintro ⟨q, hg⟩
    refine ⟨fun x => (F P.grading x).trans (F q x),
      q.continuous_toFun.comp P.grading.continuous_toFun,
      P.grading.continuous_toFun.comp q.continuous_toFun, fun x v => ?_, fun x v => ?_,
      fun e {x y} h v => ?_⟩
    · simp [hF, hg, P.grading.toFun_toFun, q.toFun_toFun]
    · simp [hF, hg]
    · simp [hF, q.op_toFun, P.grading.op_toFun, smul_smul, hs]
  · rintro ⟨u, hc, -, hu, hg, ho⟩
    refine ⟨⟨fun x => (u x).toLinearMap ∘ₗ P.grading.toFun x, fun x v => ?_,
      hc.comp P.grading.continuous_toFun, fun e {x y} h v => ?_⟩, fun x v => ?_⟩
    · simp [hg, hu, P.grading.toFun_toFun]
    · simp [ho, P.grading.op_toFun]
    · simp [hg]

end KTheory.GradedTwistedBundle

end
