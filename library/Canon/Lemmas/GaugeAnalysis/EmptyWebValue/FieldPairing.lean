/-
The left multiplication by one-forms on pairs of a function and a one-form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Field

/-!
# The left multiplication by one-forms

On a three-manifold a pair of a function and a one-form is a quaternion at each point.  The left
multiplication by a one-form is parallel.

## Main definition

* `FurtherProofs.InstantonKnot.fieldPairing`

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_fieldPairing`
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The left multiplication by a vector on the pairs of a vector and three vectors. -/
def fieldPairing : (PiLp 2 fun _ : Fin 3 => ℝ) →ₗ[ℝ] WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) →ₗ[ℝ]
    WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V) :=
  LinearMap.mk₂ ℝ (fun v p => fieldMap v p)
    (fun v w p => WithLp.ofLp_injective 2 (Prod.ext
      (by
        show -∑ j, (v j + w j) • p.snd j = -∑ j, v j • p.snd j + -∑ j, w j • p.snd j
        simp only [add_smul, Finset.sum_add_distrib, neg_add])
      (PiLp.ext fun i => by
        show (v i + w i) • p.fst +
          ((v (i + 1) + w (i + 1)) • p.snd (i + 2) - (v (i + 2) + w (i + 2)) • p.snd (i + 1)) =
            (v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1))) +
              (w i • p.fst + (w (i + 1) • p.snd (i + 2) - w (i + 2) • p.snd (i + 1)))
        module)))
    (fun c v p => WithLp.ofLp_injective 2 (Prod.ext
      (by
        show -∑ j, (c * v j) • p.snd j = c • -∑ j, v j • p.snd j
        simp only [mul_smul, Finset.smul_sum, smul_neg])
      (PiLp.ext fun i => by
        show (c * v i) • p.fst +
          ((c * v (i + 1)) • p.snd (i + 2) - (c * v (i + 2)) • p.snd (i + 1)) =
            c • (v i • p.fst + (v (i + 1) • p.snd (i + 2) - v (i + 2) • p.snd (i + 1)))
        module)))
    (fun v p q => map_add _ _ _) fun c v p => map_smul _ _ _

@[simp]
theorem fieldPairing_apply (v : PiLp 2 fun _ : Fin 3 => ℝ)
    (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) : fieldPairing V v p = fieldMap v p := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 3} [FiniteDimensional ℝ V]

/-- The product of a one-form and a vector. -/
private def scaleForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (PiLp 2 fun _ : Fin 3 => ℝ) →ₗ[ℝ] V →ₗ[ℝ] PiLp 2 fun _ : Fin 3 => V :=
  (mapForm 3 ∘ₗ (LinearMap.lsmul ℝ V).flip).flip

/-- **The left multiplication by one-forms is parallel.** -/
theorem MetricBundle.isParallelPairing_fieldPairing (F : MetricBundle T V) :
    IsParallelPairing (trivial T ℝ).forms (F.prod F.forms) (F.prod F.forms) (fieldPairing V) := by
  have h1 : IsParallelPairing (trivial T ℝ).forms F F.forms (scaleForm V) :=
    F.isParallelPairing_smul.flip.forms.flip
  have h2 := F.isParallel_traceForm.comp_pairing h1.forms
  have h3 := F.isParallel_curlForm.comp_pairing h1.forms
  have e1 (v : PiLp 2 fun _ : Fin 3 => ℝ) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
      (fieldPairing V v p).fst = -(mapForm 3 ∘ₗ scaleForm V).compr₂ traceForm v p.snd := rfl
  have e2 (v : PiLp 2 fun _ : Fin 3 => ℝ) (p : WithLp 2 (V × PiLp 2 fun _ : Fin 3 => V)) :
      (fieldPairing V v p).snd =
        scaleForm V v p.fst - (mapForm 3 ∘ₗ scaleForm V).compr₂ curlForm v p.snd :=
    PiLp.ext fun i => congrArg (v i • p.fst + ·) (neg_sub _ _).symm |>.trans
      (sub_eq_add_neg _ _).symm
  refine ⟨fun {k x} hk v p => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_),
    fun {k x} hk i v p => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
  · refine (congrArg (F.turn k x) (e1 v p)).trans ((map_neg _ _).trans ?_)
    exact (congrArg Neg.neg (h2.turn hk v p.snd)).trans (e1 _ ((F.prod F.forms).turn k x p)).symm
  · refine (congrArg (F.forms.turn k x) (e2 v p)).trans ((map_sub _ _ _).trans ?_)
    exact (congrArg₂ (· - ·) (h1.turn hk v p.fst) (h3.turn hk v p.snd)).trans
      (e2 _ ((F.prod F.forms).turn k x p)).symm
  · refine (congrArg (F.form k i x) (e1 v p)).trans ((map_neg _ _).trans ?_)
    refine (congrArg Neg.neg (h2.form hk i v p.snd)).trans ((neg_add _ _).trans ?_)
    exact (congrArg₂ (· + ·) (e1 _ p) (e1 v ((F.prod F.forms).form k i x p))).symm
  · refine (congrArg (F.forms.form k i x) (e2 v p)).trans ((map_sub _ _ _).trans ?_)
    refine (congrArg₂ (· - ·) (h1.form hk i v p.fst) (h3.form hk i v p.snd)).trans
      ((add_sub_add_comm _ _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (e2 _ p) (e2 v ((F.prod F.forms).form k i x p))).symm

end FurtherProofs.InstantonKnot

end
