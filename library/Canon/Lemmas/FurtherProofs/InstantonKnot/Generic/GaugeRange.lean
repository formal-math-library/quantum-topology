/-
Values of the linearised equation of anti-self-duality in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Rebase
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Values in the direction of the gauge group

The values of the linearised equation of anti-self-duality with gauge fixing are pairs of an
imaginary section and a self-dual form.  At a solution on a manifold with ends all pairs whose form
vanishes are values, whatever the metric for the parameter of the solution.

## Main results

* `FurtherProofs.InstantonKnot.Family.isSolution_of_metric_eq_one`: solutions for the metric of
  the manifold.
* `FurtherProofs.InstantonKnot.Family.exists_rebase`: the linearised problem with respect to the
  metric for the parameter of the solution.
* `FurtherProofs.InstantonKnot.Family.exists_linearization_eq`: the values in the direction of the
  gauge group.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Family F Λ} {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
  {f : Λ → Φ} {l : Λ} {A : M → FormSpace}

namespace Family

/-- Conditions on the parameter do not change in the direction of the forms. -/
theorem linearization_apply_zero_snd
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L) (J : F.imaginaryForms.jets) :
    (L (0, J)).2 = 0 := by
  refine MetricBundle.jets_induction (P := fun J => (L (0, J)).2 = 0)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  refine (hL 0 J w hJ).2.unique ?_
  simpa using hasDerivAt_const (0 : ℝ) (f l)

omit [NormedSpace ℝ Φ] in
/-- **Solutions for the metric of the manifold.** -/
theorem isSolution_of_metric_eq_one (hl : ∀ x, (P.metric l).toFun x = 1) {Q : Perturbation F}
    (hQ : Q.toFun = P.term l) {c : Λ → (M → FormSpace) → Φ} (hz : (P.problem c).IsSolution (l, A)) :
    F.IsSolution Q.toFun A := by
  have hA := hz.isField.1
  refine ⟨hA, fun i x => ?_⟩
  refine Eq.trans ?_ (congrArg (fun a : FormSpace => a i.succ) (congrFun hz.equation_eq_zero x))
  show _ = (F.theory.equation (P.metric l) A x + P.term l A x) i.succ
  rw [QuaternionBundle.equation_of_eq_one hl (hA.1.isSmoothAt x), hQ]
  rfl

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The linearised problem with respect to the metric** for the parameter of the solution. -/
theorem exists_rebase {c : Λ → (M → FormSpace) → Φ} (hz : (P.problem c).IsSolution (l, A))
    (hL : (P.problem c).IsLinearization (l, A) L) :
    ∃ (e : F.imaginaryForms.jets ≃L[ℝ] (F.stretch (P.metric l)).imaginaryForms.jets)
      (i : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ]
        Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume)
      (L' : Λ × (F.stretch (P.metric l)).imaginaryForms.jets →L[ℝ]
        Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume × Φ),
      (∀ v, i v =ᵐ[(T.stretch (P.metric l)).volume] v) ∧
      (∀ l' K, L' (l', e K) = (i (L (l', K)).1, (L (l', K)).2)) ∧
      ((P.rebase l).problem fun l' B => c l' ((P.metric l).inv.components B)).IsSolution
        (l, (P.metric l).components A) ∧
      ((P.rebase l).problem fun l' B => c l' ((P.metric l).inv.components B)).IsLinearization
        (l, (P.metric l).components A) L' := by
  set e := (P.problem c).transferRebase P.isCompact_core fun _ => P.metric_eq_one l
  refine ⟨e.jets, e.values l, e.isomorphism.operators l L, fun v => ?_,
    e.isomorphism.operators_apply l L, ?_, ?_⟩
  · exact (e.coeFn_values l v).mono fun x hx => toForm.injective hx
  · exact (P.problem c).transferRebase_field P.isCompact_core (fun _ => P.metric_eq_one l) A ▸
      (e.isomorphism.isSolution_iff l A).2 hz
  · exact (P.problem c).transferRebase_field P.isCompact_core (fun _ => P.metric_eq_one l) A ▸
      (e.isomorphism.isLinearization_iff hz).2 hL

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The values in the direction of the gauge group for the metric of the manifold. -/
private theorem exists_linearization_eq_of_eq_one (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → T.volume U = ⊤)
    (hl : ∀ x, (P.metric l).toFun x = 1) (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hF : IsClosed (range fun K => L (0, K))) {v : Lp (ImaginaryForm 4) 2 T.volume}
    (hv : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (v x) i.succ = 0) : ∃ K, L (0, K) = (v, 0) := by
  obtain ⟨Q, R, hQ, -, -⟩ := P.exists_perturbation l
  obtain ⟨hA, hb⟩ := hz.isField
  obtain ⟨S, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  obtain ⟨R', hR'⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryValues
  have h1 (K : F.imaginaryForms.jets) : L (0, K) = (Q.sliceDeriv hA hb hC 0 K, 0) :=
    Prod.ext (linearization_apply_zero hl hQ hA hL hb hC K) (linearization_apply_zero_snd hL K)
  have hs := isSolution_of_metric_eq_one hl hQ hz
  set D := Q.sliceDeriv hA hb hC 0
  have h2 (u : Lp (ImaginaryForm 4) 2 T.volume) : (∃ K, L (0, K) = (u, 0)) ↔ u ∈ D.range :=
    exists_congr fun K => by
      rw [h1, Prod.mk.injEq, and_iff_left rfl]
      exact Iff.rfl
  have h3 : IsClosed (D.range : Set (Lp (ImaginaryForm 4) 2 T.volume)) := by
    have h4 : (D.range : Set (Lp (ImaginaryForm 4) 2 T.volume)) =
        (fun u => (u, (0 : Φ))) ⁻¹' range fun K => L (0, K) := Set.ext fun u => (h2 u).symm
    exact h4 ▸ hF.preimage (by fun_prop)
  rw [h2, ← h3.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).2 fun p hp => ?_
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hs.ae_apply_zero_eq_zero hb hC W.isEndSystem.isExhaustion hR'
    (fun K => (Submodule.mem_orthogonal' _ _).1 hp _ ⟨K, rfl⟩) hM, hv] with x h4 h5
  rw [← toForm.inner_map_map, PiLp.inner_apply, Fin.sum_univ_succ, h4, inner_zero_left, zero_add]
  exact Finset.sum_eq_zero fun i _ => by rw [h5, inner_zero_right]

/-- **The values in the direction of the gauge group**: at a solution the linearised equation takes
all square integrable values whose self-dual part vanishes. -/
theorem exists_linearization_eq (W : F.Ends N ε)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hz : (P.problem fun l _ => f l).IsSolution (l, A))
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hF : IsClosed (range fun K => L (0, K))) {v : Lp (ImaginaryForm 4) 2 T.volume}
    (hv : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (v x) i.succ = 0) : ∃ K, L (0, K) = (v, 0) := by
  obtain ⟨R, hR⟩ := P.isCompact_core.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  have h1 (x : M) (hx : max R 0 < W.time x) : (P.metric l).toFun x = 1 :=
    P.metric_eq_one l fun h => (hR ⟨x, h, rfl⟩).not_gt ((le_max_left _ _).trans_lt hx)
  obtain ⟨e, i, L', hi, hL', hz', hL''⟩ := P.exists_rebase hz hL
  have h2 (y : Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume × Φ) :
      (∃ K, L' (0, K) = y) ↔ ∃ K, L (0, K) = (i.symm y.1, y.2) := by
    refine e.surjective.exists.trans (exists_congr fun K => ?_)
    rw [hL', Prod.ext_iff, Prod.ext_iff, i.eq_symm_apply]
  have h3 : IsClosed (range fun K => L' (0, K)) := by
    rw [show (range fun K => L' (0, K)) = (fun y => (i.symm y.1, y.2)) ⁻¹' range fun K => L (0, K)
      from Set.ext h2]
    exact hF.preimage (by fun_prop)
  have h4 : ∀ᵐ x ∂(T.stretch (P.metric l)).volume, ∀ j : Fin 3, toForm (i v x) j.succ = 0 := by
    have h3 : (T.stretch (P.metric l)).volume ≪ T.volume := by
      rw [MetricFrame.Stretch.volume_stretch]
      exact withDensity_absolutelyContinuous _ _
    filter_upwards [hi v, h3.ae_le hv] with x h4 h5 i
    rw [h4, h5]
  obtain ⟨K, hK⟩ := (h2 _).1 (exists_linearization_eq_of_eq_one (P := P.rebase l)
    (W.stretch (le_max_right R 0) h1) (fun U hU hne => (W.stretch (le_max_right R 0)
      h1).isEndSystem.volume_eq_top hU <|
        let ⟨y, hy, h⟩ := W.isEndSystem.exists_lt hU (hW U hU hne) (max R 0)
        ⟨y, hy, sub_pos.2 h⟩) (P.rebase_metric_self l) hz' hL'' h3 h4)
  exact ⟨K, hK.trans (Prod.ext (i.symm_apply_apply v) rfl)⟩

end Family

end FurtherProofs.InstantonKnot
