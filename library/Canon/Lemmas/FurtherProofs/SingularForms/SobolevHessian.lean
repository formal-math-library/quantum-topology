/-
Critical points which are non-degenerate in a Sobolev space of connections are non-degenerate.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.IrreducibleSections
import Canon.Lemmas.FurtherProofs.SingularForms.SobolevLimits

/-!
# Non-degenerate critical points in Sobolev spaces

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  At a smooth
irreducible critical point the kernel of the extended Hessian consists of smooth one-forms over the
orbifold.  So the critical point is non-degenerate if it is so for the one-forms of class `L²_k`.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isFormLimit_const`: smooth one-forms are of class `L²_k`.
* `FurtherProofs.Orbifold.IsSphere.hasInjectiveHessian_of_isSobolevNondegenerate`
-/

open scoped Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (readPair)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]}
  {G R : Gram} {A₀ b β : Form} {r : X → ℍ[ℝ]} {k : ℕ} {f : Form → ℝ} {S : SliceTerm F}

/-- The norms of a pair which vanishes over the orbifold. -/
private theorem pairNormSq_eq_zero (h : IsSphere V G A₀ R F r) {u : Pair}
    (hu : ∀ x, r x ∈ V → readPair R r u x = 0) (m : ℕ) : pairNormSq V G A₀ m u = 0 := by
  refine le_antisymm ((h.pairNormSq_le (f := 0) MetricBundle.isSmooth_zero
    (fun x hx => (hu x hx).symm) m).trans ?_) zero_le
  simp [MetricBundle.orderSize_eq_zero_of_notMem_tsupport]

/-- **Smooth one-forms** of the orbifold are limits in the spaces `L²_k`. -/
theorem isFormLimit_const (h : IsSphere V G A₀ R F r) (hb : IsOrbifoldSmooth V G A₀ (0, b))
    (k : ℕ) : IsFormLimit V G A₀ k (fun _ => b) b := by
  refine ⟨fun _ => hb, ?_, .of_forall fun _ _ => tendsto_const_nhds⟩
  have h1 : pairNormSq V G A₀ k 0 = 0 := h.pairNormSq_eq_zero (fun x hx =>
    (h.readPair_eq_zero_iff hx).2 ⟨rfl, fun _ => rfl⟩) k
  refine tendsto_const_nhds.congr fun p => h1.symm.trans ?_
  simp only [sub_self]
  rfl

variable [CompactSpace (Cover I X)]

/-- **Non-degenerate critical points.** A smooth irreducible critical point which is non-degenerate
for the one-forms of class `L²_k` is non-degenerate. -/
theorem hasInjectiveHessian_of_isSobolevNondegenerate [T2Space X] [ConnectedSpace X]
    (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S) (hβ : β ∈ criticalSet V G A₀ f)
    (hi : IsIrreducible V β) (hn : IsSobolevNondegenerate V G A₀ f k β) :
    HasInjectiveHessian V G A₀ f β := by
  have hA : S.IsCritical (toForm V R r F (β - A₀)) := (h.isCritical_toForm_iff hS hβ.1).2 hβ.2
  refine (h.hasInjectiveHessian_iff hS hβ.1 hA.1).2 fun u hu => ?_
  have hf : (F.prod F.forms).IsSmooth fun x => (u x).1 :=
    (MetricBundle.isSmooth_restrict _).1 u.isSmooth
  have h1 : (fun x => (u x).1.fst) = 0 := h.eq_zero_of_covForm_eq_zero hβ.1 hi
    (MetricBundle.isSmooth_prod.1 hf).1 (fun x => (u x).2.1) (hA.covForm_eq_zero hu).1
  obtain ⟨w, hw⟩ : ∃ w, ofSection V R r (fun x => (u x).1) = w := ⟨_, rfl⟩
  have h2 : IsOrbifoldSmooth V G A₀ w :=
    hw ▸ h.isOrbifoldSmooth_ofSection hf fun x => ⟨(u x).2.1, (u x).2.2⟩
  have h3 : w = (0, w.2) := by
    refine Prod.ext ?_ rfl
    rw [← hw, ofSection, h1, Function.extend_zero, indicator_zero']
  have h4 (x : X) (hx : r x ∈ V) : readPair R r (perturbedHessian V G f β w) x = 0 := by
    rw [← h.coe_hessian hS hβ.1 hA.1 h2 (hw ▸ (h.toSection_ofSection hf).symm) hx, hu]
    rfl
  have h5 := hn (fun _ => β - A₀) (fun _ => w.2) w.2 (h.isFormLimit_const hβ.1 k)
    (h.isFormLimit_const (h3 ▸ h2) k) (tendsto_const_nhds.congr fun _ => by
      rw [← h3, add_sub_cancel]
      exact (h.pairNormSq_eq_zero h4 0).symm)
  have h7 : V ⊆ Metric.sphere 0 1 := h.eq_inter_sphere.subset.trans inter_subset_right
  have h6 (a : Fin 3) : EqOn (w.2 a) 0 V := eqOn_of_ae_cylinderMeasure h.isReading.isOpen
    h7 ((h2.2.1 a).continuousOn h7) continuousOn_const
      (h5.mono fun p hp hV => hp hV a)
  refine DFunLike.ext _ _ fun x => Subtype.ext (congrFun (h.eq_of_eqOn hf
    MetricBundle.isSmooth_zero fun x hx => ?_) x)
  rw [← h.readPair_ofSection (fun x => (u x).1) hx, hw]
  exact (h.readPair_eq_zero_iff hx).2 ⟨by rw [h3]; rfl, fun a => h6 a hx⟩

end FurtherProofs.Orbifold.IsSphere
