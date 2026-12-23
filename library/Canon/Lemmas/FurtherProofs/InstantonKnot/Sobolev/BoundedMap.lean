/-
Fields of linear maps that are bounded on sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Bounded fields of linear maps

A field of linear maps on the fibres of a metric bundle acts on the sections of class `L²_1` if it
is bounded on the smooth sections with compact support. No bound for its derivatives is necessary.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_jetMap_of_norm_le`: the map of the sections.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {Y : M → V →L[ℝ] V} {C : ℝ}

/-- **Fields of linear maps** act on the sections of class `L²_1` if the images of smooth sections
with compact support are smooth and bounded by these. -/
theorem exists_jetMap_of_norm_le
    (hs : ∀ w, HasCompactSupport w → F.IsSmooth w → F.IsSmooth fun x => Y x (w x))
    (hn : ∀ (J K : F.jets) w, HasCompactSupport w → F.IsJet J.1 w →
      F.IsJet K.1 (fun x => Y x (w x)) → ‖K‖ ≤ C * ‖J‖) :
    ∃ Φ : F.jets →L[ℝ] F.jets, ∀ (J : F.jets) w, HasCompactSupport w → F.IsJet J.1 w →
      F.IsJet (Φ J).1 fun x => Y x (w x) := by
  let S : Submodule ℝ (M → V) :=
    { carrier := {w | HasCompactSupport w ∧ F.IsSmooth w}
      add_mem' := fun h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩
      zero_mem' := ⟨HasCompactSupport.zero, isSmooth_zero⟩
      smul_mem' := fun c _ h => ⟨h.1.smul_left (f := fun _ => c), h.2.const_smul c⟩ }
  have hc {w : M → V} (hw : HasCompactSupport w) : HasCompactSupport fun x => Y x (w x) :=
    hw.mono fun x hx h => hx ((congrArg (Y x) h).trans (map_zero _))
  choose e he using fun w : S => w.2.2.exists_isJet w.2.1
  choose f hf using fun w : S => (hs _ w.2.1 w.2.2).exists_isJet (hc w.2.1)
  let e' : S →ₗ[ℝ] F.jets :=
    { toFun := e
      map_add' := fun w v => Subtype.ext ((he (w + v)).eq ((he w).add (he v)))
      map_smul' := fun c w => Subtype.ext ((he (c • w)).eq ((he w).smul c)) }
  let f' : S →ₗ[ℝ] F.jets :=
    { toFun := f
      map_add' := fun w v => Subtype.ext ((hf (w + v)).eq
        ((funext fun x => map_add (Y x) (w.1 x) (v.1 x)) ▸ (hf w).add (hf v)))
      map_smul' := fun c w => Subtype.ext ((hf (c • w)).eq
        ((funext fun x => map_smul (Y x) c (w.1 x)) ▸ (hf w).smul c)) }
  have hd : DenseRange e' := fun J => jets_induction (P := fun J => J ∈ closure (range e'))
    isClosed_closure (fun J w hw hJ => subset_closure
      ⟨⟨w, hw, hJ.isSmooth⟩, Subtype.ext ((he _).eq hJ)⟩) J
  refine ⟨f'.extendOfNorm e', fun J w hw hJ => ?_⟩
  have h1 : J = e' ⟨w, hw, hJ.isSmooth⟩ := Subtype.ext (hJ.eq (he _))
  rw [h1, LinearMap.extendOfNorm_eq hd ⟨C, fun w => hn _ _ _ w.2.1 (he w) (hf w)⟩]
  exact hf _

end FurtherProofs.InstantonKnot.MetricBundle
