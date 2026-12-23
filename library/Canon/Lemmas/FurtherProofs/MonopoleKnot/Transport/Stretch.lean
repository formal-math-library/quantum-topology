/-
One spin-c structure for two metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Negative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.TwoFrames
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Families
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TurnedSymbol

/-!
# One spin-c structure for two metrics

The metric of a four-manifold with a spin-c structure is changed on a compact set.  The spin-c
structure for the new metric is isomorphic to the given one, and the isomorphism is the identity.
More generally, the new structure is identified with one on another manifold.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.ofIdentification`: the isomorphism.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.stretch`: the ends, on which the metric does not
  change.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.value_ofIdentification`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Transport.carry_ofIdentification`: values and pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.isFlat_ofIdentification`: the isomorphism on
  the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}

instance SpinTurn.instOne : One (SpinTurn M) where
  one :=
    { matrix := 1
      mem := fun _ => one_mem _
      measurable_matrix := fun _ _ => measurable_const
      left := 1
      measurable_left := measurable_const
      right := 1
      measurable_right := measurable_const
      toQuaternion_mulVec := fun x v => by simp }

namespace SpinTurn

variable (x : M) (p : PairSpace)

theorem pair_one : (1 : SpinTurn M).pair x p = p := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (one_mul _))
  show ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec p.fst) i = p.fst i
  rw [Matrix.one_mulVec]

theorem target_one : (1 : SpinTurn M).target x p = p := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (one_mul _))
  show ((PropertyP.valueTurn 1).mulVec p.fst) i = p.fst i
  rw [valueTurn_one, Matrix.one_mulVec]

end SpinTurn

private theorem turnPair_one (p : PairSpace) : turnPair (1 : Circle) p = p :=
  ofLp_injective 2 (Prod.ext rfl (phase_one _))

omit [FiniteDimensional ℝ E] in
/-- Pairs at points where the metric does not change. -/
theorem stretchPair_of_eq_one {G : T.Stretch} (u : M → PairSpace) {x : M} (h : G.toFun x = 1) :
    stretchPair G u x = u x :=
  ofLp_injective 2 (Prod.ext (G.components_of_eq_one (a := fun y => (u y).fst) h) rfl)

namespace SpincBundle

variable (S : SpincBundle T)

/-- Frames which are turned by the identity. -/
private theorem isIdentification_regauge_one :
    S.plus.IsIdentification (S.regauge 1).plus (.refl M) := by
  have hT : T.IsIdentification (T.regauge (1 : SpinTurn M).matrix (1 : SpinTurn M).mem
      (1 : SpinTurn M).measurable_matrix) (.refl M) := by
    refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i x hx => ?_⟩
    show mfderiv I I id x (T.frame i x) = ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • T.frame l x
    rw [mfderiv_id]
    simp [Matrix.one_apply]
  refine MetricBundle.isIdentification_of_gauge hT id (fun k x _ hk => hk) (fun k x hx => ?_)
    fun k i x hx => ?_
  · refine LinearIsometryEquiv.ext fun p => ?_
    show S.plus.turn k x (star ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]) * p) = _
    simp
  · show ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • S.plus.form k l x = S.plus.form k i x
    simp [Matrix.one_apply]

variable {S} {S' : SpincBundle T'} {j : OpenPartialHomeomorph M' M}

private theorem isGlobalIso_regauge_one [BoundarylessManifold I M] [BoundarylessManifold I' M']
    (h : S'.plus.IsIdentification (S.regauge 1).plus j) (hs : j.source = univ)
    (ht : j.target = univ) : S'.IsGlobalIso (S.regauge 1) j 1 0 where
  toIsIso := .of_isIdentification h
  source_eq := hs
  target_eq := ht
  isSmooth_form := MetricBundle.isSmooth_zero
  deriv_plus {φ x} hφ i := by
    have h1 : (fun y => phase ((1 : M' → Circle) y) (φ (j y))) = φ ∘ j :=
      funext fun y => phase_one _
    refine (congrArg (S'.plus.deriv i · x) h1).trans
      ((h.deriv_comp (hs ▸ mem_univ x) hφ i).trans ?_)
    refine Eq.trans ?_ (phase_one _).symm
    exact ((congrArg _ (zero_smul ℝ _)).trans (add_zero _)).symm
  equation_eq {u x} hu := by
    have h1 : (fun y => turnPair ((1 : M' → Circle) y) (u (j y)) - toLp 2 (0, 0)) = u ∘ j :=
      funext fun y => (sub_zero _).trans (turnPair_one _)
    exact (congrArg (S'.equation · x) h1).trans ((equation_comp h (hs ▸ mem_univ x)
      hu.isDiffAt).trans (turnPair_one _).symm)

section Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) {G : T.Stretch}
  (hG : ∀ k, ∀ p ∈ (W.map k).source, G.toFun (W.map k p) = 1)

include hG in
private theorem isIdentification_stretch_map (k : κ) :
    (N k).spinc.plus.IsIdentification (S.stretch G).plus (W.map k) :=
  (((N k).spinc.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).1.trans
    (isIdentification_stretch_plus (W.isIdentification_plus k) (hG k))).of_eqOnSource
      ⟨by simp, fun _ _ => rfl⟩

/-- **The ends** for a metric which does not change on them. -/
@[simps map time]
def Ends.stretch : (S.stretch G).Ends N ε where
  sign_mul_self := W.sign_mul_self
  map := W.map
  mem_source_map := W.mem_source_map
  isIdentification k := (isIdentification_stretch_map W hG k).toIsIdentification
  time := W.time
  isEndSystem := ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, W.isEndSystem.apply_map,
    W.isEndSystem.iUnion_target, W.isEndSystem.disjoint⟩
  isIdentification_plus := isIdentification_stretch_map W hG
  isIdentification_minus k := isIdentification_minus_of_plus (isIdentification_stretch_map W hG k)

end Ends

namespace Transport

variable [BoundarylessManifold I M] [BoundarylessManifold I' M'] {G : T.Stretch} {K : Set M}
  (hK : IsCompact K) (hG : ∀ x ∉ K, G.toFun x = 1)
  (h : S'.plus.IsIdentification (S.stretch G).plus j) (hs : j.source = univ) (ht : j.target = univ)

/-- **An identification** with a structure for another metric. -/
def ofIdentification : S'.Transport S where
  metric := G
  core := K
  isCompact_core := hK
  metric_eq_one := hG _
  rotation := 1
  map := j
  phase := 1
  form := 0
  isGlobalIso := isGlobalIso_regauge_one
    (j.trans_refl ▸ h.trans (S.stretch G).isIdentification_regauge_one) hs ht
  exists_norm_form_le := ⟨0, fun _ => norm_zero.le⟩

theorem value_ofIdentification (x : M') (w : PairSpace) :
    (ofIdentification hK hG h hs ht).value x w = w :=
  (turnPair_one _).trans (SpinTurn.target_one (j x) w)

theorem carry_ofIdentification (u : M → PairSpace) :
    (ofIdentification hK hG h hs ht).carry u = fun x => stretchPair G u (j x) :=
  funext fun x => ((ofIdentification hK hG h hs ht).carry_apply u x).trans ((sub_zero _).trans
    ((turnPair_one _).trans (SpinTurn.pair_one (j x) _)))

include hK hG in
/-- **Self-dual forms** do not depend on the metric. -/
theorem _root_.FurtherProofs.MonopoleKnot.SpincBundle.isForm_stretch_iff [T2Space M]
    {η : M → PairSpace} : (S.stretch G).IsForm η ↔ S.IsForm η := by
  have h := (S.stretch G).plus.isIdentification_refl
  exact (iff_of_eq (congrArg (S.stretch G).IsForm (funext fun x =>
    value_ofIdentification hK hG h rfl rfl x (η x)))).symm.trans
      (ofIdentification hK hG h rfl rfl).isForm_value_iff

/-- **On ends with the same metric** the isomorphism does not turn the spinors. -/
theorem isFlat_ofIdentification (hG0 : ∀ x, (G.toFun x).PosDef) {κ : Type*} {N : κ → SliceDatum}
    {ε : κ → ℝ} {W' : S'.Ends N ε} {W : S.Ends N ε}
    (hW : ∀ k p, 0 < ε k * p.1 → j (W'.map k p) = W.map k p)
    (h1 : ∀ x, 0 < W.time x → G.toFun x = 1) :
    (ofIdentification hK hG h hs ht).IsFlat W' W fun _ _ => 1 where
  posDef := hG0
  map_eq := hW
  eq_one x hx := ⟨h1 x hx, rfl, rfl, rfl⟩
  contMDiff _ := contMDiff_const
  phase_eq _ _ _ _ := rfl
  form_eq _ _ _ _ := (gaugeForm_one _).symm

end Transport

end SpincBundle

end FurtherProofs.MonopoleKnot
