/-
Equations whose terms are those of the slices, switched on along the ends, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndWeights

/-!
# Families with given weights on the ends

On the ends of a four-dimensional orbifold the perturbation of each slice is switched on with a
given function of the time, and a further perturbation lives there for some time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_weightedFamily`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (headForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] [Finite κ]

/-- The points of the ends from the time `R` on which lie over the sets `Z k` of the slices. -/
def region (W : F.Ends N ε) (R : ℝ) (Z : ∀ k, Set (N k).Slice) : Set M :=
  ⋃ k, (W.endAt k).map '' {p | R ≤ ε k * p.1 ∧ p.2 ∈ Z k}

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [J.Boundaryless] [Finite κ] in
theorem region_subset (W : F.Ends N ε) {R : ℝ} (hR : 0 < R) {Z : ∀ k, Set (N k).Slice} :
    W.region R Z ⊆ {x | R ≤ W.time x} := by
  refine iUnion_subset fun k => image_subset_iff.2 fun p hp => ?_
  exact hp.1.trans_eq (W.isEndSystem.apply_map k p
    (((W.toEnd k).toEnd.mem_source_map p).2 (hR.trans_le hp.1))).symm

/-- **The terms of the slices, switched on along the ends**, and further terms. -/
theorem exists_weightedFamily [T2Space M] [∀ k, PreconnectedSpace (N k).Slice] (W : F.Ends N ε)
    (S : ∀ k, SliceTerm (N k).bundle) {Z : ∀ k, Set (N k).Slice} (hZ : ∀ k, IsClosed (Z k))
    (hNZ : ∀ k, _root_.DependsOn (N k).term.majorant.toFun (Z k))
    (hSZ : ∀ k, _root_.DependsOn (S k).majorant.toFun (Z k)) {φ ψ : κ → ℝ → ℝ}
    (hφ : ∀ k, ContDiff ℝ ∞ (φ k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k)) {R R' : ℝ} (hR : 0 < R)
    (h0 : ∀ k t, ε k * t ≤ R → φ k t = 0 ∧ ψ k t = 0)
    (h1 : ∀ k t, R' ≤ ε k * t → φ k t = 1 ∧ ψ k t = 0) :
    ∃ P : Family F Unit, P.metric () = 1 ∧ P.IsCylindrical W ∧ P.IsSlicedAfter W 0 R ∧
      (∀ A x, W.time x ≤ 0 → P.term () A x = 0) ∧
        (∀ A, F.IsConnection A → ∀ k (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
          P.term () A ((W.endAt k).map p) =
            liftForm (φ k p.1 • (N k).term.toFun ((W.toEnd k).slice A p.1) p.2 +
              ψ k p.1 • (S k).toFun ((W.toEnd k).slice A p.1) p.2)) ∧
          ((∀ k, (N k).term.IsSmoothTerm) → (∀ k, (S k).IsSmoothTerm) →
            P.fixedTerm.IsSmoothTerm ∧ IsEmpty P.Index) ∧
              ∀ C, W.region R Z ⊆ C → P.IsWithin C := by
  obtain ⟨P, hPC, hPJ, hPl, hP, hPs⟩ := W.exists_isWeightedTerm (fun k => (N k).term) hZ hNZ hφ hR
    (fun k t ht => (h0 k t ht).1) fun k t ht => (h1 k t ht).1
  obtain ⟨Q, hQC, hQJ, hQl, hQ, hQs⟩ := W.exists_isWeightedTerm S hZ hSZ hψ hR
    (fun k t ht => (h0 k t ht).2) fun k t ht => (h1 k t ht).2
  have hC {φ : κ → ℝ → ℝ} (h : ∀ k t, ε k * t ≤ R → φ k t = 0) :
      ⋃ k, (W.endAt k).map '' tsupport (φ k) ×ˢ Z k ⊆ W.region R Z :=
    iUnion_mono fun k => image_mono fun p hp => ⟨closure_minimal
      (fun t (ht : φ k t ≠ 0) => not_lt.1 fun h' => ht (h k t h'.le))
        (isClosed_le continuous_const (continuous_const_mul (ε k))) hp.1, hp.2⟩
  replace hPC := hPC.trans_subset (hC fun k t ht => (h0 k t ht).1)
  replace hQC := hQC.trans_subset (hC fun k t ht => (h0 k t ht).2)
  have hPR (x) (hx : x ∈ P.support) : R ≤ W.time x := W.region_subset hR (hPC hx)
  have hQR (x) (hx : x ∈ Q.support) : R ≤ W.time x := W.region_subset hR (hQC hx)
  have hPQ (A x) (hx : W.time x < R) : (P + Q).toFun A x = 0 :=
    (P + Q).eq_zero fun h => h.elim (fun h => (hPR x h).not_gt hx) fun h => (hQR x h).not_gt hx
  have hl : W.IsLate (P + Q).toFun R :=
    (show F.IsSliced _ _ _ _ from W.isLate_of_isWeightedTerm
      (fun A x hx => P.eq_zero fun h => (hPR x h).not_gt hx) fun k => ⟨_, _, hP k⟩).add
        (W.isLate_of_isWeightedTerm (fun A x hx => Q.eq_zero fun h => (hQR x h).not_gt hx)
          fun k => ⟨_, _, hQ k⟩)
  have hf (A) (hA : F.IsConnection A) (k) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      (P + Q).toFun A ((W.endAt k).map p) =
        liftForm (φ k p.1 • (N k).term.toFun ((W.toEnd k).slice A p.1) p.2 +
          ψ k p.1 • (S k).toFun ((W.toEnd k).slice A p.1) p.2) :=
    (congrArg₂ (· + ·) ((hP k A hA p.1 hp p.2).trans (map_smul (headForm 3 ℍ[ℝ]) _ _).symm)
      ((hQ k A hA p.1 hp p.2).trans (map_smul (headForm 3 ℍ[ℝ]) _ _).symm)).trans
        (map_add (headForm 3 ℍ[ℝ]) _ _).symm
  refine ⟨(P + Q).family Unit, rfl, ⟨fun _ _ => .one, ⟨max 0 R', fun k A hA t y ht => ?_⟩, 0,
    (hPl.add hQl).mono fun x y hxy => by rw [hxy], Empty.rec⟩, fun l => ?_, fun A x hx => ?_,
    fun A hA k p hp => ?_, fun h h' => ⟨((hPs h).add (hQs h')).isSmoothTerm,
      inferInstanceAs (IsEmpty Empty)⟩, fun C hC => ⟨⟨(union_subset hPC hQC).trans hC,
        fun hfg x _ => congrFun (congrArg₂ (· + ·) (hPJ fun y hy => hfg (hC (hPC hy)))
          (hQJ fun y hy => hfg (hC (hQC hy)))) x⟩, Empty.rec⟩⟩
  · have ht' : max 0 R' < ε k * t := ht
    refine (hf A hA k (t, y) ((le_max_left _ _).trans_lt ht')).trans (congrArg liftForm ?_)
    obtain ⟨h2, h3⟩ := h1 k t ((le_max_right _ _).trans ht'.le)
    rw [h2, h3, one_smul, zero_smul, add_zero]
    rfl
  · obtain ⟨t, N', J', h2⟩ := W.exists_isProductSystem (G := ((P + Q).family Unit).metric l)
      (fun _ _ => rfl) le_rfl hR
    have h3 : F.IsSliced {x | W.time x < R} t N' (P + Q).toFun :=
      (hl.isSliced h2 le_rfl hR le_rfl).mono fun x hx => ⟨hx, hx⟩
    exact ⟨κ, _, t, N', J', h2, h3, ((P + Q).family_term l).symm ▸ h3⟩
  · rw [Perturbation.family_term]
    exact hPQ A x (hx.trans_lt hR)
  · rw [Perturbation.family_term]
    exact hf A hA k p hp

end FurtherProofs.Orbifold.QuaternionBundle.Ends
