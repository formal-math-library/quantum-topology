/-
Metrics with one late perturbation on two equivalent manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CylindricalFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.CommonTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.DataImages

/-!
# Late perturbations on equivalent manifolds

Let two four-manifolds with ends be equivalent, by a diffeomorphism which is the identity far out on
the ends.  Families of metrics on the one manifold with one late perturbation are carried to the
other manifold.  There, too, they have one perturbation, which contains a given late one.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.exists_carriedTerm`: **the
  perturbation on the other manifold**.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The terms of a family within a set are off the complement. -/
theorem Family.IsWithin.isTermOff {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {C : Set M} (hP : P.IsWithin Cᶜ) (l : Λ) : F.IsTermOff C (P.term l) where
  eq_zero A x hx := hP.term_eq_zero (not_not.2 hx) l A
  congr {A B} hA hB hAB := funext fun x => by
    rw [Family.term, Family.term, hP.fixedTerm.toFun_eq hA hB hAB]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => by
      rw [(hP.localTerm m).toFun_eq hA hB hAB])

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame I' N 4}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space N] [SigmaCompactSpace N]
  [BoundarylessManifold I' N]

/-- The image of a family within `C` is within the set of the points which are carried to `C`. -/
theorem Family.IsWithin.carry {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {C : Set M} (hP : P.IsWithin C) (h : F'.IsEquivalence F j U K)
    (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C) : (P.carry hP h hC hK).IsWithin (j ⁻¹' C) := by
  have h1 {Q : Perturbation F} (hQ : Q.IsWithin C) :
      (h.carryTerm hC hK hQ).IsWithin (j ⁻¹' C) := by
    refine ⟨(h.support_carryTerm hC hK hQ).trans_subset (preimage_mono hQ.support_subset),
      fun {f g} hfg x _ => ?_⟩
    have h2 : C.indicator (f ∘ j.symm) = C.indicator (g ∘ j.symm) := indicator_congr fun y hy =>
      hfg ((congrArg (· ∈ C) (h.apply_symm_apply y)).mpr hy)
    rw [h.majorant_carryTerm, h.majorant_carryTerm, h2]
  exact ⟨h1 hP.fixedTerm, fun m => h1 (hP.localTerm m)⟩

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} [J.Boundaryless] {κ : Type} {S : κ → SliceDatum J}
  [∀ k, PreconnectedSpace (S k).Slice] {ε : κ → ℝ} {W : F.Ends S ε} {W' : F'.Ends S ε} {r R : ℝ}

/-- **One late perturbation on the other manifold**: families of metrics with the late perturbation
of `p` are carried to families with one perturbation over `Q`. -/
theorem QuaternionBundle.IsEquivalence.exists_carriedTerm (h : F'.IsEquivalence F j U K)
    (hj : ∀ k t y, r < ε k * t → j ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hKr : ∀ x ∈ K, W'.time x ≤ r) (hr : 0 ≤ r) (hrR : r < R) {Q : Perturbation F'}
    (hQ : W'.IsLateTerm Q R) {p : Family F Unit} (hp : p.IsCylindrical W)
    (hpR : p.IsWithin {x | R ≤ W.time x})
    (hp1 : ∀ x, r < W.time x → (p.metric ()).toFun x = 1) :
    ∃ τ, F'.IsTermOff {x | W'.time x < R} τ ∧ ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
      {P : Family F Λ}, P.IsCylindrical W → P.IsWithin {x | R ≤ W.time x} →
        (∀ l x, r < W.time x → (P.metric l).toFun x = 1) → (∀ l, P.term l = p.term ()) →
          P.IsSliced W r → ∃ P' : Family F' Λ, P'.IsIn W' Q (W'.slicedData R) ∧
            (∀ l, P'.metric l = (P.metric l).comap h.contMDiff h.det_derivMatrix_pos) ∧
              (∀ l, P'.term l = τ) ∧
                h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) := by
  obtain ⟨hQR, hQl, -, R', hQ⟩ := hQ
  have hC : IsClosed {x | R ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have ht (x : N) : max r (W.time (j x)) = max r (W'.time x) := h.max_time_eq hj le_rfl hr x
  have hj' : j ⁻¹' {x | R ≤ W.time x} = {x | R ≤ W'.time x} := by
    ext x
    have h1 (a : ℝ) : R ≤ a ↔ R ≤ max r a := by simp [hrR.not_ge]
    exact (h1 _).trans ((ht x).symm ▸ (h1 _).symm)
  have hK (x) (hx : x ∈ K) : j x ∉ {x | R ≤ W.time x} := fun h1 =>
    (hrR.trans_le (hj'.subset h1)).not_ge (hKr x hx)
  have h1 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
      (hP : P.IsWithin {x | R ≤ W.time x}) (hP1 : ∀ l x, r < W.time x → (P.metric l).toFun x = 1)
      (l : Λ) {x : N} (hx : r < W'.time x) : ((P.carry hP h hC hK).metric l).toFun x = 1 := by
    have h2 := hP1 l (j x) ((lt_max_iff.1 ((lt_max_of_lt_right hx).trans_eq
      (ht x).symm)).resolve_left (lt_irrefl r))
    rw [Family.metric_carry hP h hC hK (fun hx' => (hKr x hx').not_gt hx) (h2 ▸ .one), h2]
  have hp1' {x} (hx : R ≤ W'.time x) : ∀ᶠ y in 𝓝 x, ∀ l,
      ((p.carry hpR h hC hK).metric l).toFun y = 1 := by
    filter_upwards [W'.isEndSystem.contMDiff.continuous.continuousAt.eventually
      (lt_mem_nhds (hrR.trans_le hx))] with y hy l
    exact h1 hpR (fun _ => hp1) l hy
  -- the perturbation
  obtain ⟨p₂, hp₂, h2, h3⟩ := (hp.carry hpR h hC hK hj).exists_isOver_support_subset hp1' hQR hQl hQ
  have hpw : (p.carry hpR h hC hK).IsWithin {x | W'.time x < R}ᶜ := by
    have h4 := hpR.carry h hC hK
    rwa [hj', show {x | R ≤ W'.time x} = {x | W'.time x < R}ᶜ by ext; simp] at h4
  have h4 : F'.IsTermOff {x | W'.time x < R} (p₂.term ()) := by
    refine ⟨fun A x hx => ?_, fun {A B} hA hB hAB => ?_⟩
    · have h4 : x ∉ Q.support := fun h => (hQR x h).not_gt hx
      have h5 (m : p₂.Index) : x ∉ (p₂.localTerm m).support := fun h => (h3 m h).elim
        (fun h => h.elim h4 fun h => hpw.fixedTerm.support_subset h hx) fun h =>
          let ⟨i, hi⟩ := mem_iUnion.1 h
          (hpw.localTerm i).support_subset hi hx
      rw [Family.term, hp₂.fixedTerm_eq, Q.eq_zero h4, zero_add]
      exact Finset.sum_eq_zero fun m _ => by rw [Perturbation.eq_zero _ (h5 m), smul_zero]
    · rw [(h2 ()).2 A hA, (h2 ()).2 B hB]
      exact (hpw.isTermOff ()).congr hA hB hAB
  have hO : IsOpen {x | W'.time x < R} :=
    isOpen_lt W'.isEndSystem.contMDiff.continuous continuous_const
  obtain ⟨p₃, hp₃, h5, h6⟩ := hp₂.exists_agreesAt (fun _ => h4)
    (disjoint_left.2 fun x hx hx' => (hQR x hx).not_gt hx')
      (isClosed_le W'.isEndSystem.contMDiff.continuous continuous_const)
        (C := {x | W'.time x ≤ r}) (hO.interior_eq.symm ▸ fun x hx => lt_of_le_of_lt hx hrR)
  refine ⟨p₃.term (), (h6 ()).2 ▸ h4, fun {Λ} _ _ P hP hPR hP1 hPp hPs => ?_⟩
  have h7 (l : Λ) (x) (hx : x ∉ {x | W'.time x ≤ r}) :
      ((P.carry hPR h hC hK).metric l).toFun x = (p₃.metric ()).toFun x := by
    rw [h1 hPR hP1 l (not_le.1 hx), (h6 ()).1, (h2 ()).1, h1 hpR (fun _ => hp1) () (not_le.1 hx)]
  have h8 (l : Λ) (A : N → FormSpace) (hA : F'.IsConnection A) :
      p₃.term () A = (P.carry hPR h hC hK).term l A := by
    obtain ⟨A, rfl⟩ := h.carry.surjective A
    have hA' := h.isConnection_carry.1 hA
    refine funext fun x => Eq.trans ?_ (Family.term_carry hPR h hC hK hA' l x).symm
    rw [(h6 ()).2, (h2 ()).2 _ hA, Family.term_carry hpR h hC hK hA', hPp]
  have h9 := Family.isImage_carry hPR h hC hK hP.posDef (c := fun _ _ => ()) (c' := fun _ _ => ())
    fun _ _ => rfl
  refine ⟨Family.withMetrics h5 (W'.isEndSystem.isCompact_le r) ()
    (P.carry hPR h hC hK).isSmoothFamily_metric h7, ⟨hp₃.withMetrics _ _ _ _ _
      (Family.posDef_carry hPR h hC hK), fun l => ?_⟩, fun _ => rfl, fun _ => rfl,
        h9.isIsometry, fun l A x hA => ?_, h9.condition_eq⟩
  · exact QuaternionBundle.Ends.mem_slicedData_congr ((Family.IsSliced.carry h hj hKr hr hrR
      (fun y hy => hy) hPR hC hK hPs).mem_slicedData l) fun A hA => h8 l A hA
  · exact (congrFun (h8 l _ (h.isConnection_carry.2 hA)) x).trans (h9.term_eq l x hA)

end FurtherProofs.InstantonKnot
