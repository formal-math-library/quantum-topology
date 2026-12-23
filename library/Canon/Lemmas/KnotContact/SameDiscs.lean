/-
Almost complex structures with the same discs.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.LogNorm
import Canon.Lemmas.KnotContact.OfficialDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PuncturePotentials
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SameCaps

/-!
# Structures with the same discs

If two cylindrical structures agree over a ball that contains the knot and all discs of both, then
the discs for one are those for the other, with the same linearised equations, signs and weights.
So both have the same Legendrian algebra.

## Main definitions

* `KnotContact.HaveSameDiscs K J J'`: the structures agree near their discs.
* `KnotContact.HaveSameDiscs.equiv`: the discs for one structure are those for the other.

## Main results

* `KnotContact.HaveSameDiscs.isTransverse`: transversality.
* `KnotContact.HaveSameDiscs.exists_framedCappings`: the capping operators.
* `KnotContact.HaveSameDiscs.isSumOverClasses`: the sums over the classes of discs.
* `KnotContact.HaveSameDiscs.hasDiscSums`: the sums in the order of the boundary.
* `KnotContact.IsConormalDifferential.of_haveSameDiscs`: the differential.
-/

open ComplementaryLemmas Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Discs that correspond to each other have the same sum. -/
theorem IsSumOverClasses.map {Disc Disc' A : Type*} [Semiring A] [Algebra Coefficient A]
    {counted : Disc → Prop} {counted' : Disc' → Prop} {same : Disc → Disc → Prop}
    {same' : Disc' → Disc' → Prop} {value : Disc → ℤˣ → (Fin 3 → ℤ) → Prop}
    {value' : Disc' → ℤˣ → (Fin 3 → ℤ) → Prop} {word : Disc → A} {word' : Disc' → A} {x : A}
    (h : IsSumOverClasses counted same value word x) (e : Disc ≃ Disc')
    (hc : ∀ D, counted' (e D) ↔ counted D) (hs : ∀ D E, same' (e D) (e E) ↔ same D E)
    (hv : ∀ D σ m, value' (e D) σ m ↔ value D σ m) (hw : ∀ D, word' (e D) = word D) :
    IsSumOverClasses counted' same' value' word' x := by
  obtain ⟨n, D, σ, m, h1, h2, h3, rfl⟩ := h
  refine ⟨n, fun i => e (D i), σ, m, fun i => ⟨(hc _).2 (h1 i).1, (hv _ _ _).2 (h1 i).2⟩,
    fun i j hij => h2 i j ((hs _ _).1 hij), fun E hE => ?_, by simp only [hw]⟩
  obtain ⟨E, rfl⟩ := e.surjective E
  obtain ⟨i, hi, hi'⟩ := h3 E ((hc E).1 hE)
  exact ⟨i, (hs _ _).2 hi, (hv _ _ _).2 hi'⟩

variable {K : SpaceKnot} {J J' : Phase → Phase →L[ℝ] Phase}

/-- The structures `J` and `J'` have the same discs: they agree over an open ball of `ℝ³` that
contains the knot and over which all discs for `J` and all discs for `J'` lie. -/
def HaveSameDiscs (K : SpaceKnot) (J J' : Phase → Phase →L[ℝ] Phase) : Prop :=
  ∃ R : ℝ, (∀ s, ‖K 0 s‖ < R) ∧ (∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ < R → J x = J' x) ∧
    (∀ D : ConeDisc K J, ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ < R) ∧
    ∀ D : ConeDisc K J', ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ < R

namespace HaveSameDiscs

variable (h : HaveSameDiscs K J J')
include h

theorem symm : HaveSameDiscs K J' J :=
  let ⟨R, hK, hJ, h1, h2⟩ := h
  ⟨R, hK, fun x hx hR => (hJ x hx hR).symm, h2, h1⟩

/-- The structures agree near the points of the discs. -/
theorem eventually_eq (D : ConeDisc K J) {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    J' =ᶠ[𝓝 (D.toFun z)] J := by
  obtain ⟨R, -, hJ, h1, -⟩ := h
  filter_upwards [continuous_snd.continuousAt.eventually_ne (D.fibre_ne_zero z hz),
    continuous_fst.norm.continuousAt.eventually_lt_const (h1 D z hz)] with x hx hR
  exact (hJ x hx hR).symm

/-- The structures agree on the cone over the lift of the knot. -/
theorem eq_of_mem_cone {x : Phase} (hx : x ∈ conormalCone K) : J' x = J x := by
  obtain ⟨R, hK, hJ, -, -⟩ := h
  obtain ⟨h0, s, hs, -⟩ := hx
  exact (hJ x h0 (hs ▸ hK s)).symm

/-- The structures agree near the cylinders over the chords. -/
theorem eventually_eq_chordCylinder (c : ReebChord K) {w : ℂ} (hw : w ∈ endStrip) :
    J' =ᶠ[𝓝 (chordCylinder c w)] J := by
  obtain ⟨R, hK, hJ, -, -⟩ := h
  obtain ⟨s, hs, hn, -⟩ := c.start_mem
  obtain ⟨t, ht, -⟩ := c.finish_mem
  have h1 : (chordCylinder c w).1 ∈ Metric.ball 0 R := by
    rw [chordCylinder, mul_smul]
    refine (convex_ball (0 : Space) R).add_smul_mem (mem_ball_zero_iff.2 (hs ▸ hK s))
      (mem_ball_zero_iff.2 ((congrArg norm ht).symm.trans_lt (hK t))) ⟨?_, ?_⟩
    · exact div_nonneg hw.1 Real.pi_pos.le
    · exact (div_le_one Real.pi_pos).2 hw.2
  have h2 : (chordCylinder c w).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (hn ▸ one_ne_zero))
  filter_upwards [continuous_snd.continuousAt.eventually_ne h2,
    continuous_fst.norm.continuousAt.eventually_lt_const (mem_ball_zero_iff.1 h1)] with x hx hR
  exact (hJ x hx hR).symm

/-- The complex vector of a chord is the same. -/
theorem radialVector_eq (c : ReebChord K) : radialVector J' c = radialVector J c := by
  obtain ⟨s, hs, hn, h0⟩ := c.start_mem
  have h1 : c.start ∈ conormalCone K := ⟨norm_ne_zero_iff.1 (hn ▸ one_ne_zero), s, hs, h0⟩
  simp only [radialVector, complexFrame, h.eq_of_mem_cone h1]

/-- The linearised equations have the same boundary conditions. -/
theorem boundaryFrame_eq (u : ℂ → Phase) :
    (knotTarget K J').boundaryFrame u = (knotTarget K J).boundaryFrame u := by
  funext s
  by_cases hs : u s ∈ conormalCone K
  · simp only [FramedTarget.boundaryFrame, knotTarget, complexFrame, h.eq_of_mem_cone hs]
  · simp only [FramedTarget.boundaryFrame, knotTarget, coneFrame, if_neg hs,
      ContinuousLinearMap.comp_zero]

/-- The linearised equations have the same terms of order zero off the punctures. -/
theorem potential_eq (D : ConeDisc K J) {z : ℂ} (hz : ∀ i, z ≠ D.puncture i) :
    (knotTarget K J').potential D.toFun z = (knotTarget K J).potential D.toFun z := by
  by_cases h0 : 0 ≤ z.im
  · have e := h.eventually_eq D ⟨h0, hz⟩
    have e0 : complexFrame J' (D.toFun z) = complexFrame J (D.toFun z) := by
      simp only [complexFrame, e.self_of_nhds]
    have e1 : (fun w => complexFrame J' (D.toFun w)) =ᶠ[𝓝[upperHalf] z]
        fun w => complexFrame J (D.toFun w) :=
      ((ContactCurves.ConormalDGA.contDiffWithinAt_toFun D
        ⟨h0, hz⟩).continuousWithinAt.eventually e).mono fun w hw => by simp only [complexFrame, hw]
    simp only [FramedTarget.potential, knotTarget, e1.fderivWithin_eq e0, e.fderiv_eq, e0,
      e.self_of_nhds]
  · have h1 : z ∉ closure upperHalf := fun h1 =>
      h0 ((isClosed_le continuous_const Complex.continuous_im).closure_subset h1)
    simp only [FramedTarget.potential, fderivWithin_zero_of_notMem_closure h1]
    ext
    simp

/-- Velocities are the same in the complex frames. -/
theorem field_eq (D : ConeDisc K J) (V : ℂ → Phase) :
    (knotTarget K J').field D.puncture D.toFun V =
      (knotTarget K J).field D.puncture D.toFun V := by
  funext z
  simp only [FramedTarget.field]
  split_ifs with hz
  · simp only [knotTarget, complexFrame, (h.eventually_eq D hz).self_of_nhds]
  · rfl

theorem endVariation_eq (D : ConeDisc K J) :
    (knotTarget K J').endVariation D.puncture D.toFun =
      (knotTarget K J).endVariation D.puncture D.toFun := by
  simp only [funext_iff, FramedTarget.endVariation, FramedTarget.radialField,
    FramedTarget.translationField, h.field_eq D, implies_true]

variable (hJ : IsCylindrical J) (hJ' : IsCylindrical J')

/-- A disc for one of the structures as one for the other. -/
def disc (D : ConeDisc K J) : ConeDisc K J' :=
  { D with
    holomorphic := fun z hz => (h.eventually_eq D hz).self_of_nhds ▸ D.holomorphic z hz
    cylindrical := hJ' }

/-- The discs for one of the structures are those for the other. -/
def equiv : ConeDisc K J ≃ ConeDisc K J' where
  toFun := h.disc hJ'
  invFun := h.symm.disc hJ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regular discs stay regular. -/
theorem isRegular_disc {D : ConeDisc K J} (hD : D.IsRegular) : (h.disc hJ' D).IsRegular := by
  rw [ConeDisc.isRegular_iff] at hD ⊢
  rw [show (h.disc hJ' D).positive = D.positive from rfl, h.radialVector_eq]
  exact FramedTarget.isRegular_congr_problem (h.boundaryFrame_eq D.toFun)
    (fun z hz => h.potential_eq D hz) (h.endVariation_eq D) hD

include hJ hJ' in
/-- Transverse data stay transverse. -/
theorem isTransverse (hT : IsTransverse K J) : IsTransverse K J' :=
  ⟨hT.1, fun D => h.isRegular_disc hJ' (hT.2 (h.symm.disc hJ D))⟩

include hJ' in
/-- The capping operators for one of the structures are those for the other. -/
theorem exists_framedCappings (cap : ∀ c : ReebChord K, FramedCapping J c) :
    ∃ cap' : ∀ c : ReebChord K, FramedCapping J' c,
      ∀ c, (cap' c).toEndOperator = (cap c).toEndOperator := by
  choose cap' h1 using fun c => (cap c).exists_toEndOperator_eq hJ' fun w hw =>
    ⟨(h.eventually_eq_chordCylinder c hw).self_of_nhds,
      (h.eventually_eq_chordCylinder c hw).fderiv_eq⟩
  exact ⟨cap', h1⟩

/-- A disc keeps its sign. -/
theorem hasSign_disc {cap : ∀ c : ReebChord K, FramedCapping J c}
    {cap' : ∀ c : ReebChord K, FramedCapping J' c}
    (hcap : ∀ c, (cap' c).toEndOperator = (cap c).toEndOperator) {D : ConeDisc K J} {σ : ℤˣ}
    (hD : D.HasFramedSign cap σ) : (h.disc hJ' D).HasFramedSign cap' σ := by
  rw [ConeDisc.hasFramedSign_iff] at hD ⊢
  have h1 : (knotTarget K J').symmetryFields D.puncture D.toFun =
      (knotTarget K J).symmetryFields D.puncture D.toFun := by
    simp only [FramedTarget.symmetryFields, FramedTarget.translationField,
      FramedTarget.scalingField, FramedTarget.radialField, h.field_eq D]
  have h2 := FramedTarget.hasSign_congr_problem (h.boundaryFrame_eq D.toFun)
    (fun z hz => h.potential_eq D hz) (h.endVariation_eq D) D.puncture_strictMono.injective hD
  rw [← h1, ← h.radialVector_eq, ← hcap, funext fun i => (hcap (D.negative i)).symm] at h2
  exact h2

include hJ in
/-- The sums over the classes of discs are the same. -/
theorem isSumOverClasses {V : Type*} [Semiring V] [Algebra Coefficient V]
    {cap : ∀ c : ReebChord K, FramedCapping J c} {cap' : ∀ c : ReebChord K, FramedCapping J' c}
    (hcap : ∀ c, (cap' c).toEndOperator = (cap c).toEndOperator) {c : ReebChord K}
    {weight : ConeDisc K J → (Fin 3 → ℤ) → Prop}
    {weight' : ConeDisc K J' → (Fin 3 → ℤ) → Prop}
    (hweight : ∀ D m, weight' (h.disc hJ' D) m ↔ weight D m)
    {word : ConeDisc K J → V} {word' : ConeDisc K J' → V} {x : V}
    (hx : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasFramedSign cap σ ∧ weight D m) word x)
    (hword : ∀ D, word' (h.disc hJ' D) = word D := by exact fun _ => rfl) :
    IsSumOverClasses (fun D : ConeDisc K J' => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasFramedSign cap' σ ∧ weight' D m) word' x :=
  hx.map (h.equiv hJ hJ') (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun D _ m => and_congr ⟨h.symm.hasSign_disc hJ fun c => (hcap c).symm,
      h.hasSign_disc hJ' hcap⟩ (hweight D m)) hword

include hJ hJ' in
/-- **The sums over discs** in the order of the boundary are the same. -/
theorem hasDiscSums {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hK : HasMorseChords K) (hd : HasDiscSums (boundaryWord (J := J)) d) :
    HasDiscSums (boundaryWord (J := J')) d := by
  obtain ⟨N, hN, cap, path, w, hw, hsum⟩ := (hasDiscSums_iff_framed hK).1 hd
  obtain ⟨cap', hcap⟩ := h.exists_framedCappings hJ' cap
  exact (hasDiscSums_iff_framed hK).2 ⟨N, hN, cap', path, w, hw,
    fun c => h.isSumOverClasses hJ hJ' hcap (fun _ _ => Iff.rfl) (hsum c)⟩

end HaveSameDiscs

/-- **The Legendrian algebra does not change** if the structure does not change near the discs. -/
theorem IsConormalDifferential.of_haveSameDiscs
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} (hd : IsConormalDifferential K J d)
    (h : HaveSameDiscs K J J') (hJ : IsCylindrical J) (hJ' : IsCylindrical J')
    (hr : IsRegularStructure K J') : IsConormalDifferential K J' d :=
  isConormalDifferential_iff.2
    ⟨hr, h.hasDiscSums hJ hJ' hr.transverse.1.hasMorseChords (isConormalDifferential_iff.1 hd).2⟩

end KnotContact

end
