/-
Numbers of solutions over two four-orbifolds which differ by a boundary.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.LaterDatum
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.TotalNumbers

/-!
# Homotopic numbers of solutions

Two four-dimensional orbifolds have the same slices at their ends.  Regular data on them have
homotopic numbers of solutions if the sum of the numbers is the boundary of a function of the orbits
of the limits.  This does not depend on the data, on the start of the ends and on their order.  It
holds if the bundles are isomorphic and the isomorphism keeps the ends.

## Main definition

* `FurtherProofs.Orbifold.ModTwoSlice.HaveHomotopicNumbers`: all regular data on the two orbifolds
  have homotopic numbers of solutions.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsCountingSpace.haveHomotopicNumbers_late`: the ends may
  begin later.
* `FurtherProofs.Orbifold.ModTwoSlice.HaveHomotopicNumbers.of_comp`: the order of the ends does
  not matter.
* `FurtherProofs.Orbifold.ModTwoSlice.IsCountingSpace.haveHomotopicNumbers_of_endAt_eq`:
  **isomorphic bundles with the same ends.**
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {κ : Type}
  {N : κ → ModTwoSlice} {ε : κ → ℝ} {W : F.Ends (fun k => (N k).datum) ε}
  {W₁ : F₁.Ends (fun k => (N k).datum) ε}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {S : Set κ} {r : ℝ} {ν : ℕ}
  {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The points of the ends. -/
theorem exists_endAt_eq {x : M} (hx : 0 < W.time x) : ∃ k, ∃ p : ℝ × (N k).datum.Slice,
    (W.endAt k).map p = x ∧ ε k * p.1 = W.time x := by
  obtain ⟨k, p, hp, rfl⟩ : ∃ k, ∃ p : ℝ × (N k).datum.Slice, p ∈ (W.endAt k).map.source ∧
    (W.endAt k).map p = x := W.isEndSystem.exists_map_eq hx
  exact ⟨k, p, rfl, (W.time_map k (((W.endAt k).mem_source_map p).1 hp)).symm⟩

/-- Isomorphic bundles with the same ends are equivalent. -/
private theorem isEquivalence_of_endAt_eq (hs : j.source = univ) (ht : j.target = univ)
    (hp : T₁.IsPositive T j) (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hj : ∀ k t y, 0 < ε k * t →
      j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
        U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) :
    F₁.IsEquivalence F j U {x | W₁.time x ≤ 0} := by
  refine ⟨hs, ht, hp, hU, hmul, W₁.isEndSystem.isCompact_le 0, ?_, fun {x} hx => ?_⟩
  · refine .of_forall_exists fun x hx => ?_
    have hx' : 0 < W₁.time x := by
      have h1 : x ∈ interior {x | W₁.time x ≤ 0}ᶜ := hx.2
      exact not_le.1 (interior_subset h1)
    obtain ⟨k, p, rfl, hp⟩ := exists_endAt_eq hx'
    have hps := ((W₁.endAt k).mem_source_map p).2 (hx'.trans_eq hp.symm)
    refine ⟨(W₁.endAt k).map.symm.trans (W.endAt k).map,
      (W₁.endAt k).isIdentification.symm.trans (W.endAt k).isIdentification, ⟨?_, ?_⟩, ?_⟩
    · exact (W₁.endAt k).map.map_source hps
    · show (W₁.endAt k).map.symm _ ∈ (W.endAt k).map.source
      rw [(W₁.endAt k).map.left_inv hps]
      exact ((W.endAt k).mem_source_map p).2 (hx'.trans_eq hp.symm)
    · filter_upwards [(W₁.endAt k).map.open_target.mem_nhds ((W₁.endAt k).map.map_source hps)]
        with y hy
      show j y = (W.endAt k).map ((W₁.endAt k).map.symm y)
      rw [← (hj k _ _ (((W₁.endAt k).mem_source_map _).1 ((W₁.endAt k).map.map_target hy))).1,
        (W₁.endAt k).map.right_inv hy]
  · have hx' : 0 < W₁.time x := not_le.1 hx
    obtain ⟨k, p, rfl, hp⟩ := exists_endAt_eq hx'
    exact (hj k p.1 p.2 (hx'.trans_eq hp.symm)).2

/-- All components have an end in `S` whose group acts freely on the classes of critical
connections. -/
def HasFreeEnds (W : F.Ends (fun k => (N k).datum) ε)
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (S : Set κ) : Prop :=
  ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k ∈ S, (N k).datum.IsSymmetryGroup (G k) ∧
    (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U

namespace HasFreeEnds

variable (h : HasFreeEnds W G S)
include h

theorem exists_isSymmetryGroup (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧ (N k).datum.IsDetected (G k) ∧
      ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U :=
  let ⟨k, _, h⟩ := h U hU hne
  ⟨k, h⟩

/-- Ends with points on the given ends. -/
theorem of_map (hs : j.source = univ) (ht : j.target = univ) (hj : ∀ k, ∃ p p', 0 < ε k * p.1 ∧
    0 < ε k * p'.1 ∧ j ((W₁.endAt k).map p) = (W.endAt k).map p') : HasFreeEnds W₁ G S := by
  intro U hU hne
  let e : M₁ ≃ₜ M := j.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  have hU' : IsClopen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  obtain ⟨k, hk, h1, h2, q, hq, hqU⟩ := h _ hU' (hne.preimage e.symm.surjective)
  obtain ⟨p, p', hp, hp', h3⟩ := hj k
  have := (N k).connectedSpace
  have h4 : IsPreconnected (W.endAt k).map.source := by
    have h5 : (W.endAt k).map.source = {t : ℝ | 0 < ε k * t} ×ˢ univ := by
      ext p
      simpa using (W.endAt k).mem_source_map p
    have h6 : Convex ℝ {t : ℝ | 0 < ε k * t} :=
      convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) 0
    exact h5 ▸ h6.isPreconnected.prod isPreconnected_univ
  have h5 := (h4.image _ (W.endAt k).map.continuousOn).subset_isClopen hU'
    ⟨_, mem_image_of_mem _ (((W.endAt k).mem_source_map q).2 hq), hqU⟩
      (mem_image_of_mem _ (((W.endAt k).mem_source_map p').2 hp'))
  rw [← h3] at h5
  exact ⟨k, hk, h1, h2, p, hp, (e.symm_apply_apply ((W₁.endAt k).map p)).subst h5⟩

theorem late [I.Boundaryless] (hr : 0 ≤ r) : HasFreeEnds (W.late hr) G S :=
  h.of_map (j := .refl M) rfl rfl fun k => by
    obtain ⟨y⟩ := (N k).connectedSpace.toNonempty
    have h1 : 0 < ε k * ε k := one_pos.trans_eq (W.sign_mul_self k).symm
    refine ⟨(ε k, y), (ε k + ε k * r, y), h1, ?_, rfl⟩
    show 0 < ε k * (ε k + ε k * r)
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact add_pos_of_pos_of_nonneg one_pos hr

end HasFreeEnds

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]

section Datum

variable [T2Space M]

/-- Regular data for a closed set `C`, such that the components of strata which meet `C` have
ends. -/
structure IsCountDatum (P : Family F Unit) (W : F.Ends (fun k => (N k).datum) ε)
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (C : Set M) : Prop extends
    IsRegularDatum P W G C where
  exists_time_pos (U : Set M) : IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y

/-- **Regular data exist** for ends which begin later. -/
theorem HasFreeEnds.exists_isCountDatum [SigmaCompactSpace M] [Finite κ] (h : HasFreeEnds W G S)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) (hr : 0 ≤ r) {C : Set M} (hC : IsClosed C)
    (hWC : ∀ x, r < W.time x → x ∈ C) (hCW : ∀ x ∈ C, 0 < W.time x) :
    ∃ P, IsCountDatum P (W.late hr) G C ∧ P.metric () = 1 ∧
      P.IsWithin {x | 1 ≤ (W.late hr).time x} ∧ (W.late hr).IsLate (P.term ()) 1 := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := exists_isRegularDatum (W.late hr) hG
    (h.late hr).exists_isSymmetryGroup hC (fun x hx => hWC x (sub_pos.1 hx)) one_pos
  exact ⟨P, ⟨h1, fun U hU hne => (W.isEndSystem.exists_lt_of_isClopenOnStrata hU
    (hne.imp fun x hx => ⟨hx.1, hCW x hx.2⟩) r).imp fun y hy => ⟨hy.1, sub_pos.2 hy.2⟩⟩, h2,
      h3 _ subset_rfl, h4⟩

theorem HasFreeEnds.exists_isCountDatum_late [SigmaCompactSpace M] [Finite κ]
    (h : HasFreeEnds W G S) (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) (hr : 0 < r) :
    ∃ C P, IsCountDatum P (W.late hr.le) G C :=
  let ⟨P, hP, _⟩ := h.exists_isCountDatum hG hr.le (C := {x | r ≤ W.time x})
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous) (fun _ hx => le_of_lt hx)
    fun _ hx => hr.trans_le hx
  ⟨_, P, hP⟩

private theorem IsCountDatum.comp {κ' : Type} (e : κ' ≃ κ) {P : Family F Unit} {C : Set M}
    (h : IsCountDatum P W G C) :
    IsCountDatum (N := fun k => N (e k)) P (W.comp e) (fun k => G (e k)) C :=
  have h1 := W.isReindexed_comp e
  ⟨⟨h1.isCylindrical h.isCylindrical, h.exists_mem.imp fun _ => h1.mem_slicedData,
    (h1.symmetries_eq (G := G) fun _ => .rfl) ▸ h.mem_commutingData,
    h1.isRegularBelow h.isRegularBelow⟩, h.exists_time_pos⟩

end Datum

/-- The number of solutions with limits in the orbits `s`, modulo two and modulo automorphisms. -/
def solutionNumber (P : Family F Unit) (W : F.Ends (fun k => (N k).datum) ε)
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (s : ∀ k, (N k).datum.Orbit (G k)) : ZMod 2 :=
  F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ()) {z | z.2 ∈ W.withOrbits G s} 1

private theorem solutionNumber_comp {κ' : Type} (e : κ' ≃ κ) (P : Family F Unit)
    (s : ∀ k, (N k).datum.Orbit (G k)) :
    solutionNumber (N := fun k => N (e k)) P (W.comp e) (fun k => G (e k)) (fun k => s (e k)) =
      solutionNumber P W G s := by
  have h1 := W.isReindexed_comp e
  rw [solutionNumber, solutionNumber, h1.symmetries_eq (G := G) fun _ => .rfl,
    h1.withOrbits_eq (G := G) (s := s) (fun _ => .rfl) fun _ => .rfl]

variable [T2Space M] [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [T2Space M₁]
  [MeasurableSpace M₁] [BorelSpace M₁] [Fintype κ]

/-- All regular data on the two orbifolds have **homotopic numbers of solutions**. -/
def HaveHomotopicNumbers (W : F.Ends (fun k => (N k).datum) ε)
    (W₁ : F₁.Ends (fun k => (N k).datum) ε)
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop :=
  ∀ ⦃C P C₁ P₁⦄, IsCountDatum P W G C → IsCountDatum P₁ W₁ G C₁ →
    ∃ f, ∀ s, solutionNumber P W G s + solutionNumber P₁ W₁ G s = orbitBoundary G ε f s

/-- Functions whose sums are boundaries. -/
theorem exists_orbitBoundary_eq_trans {m n n' : (∀ k, (N k).datum.Orbit (G k)) → ZMod 2}
    (h : ∃ f, ∀ s, m s + n s = orbitBoundary G ε f s)
    (h' : ∃ f, ∀ s, n s + n' s = orbitBoundary G ε f s) :
    ∃ f, ∀ s, m s + n' s = orbitBoundary G ε f s := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine ⟨fun s => ∑ i, ![f, g] i s, fun s => ?_⟩
  rw [orbitBoundary_sum]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hf, ← hg, add_assoc, ← add_assoc (n s), CharTwo.add_self_eq_zero, zero_add]

namespace HaveHomotopicNumbers

theorem symm (h : HaveHomotopicNumbers W W₁ G) : HaveHomotopicNumbers W₁ W G :=
  fun _ _ _ _ hP hP₁ => by simpa only [add_comm] using h hP₁ hP

theorem trans {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {M₂ : Type*} [TopologicalSpace M₂]
    [OrbifoldSpace I₂ M₂] [T2Space M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    {T₂ : MetricFrame I₂ M₂ 4} {F₂ : QuaternionBundle T₂} {W₂ : F₂.Ends (fun k => (N k).datum) ε}
    (h : HaveHomotopicNumbers W W₁ G) (h' : HaveHomotopicNumbers W₁ W₂ G)
    (hW₁ : ∃ C P, IsCountDatum P W₁ G C) : HaveHomotopicNumbers W W₂ G := fun _ _ _ _ hP hP₂ =>
  let ⟨_, _, hP₁⟩ := hW₁
  exists_orbitBoundary_eq_trans (h hP hP₁) (h' hP₁ hP₂)

section Order

variable {κ' : Type} [Fintype κ'] (e : κ' ≃ κ)

open Classical in
/-- The boundary for the ends in another order. -/
private theorem orbitBoundary_comp (f : (∀ k, (N (e k)).datum.Orbit (G (e k))) → ZMod 2)
    (s : ∀ k, (N k).datum.Orbit (G k)) : orbitBoundary (N := fun k => N (e k)) (fun k => G (e k))
      (fun k => ε (e k)) f (fun k => s (e k)) = orbitBoundary G ε (fun s => f fun k => s (e k)) s :=
  Fintype.sum_equiv e _ _ fun k => finsum_congr fun t => congrArg₂ (· * ·) rfl
    (congrArg f (Function.update_comp_eq_of_injective' s e.injective k t).symm)

/-- **The order of the ends** does not matter. -/
theorem of_comp (h : HaveHomotopicNumbers (N := fun k => N (e k)) (ε := fun k => ε (e k))
    (W.comp e) (W₁.comp e) fun k => G (e k)) : HaveHomotopicNumbers W W₁ G := by
  intro C P C₁ P₁ hP hP₁
  obtain ⟨f, hf⟩ := h (hP.comp e) (hP₁.comp e)
  refine ⟨fun s => f fun k => s (e k), fun s => ?_⟩
  rw [← orbitBoundary_comp, ← hf, solutionNumber_comp, solutionNumber_comp]

end Order

end HaveHomotopicNumbers

variable (I M ν) in
/-- Solutions over the orbifold `M` can be counted: a bubble takes away the dimension `ν > 1` or
more, and no stratum contains an isolated point. -/
structure IsCountingSpace : Prop where
  one_lt : 1 < ν
  hasIndexStep : HasIndexStep ν I M
  isSharp : IsSharp I M
  not_isClopenOnStrata (x : M) : ¬IsClopenOnStrata I {x}
  hasSignChart (x : M) : HasSignChart 4 I x

namespace IsCountingSpace

variable [SigmaCompactSpace M] (hM : IsCountingSpace I M ν)
  (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
  (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
  (hW : HasFreeEnds W G S)
include hM hG hN hW

/-- Two regular data on the same orbifold. -/
theorem haveHomotopicNumbers_refl : HaveHomotopicNumbers W W G := fun _ _ _ _ hP hP' =>
  exists_orbitBoundary_eq_of_isRegularDatum hM.hasIndexStep hM.one_lt hM.isSharp
    hW.exists_isSymmetryGroup hM.not_isClopenOnStrata hM.hasSignChart hG hN hP.exists_time_pos
    hP'.exists_time_pos hP.toIsRegularDatum hP'.toIsRegularDatum

/-- **The ends may begin later.** -/
theorem haveHomotopicNumbers_late (hr : 0 ≤ r) : HaveHomotopicNumbers W (W.late hr) G := by
  intro C P C' P' hP hP'
  have hW' := hW.late hr
  have hC := hP.isRegularBelow.isClosed.union hP'.isRegularBelow.isClosed
  have h0 (U : Set M) (hU : IsClopenOnStrata I U) (hne : (U ∩ (C ∪ C')).Nonempty) :
      ∃ y ∈ U, r < W.time y := by
    refine W.isEndSystem.exists_lt_of_isClopenOnStrata hU ?_ r
    rw [inter_union_distrib_left] at hne
    exact (union_nonempty.1 hne).elim (hP.exists_time_pos U hU) fun hne =>
      (hP'.exists_time_pos U hU hne).imp fun y hy => ⟨hy.1, hy.2.trans_le (sub_le_self _ hr)⟩
  obtain ⟨P₂, h1, h2, -, h3, h4⟩ := exists_isRegularDatum (W.late hr) hG hW'.exists_isSymmetryGroup
    hC (fun x hx => .inr (hP'.isRegularBelow.mem x hx)) one_pos
  obtain ⟨f, hf⟩ := hM.haveHomotopicNumbers_refl hG hN hW' ⟨h1, fun U hU hne =>
    (h0 U hU hne).imp fun y hy => ⟨hy.1, sub_pos.2 hy.2⟩⟩ hP'
  refine exists_orbitBoundary_eq_trans (hM.haveHomotopicNumbers_refl hG hN hW hP
    ⟨h1.of_late (fun x hx => .inl (hP.isRegularBelow.mem x hx)) one_pos h2 h3 h4, fun U hU hne =>
      (h0 U hU hne).imp fun y hy => ⟨hy.1, hr.trans_lt hy.2⟩⟩) ⟨f, fun s => ?_⟩
  exact (congrArg (· + _) (congrArg Int.cast (orbitNumber_late s).symm)).trans (hf s)

/-- **Isomorphic bundles with the same ends** have homotopic numbers. -/
theorem haveHomotopicNumbers_of_endAt_eq [SigmaCompactSpace M₁] (hM₁ : IsCountingSpace I₁ M₁ ν)
    (hs : j.source = univ) (ht : j.target = univ) (hp : T₁.IsPositive T j)
    (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hj : ∃ r, ∀ k t y, r < ε k * t →
      j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
        U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) : HaveHomotopicNumbers W W₁ G := by
  intro C P C₁ P₁ hP hP₁
  obtain ⟨r, hr, hj⟩ : ∃ r, 0 < r ∧ ∀ k t y, r ≤ ε k * t →
      j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
        U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ] :=
    let ⟨r, hr⟩ := hj
    ⟨max (r + 1) 1, lt_max_of_lt_right one_pos, fun k t y h =>
      hr k t y ((lt_add_one r).trans_le ((le_max_left _ _).trans h))⟩
  have hW₁ : HasFreeEnds W₁ G S := hW.of_map hs ht fun k => by
    obtain ⟨y⟩ := (N k).connectedSpace.toNonempty
    have h1 : ε k * (ε k * r) = r := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    exact ⟨(ε k * r, y), (ε k * r, y), hr.trans_eq h1.symm, hr.trans_eq h1.symm, (hj k _ y h1.ge).1⟩
  have hC : IsClosed {x | r ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  obtain ⟨P₂, h1, h2, h3, h4⟩ := hW.exists_isCountDatum hG hr.le hC (fun x hx => le_of_lt hx)
    fun x hx => hr.trans_le hx
  obtain ⟨P₃, h5, -⟩ := hW₁.exists_isCountDatum hG hr.le
    (hC.preimage (continuousOn_univ.1 (hs ▸ j.continuousOn))) (fun x hx => by
      obtain ⟨k, p, rfl, hp⟩ := exists_endAt_eq (hr.trans hx)
      have h6 := (hx.trans_eq hp.symm).le
      show r ≤ W.time _
      rw [(hj k p.1 p.2 h6).1]
      exact h6.trans_eq (W.time_map k (hr.trans_le h6)).symm) fun x hx => by
      have hx : r ≤ W.time (j x) := hx
      obtain ⟨k, p, hpx, hp⟩ := exists_endAt_eq (hr.trans_le hx)
      have h6 := hx.trans_eq hp.symm
      have h7 : (W₁.endAt k).map p = x := j.injOn (hs ▸ mem_univ _) (hs ▸ mem_univ _)
        ((hj k p.1 p.2 h6).1.trans hpx)
      exact (hr.trans_le h6).trans_eq ((W₁.time_map k (hr.trans_le h6)).symm.trans
        (congrArg W₁.time h7))
  have hj' (k t y) (ht : 0 < ε k * t) :
      j (((W₁.late hr.le).endAt k).map (t, y)) = ((W.late hr.le).endAt k).map (t, y) ∧
        U (((W₁.late hr.le).endAt k).map (t, y)) = .refl ℝ ℍ[ℝ] := hj k (t + ε k * r) y (by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact le_add_of_nonneg_left ht.le)
  refine exists_orbitBoundary_eq_trans (hM.haveHomotopicNumbers_late hG hN hW hr.le hP h1)
    (exists_orbitBoundary_eq_trans ?_
      ((hM₁.haveHomotopicNumbers_late hG hN hW₁ hr.le).symm h5 hP₁))
  exact exists_orbitBoundary_eq_of_isEquivalence hM₁.hasIndexStep hM₁.one_lt hM₁.isSharp
    (fun x _ => hM₁.hasSignChart x) (hW₁.late hr.le).exists_isSymmetryGroup
    (fun x hx => (W₁.late hr.le).isEndSystem.hasOuterExtension_of_mem (fun S hS hxS =>
      h5.exists_time_pos S hS ⟨x, hxS, hx⟩) fun k => ((W₁.late hr.le).endAt k).isIdentification)
    hM₁.not_isClopenOnStrata hG hN h1.toIsRegularDatum h5.toIsRegularDatum
    (isEquivalence_of_endAt_eq hs ht hp hU hmul hj') (fun k t y h => (hj' k t y h).1)
    (fun x hx => hx) one_pos h3 h2 h4

end IsCountingSpace

end FurtherProofs.Orbifold.ModTwoSlice
