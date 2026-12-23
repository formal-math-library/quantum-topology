/-
The boundary formula on four-orbifolds without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Strata
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Totals

/-!
# The boundary formula without finitely many points

A four-orbifold without finitely many points has further cylindrical ends in their places.  The
solutions on the orbifold without the points are counted modulo all automorphisms at these ends.
The numbers of trajectories cancel there, so only the other ends contribute to the boundary formula.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.isSlicewise`: terms which are given slice
  by slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.term_eq_of_eqOn`: the terms of a
  family without the points.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.hasInnerLimits_outer`: solutions have limits.
* `FurtherProofs.Orbifold.ModTwoSlice.orbitBoundary_outerGroups`: the boundary.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.orbitBoundary_outerNumber`: **the boundary
  formula**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function TopologicalSpace
open FurtherProofs.InstantonKnot (liftForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

namespace QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M']
  [OrbifoldSpace I M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {C K : Set M} (p : Puncture W' W j q K)
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

include p in
/-- **Terms which are given slice by slice** on the ends are so without the points. -/
theorem isSlicewise (hWC : ∀ x, 0 < W.time x → x ∈ C) {Q : (M → FormSpace) → M → FormSpace}
    {Q' : (M' → FormSpace) → M' → FormSpace} (hQ : W.IsSlicewise G Q)
    (hQQ' : ∀ {A'}, F'.IsConnection A' → ∃ A, F.IsConnection A ∧ (∀ y, j y ∈ C → A' y = A (j y)) ∧
      ∀ y, Q' A' y = Q A (j y)) : W'.IsSlicewise (outerGroups N₀ G) Q' := by
  refine ⟨fun {A' y} hA' hy => ?_, Sum.rec (fun k t ht => ?_) fun i t ht => ?_⟩
  · obtain ⟨A, hA, -, h1⟩ := hQQ' hA'
    refine (h1 y).trans (hQ.eq_zero hA ?_)
    by_cases hK : j y ∈ K
    · exact p.time_nonpos hK
    · have h3 := p.max_time_eq hK
      rw [max_eq_left hy] at h3
      exact max_eq_left_iff.1 h3.symm
  · obtain ⟨V, hV, h1⟩ := hQ.exists_eq k ht
    refine ⟨V, hV, fun A' hA' y => ?_⟩
    obtain ⟨A, hA, h2, h3⟩ := hQQ' hA'
    have h4 (z : (N k).Slice) : j ((W'.endAt (.inl k)).map (t, z)) = (W.endAt k).map (t, z) :=
      p.apply_inl k (t, z) ht
    have h5 : (W.toEnd k).slice A t = (W'.toEnd (.inl k)).slice A' t := funext fun z => by
      refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
      refine (congrArg A (h4 z).symm).trans (h2 _ (hWC _ ?_)).symm
      exact ht.trans_eq ((congrArg W.time (h4 z)).trans (W.isEndSystem.apply_map k (t, z)
        (((W.endAt k).mem_source_map _).2 ht))).symm
    exact (h3 _).trans ((congrArg (Q A) (h4 y)).trans
      ((h1 A hA y).trans (congrArg (fun a => liftForm (V a y)) h5)))
  · refine ⟨0, fun u hu c h a ha y => (map_zero _).symm, fun A' hA' y => ?_⟩
    obtain ⟨A, hA, -, h1⟩ := hQQ' hA'
    refine (h1 _).trans ((hQ.eq_zero hA (p.time_nonpos (p.apply_inr_mem i (t, y) ?_))).trans
      (PiLp.ext (Fin.cases rfl fun _ => rfl) : (0 : FormSpace) = liftForm 0))
    exact (one_mul t).subst ht

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace M'] [BorelSpace M'] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ} {p}

omit [J.Boundaryless] [T2Space M] in
/-- **The terms without the points** only depend on the connection on `C`. -/
theorem IsPulled.term_eq_of_eqOn (hP : p.IsPulled P' P) (hCK : Disjoint C K)
    (hPC : P'.IsWithin (j ⁻¹' C)) {A' : M' → FormSpace} (hA' : F'.IsConnection A')
    {A : M → FormSpace} (hA : F.IsConnection A) (hAA' : ∀ y, j y ∈ C → A' y = A (j y)) (l : Λ)
    (y : M') : P'.term l A' y = P.term l A (j y) := by
  rw [← hP.term_eq l hA (p.isConnection_pull hA) fun y hy => p.pull_eq hy]
  exact congrFun (hPC.term_eq hA' (p.isConnection_pull hA) (fun y hy =>
    (hAA' y hy).trans (p.pull_eq (disjoint_left.1 hCK hy)).symm) l) y

/-- **Families which are given slice by slice** commute with automorphisms without the points. -/
theorem IsPulled.mem_commutingData [T2Space M'] (hP : p.IsPulled P' P) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCK : Disjoint C K) (hPC : P'.IsWithin (j ⁻¹' C))
    (hG : ∀ k, (N k).IsSymmetryGroup (G k)) (hG' : ∀ i, (N₀ i).IsUniformGroup
      (N₀ i).bundle.automorphisms) {l : Λ} (h : W.IsSlicewise G (P.term l)) :
    (P'.metric l, P'.term l) ∈ F'.commutingData (W'.symmetries (outerGroups N₀ G)) :=
  (p.isSlicewise hWC h fun hA' =>
    let ⟨A, hA, h1⟩ := p.exists_isConnection hC hCK hA'
    ⟨A, hA, h1, hP.term_eq_of_eqOn hCK hPC hA' hA h1 l⟩).mem_commutingData
      (Sum.rec (fun k => (hG k).le_automorphisms) fun _ => le_rfl)
      (Sum.rec (fun k => (hG k).innerAutomorphisms_le) fun i => (hG' i).innerAutomorphisms_le) _

end QuaternionBundle.Ends.Puncture

namespace ModTwoSlice

variable {κ ι : Type} {N : κ → ModTwoSlice} {N₀ : ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}

variable (N N₀) in
/-- The slices at the old and at the new ends. -/
def outerSlice (k : κ ⊕ ι) : ModTwoSlice where
  datum := Sum.elim (fun k => (N k).datum) (fun _ => N₀.datum) k
  connectedSpace := by cases k; exacts [(N _).connectedSpace, N₀.connectedSpace]
  isSmoothTerm_term := by cases k; exacts [(N _).isSmoothTerm_term, N₀.isSmoothTerm_term]
  isRegular := by cases k; exacts [(N _).isRegular, N₀.isRegular]
  isRegularTo := by cases k; exacts [(N _).isRegularTo, N₀.isRegularTo]
  exists_isSmoothTerm_detects := by
    cases k; exacts [(N _).exists_isSmoothTerm_detects, N₀.exists_isSmoothTerm_detects]
  exists_isSmoothTerm_isClock := by
    cases k; exacts [(N _).exists_isSmoothTerm_isClock, N₀.exists_isSmoothTerm_isClock]
  differential := Sum.rec (motive := fun k => Matrix
    (Sum.elim (fun k => (N k).datum) (fun _ => N₀.datum) k).CriticalClass
      (Sum.elim (fun k => (N k).datum) (fun _ => N₀.datum) k).CriticalClass (ZMod 2))
        (fun k => (N k).differential) (fun _ => N₀.differential) k
  differential_self := by cases k; exacts [(N _).differential_self, N₀.differential_self]
  isCount := by cases k; exacts [(N _).isCount, N₀.isCount]

/-- A function on a sum of two types with another value at one point of the first type. -/
private theorem update_rec {α β : Type*} {γ : α ⊕ β → Type*} {_ : DecidableEq α}
    {_ : DecidableEq (α ⊕ β)} (s : ∀ a, γ (.inl a))
    (t : ∀ b, γ (.inr b)) (a : α) (x : γ (.inl a)) :
    update (fun k => k.rec s t : ∀ k, γ k) (.inl a) x = fun k => k.rec (update s a x) t := by
  classical
  convert (Sum.rec_update_left s t a x).symm

/-- **The boundary without the points**: the numbers of trajectories at the new ends cancel. -/
theorem orbitBoundary_outerGroups [Fintype κ] [Fintype ι] (h : N₀.IsLink)
    (f : (∀ k : κ ⊕ ι, (outerSlice N N₀ k).datum.Orbit (outerGroups (fun _ => N₀.datum) G k)) →
      ZMod 2) (s : ∀ k, (N k).datum.Orbit (G k))
    (t : ι → N₀.datum.Orbit N₀.datum.bundle.automorphisms) :
    orbitBoundary (N := outerSlice N N₀) (outerGroups (fun _ => N₀.datum) G)
        (Sum.elim ε fun _ => 1) f (fun k => k.rec s t) =
      orbitBoundary G ε (fun s => f fun k => k.rec s t) s := by
  refine (Fintype.sum_sum_type _).trans ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)).trans
    (Finset.sum_congr rfl fun k _ => finsum_congr fun t' => ?_))
  · refine finsum_eq_zero_of_forall_eq_zero fun t' => ?_
    exact (congrArg (· * _) ((if_pos one_pos).trans
      (h.orbitDifferential_eq_zero t' (t i)))).trans (zero_mul _)
  · exact congrArg₂ (· * ·) rfl (congrArg f (update_rec (γ := fun k =>
      (outerSlice N N₀ k).datum.Orbit (outerGroups (fun _ => N₀.datum) G k)) s t k t'))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends (fun k => (N k).datum) ε} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {j : OpenPartialHomeomorph O M} {T' : MetricFrame I O 4} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}

namespace IsConical

variable [Fintype κ] [Fintype ι] (h : IsConical F W G N₀ q c r O C ν) {p : Puncture W' W j q K}
  (hj : ∀ y, j y = y) (hCK : Disjoint C K)
include h

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [Fintype κ] [Fintype ι] in
/-- The groups at all ends. -/
theorem isUniformGroup (k : κ ⊕ ι) :
    (outerSlice N N₀ k).datum.IsUniformGroup (outerGroups (fun _ => N₀.datum) G k) := by
  rcases k with k | i
  exacts [(h.isSymmetryGroup k).isUniformGroup, h.isLink.isUniformGroup]

include hj hCK

/-- **Solutions without the points** have limits without bubbles. -/
theorem hasInnerLimits_outer {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} {L : Set Λ} {k : ℤ} (hk : -1 ≤ k)
    (hP : P.IsCylindrical W) (hPr : P.IsRegularBelow W C L k) {P' : Family F' Λ}
    (hP' : p.IsPulled P' P) (hPc : P'.IsCylindrical W') (hPC : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S) :
    P'.HasInnerLimits W' L ν ∧
      ∀ x, (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W'.withLimits x ∧ z.1 ∈ L} k := by
  have := sigmaCompactSpace_quotient I O
  have (k : κ ⊕ ι) : ConnectedSpace (Sum.elim (fun k => (N k).datum) (fun _ => N₀.datum) k).Slice :=
    (outerSlice N N₀ k).connectedSpace
  have hr := hP'.isRegularBelow (fun _ => h.isLink.term_eq_zero) (fun k => (N k).isRegular)
    (fun _ => N₀.isRegular) (fun _ => h.isLink.subsingleton) h.exists_time_pos hP hPc hCK hPC hPr
  obtain ⟨h1, h2⟩ := h.exists_time_pos_outer p hj
  refine ⟨(hr.hasDimensionsBelow hk).hasRegluedDimensions.hasInnerLimits (m := 0) h.hasIndexStep
    hPc (fun k => (outerSlice N N₀ k).isRegular) h.isSharp (fun U hU hne => ?_) (fun x hx =>
      W'.isEndSystem.hasOuterExtension_of_mem (fun U hU hxU => h2 U hU ⟨x, hxU, hx⟩)
        fun k => (W'.endAt k).isIdentification) h.not_isClopenOnStrata
          fun x _ => h.hasSignChart x, hr.isRegularTo_self⟩
  obtain ⟨k, x, hx, hxU⟩ := h1 U hU hne
  exact ⟨_, hxU, hx.trans_eq (W'.isEndSystem.apply_map (.inl k) x
    (((W'.endAt (.inl k)).mem_source_map x).2 hx)).symm⟩

/-- **The boundary formula without the points.** -/
theorem orbitBoundary_outerNumber (hν : 1 < ν)
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ) {P : Family F Unit} (hP : P.IsCylindrical W)
    (hPr : P.IsRegularBelow W C univ 1) {P' : Family F' Unit} (hP' : p.IsPulled P' P)
    (hPc : P'.IsCylindrical W') (hPC : ∀ S, j ⁻¹' C ⊆ S → P'.IsWithin S)
    (hPG : (P'.metric (), P'.term ()) ∈
      F'.commutingData (W'.symmetries (outerGroups (fun _ => N₀.datum) G))) (s t) :
    orbitBoundary G ε (fun s => (W'.outerNumber G P' s t : ZMod 2)) s = 0 := by
  have := sigmaCompactSpace_quotient I O
  have h0 : (-1 : ℝ) - 0 ≠ 0 := by norm_num
  obtain ⟨h1, h2⟩ := h.hasInnerLimits_outer hj hCK (by decide) hP hPr hP' hPc hPC
  have h3 := (orbitNumber_level_eq_of_isUniformGroup (N := outerSlice N N₀) (W := W')
    h.isUniformGroup (Sum.rec hN fun _ => hN₀) hPc (fun _ => hPG) (fun U hU hne =>
      let ⟨k, x, hx, hxU⟩ := (h.exists_time_pos_outer p hj).1 U hU hne
      ⟨.inl k, h.isSymmetryGroup k, x, hx, hxU⟩) (φ := fun _ => -1) contDiff_const one_pos
    (toFinite _).isCompact (fun _ l _ _ _ _ _ _ _ h4 h5 h6 h7 h8 =>
      (h1 l trivial h4 h5 h6 h7 h8).imp_right (Nat.cast_le.2 hν).trans)
    (fun x => (h2 x).mono fun _ hz => ⟨hz.1, trivial⟩)
    fun x z hz => (h0 (Prod.ext_iff.1 hz.1.condition_eq_zero).2).elim).2 fun k => k.rec s t
  have h4 : F'.orbitNumber (W'.symmetries (outerGroups (fun _ => N₀.datum) G))
      ((P'.problem fun _ _ => ()).level (fun _ _ => -1) 0)
        {z | z.2 ∈ W'.withOrbits (outerGroups (fun _ => N₀.datum) G) fun k => k.rec s t} 1 = 0 := by
    refine @finsum_of_isEmpty _ _ _ ?_ _
    exact ⟨fun c => h0 (Prod.ext_iff.1 c.out.2.1.condition_eq_zero).2⟩
  simp only [neg_lt_zero, zero_lt_one, and_true] at h3
  exact (orbitBoundary_outerGroups h.isLink _ s t).symm.trans
    (h3.symm.trans ((congrArg _ h4).trans Int.cast_zero))

end IsConical

end ModTwoSlice

end FurtherProofs.Orbifold
