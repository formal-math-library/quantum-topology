/-
Data which begin late over punctured four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.TotalNumbers

/-!
# Data which begin late over punctured four-orbifolds

A datum over a four-orbifold with conical points may begin late on the ends: its metric is the given
one, and it changes the equation far out only.  Without the points it is a datum of the same kind on
all bundles.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.IsConical.exists_isRegularDatum_outer`
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle.Ends

section Late

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C : Set M} {W : F.Ends N ε} {R : ℝ}

/-- **Late terms** are late on the other bundle. -/
theorem QuaternionBundle.IsRelative.isLate_carryFamily (h : F'.IsRelative F C) (hC : IsClosed C)
    (hW : ∀ x, 0 < W.time x → x ∈ C) {P : Family F Λ} (hP : P.IsWithin C) {l : Λ}
    (hl : W.IsLate (P.term l) R) : (h.ends W hW).IsLate ((h.carryFamily hC hP).term l) R := by
  obtain ⟨χ, hχ1, hχ⟩ := h.exists_cutoff hC
  have h3 {A : M → FormSpace} (hA : F'.IsConnection A) :
      (h.carryFamily hC hP).term l A = P.term l fun x => χ x • A x :=
    h.term_carryFamily hC hP (hχ A hA) hA (fun x hx => by simp [hχ1 x hx]) l
  refine ⟨fun hA hx => (congrFun (h3 hA) _).trans (hl.eq_zero (hχ _ hA) hx),
    fun k A B x hA hB hx hAB => ?_⟩
  refine (congrFun (h3 hA) _).trans (Eq.trans ?_ (congrFun (h3 hB) _).symm)
  exact hl.eq_of_slice k (hχ _ hA) (hχ _ hB) hx fun y hy hyx => by rw [hAB y hy hyx]

end Late

namespace ModTwoSlice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T T₀ : MetricFrame I M 4}
  {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀} {κ ι : Type} [Fintype κ] [Fintype ι]
  {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {N₀ : ModTwoSlice} {q : ι → M}
  {c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {ν : ℕ} {R : ℝ} {P : Family F Unit} {j : OpenPartialHomeomorph O M} {T' T₀' : MetricFrame I O 4}
  {F' : QuaternionBundle T'} {F₀' : QuaternionBundle T₀'}
  {W' : F'.Ends (Sum.elim (fun k => (N k).datum) fun _ => N₀.datum) (Sum.elim ε fun _ => 1)}
  {p : Puncture W' W j q K}

/-- **Data which begin late** are data on all bundles without the points. -/
theorem IsConical.exists_isRegularDatum_outer (h : IsConical F W G N₀ q c r O C ν) (hν : 0 < ν)
    (hj : ∀ y, j y = y) (hCK : Disjoint C K) (hR : 0 < R) (hP : IsRegularDatum P W G C)
    (hP1 : P.metric () = 1) (hPs : W.IsSlicewise G (P.term ()))
    (hPR : P.IsWithin {x | R ≤ W.time x}) (hPl : W.IsLate (P.term ()) R) (h₀ : F₀.IsRelative F C)
    (h₀' : F₀'.IsRelative F' (p.outer C))
    (p₀ : Puncture (h₀'.ends W' (p.mem_outer h.mem)) (h₀.ends W h.mem) j q K) :
    ∃ P₀ : Family F₀' Unit,
      p₀.IsPulled P₀ (h₀.carryFamily h.isClosed hP.isRegularBelow.isWithin) ∧
        IsRegularDatum P₀ (N := outerSlice N N₀) (h₀'.ends W' (p.mem_outer h.mem))
          (outerGroups _ G) (p.outer C) ∧
            ∀ x, Finite (Quotient ((P₀.problem fun _ _ => ()).setoid
              ((h₀'.ends W' (p.mem_outer h.mem)).ofDimension (P₀.problem fun _ _ => ()) x 0))) := by
  have := sigmaCompactSpace_quotient I O
  have hr := hP.isRegularBelow
  have hc := hP.isCylindrical.carry_of_isRelative h₀ h.isClosed hr.isWithin h.mem
  have hCR : {x | R ≤ W.time x} ⊆ C := fun x hx => h.mem x (hR.trans_le hx)
  obtain ⟨P₀, hP₀, hPA, hPc⟩ := p₀.exists_isPulled_of_isOpen (fun _ => h.isLink.term_eq_zero)
    (P := h₀.carryFamily h.isClosed hr.isWithin)
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
    (disjoint_left.2 fun x hx hK => disjoint_left.1 hCK (hCR hx) hK)
    (h₀.isWithin_carryFamily_of_isWithin h.isClosed hr.isWithin hPR) isOpen_univ (subset_univ _)
      fun _ x _ => by
        show (P.metric ()).toFun x = 1
        rw [hP1]
        rfl
  have hPC (S) (hS : j ⁻¹' C ⊆ S) : P₀.IsWithin S := hPA S ((preimage_mono hCR).trans hS)
  replace hPc := hPc hc
  have h1 : P₀.metric () = 1 := MetricFrame.Stretch.ext (funext fun y => by
    rw [hP₀.metric_eq]
    show (P.metric ()).toFun _ = 1
    rw [hP1]
    rfl)
  have h2 := hP₀.isLate hR (hPA _ subset_rfl)
    (h₀.isLate_carryFamily h.isClosed h.mem hr.isWithin hPl)
  have h3 := hP₀.isRegularBelow (fun _ => h.isLink.term_eq_zero) (fun k => (N k).isRegular)
    (fun _ => N₀.isRegular) (fun _ => h.isLink.subsingleton) h.exists_time_pos hc hPc hCK hPC
      (hr.carryFamily h₀)
  have (k : κ ⊕ ι) : ConnectedSpace (outerSlice N N₀ k).datum.Slice :=
    (outerSlice N N₀ k).connectedSpace
  refine ⟨P₀, hP₀, ⟨hPc, ⟨R, mem_slicedData_of_isLate h2 (fun _ _ => by rw [h1]; rfl) le_rfl hR⟩,
    hP₀.mem_commutingData h.isClosed h.mem hCK (hPC _ subset_rfl) h.isSymmetryGroup
      (fun _ => h.isLink.isUniformGroup) (hPs.carryFamily h₀ h.isClosed _ h.mem), h3⟩, fun x => ?_⟩
  exact h3.finite_quotient hPc h.hasIndexStep hν h.isSharp h.hasSignChart h.not_isClopenOnStrata
    (fun U hU hne => p₀.exists_pos_time h.exists_time_pos hU hne) (h.exists_time_pos_outer p hj).2
      (Sum.rec (fun k => (N k).isMorse) fun _ => N₀.isMorse) x

end ModTwoSlice

end FurtherProofs.Orbifold
