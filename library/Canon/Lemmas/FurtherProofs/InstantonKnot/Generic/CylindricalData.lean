/-
Metrics and terms of equations for which the ends of a four-manifold are products from their start.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.ContinuationClass

/-!
# Cylindrical data

Let the terms of an equation on a four-manifold with ends only depend on the slices of some
products, among which are the whole ends.  This is kept if the terms are multiplied with a number or
if further terms begin late on the ends.  So sets of such data which are closed under these changes
contain paths and regular families.  An example is the set of all late terms.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.cylindricalData W R`: the data for which the
  whole ends are products.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.lateData W R`: the terms which live late on
  the ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLateClosed W 𝒟 R`: sets of data which are
  closed under late terms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLateClosed.isPathClosed`: paths.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsLateClosed.isContinuationClass`: unique
  continuation.
-/

open scoped Manifold ContDiff
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {R : ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε)

/-- The metrics and terms for which the terms vanish off disjoint products and only depend on the
connection on the slices there.  The whole ends `W` are among these products, and the terms on them
begin after the time `R`. -/
def cylindricalData (R : ℝ) : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | ∃ (η : Type) (Ω : Set M) (t : η → M → ℝ) (N' : η → Set M) (J' : η → Set ℝ),
    W.IsProductSystem z.1 0 R Ω t N' J' ∧ F.IsSliced Ω t N' z.2}

/-- The metrics which are constant on the ends `W`, with terms which live on the ends after the time
`R` and only depend on the connection on the slices. -/
def lateData (R : ℝ) : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | (∀ x, 0 < W.time x → z.1.toFun x = 1) ∧ (∀ A x, W.time x < R → z.2 A x = 0) ∧
    W.IsLate z.2 R}

/-- The set `𝒟` of data for which the ends are products contains the late terms, and it is closed
under their sums with multiples of its terms. -/
structure IsLateClosed (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (R : ℝ) :
    Prop where
  lateData_subset : W.lateData R ⊆ 𝒟
  subset_cylindricalData : 𝒟 ⊆ W.cylindricalData R
  add_mem {G : T.Stretch} {τ τ' q : (M → FormSpace) → M → FormSpace} {a b : ℝ} : (G, τ) ∈ 𝒟 →
    (1, q) ∈ W.lateData R → (∀ A x, τ' A x = a • τ A x + b • q A x) → (G, τ') ∈ 𝒟

variable {W} {z : T.Stretch × ((M → FormSpace) → M → FormSpace)}

theorem cylindricalData_subset (hR : 0 < R) : W.cylindricalData R ⊆ W.slicedData R :=
  fun _ h => ⟨0, R, le_rfl, hR, le_rfl, h⟩

/-- The metrics are constant on the ends. -/
theorem eq_one_of_mem_cylindricalData (h : z ∈ W.cylindricalData R) {x : M} (hx : 0 < W.time x) :
    z.1.toFun x = 1 := by
  obtain ⟨η, Ω, t, N', J', h1, -⟩ := h
  exact h1.eq_one hx

/-- Terms which agree at connections. -/
theorem mem_cylindricalData_congr {τ : (M → FormSpace) → M → FormSpace}
    (h : z ∈ W.cylindricalData R) (hτ : ∀ A, F.IsConnection A → τ A = z.2 A) :
    (z.1, τ) ∈ W.cylindricalData R := by
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨η, Ω, t, N', J', h1, fun hA hx => ?_, fun j A B x hA hB hx h => ?_⟩
  · exact (congrFun (hτ _ hA) _).trans (h2.eq_zero hA hx)
  · exact (congrFun (hτ _ hA) _).trans ((h2.eq_of_slice j hA hB hx h).trans
      (congrFun (hτ _ hB) _).symm)

variable [J.Boundaryless] [∀ k, PreconnectedSpace (N k).Slice] (hR : 0 < R)
include hR

/-- **The late terms** are closed. -/
theorem isLateClosed_lateData : W.IsLateClosed (W.lateData R) R where
  lateData_subset := subset_rfl
  subset_cylindricalData z hz := by
    obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem hz.1 le_rfl hR
    exact ⟨κ, _, t, N', J', h1, (hz.2.2.isSliced h1 le_rfl hR le_rfl).mono fun x hx => ⟨hx, hx⟩⟩
  add_mem {_ _ _ _ a b} h hq hτ := ⟨h.1, fun A x hx => (hτ A x).trans <|
    (congrArg₂ (fun v w => a • v + b • w) (h.2.1 A x hx) (hq.2.1 A x hx)).trans (by simp),
      funext₂ hτ ▸ (h.2.2.const_smul a).add (hq.2.2.const_smul b)⟩

/-- **The cylindrical data** are closed. -/
theorem isLateClosed_cylindricalData : W.IsLateClosed (W.cylindricalData R) R where
  lateData_subset := (isLateClosed_lateData hR).subset_cylindricalData
  subset_cylindricalData := subset_rfl
  add_mem := by
    rintro G τ τ' q a b ⟨η, Ω, t, N', J', h1, h2⟩ hq hτ
    exact ⟨η, _, t, N', J', h1.inter_lt le_rfl hR, funext₂ hτ ▸ ((h2.mono
      inter_subset_left).const_smul a).add ((hq.2.2.isSliced h1 le_rfl hR le_rfl).const_smul b)⟩

end QuaternionBundle.Ends

open QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {W : F.Ends N ε}
  {Q : Perturbation F} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- Families of cylindrical data. -/
theorem Family.IsIn.isSlicedAfter (hP : P.IsIn W Q (W.cylindricalData R)) (hR : 0 < R)
    (hQ : W.IsLate Q.toFun R) : P.IsSlicedAfter W 0 R := fun l => by
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := hP.mem l
  exact ⟨η, _, t, N', J', h1.inter_lt le_rfl hR, hP.fixedTerm_eq ▸ hQ.isSliced h1 le_rfl hR le_rfl,
    h2.mono inter_subset_left⟩

/-- **Paths** in closed sets. -/
theorem QuaternionBundle.Ends.IsLateClosed.isPathClosed (h : W.IsLateClosed 𝒟 R)
    (hQ : (1, Q.toFun) ∈ W.lateData R) : Q.IsPathClosed 𝒟 where
  switch_mem {_ _ _ c} hz _ hτ := h.add_mem (a := c) (b := 1 - c) hz hQ fun A x =>
    (hτ A x).trans (by module)
  mean_mem hz hz' _ hG := h.lateData_subset ⟨fun x hx => by
    rw [hG, eq_one_of_mem_cylindricalData (h.subset_cylindricalData hz) hx,
      eq_one_of_mem_cylindricalData (h.subset_cylindricalData hz') hx, ← add_smul, sub_add_cancel,
      one_smul], hQ.2⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Closed sets** are classes of data with unique continuation. -/
theorem QuaternionBundle.Ends.IsLateClosed.isContinuationClass (h : W.IsLateClosed 𝒟 R) (hR : 0 < R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    W.IsContinuationClass 𝒟 R where
  subset := h.subset_cylindricalData.trans
    ((cylindricalData_subset hR).trans (slicedData_subset hM))
  add_mem {_ _ q} hz hq hq' := h.add_mem (a := 1) (b := 1) hz
    ⟨fun _ _ => rfl, fun _ _ hx => q.eq_zero fun h' => (hq _ h').not_gt hx, hq'⟩
      fun _ _ => by rw [one_smul, one_smul, Pi.add_apply]

end FurtherProofs.InstantonKnot
