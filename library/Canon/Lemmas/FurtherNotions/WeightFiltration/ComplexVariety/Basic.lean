/-
Complex varieties and the functions that are regular at a point.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.ComplexVariety
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Charts

/-!
# Complex varieties and the functions that are regular at a point

The functions that are regular at a point determine a complex variety, and they define one when they
have affine charts and the classical topology is Hausdorff.

## Main definitions

* `FurtherNotions.ComplexVariety.IsRegularAt X z x`: the function `z` is regular at the point `x`.
* `FurtherNotions.ComplexVariety.ofRegularAt`: the variety with given functions regular at a point.

## Main results

* `FurtherNotions.IsRegularChart.isAffineChart`, `FurtherNotions.IsAffineChart.isRegularChart`: affine
  charts in terms of the functions that are regular at a point.
* `FurtherNotions.ComplexVariety.t2Space`: the classical topology of a variety is Hausdorff.
* `FurtherNotions.ComplexVariety.isGerms`: the regular functions are those regular at each point.
* `FurtherNotions.ComplexVariety.isRegularMap_iff`: regular maps pull back the functions that are
  regular at a point.
-/

open MvPolynomial Set Topology TopologicalSpace

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M]

/-- Affine charts of the functions regular at a point are affine charts of the sheaf. -/
theorem IsRegularChart.isAffineChart {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (h : IsRegularChart R U f) {O : SpaceWithFunctions M}
    (hO : IsGerms O.1 O.2 R) : IsAffineChart O U f :=
  ⟨h.1, h.2.1, fun _ => h.isOpen_iff hO, fun _ z hT => h.pred_iff hO hT z⟩

/-- In an affine chart the functions that are regular at a point are quotients of polynomials. -/
theorem IsAffineChart.isRegularChart {O : SpaceWithFunctions M} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (h : IsAffineChart O U f) : IsRegularChart (IsRegularNear O.1 O.2) U f :=
  isRegularChart_of_sheaf h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The functions that are regular at a point are determined by the sheaf. -/
theorem IsRegularChart.isRegularNear_iff {O : SpaceWithFunctions M} {R : (M → ℂ) → M → Prop}
    {U : Set M} {n : ℕ} {f : M → Fin n → ℂ} (h : IsRegularChart R U f) (hO : IsGerms O.1 O.2 R)
    {z : M → ℂ} {x : M} (hx : x ∈ U) : IsRegularNear O.1 O.2 z x ↔ R z x :=
  ((h.isAffineChart hO).isRegularChart.2.2.2 x hx z).trans (h.2.2.2 x hx z).symm

namespace ComplexVariety

/-- The function `z` is regular at the point `x` of the variety `X`. -/
abbrev IsRegularAt (X : ComplexVariety M) (z : M → ℂ) (x : M) : Prop :=
  IsRegularNear X.regular.1 X.regular.2 z x

section ofRegularAt

variable {R : (M → ℂ) → M → Prop} (hR : ∃ C : Set (Set M), C.Finite ∧ ⋃₀ C = univ ∧
  ∀ U ∈ C, ∃ (n : ℕ) (f : M → Fin n → ℂ), IsRegularChart R U f)

include hR in
theorem exists_isRegularChart_of_cover (x : M) :
    ∃ (U : Set M) (n : ℕ) (f : M → Fin n → ℂ), x ∈ U ∧ IsRegularChart R U f := by
  obtain ⟨C, -, hCU, h⟩ := hR
  obtain ⟨U, hU, hx⟩ := hCU.ge (mem_univ x)
  obtain ⟨n, f, hf⟩ := h U hU
  exact ⟨U, n, f, hx, hf⟩

variable [T2Space M]

/-- A complex variety from the functions that are regular at a point. -/
def ofRegularAt : ComplexVariety M where
  regular := ⟨regularTopology R (exists_isRegularChart_of_cover hR), regularSheaf R _⟩
  exists_cover := by
    obtain ⟨C, hC, hCU, h⟩ := id hR
    exact ⟨C, hC, hCU, fun U hU => by
      obtain ⟨n, f, hf⟩ := h U hU
      exact ⟨n, f, hf.isAffineChart (isGerms_regularSheaf R _)⟩⟩
  isSeparated h h' := h.isRegularChart.isAlgebraicSet_diagonal h'.isRegularChart

theorem isRegularAt_ofRegularAt {z : M → ℂ} {x : M} :
    (ofRegularAt hR).IsRegularAt z x ↔ R z x := by
  obtain ⟨U, n, f, hx, hf⟩ := exists_isRegularChart_of_cover hR x
  exact hf.isRegularNear_iff (isGerms_regularSheaf R (exists_isRegularChart_of_cover hR)) hx

end ofRegularAt

variable (X : ComplexVariety M)

/-- Finitely many affine charts cover a variety. -/
theorem exists_regularCover : ∃ C : Set (Set M), C.Finite ∧ ⋃₀ C = univ ∧
    ∀ U ∈ C, ∃ (n : ℕ) (f : M → Fin n → ℂ), IsRegularChart X.IsRegularAt U f := by
  obtain ⟨C, hC, hCU, h⟩ := X.exists_cover
  exact ⟨C, hC, hCU, fun U hU => by
    obtain ⟨n, f, hf⟩ := h U hU
    exact ⟨n, f, hf.isRegularChart⟩⟩

/-- The part of a chart with coordinates in an open set is open. -/
theorem _root_.FurtherNotions.IsRegularChart.isOpen_sep {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
    {f : M → Fin n → ℂ} (h : IsRegularChart R U f) {A : Set (Fin n → ℂ)} (hA : IsOpen A) :
    IsOpen {x ∈ U | f x ∈ A} := by
  convert h.1.isOpenMap_subtype_val _ (hA.preimage h.2.1.continuous) using 1
  ext x
  simp [and_comm]

/-- The classical topology of a variety is Hausdorff. -/
theorem t2Space (X : ComplexVariety M) : T2Space M := by
  obtain ⟨C, -, hCU, h⟩ := X.exists_cover
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨U, hU, hxU⟩ := hCU.ge (mem_univ x)
  obtain ⟨U', hU', hyU'⟩ := hCU.ge (mem_univ y)
  obtain ⟨n, f, hf⟩ := h U hU
  obtain ⟨n', f', hf'⟩ := h U' hU'
  have hv : Sum.elim (f x) (f' y) ∉ (fun x => Sum.elim (f x) (f' x)) '' (U ∩ U') := by
    rintro ⟨w, hw, he⟩
    have h1 : f w = f x := by simpa using congrArg (· ∘ Sum.inl) he
    have h2 : f' w = f' y := by simpa using congrArg (· ∘ Sum.inr) he
    exact hxy ((hf.isRegularChart.injOn hw.1 hxU h1).symm.trans
      (hf'.isRegularChart.injOn hw.2 hyU' h2))
  obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem (X.isSeparated hf hf') hv
  have hc : Continuous fun v : (Fin n → ℂ) × (Fin n' → ℂ) => eval (Sum.elim v.1 v.2) P :=
    (MvPolynomial.continuous_eval P).comp (continuous_pi fun s => by
      rcases s with s | s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop)
  obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := isOpen_prod_iff.1 (isOpen_ne.preimage hc) (f x) (f' y) hP
  refine ⟨_, _, hf.isRegularChart.isOpen_sep hA, hf'.isRegularChart.isOpen_sep hB, ⟨hxU, hxA⟩,
    ⟨hyU', hyB⟩, disjoint_left.2 fun w hw hw' => ?_⟩
  exact hAB (show (f w, f' w) ∈ A ×ˢ B from ⟨hw.2, hw'.2⟩) (hPU _ ⟨w, ⟨hw.1, hw'.1⟩, rfl⟩)

/-- The regular functions of a variety are given by the functions that are regular at a point. -/
theorem isGerms : IsGerms X.regular.1 X.regular.2 X.IsRegularAt := by
  obtain ⟨C, -, hCU, h⟩ := X.exists_cover
  have hpred (T : @Opens M X.regular.1) (z : M → ℂ) (hz : ∀ x ∈ T, X.IsRegularAt z x) :
      X.regular.2.pred (fun y : T => z y) := by
    refine X.regular.2.locality _ fun x => ?_
    obtain ⟨T', hxT', hz'⟩ := hz x x.2
    exact ⟨T ⊓ T', ⟨x.2, hxT'⟩, CategoryTheory.homOfLE inf_le_left,
      X.regular.2.res (CategoryTheory.homOfLE inf_le_right) _ hz'⟩
  refine ⟨fun T => ⟨fun hT x hx => ?_, fun hT => ?_⟩, fun T z => ⟨fun hz x hx => ⟨T, hx, hz⟩,
    hpred T z⟩⟩
  · let T' : @Opens M X.regular.1 := @Opens.mk M X.regular.1 T hT
    have h1 := hpred T' 1 fun y _ => by
      obtain ⟨U, hU, hyU⟩ := hCU.ge (mem_univ y)
      obtain ⟨n, f, hf⟩ := h U hU
      exact (hf.isRegularChart.2.2.2 y hyU _).2 ⟨1, 1, by simp, fun _ _ => by simp⟩
    refine ⟨T', hx, ?_⟩
    rwa [show (fun y : T' => T.indicator (1 : M → ℂ) y) = fun y : T' => (1 : M → ℂ) y from
      funext fun y => indicator_of_mem y.2 _]
  · have hTU : T = ⋃ U ∈ C, T ∩ U := by
      rw [← inter_iUnion₂, ← sUnion_eq_biUnion, hCU, inter_univ]
    rw [hTU]
    refine @isOpen_biUnion M _ X.regular.1 _ _ fun U hU => ?_
    obtain ⟨n, f, hf⟩ := h U hU
    refine (hf.2.2.1 _ inter_subset_right).2
      ((hf.isRegularChart.forall_indicator_iff inter_subset_right).1 fun x hx => ?_)
    obtain ⟨P, Q, hQ, hP⟩ := (hf.isRegularChart.2.2.2 x hx.2 _).1 (hT x hx.1)
    refine (hf.isRegularChart.2.2.2 x hx.2 _).2 ⟨P, Q, hQ, fun y hy => ?_⟩
    rw [← hP y hy]
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT, indicator_of_mem (show y ∈ T ∩ U from ⟨hyT, hy⟩)]
    · rw [indicator_of_notMem hyT, indicator_of_notMem fun h => hyT h.1]

/-- A map is regular when functions regular at the image of a point pull back to functions regular
at the point. -/
theorem isRegularMap_iff {N : Type} [TopologicalSpace N] {Y : ComplexVariety N}
    {ε : N → OnePoint M} : Y.IsRegularMap X ε ↔ ∀ (y : N) (x : M), ε y = x →
      ∀ z : OnePoint M → ℂ, X.IsRegularAt (fun m => z m) x → Y.IsRegularAt (z ∘ ε) y := by
  constructor
  · rintro h y x hyx z ⟨T, hxT, hz⟩
    obtain ⟨T', w, hw, hT', hwz⟩ := h T _ hz
    have hmem (y' : T') : ∃ x ∈ T, ε y' = (x : OnePoint M) := by
      obtain ⟨x, hx, hx'⟩ := hT'.subset y'.2
      exact ⟨x, hx, hx'.symm⟩
    refine ⟨T', hT'.superset ⟨x, hxT, hyx.symm⟩, ?_⟩
    convert hw using 2 with y'
    obtain ⟨x, hx, hx'⟩ := hmem y'
    rw [hwz y' ⟨x, hx⟩ hx', Function.comp_apply, hx']
  · intro h T z hz
    let z' : OnePoint M → ℂ := Function.extend (fun x : T => (x.1 : OnePoint M)) z 0
    have hz' (x : T) : z' x.1 = z x :=
      (OnePoint.coe_injective.comp Subtype.val_injective).extend_apply z 0 x
    have hT' : IsOpen[Y.regular.1] (ε ⁻¹' (OnePoint.some '' T)) := by
      refine (Y.isGerms.isOpen_iff _).2 ?_
      rintro y ⟨x, hx, hxy⟩
      exact h y x hxy.symm ((OnePoint.some '' T).indicator 1) (by
        classical
        convert (X.isGerms.isOpen_iff T).1 (@Opens.isOpen M X.regular.1 T) x hx using 2
        simp [indicator_apply])
    refine ⟨@Opens.mk N Y.regular.1 _ hT', fun y => z' (ε y), ?_, rfl, fun y x hyx => ?_⟩
    · refine (Y.isGerms.pred_iff _ (z' ∘ ε)).2 ?_
      rintro y ⟨x, hx, hxy⟩
      refine h y x hxy.symm z' ⟨T, hx, ?_⟩
      convert hz using 2 with m
      exact hz' m
    · simp only [hyx, hz']

end ComplexVariety

end FurtherNotions
