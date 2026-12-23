/-
Classes of rows in the state space at zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceAtZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorRows

/-!
# The state space at zero as a space of rows

The class at `x₁ = … = x_N = 0` of a combination of foams into a web depends only on its row. It
vanishes exactly when the row pairs with all columns to symmetric polynomials without constant
term, and a matrix that pairs to symmetric polynomials acts on these classes.

* `GlFoam.specialClass`: the class of a row, with `GlFoam.specialClass_eq_zero_iff`.
* `GlFoam.HasDualFamilies.finrank_specialStateSpace`: its dimension is the number of colourings.
* `GlFoam.specialMatrixMap`: the map of a matrix.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- The class at zero of a combination of foams into a web. -/
noncomputable def specialMk (N : ℕ) (Γ : PlaneWeb) :
    (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) →ₗ[ℚ] StateSpace.AtZero N ℚ Γ :=
  ((Submodule.mkQ (DrawnDiagram.augmentationIdeal N ℚ •
      (⊤ : Submodule (SymPoly N ℚ) (StateSpace N ℚ Γ)))).restrictScalars ℚ).comp
    ((LinearMap.ker (foamPairing N ℚ Γ)).mkQ.restrictScalars ℚ)

/-- Combinations with the same row have the same class. -/
theorem mk_eq_mk_of_colourRow_eq {u u' : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ}
    (h : colourRow N u = colourRow N u') :
    (Submodule.Quotient.mk u : StateSpace N ℚ Γ) = Submodule.Quotient.mk u' :=
  (LinkPoly.UniversalConstruction.mk_eq_mk_iff _ u u').2 fun v => symPolyMap_injective N (by
    rw [foamPairing_colour, foamPairing_colour, h])

/-- The rows of all combinations of foams into a web. -/
noncomputable abbrev allRows (N : ℕ) (Γ : PlaneWeb) : Submodule ℚ (ColouringFunction N Γ) :=
  LinearMap.range (colourRowMap N Γ)

/-- Rows of one degree are rows. -/
theorem rowsOfDegree_le_allRows {j : ℤ} : rowsOfDegree N Γ j ≤ allRows N Γ :=
  LinearMap.map_le_range

/-- The class at zero of a row. -/
noncomputable def specialClass (N : ℕ) (Γ : PlaneWeb) :
    allRows N Γ →ₗ[ℚ] StateSpace.AtZero N ℚ Γ :=
  ((LinearMap.ker (colourRowMap N Γ)).liftQ (specialMk N Γ) fun u hu => by
      rw [LinearMap.mem_ker, colourRowMap_apply] at hu
      rw [LinearMap.mem_ker]
      show Submodule.Quotient.mk (Submodule.Quotient.mk u) = 0
      rw [mk_eq_mk_of_colourRow_eq (u' := 0) (hu.trans colourRow_zero.symm)]
      simp).comp
    (LinearMap.quotKerEquivRange (colourRowMap N Γ)).symm.toLinearMap

/-- The class of the row of a combination is that of the combination. -/
theorem specialClass_colourRow (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    specialClass N Γ ⟨colourRow N u, LinearMap.mem_range_self (colourRowMap N Γ) u⟩ =
      specialMk N Γ u := by
  have h : (LinearMap.quotKerEquivRange (colourRowMap N Γ)).symm
      ⟨colourRow N u, LinearMap.mem_range_self (colourRowMap N Γ) u⟩ =
      Submodule.Quotient.mk u := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  simp only [specialClass, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- A combination of one degree has a class of that degree. -/
theorem specialMk_mem_partAtZero {j : ℤ}
    {u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ}
    (hu : u ∈ foamSpanPart N PlaneWeb.empty Γ j) :
    specialMk N Γ u ∈ StateSpace.partAtZero N ℚ Γ j := by
  refine Submodule.mem_map_of_mem (f := (Submodule.mkQ (DrawnDiagram.augmentationIdeal N ℚ •
    (⊤ : Submodule (SymPoly N ℚ) (StateSpace N ℚ Γ)))).restrictScalars ℚ)
    (p := StateSpace.part N ℚ Γ j) ?_
  refine foamSpanPart_induction
    (P := fun w => Submodule.Quotient.mk w ∈ StateSpace.part N ℚ Γ j) ?_ ?_ ?_ hu
  · rw [Submodule.Quotient.mk_zero]
    exact zero_mem _
  · intro w w' hw hw'
    rw [Submodule.Quotient.mk_add]
    exact add_mem hw hw'
  · intro p m F hp hF hd
    refine Submodule.subset_span ⟨p, m, F, hp, hF, hd, ?_⟩
    rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]

/-- A row of one degree has a class of that degree. -/
theorem specialClass_mem_partAtZero {j : ℤ} {r : allRows N Γ}
    (hr : r.1 ∈ rowsOfDegree N Γ j) : specialClass N Γ r ∈ StateSpace.partAtZero N ℚ Γ j := by
  obtain ⟨u, hu, hur⟩ := hr
  rw [show r = ⟨colourRow N u, LinearMap.mem_range_self (colourRowMap N Γ) u⟩ from
    Subtype.ext hur.symm, specialClass_colourRow]
  exact specialMk_mem_partAtZero hu

/-- A symmetric polynomial is the sum of its homogeneous components. -/
theorem exists_sum_isSymDegree (p : SymPoly N ℚ) :
    ∃ (s : Finset ℕ) (q : ℕ → SymPoly N ℚ),
      (∀ i, IsSymDegree (q i) (2 * i)) ∧ ∑ i ∈ s, q i = p :=
  ⟨Finset.range (p.1.totalDegree + 1), fun i => symmetricComponent i p,
    fun _ => IsSymDegree.of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
    Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact MvPolynomial.sum_homogeneousComponent p.1)⟩

/-- With dual families every row is a sum of rows of one degree. -/
theorem HasDualFamilies.allRows_le (h : HasDualFamilies N Γ) :
    allRows N Γ ≤ ⨆ j, rowsOfDegree N Γ j := by
  rintro _ ⟨u, rfl⟩
  obtain ⟨n, d, us, vs, Q, hus, -, -, hexp, -⟩ := h.exists_expansion
  rw [colourRowMap_apply, hexp (colourRow N u)]
  refine Submodule.sum_mem _ fun i _ => ?_
  simp only [← foamPairing_colour, ← map_mul, ← map_sum]
  obtain ⟨s, q, hq, hqs⟩ := exists_sum_isSymDegree
    (∑ b, foamPairing N ℚ Γ u (vs b) * Q b i)
  rw [← hqs, map_sum, Finset.sum_smul]
  refine Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem (d i + 2 * l) ?_
  exact ⟨q l • us i, smul_mem_foamSpanPart (hq l) (hus i), colourRow_smul _ _⟩

/-- **The test for zero.** -/
theorem specialClass_eq_zero_iff (h : HasDualFamilies N Γ) (r : allRows N Γ) :
    specialClass N Γ r = 0 ↔
      ∀ e, ∀ v ∈ foamSpanPart N Γ PlaneWeb.empty e, ∀ s : SymPoly N ℚ,
        symPolyMap N s = r.1 ⬝ᵥ colourColumn N v → evalZero N ℚ s = 0 := by
  obtain ⟨_, u, rfl⟩ := r
  rw [show (⟨colourRowMap N Γ u, _⟩ : allRows N Γ) =
      ⟨colourRow N u, LinearMap.mem_range_self (colourRowMap N Γ) u⟩ from rfl,
    specialClass_colourRow]
  show Submodule.Quotient.mk (Submodule.Quotient.mk u) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hu e v _ s hs
    obtain rfl : s = foamPairing N ℚ Γ u v :=
      symPolyMap_injective N (hs.trans (foamPairing_colour u v).symm)
    let π : StateSpace N ℚ Γ →ₗ[SymPoly N ℚ] SymPoly N ℚ :=
      (LinearMap.ker (foamPairing N ℚ Γ)).liftQ ((foamPairing N ℚ Γ).flip v) fun w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        simp [hw]
    have key : ∀ x ∈ DrawnDiagram.augmentationIdeal N ℚ •
        (⊤ : Submodule (SymPoly N ℚ) (StateSpace N ℚ Γ)), evalZero N ℚ (π x) = 0 := fun x hx =>
      Submodule.smul_induction_on hx
        (fun a ha m _ => by
          rw [map_smul, smul_eq_mul, map_mul, show evalZero N ℚ a = 0 from ha, zero_mul])
        fun x y hx hy => by rw [map_add, map_add, hx, hy, add_zero]
    exact key _ hu
  · intro H
    obtain ⟨n, d, us, vs, Q, -, hvs, -, hexp, -⟩ := h.exists_expansion
    have hrow : colourRow N u =
        colourRow N (∑ i, (∑ b, foamPairing N ℚ Γ u (vs b) * Q b i) • us i) := by
      conv_lhs => rw [hexp (colourRow N u)]
      rw [← colourRowMap_apply (∑ i, _), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [colourRowMap_apply, colourRow_smul, map_sum]
      simp only [map_mul, foamPairing_colour]
    rw [mk_eq_mk_of_colourRow_eq hrow, ← Submodule.mkQ_apply, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    show evalZero N ℚ (∑ b, foamPairing N ℚ Γ u (vs b) * Q b i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_mul, H _ (vs b) (hvs b) _ (foamPairing_colour u (vs b)), zero_mul]

/-- The state space at zero is finite dimensional. -/
theorem HasDualFamilies.finiteDimensional_specialStateSpace (h : HasDualFamilies N Γ) :
    FiniteDimensional ℚ (StateSpace.AtZero N ℚ Γ) := by
  obtain ⟨n, b, -⟩ := h.hasHomogeneousBasis
  exact finiteDimensional_quotient_smul_top b (evalZero N ℚ)

/-- **Dimension.**  The state space at zero has as many dimensions as the web has colourings. -/
theorem HasDualFamilies.finrank_specialStateSpace (h : HasDualFamilies N Γ) :
    Module.finrank ℚ (StateSpace.AtZero N ℚ Γ) = (Γ.colourings N).card := by
  obtain ⟨n, b, deg, -, -, hmoy⟩ := h.hasHomogeneousBasis
  rw [← Fintype.card_coe, card_colourings_eq hmoy]
  have := finrank_map_mkQ_smul_top b (evalZero N ℚ) (⊤ : Submodule ℚ (StateSpace N ℚ Γ))
    (Finset.univ : Finset (Fin n)) (fun _ _ => Submodule.mem_top)
    (fun _ _ a ha => absurd (Finset.mem_univ a) ha)
  rw [Submodule.map_top, LinearMap.range_restrictScalars,
    LinearMap.range_eq_top.2 (Submodule.mkQ_surjective _), Submodule.restrictScalars_top,
    finrank_top, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-! ### Maps of matrices -/

variable {s : ℤ} {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
  (FractionRing (MvPolynomial (Fin N) ℚ))}

/-- A matrix of some degree carries rows to rows. -/
theorem IsMatrixOfDegree.vecMul_mem_allRows (hM : IsMatrixOfDegree s M)
    (h : HasDualFamilies N Γ) (h' : HasDualFamilies N Γ') {r : ColouringFunction N Γ}
    (hr : r ∈ allRows N Γ) : Matrix.vecMul r M ∈ allRows N Γ' := by
  have hr' := h.allRows_le hr
  clear hr
  induction hr' using Submodule.iSup_induction' with
  | mem j x hx => exact rowsOfDegree_le_allRows (hM.vecMul_mem h' hx)
  | zero => rw [Matrix.zero_vecMul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact add_mem hx hy

/-- A matrix of some degree respects the classes at zero. -/
theorem IsMatrixOfDegree.specialClass_vecMul_eq_zero (hM : IsMatrixOfDegree s M)
    (h : HasDualFamilies N Γ) (h' : HasDualFamilies N Γ') (r : allRows N Γ)
    (hr : specialClass N Γ r = 0) :
    specialClass N Γ' ⟨Matrix.vecMul r.1 M, hM.vecMul_mem_allRows h h' r.2⟩ = 0 := by
  rw [specialClass_eq_zero_iff h'] at *
  rw [specialClass_eq_zero_iff h] at hr
  intro e v hv t ht
  obtain ⟨w, hw, hwe⟩ := hM.mulVec_mem h (c := colourColumn N v) (e := e) ⟨v, hv, rfl⟩
  refine hr _ w hw t ?_
  rw [ht, ← colourColumnMap_apply w, hwe, Matrix.dotProduct_mulVec]

/-- The rows carried by a matrix of some degree. -/
noncomputable def IsMatrixOfDegree.rowMap (hM : IsMatrixOfDegree s M) (h : HasDualFamilies N Γ)
    (h' : HasDualFamilies N Γ') : allRows N Γ →ₗ[ℚ] allRows N Γ' :=
  LinearMap.restrict ((Matrix.vecMulLinear M).restrictScalars ℚ)
    fun _ hr => hM.vecMul_mem_allRows h h' hr

/-- Every class at zero is that of a row. -/
theorem specialClass_surjective : Function.Surjective (specialClass N Γ) := fun x => by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨_, specialClass_colourRow u⟩

/-- **The map of a matrix on the state spaces at zero.** -/
noncomputable def specialMatrixMap (hM : IsMatrixOfDegree s M) (h : HasDualFamilies N Γ)
    (h' : HasDualFamilies N Γ') : StateSpace.AtZero N ℚ Γ →ₗ[ℚ] StateSpace.AtZero N ℚ Γ' :=
  ((LinearMap.ker (specialClass N Γ)).liftQ ((specialClass N Γ').comp (hM.rowMap h h'))
      fun r hr => LinearMap.mem_ker.2
        (hM.specialClass_vecMul_eq_zero h h' r (LinearMap.mem_ker.1 hr))).comp
    (LinearMap.quotKerEquivOfSurjective (specialClass N Γ) specialClass_surjective).symm.toLinearMap

/-- The map of a matrix on the class of a row. -/
theorem specialMatrixMap_specialClass (hM : IsMatrixOfDegree s M) (h : HasDualFamilies N Γ)
    (h' : HasDualFamilies N Γ') (r : allRows N Γ) :
    specialMatrixMap hM h h' (specialClass N Γ r) =
      specialClass N Γ' ⟨Matrix.vecMul r.1 M, hM.vecMul_mem_allRows h h' r.2⟩ := by
  have e : (LinearMap.quotKerEquivOfSurjective (specialClass N Γ) specialClass_surjective).symm
      (specialClass N Γ r) = Submodule.Quotient.mk r := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [specialMatrixMap, LinearMap.comp_apply, LinearEquiv.coe_coe, e]
  rfl

/-! ### The degrees -/

/-- The classes of one degree come from combinations of that degree. -/
theorem partAtZero_le {j : ℤ} :
    StateSpace.partAtZero N ℚ Γ j ≤ (foamSpanPart N PlaneWeb.empty Γ j).map (specialMk N Γ) := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨p, m, F, hp, hF, hd, rfl⟩
  refine ⟨Finsupp.single F p, Submodule.subset_span ⟨p, m, F, hp, hF, hd, rfl⟩, ?_⟩
  show Submodule.Quotient.mk (Submodule.Quotient.mk (Finsupp.single F p)) = _
  rw [← Finsupp.smul_single_one F p, Submodule.Quotient.mk_smul]
  rfl

/-- **The degrees are independent.** -/
theorem HasDualFamilies.iSupIndep_partAtZero (h : HasDualFamilies N Γ) :
    iSupIndep (StateSpace.partAtZero N ℚ Γ) := by
  intro j
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨r, rfl⟩ := specialClass_surjective x
  rw [specialClass_eq_zero_iff h]
  intro e v hv t ht
  obtain ⟨_, u, rfl⟩ := r
  rw [show (⟨colourRowMap N Γ u, _⟩ : allRows N Γ) =
      ⟨colourRow N u, LinearMap.mem_range_self (colourRowMap N Γ) u⟩ from rfl,
    specialClass_colourRow] at hx hx'
  obtain rfl : t = foamPairing N ℚ Γ u v :=
    symPolyMap_injective N (ht.trans (foamPairing_colour u v).symm)
  -- the value at zero of the pairing with `v` on the classes
  let π : StateSpace N ℚ Γ →ₗ[SymPoly N ℚ] SymPoly N ℚ :=
    (LinearMap.ker (foamPairing N ℚ Γ)).liftQ ((foamPairing N ℚ Γ).flip v) fun w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      simp [hw]
  let ev : StateSpace.AtZero N ℚ Γ →ₗ[ℚ] ℚ :=
    ((Submodule.restrictScalars ℚ (DrawnDiagram.augmentationIdeal N ℚ •
        (⊤ : Submodule (SymPoly N ℚ) (StateSpace N ℚ Γ)))).liftQ
      ((evalZero N ℚ).toLinearMap ∘ₗ π.restrictScalars ℚ) fun y hy =>
        Submodule.smul_induction_on ((Submodule.restrictScalars_mem ℚ _ _).1 hy)
          (fun a ha m _ => by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
              map_smul, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul,
              show evalZero N ℚ a = 0 from ha, zero_mul])
          fun y z hy hz => add_mem hy hz).comp
      (Submodule.Quotient.restrictScalarsEquiv ℚ (DrawnDiagram.augmentationIdeal N ℚ •
        (⊤ : Submodule (SymPoly N ℚ) (StateSpace N ℚ Γ)))).symm.toLinearMap
  have hmk : ∀ w, ev (specialMk N Γ w) = evalZero N ℚ (foamPairing N ℚ Γ w v) := fun _ => rfl
  have hev : ∀ i, i + e ≠ 0 → StateSpace.partAtZero N ℚ Γ i ≤ LinearMap.ker ev :=
      fun i hi x hx => by
    obtain ⟨w, hw, rfl⟩ := partAtZero_le (N := N) (Γ := Γ) hx
    rw [LinearMap.mem_ker, hmk]
    exact evalZero_pairing_eq_zero hw hv hi
  rw [← hmk, ← LinearMap.mem_ker]
  rcases eq_or_ne (j + e) 0 with hje | hje
  · exact (iSup₂_le (a := LinearMap.ker ev) fun i hi => hev i (by omega)) hx'
  · exact hev j hje hx

end GlFoam
