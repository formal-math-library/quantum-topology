import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Family
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.StatementNotions.Tubes.Chart

/-!
# Potentials in coordinates

A function of holomorphic coordinates about a compact set is there the same as a smooth function on
the whole space, with the same Levi form.

## Main results

* `SeidelSmith.exists_localPotential`.
-/

open Function Set Filter Topology
open scoped ContDiff

namespace SeidelSmith

variable {P Z E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z]
  [NormedSpace ℂ Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The derivative of a map in a holomorphic variable. -/
theorem fderiv_inr {Ψ : P × Z → E} {x : P × Z} (h : DifferentiableAt ℝ Ψ x)
    (hd : DifferentiableAt ℂ (fun z => Ψ (x.1, z)) x.2) (w : Z) :
    fderiv ℝ Ψ x (0, w) = fderiv ℂ (fun z => Ψ (x.1, z)) x.2 w := by
  have h1 : HasFDerivAt (fun z => Ψ (x.1, z)) ((fderiv ℝ Ψ x).comp (.inr ℝ P Z)) x.2 :=
    HasFDerivAt.comp (g := Ψ) x.2 h.hasFDerivAt (hasFDerivAt_prodMk_right x.1 x.2)
  exact DFunLike.congr_fun (h1.unique (hd.hasFDerivAt.restrictScalars ℝ)) w

/-- Coordinates with parameters are coordinates of the product with the parameters. -/
theorem bijective_fderiv_prodMk_iff {Ψ : P × Z → E} {x : P × Z} (h : DifferentiableAt ℝ Ψ x)
    (hd : DifferentiableAt ℂ (fun z => Ψ (x.1, z)) x.2) :
    Bijective (fderiv ℝ (fun x => (x.1, Ψ x)) x) ↔
      Bijective (fderiv ℂ (fun z => Ψ (x.1, z)) x.2) := by
  have h1 : HasFDerivAt (fun x => (x.1, Ψ x))
    ((ContinuousLinearMap.fst ℝ P Z).prod (fderiv ℝ Ψ x)) x := hasFDerivAt_fst.prodMk h.hasFDerivAt
  have h2 : ∀ u w, fderiv ℝ (fun x => (x.1, Ψ x)) x (u, w) = (u, fderiv ℝ Ψ x (u, w)) :=
    fun u w => by
      rw [h1.fderiv]
      rfl
  have h3 := fderiv_inr h hd
  constructor
  · refine fun H => ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun v => ?_⟩
    · have h4 := H.1 (a₁ := (0, w)) (a₂ := 0) (by rw [h2, h3, hw, map_zero]; rfl)
      exact congrArg Prod.snd h4
    · obtain ⟨⟨u, w⟩, h4⟩ := H.2 (0, v)
      rw [h2, Prod.mk.injEq] at h4
      obtain ⟨rfl, h4⟩ := h4
      exact ⟨w, (h3 w).symm.trans h4⟩
  · refine fun H => ⟨(injective_iff_map_eq_zero _).2 fun ⟨u, w⟩ h => ?_, fun ⟨u, v⟩ => ?_⟩
    · rw [h2, Prod.mk_eq_zero] at h
      obtain ⟨rfl, h⟩ := h
      rw [h3] at h
      rw [H.1 (h.trans (map_zero _).symm)]
      rfl
    · obtain ⟨w, hw⟩ := H.2 (v - fderiv ℝ Ψ x (u, 0))
      refine ⟨(u, w), ?_⟩
      rw [h2, ← add_zero u, ← zero_add w, ← Prod.mk_add_mk, map_add, h3, hw]
      simp

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ E]

/-- **Potentials in coordinates.**  Let `Ψ (p, ·)` be holomorphic coordinates about a compact set
`C`, with parameters `p`.  A function `χ` that is strictly plurisubharmonic at the points of `C`
becomes a function on the whole space which is so at their images. -/
theorem exists_localPotential {Ψ : P × Z → E} (hΨ : ContDiff ℝ ∞ Ψ)
    (hd : ∀ p, Differentiable ℂ fun z => Ψ (p, z)) {C : Set (P × Z)} (hC : IsCompact C)
    (hi : InjOn (fun x => (x.1, Ψ x)) C)
    (hb : ∀ x ∈ C, Bijective (fderiv ℂ (fun z => Ψ (x.1, z)) x.2)) {χ : P × Z → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hpos : ∀ x ∈ C, ∀ w ≠ 0, 0 < levi (fun z => χ (x.1, z)) x.2 w) :
    ∃ φ : P × E → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ x ∈ C, ∀ v ≠ 0, 0 < levi (fun y => φ (x.1, y)) (Ψ x) v) ∧
      ∀ᶠ x in 𝓝ˢ C, φ (x.1, Ψ x) = χ x ∧ ∀ w : Z, potentialForm (fun y => φ (x.1, y)) (Ψ x)
        (fderiv ℂ (fun z => Ψ (x.1, z)) x.2 w) = potentialForm (fun z => χ (x.1, z)) x.2 w := by
  have h2 : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact WithTop.coe_le_coe.2 le_top
  let T : P × Z → P × E := fun x => (x.1, Ψ x)
  have hT : ContDiff ℝ ∞ T := contDiff_fst.prodMk hΨ
  have hTb : ∀ x ∈ C, Bijective (fderiv ℝ T x) := fun x hx =>
    (bijective_fderiv_prodMk_iff (hΨ.differentiable (by simp) x) (hd x.1 x.2)).2 (hb x hx)
  obtain ⟨W, hW, hCW, -, hWi, hWo, -, hinv, -⟩ := StatementNotions.Tubes.exists_chart_nhdsSet hC
    (Eventually.of_forall fun x => hT.contDiffAt) hTb hi isOpen_univ (subset_univ C)
  obtain ⟨ρ, hρ, -, hρ1, hρ0⟩ := exists_contDiff_cutoff (hC.image hT.continuous) hWo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (image_mono hCW))
  let φ : P × E → ℝ := fun y => ρ y * χ (invFunOn T W y)
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ T '' W
    · exact hρ.contDiffAt.mul (hχ.contDiffAt.comp y (hinv.contDiffAt (hWo.mem_nhds hy)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hρ0.filter_mono (nhds_le_nhdsSet (mem_compl hy))] with z hz
      simp [φ, hz]
  have key : ∀ᶠ x in 𝓝ˢ C, φ (T x) = χ x := by
    have h1 : ∀ᶠ x in 𝓝ˢ C, ρ (T x) = 1 :=
      (hT.continuous.tendsto_nhdsSet (mapsTo_image T C)).eventually hρ1
    filter_upwards [h1, hW.mem_nhdsSet.2 hCW] with x hx hxW
    rw [show φ (T x) = ρ (T x) * χ (invFunOn T W (T x)) from rfl, hx, one_mul,
      hWi.leftInvOn_invFunOn hxW]
  have key' : ∀ᶠ x in 𝓝ˢ C, (fun z => φ (x.1, Ψ (x.1, z))) =ᶠ[𝓝 x.2] fun z => χ (x.1, z) := by
    filter_upwards [key.eventually_nhdsSet] with x hx
    exact ((Continuous.prodMk_right x.1).tendsto x.2).eventually hx
  have hφx : ∀ x : P, ContDiff ℝ ∞ fun y => φ (x, y) := fun x => hφ.comp (contDiff_prodMk_right x)
  have hΨx : ∀ x : P, ContDiff ℝ ∞ fun z => Ψ (x, z) := fun x => hΨ.comp (contDiff_prodMk_right x)
  refine ⟨φ, hφ, fun x hx v hv => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (hb x hx).2 v
    refine (hpos x hx w fun hw => hv (by rw [hw, map_zero])).trans_eq ?_
    rw [← levi_congr (key'.self_of_nhdsSet x hx),
      levi_comp ((hφx x.1).of_le h2) ((hΨx x.1).of_le h2) (hd x.1)]
  · filter_upwards [key, key'] with x hx hx'
    refine ⟨hx, fun w => ?_⟩
    have h1 : HasFDerivAt (fun z => φ (x.1, Ψ (x.1, z))) _ x.2 :=
      HasFDerivAt.comp (g := fun y => φ (x.1, y)) x.2
        ((hφx x.1).differentiable (by simp) (Ψ x)).hasFDerivAt
        ((hd x.1 x.2).hasFDerivAt.restrictScalars ℝ)
    rw [potentialForm, potentialForm, ← hx'.fderiv_eq, h1.fderiv, ← map_smul]
    rfl

end SeidelSmith
