import Canon.Lemmas.AlgebraicGeometry.SmoothLifting.Coordinates
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Homogeneous

/-!
# Projective chart data with integral charts

The charts of a smooth projective scheme can be chosen so that their functions form integrally
closed domains: each chart is divided into its parts in the components of the scheme.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_chartData_isDomain`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FurtherTheory.EquivariantSheaf

universe u

variable {Y : Scheme.{u}}

/-- A part of an open is the image of its preimage. -/
theorem inf_eq_image_preimage (U Z : Y.Opens) : U ⊓ Z = Z.ι ''ᵁ Z.ι ⁻¹ᵁ U := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]

/-- Functions on an affine open restrict surjectively to a closed part of it. -/
theorem surjective_restrict {U Z W : Y.Opens} (hU : IsAffineOpen U) (hZ : IsClosed (Z : Set Y))
    (h : W ≤ U) (hW : W = U ⊓ Z) : Function.Surjective (Y.presheaf.map (homOfLE h).op) := by
  have : IsClosedImmersion Z.ι := .of_isPreimmersion Z.ι (Z.range_ι ▸ hZ)
  rw [inf_eq_image_preimage] at hW
  subst hW
  exact Z.ι.app_surjective U hU

/-- The closed part of an affine open is affine. -/
theorem isAffineOpen_inf_of_isClosed {U Z : Y.Opens} (hU : IsAffineOpen U)
    (hZ : IsClosed (Z : Set Y)) : IsAffineOpen (U ⊓ Z) := by
  have : IsClosedImmersion Z.ι := .of_isPreimmersion Z.ι (Z.range_ι ▸ hZ)
  exact inf_eq_image_preimage U Z ▸ (hU.preimage Z.ι).image_of_isOpenImmersion Z.ι

/-- There are no functions on an empty open. -/
theorem subsingleton_sections {U : Y.Opens} (h : U = ⊥) : Subsingleton Γ(Y, U) := by
  subst h
  infer_instance

open scoped Classical in
/-- Chart data divided by a decomposition of the scheme into open parts. -/
def divideCharts {A : Type u} [CommRing A] {t : Y ⟶ Spec (.of A)} (D : ProjectiveChartData t)
    [IsReduced Y] {α : Type} [Finite α] (Z : α → Y.Opens) (hZ : ∀ a, IsClosed (Z a : Set Y))
    (hdis : ∀ a b, a ≠ b → Z a ⊓ Z b = ⊥) (hcov : ⨆ a, Z a = ⊤) : ProjectiveChartData t where
  index := {q : D.index × α // D.chart q.1 ⊓ Z q.2 ≠ ⊥}
  chart q := D.chart q.1.1 ⊓ Z q.1.2
  isAffineOpen_chart q := isAffineOpen_inf_of_isClosed (D.isAffineOpen_chart q.1.1) (hZ q.1.2)
  iSup_chart := top_unique fun x _ => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top x))
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hcov.ge (Opens.mem_top x))
    have h : x ∈ D.chart i ⊓ Z a := ⟨hi, ha⟩
    exact Opens.mem_iSup.2 ⟨⟨(i, a), fun h0 => h0.le h⟩, h⟩
  ratio q r := if q.1.2 = r.1.2 then
    Y.presheaf.map (homOfLE (inf_le_left : D.chart q.1.1 ⊓ Z q.1.2 ≤ _)).op
      (D.ratio q.1.1 r.1.1) else 0
  ratio_self q := by rw [if_pos rfl, D.ratio_self, map_one]
  basicOpen_ratio q r := by
    split_ifs with h
    · rw [Scheme.basicOpen_res, D.basicOpen_ratio, ← h, ← inf_assoc, inf_assoc (D.chart q.1.1),
        inf_comm (Z q.1.2), ← inf_assoc, inf_idem, ← inf_inf_distrib_right, inf_right_comm]
    · rw [Scheme.basicOpen_zero, inf_inf_inf_comm, hdis _ _ h, inf_bot_eq]
  ratio_mul q r s := by
    by_cases h : q.1.2 = r.1.2
    · by_cases h' : r.1.2 = s.1.2
      · rw [if_pos h, if_pos h', if_pos (h.trans h')]
        have h1 := congrArg (Y.presheaf.map (homOfLE (inf_le_inf inf_le_left inf_le_left :
          (D.chart q.1.1 ⊓ Z q.1.2) ⊓ (D.chart r.1.1 ⊓ Z r.1.2) ≤
            D.chart q.1.1 ⊓ D.chart r.1.1)).op) (D.ratio_mul q.1.1 r.1.1 s.1.1)
        rw [map_mul] at h1
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1 ⊢
        exact h1
      · rw [if_neg h', if_neg fun h0 => h' (h.symm.trans h0), map_zero, map_zero, mul_zero]
    · have := subsingleton_sections (Y := Y)
        (U := (D.chart q.1.1 ⊓ Z q.1.2) ⊓ (D.chart r.1.1 ⊓ Z r.1.2))
        (by rw [inf_inf_inf_comm, hdis _ _ h, inf_bot_eq])
      exact Subsingleton.elim _ _
  closure_eq_top q := by
    refine Subring.closure_eq_top_of_surjective _ (surjective_restrict
      (D.isAffineOpen_chart q.1.1) (hZ q.1.2) inf_le_left rfl) (D.closure_eq_top q.1.1) ?_
    rintro _ ⟨_, ⟨a, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · refine Or.inl ⟨a, ?_⟩
      simp only [baseHom, ← ConcreteCategory.comp_apply, Category.assoc, Scheme.Hom.appLE_map]
    · by_cases h : D.chart j ⊓ Z q.1.2 = ⊥
      · refine Or.inl ⟨0, (map_zero _).trans ((basicOpen_eq_bot_iff _).1 ?_).symm⟩
        rw [Scheme.basicOpen_res, D.basicOpen_ratio, inf_comm]
        exact le_bot_iff.1 ((le_inf (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)).trans h.le)
      · exact Or.inr ⟨⟨(j, q.1.2), h⟩, if_pos rfl⟩

/-- The functions on a non-empty irreducible affine open of a smooth scheme are an integrally closed
domain. -/
theorem isIntegrallyClosed_sections {k : Type u} [Field k] (p : Y ⟶ Spec (.of k)) [Smooth p]
    [IsReduced Y] {U : Y.Opens} (hU : IsAffineOpen U) (h : IsIrreducible (U : Set Y)) :
    IsDomain Γ(Y, U) ∧ IsIntegrallyClosed Γ(Y, U) := by
  have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.1 h
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced U.toScheme
  have h1 : IsDomain Γ(Y, U) :=
    MulEquiv.isDomain Γ(U.toScheme, ⊤) U.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv
  have : Algebra.Smooth k (SmoothLifting.Functions p U) := SmoothLifting.smooth_functions hU
  have : IsDomain (SmoothLifting.Functions p U) := h1
  exact ⟨h1, GinzburgKazhdan.isIntegrallyClosed_of_smooth k (SmoothLifting.Functions p U)⟩

/-- **A smooth projective scheme has chart data with integrally closed domains of functions.** -/
theorem exists_chartData_isDomain {Y : Scheme.{0}} {k : Type} [Field k] {p : Y ⟶ Spec (.of k)}
    (D : ProjectiveChartData p) [Smooth p] : ∃ D' : ProjectiveChartData p, ∀ i,
      IsDomain Γ(Y, D'.chart i) ∧ IsIntegrallyClosed Γ(Y, D'.chart i) := by
  have (x : Y) := Scheme.isDomain_stalk_of_smooth p x
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have : CompactSpace Y := by
    refine isCompact_univ_iff.1 ?_
    have h : (Set.univ : Set Y) = ⋃ j, (D.chart j : Set Y) := by
      rw [← Opens.coe_iSup, D.iSup_chart]
      rfl
    rw [h]
    exact isCompact_iUnion fun j => (D.isAffineOpen_chart j).isCompact
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian Y := {}
  have : Finite (irreducibleComponents Y) :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let Z (C : irreducibleComponents Y) : Y.Opens :=
    ⟨C, Scheme.isOpen_of_mem_irreducibleComponents_of_smooth p C.2⟩
  refine ⟨divideCharts D Z (fun C => isClosed_of_mem_irreducibleComponents C.1 C.2)
    (fun C C' h => ?_) (top_unique fun x _ => Opens.mem_iSup.2
      ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩),
        fun q => isIntegrallyClosed_sections p
          ((divideCharts D Z _ _ _).isAffineOpen_chart q) ⟨?_, ?_⟩⟩
  · by_contra h0
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 h0
    have h1 : C.1 ⊆ C'.1 :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen C.2.1.isPreirreducible (Z C').isOpen
        ⟨x, hx⟩).trans ((closure_mono Set.inter_subset_right).trans
          (isClosed_of_mem_irreducibleComponents C'.1 C'.2).closure_subset)
    exact h (Subtype.ext (h1.antisymm (C.2.2 C'.2.1 h1)))
  · exact (Opens.ne_bot_iff_nonempty _).1 q.2
  · exact q.1.2.2.1.isPreirreducible.open_subset (D.chart q.1.1 ⊓ Z q.1.2).isOpen
      Set.inter_subset_right

end FurtherTheory.EquivariantSheaf
