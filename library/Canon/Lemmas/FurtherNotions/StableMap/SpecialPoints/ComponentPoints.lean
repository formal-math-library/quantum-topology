import Canon.Lemmas.ComplementaryLemmas.FermatCubic.Surface
import Canon.Lemmas.FurtherNotions.StableMap.ChartJets
import Canon.Lemmas.FurtherNotions.StableMap.Criterion
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.PlacesAt
import Canon.Lemmas.StatementNotions.GromovWitten.DegreeOne
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# The points of a component of a nodal curve

A component of a proper curve with at most nodes is a curve: its points are closed except for the
generic one. So there are finitely many points on other components, and finitely many nodes.

## Main definitions

* `FurtherNotions.StableMap.specialPoints`: the points of a component on another component.

## Main results

* `FurtherNotions.StableMap.HasAxesChart.not_isOpen_singleton`: a nodal curve has no isolated point.
* `FurtherNotions.StableMap.isClosed_singleton_iff_of_component`: the closed points of a component.
* `FurtherNotions.StableMap.finite_specialPoints`: there are finitely many points on other components.
* `FurtherNotions.StableMap.finite_nodes`: an integral curve has finitely many nodes.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing AlgebraicSet
open StatementNotions.GromovWitten

noncomputable section

namespace FurtherNotions.StableMap

/-- In a space of dimension at most one the points that are not generic are closed. -/
theorem isClosed_singleton_of_krullDim_le {T : Type*} [TopologicalSpace T] [T0Space T]
    (h : topologicalKrullDim T ≤ 1) {η x : T} (hη : IsGenericPoint η Set.univ) (hx : x ≠ η) :
    IsClosed {x} := by
  let Z (y : T) : IrreducibleCloseds T :=
    ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hZ {y z : T} : Z y ≤ Z z ↔ z ⤳ y := specializes_iff_closure_subset.symm
  rcases Order.krullDim_le_one_iff.1 h (Z x) with h | h
  · refine isClosed_of_closure_subset fun y hy ↦ ?_
    have h1 : x ⤳ y := specializes_iff_mem_closure.2 hy
    exact (h1.antisymm (hZ.1 (h (hZ.2 h1)))).symm.eq
  · have h1 : η ⤳ x := specializes_iff_mem_closure.2 (hη.def ▸ Set.mem_univ x)
    exact (hx (h1.antisymm (hZ.1 (h (hZ.2 h1)))).symm.eq).elim

section Isolated

open MvPolynomial in
/-- The sum of the coordinates minus a constant is not a zero divisor on the union of the axes. -/
theorem axesCoord_add_sub_mem_nonZeroDivisors (c : ℂ) :
    axesCoord 0 + axesCoord 1 - algebraMap ℂ AxesRing c ∈ nonZeroDivisors AxesRing := by
  have hnd (i : Fin 2) : ¬(X i : MvPolynomial (Fin 2) ℂ) ∣ X 0 + X 1 - C c := by
    rintro ⟨q, hq⟩
    have := congrArg (eval (Function.update (fun _ ↦ c + 1) i 0)) hq
    fin_cases i <;> simp [Function.update] at this
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ) ∣ a * (X 0 + X 1 - C c) :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  obtain ⟨b, rfl⟩ := (X_prime.dvd_or_dvd (dvd_of_mul_right_dvd h)).resolve_right (hnd 0)
  obtain h1 := (X_prime.dvd_or_dvd (dvd_of_mul_left_dvd h)).resolve_right (hnd 1)
  have h2 := (X_prime.dvd_or_dvd h1).resolve_left (by simp [X_dvd_X])
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (mul_dvd_mul_left _ h2))

variable {C : Scheme.{0}} {p : C ⟶ Spec (.of ℂ)}

/-- A reduced scheme has no isolated point with an étale chart to the union of the axes. -/
theorem HasAxesChart.not_isOpen_singleton [IsReduced C] [LocallyOfFiniteType p] {x : C}
    (h : HasAxesChart p x) : ¬IsOpen ({x} : Set C) := by
  intro hx
  obtain ⟨W, hW, hxW, hWx⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⟨{x}, hx⟩) rfl
  obtain ⟨y, rfl⟩ : x ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge hxW
  have hy (a : PrimeSpectrum Γ(C, W)) : a = y :=
    hW.fromSpec.isOpenEmbedding.injective (hWx (hW.range_fromSpec.le ⟨a, rfl⟩))
  have hc := HasAxesChart.comap (p := p) hW.fromSpec h
  obtain ⟨f, hf⟩ := Spec.map_surjective (hW.fromSpec ≫ p)
  have hft : f.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1
    (hf ▸ inferInstance)
  let := f.hom.toAlgebra
  have : Algebra.FiniteType ℂ Γ(C, W) := hft
  have : Nontrivial Γ(C, W) := y.nontrivial
  let := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.1
    ⟨fun a b ↦ (hy a).trans (hy b).symm⟩ : IsField Γ(C, W)).toField
  rw [← hf] at hc
  obtain ⟨B, _, _, u, v, q, hu, hv, hq, -⟩ := exists_etale_of_chart (R := Γ(C, W)) hc
  algebraize [u.toRingHom, v.toRingHom]
  have : IsScalarTower ℂ Γ(C, W) B := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : Module.Finite ℂ Γ(C, W) := finite_of_finite_type_of_isJacobsonRing ℂ Γ(C, W)
  have : Module.Finite Γ(C, W) B := Algebra.FormallyUnramified.finite_of_free _ _
  have : Module.Finite ℂ B := .trans Γ(C, W) B
  have : IsArtinianRing B := .of_finite ℂ B
  have : Nontrivial B := PrimeSpectrum.nontrivial ⟨q, hq⟩
  obtain ⟨c, hc⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ
    (v (axesCoord 0 + axesCoord 1))
  have hr : IsSMulRegular B (axesCoord 0 + axesCoord 1 - algebraMap ℂ AxesRing c) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (axesCoord_add_sub_mem_nonZeroDivisors c)
  refine hc (spectrum.mem_resolventSet_iff.2 ?_)
  rw [← neg_sub, IsUnit.neg_iff]
  refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_right.2 fun b hb ↦ hr.right_eq_zero_of_smul ?_)
  rw [Algebra.smul_def, mul_comm]
  refine Eq.trans (congrArg (b * ·) ?_) hb
  change v _ = _
  rw [map_sub, AlgHom.commutes]

end Isolated

section Nodes

variable {X : Scheme.{0}} [IsIntegral X]

/-- A regular local ring of a curve is a valuation ring. -/
theorem valuationRing_stalk (hX : topologicalKrullDim X ≤ 1) (x : X)
    [h : IsRegularLocalRing (X.presheaf.stalk x)] : ValuationRing (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) ≤ 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans_le
      ((X.fromSpecStalk x).isEmbedding.isInducing.topologicalKrullDim_le.trans hX)
  have h := h.spanFinrank_maximalIdeal.trans_le hdim
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 5 1).1
    (by exact_mod_cast h)

variable (f : X ⟶ Spec (.of ℂ))

/-- There is at most one place at a point whose local ring is a valuation ring. -/
theorem subsingleton_placesAt (x : X) [ValuationRing (X.presheaf.stalk x)] :
    (placesAt f x).Subsingleton := by
  let := functionFieldAlgebra f
  have h {v : Place ℂ X.functionField} (hv : v ∈ placesAt f x) (z : X.functionField) :
      z ∈ v.ring ↔ z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    refine ⟨fun hz ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ (hv a).1⟩
    rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) z with h | ⟨a, ha⟩
    · exact h
    · by_cases hu : IsUnit a
      · obtain ⟨u, rfl⟩ := hu
        exact ⟨↑u⁻¹, by rw [map_units_inv, ha, inv_inv]⟩
      · have h1 := (hv a).2 hu
        rw [ha, v.ring.inv_mem_nonunits_iff, or_iff_left (not_not.2 hz)] at h1
        exact h1 ▸ zero_mem _
  exact fun v hv w hw ↦ ClassicalLanglands.CurveBridge.place_ext
    (SetLike.ext fun z ↦ (h hv z).trans (h hw z).symm)

/-- **An integral curve has finitely many nodes.** -/
theorem finite_nodes [NoetherianSpace X] [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    (nodes f).Finite := by
  have : LocallyOfFinitePresentation f := inferInstance
  refine (finite_of_isClosed hX f.smoothLocus.2.isClosed_compl fun h ↦
    h.ge (Set.mem_univ _) f.genericPoint_mem_smoothLocus_of_perfectField).subset fun x hx hsm ↦ ?_
  have : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Opens.ι_preimage_self]
  have := ComplementaryLemmas.isRegularLocalRing_stalk_of_smooth (f.smoothLocus.ι ≫ f) ⟨x, hsm⟩
  have : IsRegularLocalRing (X.presheaf.stalk x) :=
    .of_ringEquiv (f.smoothLocus.stalkIso ⟨x, hsm⟩).commRingCatIsoToRingEquiv
  have := valuationRing_stalk hX x
  have h := Set.encard_le_one_iff_subsingleton.2 (subsingleton_placesAt f x)
  rw [show _ = _ from hx] at h
  exact absurd h (by norm_num)

end Nodes

section Component

variable {C E : Scheme.{0}}

/-- A scheme that is proper over the complex numbers is a Noetherian space. -/
theorem noetherianSpace_of_isProper (p : C ⟶ Spec (.of ℂ)) [IsProper p] : NoetherianSpace C :=
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian C := {}
  inferInstance

variable (i : E ⟶ C)

/-- The points of a component that lie on another component. -/
def specialPoints : Set E := {y | ∃ Z ∈ irreducibleComponents C, Z ≠ Set.range i ∧ i y ∈ Z}

/-- The generic point of a component lies on no other component. -/
theorem genericPoint_notMem_specialPoints [IsIntegral E]
    (hi : Set.range i ∈ irreducibleComponents C) : genericPoint E ∉ specialPoints i := by
  rintro ⟨Z, hZ, hne, hmem⟩
  have h : Set.range i ⊆ Z := by
    rintro _ ⟨y, rfl⟩
    exact ((genericPoint_specializes y).map i.continuous).mem_closed
      (isClosed_of_mem_irreducibleComponents Z hZ) hmem
  exact hne ((hi.2 hZ.1 h).antisymm h)

variable {p : C ⟶ Spec (.of ℂ)} (hp : ∀ x, HasAxesChart p x) [IsClosedImmersion i]

include i hp

/-- A closed subscheme of a nodal curve has dimension at most one. -/
theorem topologicalKrullDim_le_of_isClosedImmersion : topologicalKrullDim E ≤ 1 :=
  i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
    (topologicalKrullDim_le_of_hasAxesChart hp)

variable [IsIntegral E] (hi : Set.range i ∈ irreducibleComponents C)

include hi

/-- The points on other components are closed. -/
theorem isClosed_of_mem_specialPoints {y : E} (hy : y ∈ specialPoints i) : IsClosed {y} :=
  isClosed_singleton_of_krullDim_le (topologicalKrullDim_le_of_isClosedImmersion i hp)
    (genericPoint_spec E) fun h ↦ genericPoint_notMem_specialPoints i hi (h ▸ hy)

variable [IsProper p]

/-- The closed points of a component are its points other than the generic one. -/
theorem isClosed_singleton_iff_of_component (y : E) : IsClosed {y} ↔ y ≠ genericPoint E := by
  refine ⟨?_, isClosed_singleton_of_krullDim_le (topologicalKrullDim_le_of_isClosedImmersion i hp)
    (genericPoint_spec E)⟩
  rintro hy rfl
  have := isReduced_of_hasAxesChart hp
  have := noetherianSpace_of_isProper p
  obtain ⟨U, hU, ⟨x, hx⟩, hUi⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hi
  have h (y : E) : y = genericPoint E := (genericPoint_specializes y).mem_closed hy rfl
  have hU' : U = {x} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hUi hx
    obtain ⟨b, rfl⟩ := hUi hy
    rw [h a, h b]
  exact (hp x).not_isOpen_singleton (hU' ▸ hU)

/-- **There are finitely many points on other components.** -/
theorem finite_specialPoints : (specialPoints i).Finite := by
  have := noetherianSpace_of_isProper p
  have : NoetherianSpace E := i.isClosedEmbedding.isInducing.noetherianSpace
  have h : specialPoints i = ⋃ Z ∈ irreducibleComponents C \ {Set.range i}, i ⁻¹' Z := by
    ext y
    simp [specialPoints, and_assoc]
  have hcl : IsClosed (specialPoints i) := by
    rw [h]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion fun Z hZ ↦
      (isClosed_of_mem_irreducibleComponents Z hZ.1).preimage i.continuous
  exact finite_of_isClosed (topologicalKrullDim_le_of_isClosedImmersion i hp) hcl fun h ↦
    genericPoint_notMem_specialPoints i hi (h ▸ Set.mem_univ _)

omit hi in
/-- **A component has finitely many nodes.** -/
theorem finite_nodes_of_component : (nodes (i ≫ p)).Finite := by
  have := noetherianSpace_of_isProper p
  have : NoetherianSpace E := i.isClosedEmbedding.isInducing.noetherianSpace
  exact finite_nodes _ (topologicalKrullDim_le_of_isClosedImmersion i hp)

end Component

end FurtherNotions.StableMap
