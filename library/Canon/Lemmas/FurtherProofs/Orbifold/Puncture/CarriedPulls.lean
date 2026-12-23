/-
Equivalent connections over punctured four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.CarriedSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExtendedMaps

/-!
# Equivalent connections over punctured four-orbifolds

Connections on isomorphic bundles over a four-orbifold are equivalent if and only if they are so
without the points where the orbifold is a cone, as the isomorphisms extend over these points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.areCarried_pull_iff`
-/

open scoped Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M}
  {T₁ T₂ : MetricFrame I M 4} {T₁' T₂' : MetricFrame I M' 4} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {F₁' : QuaternionBundle T₁'} {F₂' : QuaternionBundle T₂'}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W₂' : F₂'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε} {W₂ : F₂.Ends N ε}
  (p₁ : Puncture W₁' W₁ j q K) (p₂ : Puncture W₂' W₂ j q K)
  (hW : ∀ k, (W₁.endAt k).map = (W₂.endAt k).map)
  (hW' : ∀ k, (W₁'.endAt k).map = (W₂'.endAt k).map)
include hW hW'

/-- On the old ends the slices of an isomorphism are the same without the points. -/
private theorem slice_eq {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M' → FormSpace}
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → FormSpace}
    (hU : F₁'.IsBundleMap F₂' (.refl M') U (fun _ => 1) b)
    (hV : F₁.IsBundleMap F₂ (.refl M) V (fun _ => 1) c)
    (h : ∀ y, (lift y : Cover I M') ∈ regular →
      V (j y) = (p₁.turn y).symm.trans ((U y).trans (p₂.turn y))) {k : κ} {t : ℝ}
    (ht : 0 < ε k * t) : (fun y => V ((W₁.endAt k).map (t, y))) =
      fun y => U ((W₁'.endAt (.inl k)).map (t, y)) := by
  let e₁ : F₁'.EndAt (N k) (ε k) := W₁'.endAt (.inl k)
  let e₂ : F₂'.EndAt (N k) (ε k) := W₂'.endAt (.inl k)
  obtain ⟨a, ha⟩ := (W₁.endAt k).slice_mem_automorphisms (W₁.sign_mul_self k) (hW k) hV ht
  obtain ⟨a', ha'⟩ :=
    e₁.slice_mem_automorphisms (e₂ := e₂) (W₁.sign_mul_self k) (hW' (.inl k)) hU ht
  refine ha.ext_of_regular ha' fun w hw => ?_
  have h1 : j (e₁.map (t, proj w)) = (W₁.endAt k).map (t, proj w) := p₁.apply_inl k _ ht
  have h2 : j (e₁.map (t, proj w)) ∉ K := fun h2 => by
    have h3 := p₁.time_nonpos h2
    rw [h1] at h3
    have h4 : W₁.time ((W₁.endAt k).map (t, proj w)) = ε k * t :=
      W₁.isEndSystem.apply_map k _ (((W₁.endAt k).mem_source_map (t, proj w)).2 ht)
    exact h3.not_gt (ht.trans_eq h4.symm)
  have h3 := h _ ((e₁.isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff
    ((e₁.mem_source_map (t, proj w)).2 ht)).2 ⟨trivial, lift_mem_regular_iff.2 hw⟩)
  rw [h1, (p₁.eq_of_notMem h2).1, (p₂.eq_of_notMem h2).1] at h3
  exact h3

omit [J.Boundaryless] hW hW' in
/-- **Isomorphisms which carry a connection to a connection** are isomorphisms without the points.
-/
private theorem exists_isBundleMap_pull [T2Space M'] (hT' : T₁'.IsIdentification T₂' (.refl M'))
    {A₁ A₂ : M → FormSpace} (hA₁ : F₁.IsConnection A₁) (hA₂ : F₂.IsConnection A₂)
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M → FormSpace}
    (hV : F₁.IsBundleMap F₂ (.refl M) V (fun _ => 1) c)
    (h : ∀ x, A₁ x = formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A₂ x) + c x) :
    ∃ U b, F₁'.IsBundleMap F₂' (.refl M') U (fun _ => 1) b ∧
      (∀ y, p₁.pull A₁ y = formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p₂.pull A₂ y) + b y) ∧
        ∀ y, (lift y : Cover I M') ∈ regular →
          V (j y) = (p₁.turn y).symm.trans ((U y).trans (p₂.turn y)) := by
  have h1 := p₁.isBundleMap.trans (hV.trans (p₂.isBundleMap.symm p₂.isPositive))
  have h2 (y : M') : y ∈ j.source := p₁.source_eq ▸ mem_univ y
  have h3 : (OpenPartialHomeomorph.refl M').restrOpen ∅ᶜ finite_empty.isClosed.isOpen_compl ≈
      j.trans ((OpenPartialHomeomorph.refl M).trans j.symm) := by
    refine ⟨?_, fun y _ => (p₁.symm_apply_apply y).symm⟩
    ext y
    simp [p₁.source_eq]
  obtain ⟨U, b, hU, hb, hVU⟩ := (h1.of_eqOnSource h3).exists_isBundleMap_of_finite
    (by norm_num) hT' finite_empty (p₂.isConnection_pull hA₂) (p₁.isConnection_pull hA₁)
      fun y _ => by
        have h4 : formMap (p₂.matrix y)⁻¹ (p₂.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (formMap (p₂.matrix y)
            ((p₂.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A₂ (j y))) = A₂ (j y) := by
          rw [formMap_formMap, Matrix.nonsing_inv_mul _
            (p₂.isBundleMap.det_pos p₂.isPositive (h2 y)).ne'.isUnit]
          simp
        have h5 (a : FormSpace) : formMap (p₁.matrix y * (1 * (p₂.matrix y)⁻¹))
            (((p₁.turn y).trans ((V (j y)).trans (p₂.turn y).symm)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
              formMap (p₁.matrix y) ((p₁.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
                (formMap 1 ((V (j y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
                  (formMap (p₂.matrix y)⁻¹ (p₂.turn y : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a)) := by
          rw [formMap_formMap, formMap_formMap, mul_assoc]
          rfl
        simp only [OpenPartialHomeomorph.refl_apply, id_eq, p₁.symm_apply_apply, h5]
        rw [pull, map_add, h4, pull, h]
        simp only [map_add, map_neg]
        abel
  refine ⟨U, b, hU, fun y => (hb y).symm, fun y hy => ?_⟩
  have h4 := hVU y (notMem_empty y) hy
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, p₁.symm_apply_apply] at h4
  rw [h4]
  ext : 1
  simp

/-- **Equivalent connections** are equivalent without the points, and conversely. -/
theorem areCarried_pull_iff [T2Space M] [T2Space M'] [Finite ι]
    (hT : T₁.IsIdentification T₂ (.refl M)) (hT' : T₁'.IsIdentification T₂' (.refl M'))
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {A₁ A₂ : M → FormSpace}
    (hA₁ : F₁.IsConnection A₁) (hA₂ : F₂.IsConnection A₂) :
    W₁'.AreCarried W₂' (outerGroups N₀ G) (p₁.pull A₁) (p₂.pull A₂) ↔
      W₁.AreCarried W₂ G A₁ A₂ := by
  constructor
  · rintro ⟨U, b, hU, ⟨R, hR⟩, h⟩
    obtain ⟨V, c, hV, hc, hVU⟩ :=
      p₂.exists_isBundleMap_of_carry p₁ hT hA₂ hA₁ hU fun y => (h y).symm
    refine ⟨V, c, hV, ⟨max R 0, fun k t ht => ⟨fun y => by rw [hW], ?_⟩⟩, fun x => (hc x).symm⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
    rw [slice_eq p₁ p₂ hW hW' hU hV hVU h2]
    exact (hR (.inl k) t h1).2
  · rintro ⟨V, c, hV, ⟨R, hR⟩, h⟩
    obtain ⟨U, b, hU, hb, hVU⟩ := exists_isBundleMap_pull p₁ p₂ hT' hA₁ hA₂ hV h
    refine ⟨U, b, hU, ⟨max R 0, fun k t ht => ⟨fun y => by rw [hW'], ?_⟩⟩, hb⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
    obtain k | i := k
    · have h3 := (hR k t h1).2
      rw [slice_eq p₁ p₂ hW hW' hU hV hVU h2] at h3
      exact h3
    · exact (W₁'.endAt (.inr i)).slice_mem_automorphisms (W₁'.sign_mul_self (.inr i)) (hW' _) hU h2

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
