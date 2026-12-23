/-
Isomorphisms of bundles without the points of a punctured four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Isomorphic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RemovablePoint
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families

/-!
# Isomorphisms of bundles without the points

Two bundles over a four-orbifold may become the same bundle without finitely many points.  An
isomorphism there which carries a connection of the first to a connection of the second is one of
the bundles over the whole orbifold.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isBundleMap_of_eq`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isBundleMap_of_carry`: extensions
  over the points.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.areIsomorphicAlong`: isomorphisms which
  are gauge transformations far out.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M' M}

/-- **Isomorphisms without finitely many points** which carry a connection to a connection extend
over the points.  Both bundles are isomorphic to the bundle `F'` without the points. -/
theorem IsBundleMap.exists_isBundleMap_of_eq {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
    {S : Set M} {U U₁ : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B B₁ : M' → Matrix (Fin 4) (Fin 4) ℝ}
    {b b₁ : M' → FormSpace} {A A₁ : M → FormSpace} (h : F'.IsBundleMap F j U B b)
    (h₁ : F'.IsBundleMap F₁ j U₁ B₁ b₁) (hjs : j.source = univ) (hjt : j.target = Sᶜ)
    (hS : S.Finite) (hj : T'.IsPositive T₁ j) (hT : T₁.IsIdentification T (.refl M))
    (hA : F.IsConnection A) (hA₁ : F₁.IsConnection A₁)
    (hAA : ∀ y, formMap (B y) (U y).symm (A (j y)) + b y =
      formMap (B₁ y) (U₁ y).symm (A₁ (j y)) + b₁ y) :
    ∃ V c, F₁.IsBundleMap F (.refl M) V (fun _ => 1) c ∧
      (∀ x, formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + c x = A₁ x) ∧
        ∀ y, (lift y : Cover I M') ∈ regular → V (j y) = (U₁ y).symm.trans (U y) := by
  have hx (y : M') : y ∈ j.source := hjs ▸ mem_univ y
  have h1 := (h₁.symm hj).trans h
  have h3 : (OpenPartialHomeomorph.refl M).restrOpen Sᶜ hS.isClosed.isOpen_compl ≈
      j.symm.trans j := by
    refine ⟨?_, fun x hx => (j.right_inv (hjt.superset hx.2)).symm⟩
    ext x
    simp [hjs, hjt]
  obtain ⟨V, c, hV, hc, hVU⟩ := (h1.of_eqOnSource h3).exists_isBundleMap_of_finite
    (by norm_num) hT hS hA hA₁ fun x hxS => by
      obtain ⟨y, rfl⟩ : ∃ y, j y = x := ⟨j.symm x, j.right_inv (hjt.superset hxS)⟩
      have h5 : formMap (B₁ y)⁻¹ (U₁ y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
          (formMap (B₁ y) ((U₁ y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A₁ (j y))) = A₁ (j y) := by
        rw [formMap_formMap, Matrix.nonsing_inv_mul _ (h₁.det_pos hj (hx y)).ne'.isUnit]
        simp
      rw [← h5, eq_sub_of_add_eq (hAA y).symm]
      simp only [j.left_inv (hx y), map_add, map_sub, formMap_formMap]
      have h6 (a s b : FormSpace) : a + (-s + b) = a + b - s := by abel
      exact h6 _ _ _
  refine ⟨V, c, hV, hc, fun y hy => ?_⟩
  obtain ⟨e, R, C, d, he⟩ := h.exists_lift (hx y)
  rw [hVU _ (hjt.subset (j.map_source (hx y)))
    (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2 hy), j.left_inv (hx y)]

namespace Ends.Puncture

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} [Finite ι] {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W : F.Ends N ε} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
include p

/-- **Isomorphisms without the points** which carry a connection to a connection extend over the
points. -/
theorem exists_isBundleMap_of_carry {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁}
    {W₁ : F₁.Ends N ε} {T₁' : MetricFrame I M' 4} {F₁' : QuaternionBundle T₁'}
    {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} (p₁ : Puncture W₁' W₁ j q K)
    (hT : T₁.IsIdentification T (.refl M)) {A A₁ : M → FormSpace} (hA : F.IsConnection A)
    (hA₁ : F₁.IsConnection A₁) {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M' → FormSpace}
    (hU : F₁'.IsBundleMap F' (.refl M') U (fun _ => 1) b)
    (h : ∀ y, formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p.pull A y) + b y = p₁.pull A₁ y) :
    ∃ V c, F₁.IsBundleMap F (.refl M) V (fun _ => 1) c ∧
      (∀ x, formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + c x = A₁ x) ∧
        ∀ y, (lift y : Cover I M') ∈ regular →
          V (j y) = (p₁.turn y).symm.trans ((U y).trans (p.turn y)) := by
  have h1 := hU.trans p.isBundleMap
  rw [OpenPartialHomeomorph.refl_trans] at h1
  refine h1.exists_isBundleMap_of_eq p₁.isBundleMap p.source_eq p.target_eq (finite_range q)
    p₁.isPositive hT hA hA₁ fun y => Eq.trans ?_ (h y)
  rw [pull, map_add, formMap_formMap, add_right_comm, add_assoc]
  rfl

omit [I.Boundaryless] [T2Space M] [Finite ι] in
/-- Points which are far out are so without the points. -/
theorem le_time {r : ℝ} (hr : 0 < r) {y : M'} (hy : r ≤ W.time (j y)) : r ≤ W'.time y := by
  have h1 := p.max_time_eq (y := y) fun h => (hr.trans_le hy).not_ge (p.time_nonpos h)
  rw [max_eq_right (hr.trans_le hy).le] at h1
  exact (le_max_iff.1 (hy.trans_eq h1.symm)).resolve_left hr.not_ge

variable {T₁ T₂ : MetricFrame I M 4} {T₁' T₂' : MetricFrame I M' 4} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {F₁' : QuaternionBundle T₁'} {F₂' : QuaternionBundle T₂'}
  {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {W₂' : F₂'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W₁ : F₁.Ends N ε} {W₂ : F₂.Ends N ε}

/-- **Isomorphisms without the points** which carry a connection to a connection and are gauge
transformations far out. -/
theorem areIsomorphicAlong (p₁ : Puncture W₁' W₁ j q K) (p₂ : Puncture W₂' W₂ j q K)
    (hT : T₁.IsIdentification T₂ (.refl M)) {A₁ A₂ : M → FormSpace}
    (hA₁ : F₁.IsConnection A₁) (hA₂ : F₂.IsConnection A₂) {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M' → FormSpace} {g : M' → ℍ[ℝ]} (hU : F₁'.IsBundleMap F₂' (.refl M') U (fun _ => 1) b)
    {r : ℝ} (hr : 0 < r) (hg : ∀ᶠ y in 𝓝ˢ {y | r ≤ W'.time y},
      (F'.IsSmoothAt g y ∧ ‖g y‖ = 1) ∧ ∀ q, U y q = (g y)⁻¹ * q * g y)
    (h : ∀ y, formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p₂.pull A₂ y) + b y = p₁.pull A₁ y) :
    F.AreIsomorphicAlong {x | r ≤ W.time x} F₁ F₂ := by
  obtain ⟨V, c, hV, -, hVU⟩ := p₂.exists_isBundleMap_of_carry p₁ hT hA₂ hA₁ hU h
  obtain ⟨O, hO, hrO, hOg⟩ := eventually_nhdsSet_iff_exists.1 hg
  set O₂ := j.target ∩ j.symm ⁻¹' O ∩ Kᶜ
  have hO₂ : IsOpen O₂ := (j.isOpen_inter_preimage_symm hO).inter p.isClosed.isOpen_compl
  have h1 := ((p₁.isBundleMap.symm p₁.isPositive).trans (hU.trans p₂.isBundleMap)).restrOpen hO₂
  have h2 {x : M} (hx : x ∈ O₂) : j (j.symm x) = x := j.right_inv hx.1.1
  have h3 {x : M} (hx : x ∈ O₂) := p₁.eq_of_notMem (y := j.symm x) ((h2 hx).symm ▸ hx.2)
  have h4 {x : M} (hx : x ∈ O₂) := p₂.eq_of_notMem (y := j.symm x) ((h2 hx).symm ▸ hx.2)
  classical
  let Ψ (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ O₂ then U (j.symm x) else V x
  have h5 {x : M} (hx : x ∈ O₂) : (p₁.turn (j.symm x)).symm.trans
      ((U (j.symm x)).trans (p₂.turn (j.symm x))) = U (j.symm x) := by
    rw [(h3 hx).1, (h4 hx).1]
    rfl
  obtain ⟨a, ha⟩ := exists_isBundleMap_of_forall_regular (F := F₁) (G := F₂) (j := .refl M) (U := Ψ)
    (fun x p q => by
      by_cases hx : x ∈ O₂
      · simp only [Ψ, if_pos hx, hU.map_mul]
      · simp only [Ψ, if_neg hx, hV.map_mul]) fun x _ => by
      by_cases hx : x ∈ O₂
      · refine ⟨_, _, _, _, h1, ⟨by simp [p.source_eq, hx.1.1], hx⟩, ?_, ?_, fun y hy => ?_⟩
        · simp [(h3 hx).2.1, (h4 hx).2.1]
        · exact (if_pos hx).trans (h5 hx).symm
        · exact ⟨mem_univ y, (h2 hy.2).symm, fun _ => (if_pos hy.2).trans (h5 hy.2).symm⟩
      · refine ⟨_, _, _, _, hV, mem_univ x, rfl, if_neg hx, fun y _ => ⟨mem_univ y, rfl,
          fun hy => ?_⟩⟩
        by_cases hy' : y ∈ O₂
        · obtain ⟨e, R, C, d, he⟩ := p.isBundleMap.exists_lift (j.map_target hy'.1.1)
          have h6 := hVU (j.symm y) <| (he.mem_regular_iff he.lift_mem_source).1 <| by
            rwa [he.apply_lift, h2 hy']
          rw [h2 hy', h5 hy'] at h6
          exact (if_pos hy').trans h6.symm
        · exact if_neg hy'
  have hrO₂ : {x | r ≤ W.time x} ⊆ O₂ := fun x hx => by
    have h6 : x ∉ K := fun h => (hr.trans_le hx).not_ge (p.time_nonpos h)
    have h7 : j (j.symm x) = x := j.right_inv (p.mem_target h6)
    exact ⟨⟨p.mem_target h6, hrO (p.le_time hr (h7.symm ▸ hx))⟩, h6⟩
  refine ⟨Ψ, a, g ∘ j.symm, ha, ?_⟩
  filter_upwards [hO₂.mem_nhdsSet.2 hrO₂] with x hx
  obtain ⟨⟨h6, h7⟩, h8⟩ := hOg _ hx.1.2
  exact ⟨⟨(p.isIdentification.symm.isSmoothAt_comp_iff ⟨hx.2, hx.1.1⟩).2 h6, h7⟩, fun q =>
    (show Ψ x = U (j.symm x) from if_pos hx) ▸ h8 q⟩

end Ends.Puncture

end FurtherProofs.Orbifold.QuaternionBundle
