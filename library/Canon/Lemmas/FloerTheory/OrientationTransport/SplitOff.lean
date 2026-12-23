/-
The complement of a split-off strip operator, and the signs of extended borders.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Mathlib.Tactic

/-!
# Split-off operators are stabilisations

If an operator on sections with `d'` coordinates splits off an operator on `d` of them and one
border of the smaller operator, extended by zero, frames the larger one, then the larger operator
is bijective on the sections that vanish along the smaller coordinates.  So it is the smaller
operator stabilised: the border extended frames exactly when the border frames, and extending
keeps relative signs.  In particular the condition of a carried orientation does not depend on
the framing of the smaller operator that is extended.

## Main results

* `FloerTheory.OrientationTransport.existsUnique_complement`: the part split off is invertible.
* `FloerTheory.OrientationTransport.isFraming_extendBorder_iff`: framings of the two operators.
* `FloerTheory.OrientationTransport.relSign_extendBorder`: their relative signs.
* `FloerTheory.OrientationTransport.sign_extendBorder`: the sign of one extended framing gives
  that of every other.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FarFloer.Signs
open FarFloer.ContactIndependence (extendCoord restrictCoord extendBorder IsSplitOff)
open FloerAnalysis.Orientation (sectionSubmodule targetSubmodule)

noncomputable section

namespace FloerTheory.OrientationTransport

variable {d d' : ℕ} (e : Fin d ↪ Fin d')

/-- Extension by zero along the embedding, as a continuous linear map. -/
def extendLinear : (Fin d → ℂ) →L[ℝ] (Fin d' → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := extendCoord e
      map_add' := fun v w => funext fun k => by
        by_cases h : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := h
          simp [extendCoord, e.injective.extend_apply]
        · simp [extendCoord, Function.extend_apply' _ _ _ h]
      map_smul' := fun c v => funext fun k => by
        by_cases h : ∃ i, e i = k
        · obtain ⟨i, rfl⟩ := h
          simp [extendCoord, e.injective.extend_apply]
        · simp [extendCoord, Function.extend_apply' _ _ _ h] }

/-- The coordinates along the embedding, as a continuous linear map. -/
def restrictLinear : (Fin d' → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)

/-- Extension by zero of sections. -/
def extendSection : (ℝ × ℝ → Fin d → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d' → ℂ) :=
  (extendLinear e).toLinearMap.compLeft (ℝ × ℝ)

/-- The coordinates along the embedding of sections. -/
def restrictSection : (ℝ × ℝ → Fin d' → ℂ) →ₗ[ℝ] (ℝ × ℝ → Fin d → ℂ) :=
  (restrictLinear e).toLinearMap.compLeft (ℝ × ℝ)

theorem extendSection_apply (ξ : ℝ × ℝ → Fin d → ℂ) :
    extendSection e ξ = extendCoord e ∘ ξ := rfl

theorem restrictSection_apply (ξ : ℝ × ℝ → Fin d' → ℂ) :
    restrictSection e ξ = restrictCoord e ∘ ξ := rfl

theorem restrictSection_extendSection (ξ : ℝ × ℝ → Fin d → ℂ) :
    restrictSection e (extendSection e ξ) = ξ :=
  funext fun p => funext fun i => e.injective.extend_apply (ξ p) (0 : Fin d' → ℂ) i

theorem extendCoord_mem_realVectors {v : Fin d → ℂ} (hv : v ∈ realVectors d) :
    extendCoord e v ∈ realVectors d' := fun k => by
  by_cases h : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := h
    rw [show extendCoord e v (e i) = v i from e.injective.extend_apply v _ i]
    exact hv i
  · rw [show extendCoord e v k = 0 from Function.extend_apply' v _ k h]
    exact Complex.zero_im

theorem extendSection_mem_sections {ξ : ℝ × ℝ → Fin d → ℂ} (h : ξ ∈ stripSections d) :
    extendSection e ξ ∈ stripSections d' :=
  comp_mem_stripSections (extendLinear e) (fun _ => extendCoord_mem_realVectors e) h

theorem restrictSection_mem_sections {ξ : ℝ × ℝ → Fin d' → ℂ} (h : ξ ∈ stripSections d') :
    restrictSection e ξ ∈ stripSections d :=
  comp_mem_stripSections (restrictLinear e) (fun _ hv i => hv (e i)) h

theorem extendSection_mem_targets {f : ℝ × ℝ → Fin d → ℂ} (h : f ∈ stripTargets d) :
    extendSection e f ∈ stripTargets d' :=
  comp_mem_stripTargets (extendLinear e) h

theorem restrictSection_mem_targets {f : ℝ × ℝ → Fin d' → ℂ} (h : f ∈ stripTargets d') :
    restrictSection e f ∈ stripTargets d :=
  comp_mem_stripTargets (restrictLinear e) h

theorem comp_restrictSection_mem_forms {l : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hl : l ∈ stripForms d) :
    (fun u => l (restrictSection e u)) ∈ stripForms d' := by
  obtain ⟨p, ℓ, hp, rfl⟩ := hl
  exact ⟨p, ℓ.comp (restrictLinear e), hp, rfl⟩

theorem extendBorder_eq_carryBorder (b : StripBorder d) :
    extendBorder e b = carryBorder (extendSection e) (restrictSection e) b := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  rfl

variable {e}
variable {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
  {D' : (ℝ × ℝ → Fin d' → ℂ) → ℝ × ℝ → Fin d' → ℂ}

/-- The operator that is split off is linear, as the larger one is. -/
theorem isLinearMap_of_isSplitOff (h : IsSplitOff e D D')
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d' => D' u) :
    IsLinearMap ℝ fun u : sectionSubmodule d => D u := by
  have key : ∀ ξ ∈ stripSections d, restrictSection e (D' (extendSection e ξ)) = D ξ :=
    fun ξ hξ => by
      rw [show D' (extendSection e ξ) = extendSection e (D ξ) from h.1 ξ hξ,
        restrictSection_extendSection]
  refine ⟨fun u v => ?_, fun c u => ?_⟩
  · show D ((u : ℝ × ℝ → Fin d → ℂ) + (v : ℝ × ℝ → Fin d → ℂ)) =
      D (u : ℝ × ℝ → Fin d → ℂ) + D (v : ℝ × ℝ → Fin d → ℂ)
    rw [← key _ ((sectionSubmodule d).add_mem u.2 v.2), ← key _ u.2, ← key _ v.2, map_add,
      show D' (extendSection e u + extendSection e v) =
          D' (extendSection e u) + D' (extendSection e v) from
        hlin.map_add ⟨_, extendSection_mem_sections e u.2⟩ ⟨_, extendSection_mem_sections e v.2⟩,
      map_add]
  · show D (c • (u : ℝ × ℝ → Fin d → ℂ)) = c • D (u : ℝ × ℝ → Fin d → ℂ)
    rw [← key _ ((sectionSubmodule d).smul_mem c u.2), ← key _ u.2, map_smul,
      show D' (c • extendSection e u) = c • D' (extendSection e u) from
        hlin.map_smul c ⟨_, extendSection_mem_sections e u.2⟩,
      map_smul]

/-- **The part split off is invertible.**  If an extended border frames the larger operator, this
operator carries the sections that vanish along the embedding bijectively to the right-hand
sides that vanish there. -/
theorem existsUnique_complement (h : IsSplitOff e D D')
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d' => D' u) {b : StripBorder d}
    (hb : (extendBorder e b).IsFraming D' (stripSections d') (stripTargets d') (stripForms d'))
    {g : ℝ × ℝ → Fin d' → ℂ} (hg : g ∈ stripTargets d') (hg0 : restrictSection e g = 0) :
    ∃! w, w ∈ stripSections d' ∧ restrictSection e w = 0 ∧ D' w = g := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨-, -, -, hsmul, hsol⟩ := hb
  have hD'0 : D' 0 = 0 := hlin.map_zero
  have hD0 : D 0 = 0 := (isLinearMap_of_isSplitOff h hlin).map_zero
  have hQ0 : Q (restrictSection e 0) = 0 := by
    have h0 := hsmul 0 0 (sectionSubmodule d').zero_mem
    rwa [zero_smul, zero_smul] at h0
  rw [map_zero] at hQ0
  obtain ⟨⟨w, v⟩, ⟨hw, hwe⟩, huniq⟩ := hsol g hg 0
  have e1 : D' w + ∑ k, v k • extendSection e (ψ k) = g := congrArg Prod.fst hwe
  have e2 : Q (restrictSection e w) + M.mulVec v = 0 := congrArg Prod.snd hwe
  have hrw : restrictSection e w ∈ stripSections d := restrictSection_mem_sections e hw
  -- the part of the solution along the embedding solves the equation for zero
  have hres : D (restrictSection e w) + ∑ k, v k • ψ k = 0 := by
    have := congrArg (restrictSection e) e1
    rwa [map_add, map_sum, hg0, show restrictSection e (D' w) = D (restrictSection e w) from
      h.2.1 w hw, Finset.sum_congr rfl fun k _ => by
        rw [map_smul, restrictSection_extendSection]] at this
  obtain ⟨z, -, hzu⟩ := hsol 0 (targetSubmodule d').zero_mem 0
  have hzero : ((extendSection e (restrictSection e w), v) :
      (ℝ × ℝ → Fin d' → ℂ) × (Fin m → ℝ)) = (0, 0) := by
    refine (hzu _ ⟨extendSection_mem_sections e hrw, Prod.ext ?_ ?_⟩).trans
      (hzu (0, 0) ⟨(sectionSubmodule d').zero_mem, Prod.ext ?_ ?_⟩).symm
    · show D' (extendSection e (restrictSection e w)) + ∑ k, v k • extendSection e (ψ k) = 0
      rw [show D' (extendSection e (restrictSection e w)) =
          extendSection e (D (restrictSection e w)) from h.1 _ hrw,
        ← Finset.sum_congr rfl fun k _ => map_smul (extendSection e) (v k) (ψ k), ← map_sum,
        ← map_add, hres, map_zero]
    · show Q (restrictSection e (extendSection e (restrictSection e w))) + M.mulVec v = 0
      rw [restrictSection_extendSection, e2]
    · show D' 0 + ∑ k, (0 : Fin m → ℝ) k • extendSection e (ψ k) = 0
      simp [hD'0]
    · show Q (restrictSection e 0) + M.mulVec (0 : Fin m → ℝ) = 0
      rw [map_zero, hQ0, Matrix.mulVec_zero, add_zero]
  obtain ⟨hw0, hv⟩ := Prod.ext_iff.1 hzero
  obtain rfl : v = (0 : Fin m → ℝ) := hv
  have hrw0 : restrictSection e w = 0 := by
    have := congrArg (restrictSection e) (show extendSection e (restrictSection e w) = 0 from hw0)
    rwa [restrictSection_extendSection, map_zero] at this
  have hDw : D' w = g := by
    refine Eq.trans ?_ e1
    refine (add_zero _).symm.trans (congrArg (D' w + ·) ?_)
    exact (Finset.sum_eq_zero fun k _ => zero_smul ℝ (extendSection e (ψ k))).symm
  refine ⟨w, ⟨hw, hrw0, hDw⟩, fun w' ⟨hw', hr', hd'⟩ => ?_⟩
  exact (Prod.ext_iff.1 (huniq (w', 0) ⟨hw', Prod.ext
    (by
      show D' w' + ∑ k, (0 : Fin m → ℝ) k • extendSection e (ψ k) = g
      simp [hd'])
    (by
      show Q (restrictSection e w') + M.mulVec (0 : Fin m → ℝ) = 0
      rw [hr', hQ0, Matrix.mulVec_zero, add_zero])⟩)).1

/-- **A split-off operator with an extended framing is a stabilisation** of the operator split
off. -/
theorem isStabilisedMap_of_isSplitOff (h : IsSplitOff e D D')
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d' => D' u) {b : StripBorder d}
    (hb : (extendBorder e b).IsFraming D' (stripSections d') (stripTargets d') (stripForms d')) :
    IsStabilisedMap D D' (sectionSubmodule d) (targetSubmodule d) (sectionSubmodule d')
      (targetSubmodule d') (extendSection e) (restrictSection e) (extendSection e)
      (restrictSection e) where
  isLinearMap := hlin
  incl_mem _ hu := extendSection_mem_sections e hu
  proj_mem _ hu := restrictSection_mem_sections e hu
  inclTarget_mem _ hf := extendSection_mem_targets e hf
  projTarget_mem _ hf := restrictSection_mem_targets e hf
  proj_incl u _ := restrictSection_extendSection e u
  projTarget_incl f _ := restrictSection_extendSection e f
  map_incl u hu := h.1 u hu
  projTarget_map u hu := h.2.1 u hu
  complement _ hf hf0 := existsUnique_complement h hlin hb hf hf0

/-- Once one extended border frames the larger operator, exactly the framings of the smaller one
do. -/
theorem isFraming_extendBorder_iff (h : IsSplitOff e D D')
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d' => D' u) {b : StripBorder d}
    (hb : (extendBorder e b).IsFraming D' (stripSections d') (stripTargets d') (stripForms d'))
    (c : StripBorder d) :
    (extendBorder e c).IsFraming D' (stripSections d') (stripTargets d') (stripForms d') ↔
      c.IsFraming D (stripSections d) (stripTargets d) (stripForms d) := by
  constructor
  · intro hc
    obtain ⟨m, n, ψ, Q, M⟩ := c
    obtain ⟨hψ, hQ, hadd, hsmul, hsol⟩ := hc
    refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => ?_, fun r u hu => ?_, fun f hf y => ?_⟩
    · have := restrictSection_mem_targets (f := extendSection e (ψ j)) e (hψ j)
      rwa [restrictSection_extendSection] at this
    · obtain ⟨p, ℓ, hp, hℓ⟩ := hQ i
      refine ⟨p, ℓ.comp (extendLinear e), hp, funext fun u => ?_⟩
      have h1 : Q (restrictSection e (extendSection e u)) i = ℓ (extendSection e u p) :=
        congrFun hℓ (extendSection e u)
      rwa [restrictSection_extendSection] at h1
    · have h1 : Q (restrictSection e (extendSection e u + extendSection e v)) =
          Q (restrictSection e (extendSection e u)) + Q (restrictSection e (extendSection e v)) :=
        hadd _ (extendSection_mem_sections e hu) _ (extendSection_mem_sections e hv)
      rwa [← map_add, restrictSection_extendSection, restrictSection_extendSection,
        restrictSection_extendSection] at h1
    · have h1 : Q (restrictSection e (r • extendSection e u)) =
          r • Q (restrictSection e (extendSection e u)) :=
        hsmul r _ (extendSection_mem_sections e hu)
      rwa [← map_smul, restrictSection_extendSection, restrictSection_extendSection] at h1
    · obtain ⟨⟨w, v⟩, ⟨hw, hwe⟩, huniq⟩ := hsol _ (extendSection_mem_targets e hf) y
      have e1 : D' w + ∑ k, v k • extendSection e (ψ k) = extendSection e f :=
        congrArg Prod.fst hwe
      refine ⟨(restrictSection e w, v), ⟨restrictSection_mem_sections e hw, Prod.ext ?_ ?_⟩,
        fun x ⟨hx, hxe⟩ => ?_⟩
      · show D (restrictSection e w) + ∑ k, v k • ψ k = f
        have := congrArg (restrictSection e) e1
        rwa [map_add, map_sum, restrictSection_extendSection,
          show restrictSection e (D' w) = D (restrictSection e w) from h.2.1 w hw,
          Finset.sum_congr rfl fun k _ => by
            rw [map_smul, restrictSection_extendSection]] at this
      · exact (congrArg Prod.snd hwe : _)
      · have h1 : D x.1 + ∑ k, x.2 k • ψ k = f := congrArg Prod.fst hxe
        have h2 := huniq (extendSection e x.1, x.2) ⟨extendSection_mem_sections e hx, Prod.ext
          (by
            show D' (extendSection e x.1) + ∑ k, x.2 k • extendSection e (ψ k) = _
            rw [show D' (extendSection e x.1) = extendSection e (D x.1) from h.1 _ hx, ← h1,
              map_add, map_sum]
            simp only [map_smul])
          (by
            show Q (restrictSection e (extendSection e x.1)) + M.mulVec x.2 = y
            rw [restrictSection_extendSection]
            exact congrArg Prod.snd hxe)⟩
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
        refine Prod.ext ?_ h4
        rw [← restrictSection_extendSection e x.1]
        exact congrArg (restrictSection e) h3
  · intro hc
    rw [extendBorder_eq_carryBorder]
    exact (isStabilisedMap_of_isSplitOff h hlin hb).isFraming_transport
      (fun _ => comp_restrictSection_mem_forms e) hc

/-- **Extending by zero keeps relative signs**: the part split off adds no sign. -/
theorem relSign_extendBorder (h : IsSplitOff e D D')
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d' => D' u) {b c : StripBorder d}
    (hb : (extendBorder e b).IsFraming D' (stripSections d') (stripTargets d') (stripForms d'))
    (hc : c.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    relSign D' (stripSections d') (stripTargets d') (stripForms d')
        (extendBorder e b) (extendBorder e c) =
      relSign D (stripSections d) (stripTargets d) (stripForms d) b c := by
  rw [extendBorder_eq_carryBorder, extendBorder_eq_carryBorder]
  exact (isStabilisedMap_of_isSplitOff h hlin hb).relSign_transport
    (fun _ => comp_restrictSection_mem_forms e) (isLinearMap_of_isSplitOff h hlin)
    ((isFraming_extendBorder_iff h hlin hb b).1 hb) hc

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα' Tβ' : Set X'}

/-- The sign of one extended framing gives that of every other: they differ by the relative sign
of the framings of the operator split off. -/
theorem sign_extendBorder (o' : CoherentOrientation 𝒥' Tα' Tβ') {x y : ↥(Tα' ∩ Tβ')}
    (φ' : WhitneyClass Tα' Tβ' (x : X') y) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} (hJ' : J' ∈ 𝒥') {r : StripRep d X}
    {r' : StripRep d' X'} (hr' : r'.IsOver φ') (h : IsSplitOff e (r.operator J) (r'.operator J'))
    {b c : StripBorder d}
    (hb : (extendBorder e b).IsFraming (r'.operator J') (stripSections d') (stripTargets d')
      (stripForms d'))
    (hc : c.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ' J' r' (extendBorder e c) =
      o'.sign φ' J' r' (extendBorder e b) *
        relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) b c := by
  have hlin := FloerAnalysis.Orientation.isLinearMap_operator r' J'
  rw [← relSign_extendBorder h hlin hb hc]
  exact o'.sign_mul_relSign φ' J' r' _ _ hJ' hr' hb
    ((isFraming_extendBorder_iff h hlin hb c).2 hc)

end FloerTheory.OrientationTransport

end
