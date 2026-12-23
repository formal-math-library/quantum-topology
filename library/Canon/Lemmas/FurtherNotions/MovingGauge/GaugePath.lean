/-
Gauge transformations which depend on the time and translations in time as moves of sections.
-/
import Canon.Lemmas.FurtherNotions.MovingGauge.Moves
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedBorders

/-!
# Gauge transformations and translations

Paths of gauge transformations over an open part `V` of the sphere and translations in time are
moves of the sections over `ℝ × V`.

## Main definitions

* `FurtherNotions.MovingGauge.IsGaugePath`: paths of gauge transformations.
* `FurtherNotions.MovingGauge.IsGaugePath.move`: their moves.
* `FurtherNotions.MovingGauge.shiftMove`: translations in time.
-/

open scoped Quaternion Topology NNReal ContDiff
open MeasureTheory Filter Metric SingularInstanton

noncomputable section

namespace FurtherNotions.MovingGauge

variable {U V : Set ℍ[ℝ]} {G : Gram}

/-- The points of the cylinder over an open part of the sphere, extended along rays, form an open
set. -/
theorem isOpen_cone (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ V} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  subst hV
  have hp0 : p.2 ≠ 0 := fun h => by simp [h] at hp
  have h1 : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1} ∈ 𝓝 p.2 := by
    filter_upwards [(contDiffAt_inv_norm_smul hp0).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hp.1), isOpen_ne.mem_nhds hp0] with y hy hy0
    exact ⟨hy, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0)⟩
  exact continuous_snd.continuousAt.preimage_mem_nhds h1

/-- A gauge transformation over the part `{(t, x) | x ∈ W t}` of `ℝ × S³` which is smooth in the
time and the point, extended by one. -/
structure IsGaugePath (W : ℝ → Set ℍ[ℝ]) (k : ℝ → ℍ[ℝ] → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => k p.1 (‖p.2‖⁻¹ • p.2))
    {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1}
  norm_eq_one (t : ℝ) (x : ℍ[ℝ]) : ‖k t x‖ = 1
  eq_one (t : ℝ) {x : ℍ[ℝ]} (hx : x ∉ W t) : k t x = 1

/-- Gauge transformations over a part of `ℝ × S³` are extended by one. -/
theorem isGaugePath_extendOne {W : ℝ → Set ℍ[ℝ]} {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1})
    (h1 : ∀ t, ∀ x ∈ W t, ‖g t x‖ = 1) :
    IsGaugePath W fun t => GaugeAnalysis.InstantonChain.extendOne (W t) (g t) where
  contDiffOn := hg.congr fun _ hp => GaugeAnalysis.InstantonChain.extendOne_of_mem hp
  norm_eq_one t x := by
    by_cases hx : x ∈ W t
    · rw [GaugeAnalysis.InstantonChain.extendOne_of_mem hx, h1 t x hx]
    · rw [GaugeAnalysis.InstantonChain.extendOne, if_neg hx, norm_one]
  eq_one _ _ hx := if_neg hx

namespace IsGaugePath

variable {W : ℝ → Set ℍ[ℝ]} {S : SobolevData} {k : ℝ → ℍ[ℝ] → ℍ[ℝ]}

/-- The inverse gauge transformations. -/
protected theorem star (hk : IsGaugePath W k) : IsGaugePath W fun t x => star (k t x) where
  contDiffOn := HasAdjoint.contDiff_star.comp_contDiffOn hk.contDiffOn
  norm_eq_one t x := (norm_star _).trans (hk.norm_eq_one t x)
  eq_one t _ hx := (congrArg star (hk.eq_one t hx)).trans (star_one _)

/-- The gauge transformations at other times. -/
theorem comp (hk : IsGaugePath (fun _ => V) k) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    IsGaugePath (fun _ => V) fun t => k (c t) where
  contDiffOn := hk.contDiffOn.comp ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hp => hp
  norm_eq_one t := hk.norm_eq_one (c t)
  eq_one t := hk.eq_one (c t)

/-- Conjugation by the inverse undoes conjugation. -/
theorem pathConj_star_pathConj (hk : IsGaugePath W k) (u : PairPath) :
    pathConj (fun t x => star (k t x)) (pathConj k u) = u := by
  funext t
  have h1 (x : ℍ[ℝ]) := GaugeAnalysis.InstantonChain.inv_eq_star (hk.norm_eq_one t x)
  have h2 (x : ℍ[ℝ]) : k t x ≠ 0 := fun h => by simpa [h] using hk.norm_eq_one t x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [pathConj, gaugeConj, ← h1, mul_assoc, h2]

section Open

variable (hW : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ W p.1}) (hW1 : ∀ t, ∀ x ∈ W t, ‖x‖ = 1)

include hW hW1 in
theorem isUnitPath_of_isOpen (hk : IsGaugePath W k) : IsUnitPath k where
  norm_eq_one := hk.norm_eq_one
  aestronglyMeasurable := by
    classical
    have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, toQuaternion p.2) :=
      continuous_fst.prodMk (continuous_toQuaternion.comp continuous_snd)
    have h1 {p : ℝ × ℍ[ℝ]} (hp : p.2 ∈ W p.1) : ‖p.2‖⁻¹ • p.2 = p.2 := by
      rw [hW1 _ _ hp, inv_one, one_smul]
    have hm : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin 4) | toQuaternion p.2 ∈ W p.1} := by
      convert (hW.preimage hq).measurableSet.inter
        ((isClosed_sphere (x := (0 : ℍ[ℝ])) (ε := 1)).preimage hq.snd).measurableSet using 1
      ext p
      refine ⟨fun hp => ⟨?_, mem_sphere_zero_iff_norm.2 (hW1 _ _ hp)⟩, fun hp => ?_⟩
      · simpa [hW1 _ _ hp] using hp
      · simpa [mem_sphere_zero_iff_norm.1 hp.2] using hp.1
    have hc : ContinuousOn (fun p : ℝ × ℍ[ℝ] => k p.1 p.2) {p | p.2 ∈ W p.1} :=
      (hk.contDiffOn.continuousOn.mono fun p hp => by simpa [h1 hp] using hp).congr
        fun p hp => by simp only [h1 hp]
    refine (AEStronglyMeasurable.piecewise hm ((hc.comp hq.continuousOn
      fun p hp => hp).aestronglyMeasurable hm) (aestronglyMeasurable_const (b := (1 : ℍ[ℝ])))).congr
        (Eventually.of_forall fun p => ?_)
    simp only [Set.piecewise, Set.mem_ofPred_eq, Function.comp_apply]
    split_ifs with hp
    exacts [rfl, (hk.eq_one p.1 hp).symm]

end Open

variable (hS : IsOpen {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1})
  (hS1 : ∀ t, ∀ x ∈ S.slice t, ‖x‖ = 1)

include hS in
/-- Conjugation keeps the smooth sections with compact support. -/
theorem pathConj_mem_testSections (hk : IsGaugePath S.slice k) {φ : PairPath}
    (hφ : φ ∈ S.testSections) : pathConj k φ ∈ S.testSections := by
  obtain ⟨h1, h2, h3, K, hK, hKS, h0⟩ := hφ
  have hs {l : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hl : IsGaugePath S.slice l) {p : ℝ × ℍ[ℝ]}
      (hp : ‖p.2‖⁻¹ • p.2 ∈ S.slice p.1) :
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => l q.1 (‖q.2‖⁻¹ • q.2)) p :=
    hl.contDiffOn.contDiffAt (hS.mem_nhds hp)
  have key {ψ : ℝ → ℍ[ℝ] → ℍ[ℝ]}
      (h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => ψ p.1 (‖p.2‖⁻¹ • p.2)) {p | p.2 ≠ 0})
      (h0 : ∀ t x, (t, x) ∉ K → ψ t x = 0) : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] =>
        (k p.1 (‖p.2‖⁻¹ • p.2))⁻¹ * ψ p.1 (‖p.2‖⁻¹ • p.2) * k p.1 (‖p.2‖⁻¹ • p.2))
          {p | p.2 ≠ 0} := fun p hp => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hpK : radial p ∈ K
    · simp only [GaugeAnalysis.InstantonChain.inv_eq_star (hk.norm_eq_one _ _)]
      exact ((hs hk.star (hKS _ hpK)).mul ((h1 p hp).contDiffAt
        (isOpen_snd_ne_zero.mem_nhds hp))).mul (hs hk (hKS _ hpK))
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
        (((contDiffAt_radial hp).continuousAt.eventually (eventually_eq_zero hK h0 hpK)).mono
          fun q hq => ?_)
      have h4 : ψ q.1 (‖q.2‖⁻¹ • q.2) = 0 := hq
      simp only [h4, mul_zero, zero_mul]
  have h5 := key (ψ := fun t => (φ t).1) h1 fun t x hx => (h0 t x hx).1
  have h6 (a : Fin 3) := key (ψ := fun t => (φ t).2 a) (h2 a) fun t x hx => (h0 t x hx).2 a
  refine ⟨h5, h6, fun t x => ?_, K, hK, hKS, fun t x hx => ?_⟩
  · exact ⟨GaugeAnalysis.InstantonChain.re_conj_eq_zero _ (h3 t x).1, fun a =>
      GaugeAnalysis.InstantonChain.re_conj_eq_zero _ ((h3 t x).2 a)⟩
  · simp [pathConj, gaugeConj, h0 t x hx]

variable (hN : IsConjInvariant S.norm) (hN' : IsConjInvariant S.valueNorm)

include hS hS1 hN hN' in
private theorem isMove (hk : IsGaugePath S.slice k) :
    IsMove S (pathConj k) (hk.isUnitPath_of_isOpen hS hS1).conj where
  mapsTo _ := hk.pathConj_mem_testSections hS
  coeFn {u} hu := by
    have h := hk.isUnitPath_of_isOpen hS hS1
    filter_upwards [h.coeFn_conj (toClass u), coeFn_toClass hu] with p h1 h2
    rw [h1, h2, h.valueAt_pathConj]
  mem h := (hk.isUnitPath_of_isOpen hS hS1).conj_mem (by rcases h with rfl | rfl <;> assumption)
  exists_normSq_le h ε := ⟨1, fun u => by
    rw [ENNReal.coe_one, one_mul, (hk.isUnitPath_of_isOpen hS hS1).normSq_conj
      (by rcases h with rfl | rfl <;> assumption)]⟩
  form_mem := by
    rintro _ ⟨η, hη, rfl⟩
    exact ⟨_, hk.star.pathConj_mem_testSections hS hη, funext fun u =>
      ((hk.isUnitPath_of_isOpen hS hS1).integralAgainst_pathConj η u).symm⟩

/-- **Gauge transformations** over a part of `ℝ × S³` are moves. -/
def moveOver (hk : IsGaugePath S.slice k) : Move S where
  path :=
    { toFun := pathConj k
      invFun := pathConj fun t x => star (k t x)
      left_inv := hk.pathConj_star_pathConj
      right_inv := fun u => by simpa using hk.star.pathConj_star_pathConj u }
  cls := (hk.isUnitPath_of_isOpen hS hS1).conj
  isMove := hk.isMove hS hS1 hN hN'
  isMove_symm := hk.star.isMove hS hS1 hN hN'

section Cylinder

variable (hk : IsGaugePath (fun _ => V) k) (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
include hk hU hV

theorem isUnitPath : IsUnitPath k :=
  hk.isUnitPath_of_isOpen (isOpen_cone hU hV) fun _ _ => GaugeAnalysis.InstantonChain.norm_eq_one hV

/-- **Gauge transformations** which depend on the time are moves. -/
def move : Move (cylinderData V G) :=
  moveOver (S := cylinderData V G) (isOpen_cone hU hV)
    (fun _ _ => GaugeAnalysis.InstantonChain.norm_eq_one hV) (isConjInvariant_pairNorm G)
      (isConjInvariant_pairNorm G) hk

end Cylinder

end IsGaugePath

section Shift

private theorem ae_shift {p : ℝ × EuclideanSpace ℝ (Fin 4) → Prop} (c : ℝ)
    (h : ∀ᵐ q ∂cylinderMeasure, p q) : ∀ᵐ q ∂cylinderMeasure, p (q.1 - c, q.2) :=
  (measurePreserving_cylinderMeasure c).quasiMeasurePreserving.ae h

/-- Translation in time is an automorphism of the classes of sections. -/
private def shiftClass (c : ℝ) : SectionClass ≃ₗ[ℝ] SectionClass where
  toFun := mapClass (shift c)
  map_add' u v := AEEqFun.ext <| by
    filter_upwards [coeFn_mapClass_shift c (u + v), ae_shift c (AEEqFun.coeFn_add u v),
      coeFn_mapClass_shift c u, coeFn_mapClass_shift c v,
      AEEqFun.coeFn_add (mapClass (shift c) u) (mapClass (shift c) v)] with p h1 h2 h3 h4 h5
    rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
  map_smul' a u := AEEqFun.ext <| by
    filter_upwards [coeFn_mapClass_shift c (a • u), ae_shift c (AEEqFun.coeFn_smul a u),
      coeFn_mapClass_shift c u, AEEqFun.coeFn_smul a (mapClass (shift c) u)] with p h1 h2 h3 h4
    rw [h1, h2, RingHom.id_apply, h4, Pi.smul_apply, Pi.smul_apply, h3]
  invFun := mapClass (shift (-c))
  left_inv u := AEEqFun.ext <| by
    filter_upwards [coeFn_mapClass_shift (-c) (mapClass (shift c) u),
      ae_shift (-c) (coeFn_mapClass_shift c u)] with p h1 h2
    rw [h1, h2]
    simp
  right_inv u := AEEqFun.ext <| by
    filter_upwards [coeFn_mapClass_shift c (mapClass (shift (-c)) u),
      ae_shift c (coeFn_mapClass_shift (-c) u)] with p h1 h2
    rw [h1, h2]
    simp

private theorem normSq_shift (c ε : ℝ) (u : SectionClass) :
    (cylinderData V G).normSq (cylinderData V G).norm ε (mapClass (shift c) u) =
      ENNReal.ofReal (Real.exp (2 * ε * c)) *
        (cylinderData V G).normSq (cylinderData V G).norm ε u := by
  have h1 (w : PairPath) (p : ℝ × EuclideanSpace ℝ (Fin 4)) :
      pairNorm G (w p.1) (toQuaternion p.2) = √(valueForm G (toQuaternion p.2) (valueAt w p)) :=
    pairNorm_eq _ _ _
  have h2 : MeasurableEmbedding fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1 - c, p.2) :=
    (measurableEmbedding_subRight c).prodMap .id
  rw [SobolevData.normSq_eq, SobolevData.normSq_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans (lintegral_congr_ae ?_)
    ((measurePreserving_cylinderMeasure c).lintegral_comp_emb h2 _)
  filter_upwards [coeFn_mapClass_shift c u] with p hp
  have h3 : (cylinderData V G).energy (cylinderData V G).norm (ofClass (mapClass (shift c) u)) p =
      (cylinderData V G).energy (cylinderData V G).norm (ofClass u) (p.1 - c, p.2) := by
    change _ * pairNorm G _ _ ^ 2 = _ * pairNorm G _ _ ^ 2
    rw [h1, h1 (ofClass u) (p.1 - c, p.2), valueAt_ofClass, valueAt_ofClass, hp]
    rfl
  rw [h3, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  congr 3
  ring

private theorem isMove_shift (c : ℝ) :
    IsMove (cylinderData V G) (shift c) (mapClass (shift c)) where
  mapsTo _ := shift_mem_testSections c
  coeFn {u} hu := by
    filter_upwards [coeFn_mapClass_shift c (toClass u), ae_shift c (coeFn_toClass hu)] with p h1 h2
    rw [h1, h2]
    rfl
  mem h := by rcases h with rfl | rfl <;> exact mapClass_shift_mem c
  exists_normSq_le h ε := by rcases h with rfl | rfl <;> exact ⟨_, fun u => (normSq_shift c ε u).le⟩
  form_mem := by
    rintro _ ⟨η, hη, rfl⟩
    exact ⟨_, shift_mem_testSections (-c) hη, funext fun u => by
      rw [← integralAgainst_shift, neg_neg]⟩

variable (V G) in
/-- **Translations in time** are moves. -/
def shiftMove (c : ℝ) : Move (cylinderData V G) where
  path :=
    { toFun := shift c
      invFun := shift (-c)
      left_inv := fun u => by
        funext t
        simp [shift]
      right_inv := fun u => by
        funext t
        simp [shift] }
  cls := shiftClass c
  isMove := isMove_shift c
  isMove_symm := isMove_shift (-c)

end Shift

end FurtherNotions.MovingGauge
