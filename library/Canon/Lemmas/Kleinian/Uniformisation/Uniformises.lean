/-
Representations that uniformise two complex structures, and their invariance under conjugation.
-/
import Canon.Geometry.Manifold.SurfaceComplexStructure
import Canon.Hyperbolic.SimultaneousUniformisation
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetConj
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Surface.Curve
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Covering.Basic

/-!
# Conjugates of representations uniformising two complex structures

A representation conjugate to one that uniformises a pair of complex structures uniformises the
same pair.  The fibres of a uniformising covering are the orbits in an invariant region.

## Main results

* `Hyperbolic.IsUniformisingCovering.image_eq`, `apply_eq_iff`, and their converse
  `Kleinian.Uniformisation.fibre_eq_orbit_of_image_eq`.
* `Hyperbolic.UniformisesPair.conj`: a conjugate representation uniformises the same pair.
-/

open Set Topology Hyperbolic
open scoped Manifold MatrixGroups ContDiff

noncomputable section

namespace Kleinian.Uniformisation

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [Fact (Module.finrank ℝ ℂ = 2)] {s₀ : S}

section Fibres

variable {X : Surface.ComplexStructure ℂ S} {ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)}
  {D : Set (OnePoint ℂ)} {p : OnePoint ℂ → S}

/-- The image of the representation carries the region onto itself. -/
theorem _root_.Hyperbolic.IsUniformisingCovering.image_eq (hp : IsUniformisingCovering X ρ D p) (h : SL(2, ℂ))
    (hh : (h : PSL(2, ℂ)) ∈ ρ.range) : moebiusAtInfinity h '' D = D := by
  refine Set.Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact ((hp.fibre_eq_orbit y hy _).2 ⟨h, hh, rfl⟩).1
  · refine ⟨moebiusAtInfinity h⁻¹ z, ((hp.fibre_eq_orbit z hz _).2 ⟨h⁻¹, ?_, rfl⟩).1, ?_⟩
    · rw [QuotientGroup.mk_inv]
      exact inv_mem hh
    · simp [moebiusAtInfinity, ← mul_smul]

/-- Two points of the region have one image exactly when they are in one orbit. -/
theorem _root_.Hyperbolic.IsUniformisingCovering.apply_eq_iff (hp : IsUniformisingCovering X ρ D p)
    {y : OnePoint ℂ} (hy : y ∈ D) {z : OnePoint ℂ} (hz : z ∈ D) :
    p y = p z ↔ ∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ ρ.range ∧ moebiusAtInfinity h y = z :=
  ⟨fun e => (hp.fibre_eq_orbit y hy z).1 ⟨hz, e.symm⟩,
    fun e => ((hp.fibre_eq_orbit y hy z).2 e).2.symm⟩

/-- An invariant region over which the fibres are the orbits has the orbits as whole fibres. -/
theorem fibre_eq_orbit_of_image_eq
    (hD : ∀ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ ρ.range → moebiusAtInfinity h '' D = D)
    (hfib : ∀ y ∈ D, ∀ z ∈ D, p y = p z ↔
      ∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ ρ.range ∧ moebiusAtInfinity h y = z) :
    ∀ y ∈ D, ∀ z, z ∈ D ∧ p z = p y ↔
      ∃ h : SL(2, ℂ), (h : PSL(2, ℂ)) ∈ ρ.range ∧ moebiusAtInfinity h y = z := by
  refine fun y hy z => ⟨fun e => (hfib y hy z e.1).1 e.2.symm, fun e => ?_⟩
  obtain ⟨h, hh, rfl⟩ := e
  have hz : moebiusAtInfinity h y ∈ D := (hD h hh).subset (Set.mem_image_of_mem _ hy)
  exact ⟨hz, ((hfib y hy _ hz).2 ⟨h, hh, rfl⟩).symm⟩

end Fibres

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [Fact (Module.finrank ℝ ℂ = 2)] in
/-- A matrix is in the image of the conjugate exactly when its conjugate back is in the image. -/
theorem coe_mem_range_conj_iff {ρ ρ' : FundamentalGroup S s₀ →* PSL(2, ℂ)} {g : SL(2, ℂ)}
    (hρ : ∀ γ, ρ' γ = (g : PSL(2, ℂ)) * ρ γ * (g : PSL(2, ℂ))⁻¹) (h : SL(2, ℂ)) :
    (h : PSL(2, ℂ)) ∈ ρ'.range ↔ ((g⁻¹ * h * g : SL(2, ℂ)) : PSL(2, ℂ)) ∈ ρ.range := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hγ, hρ]
                 group⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, by rw [hρ, hγ, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
                 group⟩

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [Fact (Module.finrank ℝ ℂ = 2)] in
/-- Conjugating a representation moves its limit set by the Möbius transformation. -/
theorem pslLimitSet_range_conj {ρ ρ' : FundamentalGroup S s₀ →* PSL(2, ℂ)} {g : SL(2, ℂ)}
    (hρ : ∀ γ, ρ' γ = (g : PSL(2, ℂ)) * ρ γ * (g : PSL(2, ℂ))⁻¹) :
    pslLimitSet ρ'.range = moebiusAtInfinity g '' pslLimitSet ρ.range := by
  unfold pslLimitSet
  rw [image_limitSet_eq]
  congr 1
  rw [Subgroup.map_map]
  ext k
  simp only [Subgroup.mem_map, Subgroup.mem_comap, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨g⁻¹ * h * g, (coe_mem_range_conj_iff hρ h).1 hh, ?_⟩
    simp [mul_assoc]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨g * h * g⁻¹, (coe_mem_range_conj_iff hρ _).2 ?_, ?_⟩
    · rwa [show g⁻¹ * (g * h * g⁻¹) * g = h by group]
    · simp [mul_assoc]

/-- **Invariance under conjugation.**  A representation conjugate to one that uniformises a pair
uniformises that pair. -/
theorem _root_.Hyperbolic.UniformisesPair.conj {X Y : Surface.ComplexStructure ℂ S}
    {ρ ρ' : FundamentalGroup S s₀ →* PSL(2, ℂ)} (hu : UniformisesPair X Y ρ) {a : PSL(2, ℂ)}
    (hρ : ∀ γ, ρ' γ = a * ρ γ * a⁻¹) : UniformisesPair X Y ρ' := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨hinj, hdisc, hJ, D, hd, hU, hD⟩ := hu
  set e := moebiusHomeomorph g
  have hlim := pslLimitSet_range_conj hρ
  have hrange := coe_mem_range_conj_iff hρ
  refine ⟨fun γ δ h => hinj ?_, ?_, ?_, fun i => e '' D i, ?_, ?_, fun i => ?_⟩
  · rw [hρ, hρ] at h
    exact mul_left_cancel (mul_right_cancel h)
  · have hmem : ∀ x : ρ'.range, (g : PSL(2, ℂ))⁻¹ * x * g ∈ ρ.range := by
      rintro ⟨_, γ, rfl⟩
      exact ⟨γ, by simp only [hρ]; group⟩
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : ρ'.range => (⟨_, hmem x⟩ : ρ.range)) (by fun_prop) fun x y h => ?_
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h)))
  · obtain ⟨c, hc, hr⟩ := hJ
    exact ⟨e ∘ c, e.isEmbedding.comp hc, by rw [range_comp, hr, hlim]; rfl⟩
  · exact (disjoint_image_iff e.injective).2 hd
  · rw [← image_union, hU, hlim]
    exact image_compl_eq e.bijective
  · obtain ⟨⟨φ⟩, p, hp⟩ := hD i
    have hi := hp.image_eq
    have hpf := fun {y z} hy hz => hp.apply_eq_iff (y := y) hy (z := z) hz
    obtain ⟨ho, -, hpc, hps, hph, x, hx, hxs, hxl⟩ := hp
    have hconj : ∀ (h : SL(2, ℂ)) y, moebiusAtInfinity (g⁻¹ * h * g) y =
        e.symm (moebiusAtInfinity h (e y)) := fun h y => by
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul]; rfl
    refine ⟨⟨(e.image (D i)).symm.trans φ⟩, p ∘ e.symm, e.isOpenMap _ ho,
      fibre_eq_orbit_of_image_eq (fun h hh => ?_) ?_, ?_, ?_, fun h z hz => ?_, ?_⟩
    · show moebiusAtInfinity h '' (e '' D i) = e '' D i
      conv_rhs => rw [← hi _ ((hrange h).1 hh)]
      rw [image_image, image_image]
      refine image_congr fun y _ => ?_
      rw [hconj, e.apply_symm_apply]
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      simp only [Function.comp_apply, e.symm_apply_apply]
      rw [hpf hy hz]
      constructor
      · rintro ⟨h, hh, he⟩
        refine ⟨g * h * g⁻¹, (hrange _).2 (by rwa [show g⁻¹ * (g * h * g⁻¹) * g = h by group]),
          ?_⟩
        apply e.symm.injective
        rw [← hconj, e.symm_apply_apply, show g⁻¹ * (g * h * g⁻¹) * g = h by group, he]
      · rintro ⟨h, hh, he⟩
        exact ⟨_, (hrange h).1 hh, by rw [hconj, he, e.symm_apply_apply]⟩
    · have : (e '' D i).domRestrict (p ∘ e.symm) =
          (D i).domRestrict p ∘ (e.image (D i)).symm := by
        funext ⟨y, hy⟩
        obtain ⟨y', hy', rfl⟩ := hy
        rfl
      rw [this]
      exact hpc.comp_homeomorph _
    · intro s hs
      obtain ⟨y, hy, rfl⟩ := hps hs
      exact ⟨e y, mem_image_of_mem _ hy, congrArg p (e.symm_apply_apply y)⟩
    · have hfun : (fun w : ℂ => (p ∘ e.symm) (moebiusAtInfinity h w)) =
          fun w : ℂ => p (moebiusAtInfinity (g⁻¹ * h) w) := funext fun w => by
        rw [moebiusAtInfinity_mul]; rfl
      have hval : (p ∘ e.symm) (moebiusAtInfinity h z) = p (moebiusAtInfinity (g⁻¹ * h) z) :=
        congrFun hfun z
      have hz' : moebiusAtInfinity (g⁻¹ * h) (z : OnePoint ℂ) ∈ D i := by
        obtain ⟨y, hy, hye⟩ := hz
        rw [moebiusAtInfinity_mul, ← hye, show (moebiusAtInfinity g⁻¹ (e y)) = e.symm (e y) from
          rfl, e.symm_apply_apply]
        exact hy
      obtain ⟨hs, hv⟩ := hph _ _ hz'
      rw [hfun, hval]
      exact ⟨hs, hv⟩
    · refine ⟨e x, mem_image_of_mem _ hx, by simpa using hxs, fun γ h hh => ?_⟩
      obtain ⟨c, σ, hc, hσ, hcl⟩ := hxl γ (g⁻¹ * h * g) (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hh, hρ]; group)
      refine ⟨(c.map e.continuous).cast (by rw [hconj, e.apply_symm_apply]) rfl, σ,
        fun t => mem_image_of_mem _ (hc t), fun t => ?_, hcl⟩
      simpa using hσ t

end Kleinian.Uniformisation

end
