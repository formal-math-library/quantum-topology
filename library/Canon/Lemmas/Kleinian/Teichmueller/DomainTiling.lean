/-
The deformed group acting on the deformed domain.
-/
import Canon.Lemmas.Kleinian.Skinning.Plane
import Canon.Lemmas.Kleinian.Teichmueller.InfinitesimalDistance

/-!
# The tiling of the deformed domain

A deformation conjugates the group to the deformed group, which acts by the maps of the plane on
the deformed domain; no translate of a point there is `∞`.  If the group acts with finite
multiplicity off the invariant set, the deformed domain has a fundamental set.

## Main definitions

* `Kleinian.Teichmueller.Deformation.deformedGroup x`: the deformed group.

## Main results

* `Kleinian.Teichmueller.Deformation.exists_isTiling_domain`: the tiling.
* `Kleinian.Teichmueller.Deformation.exists_conjugates_planeMap`,
  `Kleinian.Teichmueller.Deformation.exists_planeMap_eq`: its maps are those of the deformed
  group.
* `Kleinian.Teichmueller.eventually_dist_param_le_planeMap`: the infinitesimal distance.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open MeasurableRiemann Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Skinning
open Kleinian.QuadraticDifferential
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

variable {A : Frame}

namespace Deformation

/-- The group of the transformations to which `x` conjugates the group. -/
def deformedGroup (x : Deformation A) :
    Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) where
  carrier := {b | ∃ a ∈ A.group, Conjugates x.map a b}
  one_mem' := ⟨1, one_mem _, fun u => by simp⟩
  mul_mem' := by
    rintro b b' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    exact ⟨a * a', mul_mem ha ha', fun u => by
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, h']⟩
  inv_mem' := by
    rintro b ⟨a, ha, h⟩
    exact ⟨a⁻¹, inv_mem ha, fun u => by
      rw [map_inv, map_inv, Equiv.Perm.eq_inv_iff_eq, ← h, Equiv.Perm.coe_inv,
        Equiv.apply_symm_apply]⟩

/-- The deformed group is the image of the group. -/
theorem exists_surjective_deformed (x : Deformation A) :
    ∃ f : A.group → x.deformedGroup, Surjective f ∧ ∀ a : A.group,
      Conjugates x.map (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (f a : _) := by
  choose f hf using fun a : A.group => x.exists_conjugates a a.2
  refine ⟨fun a => ⟨f a, a, a.2, hf a⟩, fun b => ?_, hf⟩
  obtain ⟨a, ha, hb⟩ := b.2
  exact ⟨⟨a, ha⟩, Subtype.ext ((hf ⟨a, ha⟩).unique hb)⟩

/-- The deformed group of a countable group is countable. -/
theorem countable_deformedGroup (x : Deformation A) [Countable A.group] :
    Countable x.deformedGroup := by
  obtain ⟨f, hf, -⟩ := x.exists_surjective_deformed
  exact hf.countable

/-- A translate of a point of the deformed domain is finite. -/
theorem sphereMoebius_ne_infty (x : Deformation A)
    {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hb : b ∈ x.deformedGroup) {z : ℂ} (hz : z ∈ x.domain) :
    sphereMoebius b (z : OnePoint ℂ) ≠ ∞ := by
  obtain ⟨a, ha, h⟩ := hb
  rw [← QuotientGroup.out_eq' b] at h ⊢
  rw [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne (moebiusMap_mem_domain ha h hz).1]
  exact OnePoint.coe_ne_infty _

/-- No point of the deformed domain has a translate at `∞`. -/
theorem finitePart_deformedGroup (x : Deformation A) :
    finitePart x.deformedGroup (x.map.onePointCongr '' A.boundary)ᶜ = x.domain :=
  subset_antisymm (fun _ hz => hz.1) fun _ hz => ⟨hz, fun _ hb => x.sphereMoebius_ne_infty hb hz⟩

/-- A map of the deformed group is that of the plane of an element it is conjugate to. -/
theorem exists_conjugates_planeMap (x : Deformation A) (b : x.deformedGroup) :
    ∃ a ∈ A.group, ∃ g : SL(2, ℂ),
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∧
        EqOn (planeMap b) (moebiusMap g) x.domain := by
  obtain ⟨a, ha, h⟩ := b.2
  exact ⟨a, ha, (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out,
    by rw [QuotientGroup.out_eq']; exact h, fun _ _ => rfl⟩

/-- A transformation conjugate to one of the group acts as a map of the deformed group. -/
theorem exists_planeMap_eq (x : Deformation A)
    {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ A.group) {g : SL(2, ℂ)}
    (hg : Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) :
    ∃ b : x.deformedGroup, EqOn (planeMap b) (moebiusMap g) x.domain := by
  have hb : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ x.deformedGroup := ⟨a, ha, hg⟩
  refine ⟨⟨_, hb⟩, fun z hz => OnePoint.coe_injective ?_⟩
  rw [coe_planeMap _ (x.sphereMoebius_ne_infty hb hz), sphereMoebius_mk,
    moebiusAtInfinity_coe_of_ne (moebiusMap_mem_domain ha hg hz).1]

/-- **The tiling of the deformed domain.** -/
theorem exists_isTiling_domain (x : Deformation A) [Countable A.group]
    (hclosed : IsClosed A.boundary)
    (hfin : ∀ u ∉ A.boundary, ∃ V ∈ 𝓝 u, {a : A.group | (sphereMoebius
      (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) '' V ∩ V).Nonempty}.Finite) :
    ∃ F, IsTiling (fun b : x.deformedGroup => planeMap b) x.domain F := by
  have := x.countable_deformedGroup
  obtain ⟨f, hf, hconj⟩ := x.exists_surjective_deformed
  rw [← x.finitePart_deformedGroup]
  refine exists_isTiling_finitePart
    (x.map.onePointCongr.isClosedMap _ hclosed).isOpen_compl ?_ ?_
  · rintro b ⟨a, ha, h⟩ u hu ⟨v, hv, he⟩
    refine hu ⟨_, A.mapsTo _ (inv_mem ha) v hv, (sphereMoebius b).injective ?_⟩
    rw [← h, map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, he]
  · intro u hu
    obtain ⟨v, rfl⟩ := x.map.onePointCongr.surjective u
    obtain ⟨V, hV, hVfin⟩ := hfin v fun hv => hu (mem_image_of_mem _ hv)
    refine ⟨x.map.onePointCongr '' V, x.map.onePointCongr.isOpenMap.image_mem_nhds hV,
      (hVfin.image f).subset ?_⟩
    intro b hb
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨q, hq, he⟩⟩ := hb
    refine ⟨a, ⟨q, ⟨p, hp, x.map.onePointCongr.injective ?_⟩, hq⟩, rfl⟩
    rw [hconj, he]

end Deformation

/-- **The infinitesimal distance** for the maps of the deformed group. -/
theorem eventually_dist_param_le_planeMap {x : Deformation A} [Countable A.group] {ι : Type*}
    [Countable ι] {U : ι → Set ℂ} (c : ∀ i, QuasidiscChart (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hU : ⋃ i, U i = x.domain)
    (hnull : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0) {F : Set ℂ}
    (h : IsTiling (fun b : x.deformedGroup => planeMap b) x.domain F) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ v in 𝓝 (0 : coefficientSpace x), ∀ b : ℝ, 0 ≤ b →
      (∀ φ ∈ invariantDifferentials (fun b : x.deformedGroup => planeMap b) x.domain F,
        ‖∫ z in F, ((v : coefficientSpace x) : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z‖ ≤
          b * mass φ F) →
      dist (param x v) (Space.mk x) ≤ b + η * ‖v‖ :=
  have := x.countable_deformedGroup
  eventually_dist_param_le c hd hU hnull h x.exists_conjugates_planeMap
    (fun _ ha _ hg => x.exists_planeMap_eq ha hg) hη

end Kleinian.Teichmueller
