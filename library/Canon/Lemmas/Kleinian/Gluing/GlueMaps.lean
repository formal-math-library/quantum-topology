/-
Pairing maps extended to gluing maps of the sphere.
-/
import Canon.Lemmas.Kleinian.Gluing.CylinderPeriod
import Canon.Lemmas.Kleinian.Gluing.DiscModel.HalfPlaneMap
import Canon.Lemmas.Kleinian.Gluing.SphereQuasiconformal
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# Gluing maps

Let each disc of gluing data be the image of the upper half of the sphere by a quasiconformal
homeomorphism, in which the elements of its stabiliser commute with the reflection.  In these
charts a pairing map is, on the upper half, the reflection after a quasiconformal homeomorphism
commuting with it: straightened on both sides by symmetric maps it is a conformal automorphism of
the half-plane.  So it extends to a homeomorphism of the sphere, and followed by the reflection in
the chart of the partner it becomes a quasiconformal homeomorphism that carries the disc onto the
exterior of the partner, is inverse to that of the partner, and intertwines the stabilisers on
the whole sphere.

## Main results

* `Kleinian.Gluing.exists_symmetric_extension`: one pairing map.
* `Kleinian.Gluing.GluingData.IsValid.exists_glueMaps`: the gluing maps.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate UpperHalfPlane
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere upperSphere lowerSphere
  mapsTo_conjSphere_upper mapsTo_conjSphere_lower)

noncomputable section

namespace Kleinian.Gluing

/-- The half turn `z ↦ -z`. -/
def negMatrix : SL(2, ℂ) :=
  ⟨!![I, 0; 0, -I], by simp [Matrix.det_fin_two]⟩

theorem negMatrix_coe (z : ℂ) :
    moebiusAtInfinity negMatrix (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity_coe_of_ne (by simp [negMatrix]), moebiusMap]
  simp [negMatrix, mul_comm I z, div_neg]

theorem negMatrix_infty : moebiusAtInfinity negMatrix ∞ = ∞ := by
  rw [Uniformisation.moebiusAtInfinity_infty, if_pos (by simp [negMatrix])]

theorem negMatrix_negMatrix (x : OnePoint ℂ) :
    moebiusAtInfinity negMatrix (moebiusAtInfinity negMatrix x) = x := by
  induction x using OnePoint.rec with
  | infty => rw [negMatrix_infty, negMatrix_infty]
  | coe z => rw [negMatrix_coe, negMatrix_coe, neg_neg]

theorem negMatrix_conjSphere (x : OnePoint ℂ) :
    moebiusAtInfinity negMatrix (conjSphere x) = conjSphere (moebiusAtInfinity negMatrix x) := by
  induction x using OnePoint.rec with
  | infty => rw [negMatrix_infty, Uniformisation.conjSphere_infty, negMatrix_infty]
  | coe z =>
    rw [negMatrix_coe, Uniformisation.conjSphere_coe, Uniformisation.conjSphere_coe, negMatrix_coe,
      map_neg]

theorem image_negMatrix_upperSphere :
    moebiusHomeomorph negMatrix '' upperSphere = lowerSphere := by
  refine Subset.antisymm ?_ fun x hx => ⟨moebiusAtInfinity negMatrix x, ?_, negMatrix_negMatrix x⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨-z, show (-z).im < 0 by simpa using hz, (negMatrix_coe z).symm⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨-z, show 0 < (-z).im by simpa using hz, (negMatrix_coe z).symm⟩

/-- A map commuting with the reflection which preserves the upper half preserves it backwards. -/
theorem onePointCongr_image_upperSphere {w : ℂ ≃ₜ ℂ}
    (h : w '' {z | 0 < z.im} = {z | 0 < z.im}) : w.onePointCongr '' upperSphere = upperSphere := by
  rw [upperSphere, Set.image_image]
  conv_rhs => rw [← h, Set.image_image]
  rfl

theorem onePointCongr_conjSphere {w : ℂ ≃ₜ ℂ} (h : ∀ z, w (conj z) = conj (w z)) (x : OnePoint ℂ) :
    w.onePointCongr (conjSphere x) = conjSphere (w.onePointCongr x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [Uniformisation.conjSphere_coe, onePointCongr_coe, onePointCongr_coe,
      Uniformisation.conjSphere_coe, h]

/-- Two maps of the sphere that agree on the upper half and commute with the reflection agree. -/
theorem eq_of_eqOn_upperSphere {φ ψ : OnePoint ℂ → OnePoint ℂ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hφc : ∀ x, φ (conjSphere x) = conjSphere (φ x))
    (hψc : ∀ x, ψ (conjSphere x) = conjSphere (ψ x)) (h : EqOn φ ψ upperSphere) (x : OnePoint ℂ) :
    φ x = ψ x := by
  refine congrFun (Continuous.ext_on Uniformisation.dense_upperSphere_union_lowerSphere hφ hψ ?_) x
  rintro y (hy | hy)
  · exact h hy
  · rw [← conjSphere_conjSphere y, hφc, hψc, h (mapsTo_conjSphere_lower hy)]

/-- A real Möbius transformation preserves the upper half. -/
theorem moebiusAtInfinity_map_coe (g : SL(2, ℝ)) (z : ℍ) :
    moebiusAtInfinity (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g) (z : ℂ) =
      (((g • z : ℍ) : ℂ) : OnePoint ℂ) := by
  have hden : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [Uniformisation.moebiusAtInfinity_coe_div]
  · rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  · exact hden

theorem image_map_upperSphere (g : SL(2, ℝ)) :
    moebiusHomeomorph (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) g) '' upperSphere =
      upperSphere := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, (g • (⟨z, hz⟩ : ℍ)).im_pos, (moebiusAtInfinity_map_coe g ⟨z, hz⟩).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, mem_image_of_mem _ (g⁻¹ • (⟨z, hz⟩ : ℍ)).im_pos, ?_⟩
    change moebiusAtInfinity _ ((g⁻¹ • (⟨z, hz⟩ : ℍ) : ℍ) : ℂ) = _
    rw [moebiusAtInfinity_map_coe, smul_inv_smul]

/-- **The symmetric extension of one pairing map.**  A reversing quasiconformal bijection between
the images of the upper half under quasiconformal homeomorphisms `Φ` and `Ψ` is, in these charts,
the reflection after a quasiconformal homeomorphism which commutes with it and exchanges the
halves. -/
theorem exists_symmetric_extension {f : OnePoint ℂ → OnePoint ℂ} {U V : Set (OnePoint ℂ)}
    (hf : IsReversingQuasiconformalOn f U) (hU : IsOpen U) (hc : ContinuousOn f U)
    (hi : InjOn f U) (hfUV : f '' U = V) {Φ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : IsSphereQuasiconformal Φ) (hΨ : IsSphereQuasiconformal Ψ)
    (hΦU : Φ '' upperSphere = U) (hΨV : Ψ '' upperSphere = V) :
    ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, IsSphereQuasiconformal E ∧
      (∀ x, E (conjSphere x) = conjSphere (E x)) ∧ E '' upperSphere = lowerSphere ∧
      ∀ x ∈ upperSphere, f (Φ x) = Ψ (conjSphere (E x)) := by
  obtain ⟨k, F, h₀, h₁, hF, H⟩ := hf.exists_factor hU hc hi
  set h := fun y => conjSphere (f (F.onePointCongr.symm y))
  obtain ⟨k₁, R₁, A₁, a₀, a₁, hR₁, hA₁⟩ :=
    hΦ.trans (isSphereQuasiconformal_onePointCongr h₀ h₁ hF)
  obtain ⟨k₂, R₂, A₂, b₀, b₁, hR₂, hA₂⟩ :=
    (isSphereQuasiconformal_moebiusHomeomorph negMatrix).trans hΨ.conj_conj
  have hR₂c : ∀ v, moebiusAtInfinity A₂ (R₂.onePointCongr v) =
      conjSphere (Ψ (conjSphere (moebiusAtInfinity negMatrix v))) := fun v => (hA₂ v).symm
  obtain ⟨w₁, hw₁, hw₁c, hw₁u, hQ₁⟩ := exists_symmetric_straightening a₀ a₁ hR₁
  obtain ⟨w₂, hw₂, hw₂c, hw₂u, hQ₂⟩ := exists_symmetric_straightening b₀ b₁ hR₂
  set Q₁ := fun z => R₁ (w₁.symm z)
  set Q₂ := fun z => R₂ (w₂.symm z)
  set H' : Set ℂ := {z | 0 < z.im}
  have hQ₁i : InjOn Q₁ H' := fun a _ b _ e => w₁.symm.injective (R₁.injective e)
  have hQ₂i : InjOn Q₂ H' := fun a _ b _ e => w₂.symm.injective (R₂.injective e)
  have hs₁ : ∀ z ∈ H', 0 < (w₁.symm z).im := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hw₁u.symm ▸ hz
    rwa [w₁.symm_apply_apply]
  have hs₂ : ∀ z ∈ H', 0 < (w₂.symm z).im := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hw₂u.symm ▸ hz
    rwa [w₂.symm_apply_apply]
  -- the set on which the conformal map lives
  set W := F.onePointCongr '' U
  have hW : IsOpen W := F.onePointCongr.isOpenMap _ hU
  have hmemW : ∀ z, 0 < z.im → moebiusAtInfinity A₁ (R₁ z : OnePoint ℂ) ∈ W := fun z hz => by
    have := hA₁ (z : OnePoint ℂ)
    rw [onePointCongr_coe] at this
    rw [← this]
    exact mem_image_of_mem _ (hΦU ▸ mem_image_of_mem Φ (mem_image_of_mem _ hz))
  have hH := (H.comp_moebius hW A₁).moebius_comp (hW.preimage (moebiusHomeomorph A₁).continuous)
    A₂⁻¹
  set h' := fun x => moebiusAtInfinity A₂⁻¹ (h (moebiusAtInfinity A₁ x))
  -- its values in the coordinate of the target
  have hval : ∀ z, 0 < z.im → ∃ u, 0 < u.im ∧ h' (R₁ z : OnePoint ℂ) = (R₂ u : OnePoint ℂ) := by
    intro z hz
    have e := hA₁ (z : OnePoint ℂ)
    rw [onePointCongr_coe] at e
    have hΦz : Φ (z : OnePoint ℂ) ∈ U := hΦU ▸ mem_image_of_mem Φ (mem_image_of_mem _ hz)
    obtain ⟨t, ht, hte⟩ : f (Φ (z : OnePoint ℂ)) ∈ Ψ '' upperSphere :=
      hΨV.symm ▸ hfUV ▸ mem_image_of_mem f hΦz
    obtain ⟨u, hu, hue⟩ : conjSphere t ∈ moebiusHomeomorph negMatrix '' upperSphere :=
      image_negMatrix_upperSphere.symm ▸ mapsTo_conjSphere_upper ht
    obtain ⟨u, hu', rfl⟩ := hu
    refine ⟨u, hu', ?_⟩
    have e2 := hR₂c (u : OnePoint ℂ)
    rw [onePointCongr_coe, show moebiusAtInfinity negMatrix (u : OnePoint ℂ) = conjSphere t
        from hue,
      conjSphere_conjSphere, hte] at e2
    simp only [h', h, ← e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← e2,
      moebiusAtInfinity_inv_apply]
  set g := fun z => (h' (Q₁ z : OnePoint ℂ)).getD 0
  have hg : ∀ z ∈ H', (g z : OnePoint ℂ) = h' (Q₁ z : OnePoint ℂ) := fun z hz => by
    obtain ⟨u, -, e⟩ := hval _ (hs₁ z hz)
    exact coe_getD (by rw [e]; exact OnePoint.coe_ne_infty _)
  have hgd : DifferentiableOn ℂ g H' := fun z hz => by
    refine ((hH.differentiableAt (Q₁ z) (hmemW _ (hs₁ z hz)) ?_).comp z
      (hQ₁.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds hz))
      ).differentiableWithinAt
    rw [← hg z hz]
    exact OnePoint.coe_ne_infty _
  have hgi : InjOn g H' := fun a ha b hb e => hQ₁i ha hb (OnePoint.coe_injective (hH.injOn
    (hmemW _ (hs₁ a ha)) (hmemW _ (hs₁ b hb))
    (by rw [← hg a ha, e, hg b hb])))
  have himg : g '' H' = Q₂ '' H' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, e⟩ := hval _ (hs₁ z hz)
      refine ⟨w₂ u, hw₂u ▸ mem_image_of_mem _ hu, OnePoint.coe_injective ?_⟩
      rw [hg z hz, show Q₂ (w₂ u) = R₂ u by simp [Q₂]]
      exact e.symm
    · rintro _ ⟨v, hv, rfl⟩
      have hu := hs₂ v hv
      set u := w₂.symm v
      have hlow : moebiusAtInfinity negMatrix (u : OnePoint ℂ) ∈ lowerSphere :=
        image_negMatrix_upperSphere ▸ mem_image_of_mem (moebiusHomeomorph negMatrix)
          (mem_image_of_mem OnePoint.some (show u ∈ {z : ℂ | 0 < z.im} from hu))
      obtain ⟨y, hy, hye⟩ : Ψ (conjSphere (moebiusAtInfinity negMatrix (u : OnePoint ℂ)))
          ∈ f '' U :=
        hfUV ▸ hΨV ▸ mem_image_of_mem Ψ (mapsTo_conjSphere_lower hlow)
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ : y ∈ Φ '' upperSphere := hΦU ▸ hy
      refine ⟨w₁ z, hw₁u ▸ mem_image_of_mem _ hz, OnePoint.coe_injective ?_⟩
      rw [hg _ (hw₁u ▸ mem_image_of_mem _ hz), show Q₁ (w₁ z) = R₁ z by simp [Q₁]]
      have e := hA₁ (z : OnePoint ℂ)
      rw [onePointCongr_coe] at e
      have e2 := hR₂c (u : OnePoint ℂ)
      rw [onePointCongr_coe, ← hye] at e2
      simp only [h', h, ← e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← e2,
        moebiusAtInfinity_inv_apply]
      rfl
  obtain ⟨x, hx⟩ := exists_smul_eq_of_image_eq hQ₂ hQ₂i hgd hgi (M := 1) (by
    rw [himg]
    simp [moebiusAtInfinity_one, H'])
  set X := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) x
  set E := ((w₁.onePointCongr.trans (moebiusHomeomorph X)).trans w₂.onePointCongr.symm).trans
    (moebiusHomeomorph negMatrix)
  have hE : ∀ y, E y =
      moebiusAtInfinity negMatrix
          (w₂.onePointCongr.symm (moebiusAtInfinity X (w₁.onePointCongr y))) :=
    fun y => rfl
  have hw₂s : ∀ y, w₂.onePointCongr.symm (conjSphere y) =
      conjSphere (w₂.onePointCongr.symm y) := fun y => by
    apply w₂.onePointCongr.injective
    rw [Homeomorph.apply_symm_apply, onePointCongr_conjSphere hw₂c, Homeomorph.apply_symm_apply]
  refine ⟨E, (((isSphereQuasiconformal_onePointCongr a₀ a₁ hw₁).trans
    (isSphereQuasiconformal_moebiusHomeomorph X)).trans
      (isSphereQuasiconformal_onePointCongr b₀ b₁ hw₂).symm).trans
      (isSphereQuasiconformal_moebiusHomeomorph negMatrix), fun y => ?_, ?_, ?_⟩
  · rw [hE, hE, onePointCongr_conjSphere hw₁c, ← Uniformisation.conjSphere_moebiusAtInfinity
      (fun i j => by simp [X]), hw₂s, negMatrix_conjSphere]
  · have h2 : w₂.onePointCongr.symm '' upperSphere = upperSphere := by
      conv_lhs => rw [← onePointCongr_image_upperSphere hw₂u, Set.image_image]
      simp only [Homeomorph.symm_apply_apply, Set.image_id']
    rw [show ⇑E = moebiusHomeomorph negMatrix ∘ w₂.onePointCongr.symm ∘ moebiusHomeomorph X ∘
      w₁.onePointCongr from rfl, Set.image_comp, Set.image_comp, Set.image_comp,
      onePointCongr_image_upperSphere hw₁u, image_map_upperSphere, h2, image_negMatrix_upperSphere]
  · rintro _ ⟨z, hz, rfl⟩
    have hwz : 0 < (w₁ z).im := hw₁u.subset (mem_image_of_mem _ hz)
    have h1 := hx ⟨w₁ z, hwz⟩
    rw [moebiusAtInfinity_one, hg _ hwz, show Q₁ (w₁ z) = R₁ z by simp [Q₁]] at h1
    set v := w₂.symm ↑(x • (⟨w₁ z, hwz⟩ : ℍ))
    have hEz : E (z : OnePoint ℂ) = moebiusAtInfinity negMatrix (v : OnePoint ℂ) := by
      rw [hE, onePointCongr_coe, moebiusAtInfinity_map_coe x ⟨w₁ z, hwz⟩]
      rfl
    have e := hA₁ (z : OnePoint ℂ)
    rw [onePointCongr_coe] at e
    have e2 := hR₂c (v : OnePoint ℂ)
    rw [onePointCongr_coe, show R₂ v = Q₂ ↑(x • (⟨w₁ z, hwz⟩ : ℍ)) from rfl, h1] at e2
    simp only [h', h, ← e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one] at e2
    rw [hEz]
    exact conjSphere.injective e2

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- A pairing map goes onto the partner disc. -/
theorem IsValid.f_image (hv : 𝒢.IsValid) (j : J) : 𝒢.f j '' 𝒢.U j = 𝒢.U (𝒢.τ j) := by
  refine Subset.antisymm (hv.mapsTo j).image_subset fun y hy => ?_
  exact ⟨𝒢.f (𝒢.τ j) y, by simpa [hv.τ_τ] using hv.mapsTo (𝒢.τ j) hy,
    by simpa [hv.τ_τ] using hv.leftInv (𝒢.τ j) y hy⟩

/-- **The gluing maps.**  With quasiconformal charts of the discs by the upper half in which the
stabilisers commute with the reflection, there are quasiconformal homeomorphisms `Φ j` carrying
each disc onto the exterior of its partner, inverse in pairs, intertwining the stabilisers as the
pairing maps do, and agreeing on the boundary of the disc with the extended pairing map `Θ j`. -/
theorem IsValid.exists_glueMaps (hv : 𝒢.IsValid) (Ψ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hqc : ∀ j, IsSphereQuasiconformal (Ψ j)) (himg : ∀ j, Ψ j '' upperSphere = 𝒢.U j)
    (hreal : ∀ j, ∀ h ∈ 𝒢.stab j, ∀ x, (Ψ j).symm (sphereMap h (Ψ j (conjSphere x))) =
      conjSphere ((Ψ j).symm (sphereMap h (Ψ j x)))) :
    ∃ Φ Θ : J → OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ j, IsSphereQuasiconformal (Φ j) ∧
      Φ j '' 𝒢.U j = (closure (𝒢.U (𝒢.τ j)))ᶜ ∧ Φ (𝒢.τ j) = (Φ j).symm ∧
      EqOn (Θ j) (𝒢.f j) (𝒢.U j) ∧ EqOn (Φ j) (Θ j) (frontier (𝒢.U j)) ∧
      ∀ h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
        ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x) := by
  have hE : ∀ j, ∃ E : OnePoint ℂ ≃ₜ OnePoint ℂ, IsSphereQuasiconformal E ∧
      (∀ x, E (conjSphere x) = conjSphere (E x)) ∧ E '' upperSphere = lowerSphere ∧
      ∀ x ∈ upperSphere, 𝒢.f j (Ψ j x) = Ψ (𝒢.τ j) (conjSphere (E x)) := fun j =>
    exists_symmetric_extension (hv.quasiconformal j) (hv.isJordanDisc j).isOpen (hv.continuousOn j)
      (LeftInvOn.injOn (f₁' := 𝒢.f (𝒢.τ j)) fun x hx => hv.leftInv j x hx) (hv.f_image j)
      (hqc j) (hqc _) (himg j) (himg _)
  choose E hEq hEc hEu hEf using hE
  refine ⟨fun j => (Ψ j).symm.trans ((E j).trans (Ψ (𝒢.τ j))),
    fun j => (Ψ j).symm.trans ((E j).trans (conjSphere.trans (Ψ (𝒢.τ j)))), fun j => ?_⟩
  have hUp : ∀ j, ∀ u ∈ upperSphere, Ψ j u ∈ 𝒢.U j := fun j u hu => himg j ▸ mem_image_of_mem _ hu
  have hlow : ∀ j, ∀ u ∈ upperSphere, conjSphere (E j u) ∈ upperSphere := fun j u hu =>
    mapsTo_conjSphere_lower (hEu j ▸ mem_image_of_mem _ hu)
  have hsymmE : ∀ u, E (𝒢.τ j) (E j u) = u := by
    refine eq_of_eqOn_upperSphere ((E _).continuous.comp (E j).continuous) continuous_id
      (fun u => by simp only [hEc]) (fun _ => rfl) fun u hu => ?_
    have h1 := hv.leftInv j _ (hUp j u hu)
    rw [hEf j u hu, hEf _ _ (hlow j u hu), hv.τ_τ, hEc, conjSphere_conjSphere] at h1
    exact (Ψ j).injective h1
  have hfront : ∀ u ∈ frontier upperSphere, conjSphere u = u := fun u hu => by
    rw [Uniformisation.isOpen_upperSphere.frontier_eq] at hu
    exact Uniformisation.conjSphere_eq_self hu.2
      (Uniformisation.closure_upperSphere_subset hu.1)
  refine ⟨(hqc j).symm.trans ((hEq j).trans (hqc _)), ?_, ?_, ?_, ?_, ?_⟩
  · have hlo : lowerSphere = (closure upperSphere)ᶜ :=
      Subset.antisymm (fun p hp h => Uniformisation.closure_upperSphere_subset h hp)
        fun p hp => by_contra fun h => hp (Uniformisation.mem_closure_upperSphere h)
    show ((Ψ (𝒢.τ j)) ∘ (E j) ∘ (Ψ j).symm) '' 𝒢.U j = _
    rw [← himg j, Set.image_comp, Set.image_comp,
      Function.LeftInverse.image_image (Ψ j).symm_apply_apply]
    rw [hEu j, hlo, (Ψ _).image_compl, (Ψ _).image_closure, himg]
  · refine Homeomorph.ext fun x => ?_
    refine ((Ψ j).symm.trans ((E j).trans (Ψ (𝒢.τ j)))).injective ?_
    rw [Homeomorph.apply_symm_apply]
    simp only [Homeomorph.trans_apply, hv.τ_τ, Homeomorph.symm_apply_apply]
    have h1 : ∀ y, E j (E (𝒢.τ j) y) = y := fun y => by
      obtain ⟨u, rfl⟩ := (E j).surjective y
      rw [hsymmE]
    rw [h1, Homeomorph.apply_symm_apply]
  · intro y hy
    obtain ⟨u, hu, rfl⟩ : y ∈ Ψ j '' upperSphere := (himg j).symm ▸ hy
    show Ψ _ (conjSphere (E j ((Ψ j).symm (Ψ j u)))) = _
    rw [Homeomorph.symm_apply_apply, hEf j u hu]
  · intro y hy
    obtain ⟨u, hu, rfl⟩ : y ∈ Ψ j '' frontier upperSphere := by
      rwa [(Ψ j).image_frontier, himg]
    show Ψ _ (E j ((Ψ j).symm (Ψ j u))) = Ψ _ (conjSphere (E j ((Ψ j).symm (Ψ j u))))
    rw [Homeomorph.symm_apply_apply, ← hEc, hfront u hu]
  · intro h h' hh hh' hc
    have key : ∀ u, E j ((Ψ j).symm (sphereMap h (Ψ j u))) =
        (Ψ (𝒢.τ j)).symm (sphereMap h' (Ψ (𝒢.τ j) (E j u))) := by
      refine eq_of_eqOn_upperSphere ((E j).continuous.comp ((Ψ j).symm.continuous.comp
          ((continuous_sphereMap h).comp (Ψ j).continuous)))
        ((Ψ _).symm.continuous.comp ((continuous_sphereMap h').comp
          ((Ψ _).continuous.comp (E j).continuous)))
        (fun u => by simp only [hreal j h hh, hEc])
        (fun u => by simp only [hEc, hreal _ h' hh']) fun u hu => ?_
      have hy : sphereMap h (Ψ j u) ∈ 𝒢.U j :=
        (mem_setStabiliser.1 hh.2) ▸ mem_image_of_mem _ (hUp j u hu)
      obtain ⟨v, hv', hve⟩ : sphereMap h (Ψ j u) ∈ Ψ j '' upperSphere := (himg j).symm ▸ hy
      have h1 := hc _ (hUp j u hu)
      rw [hEf j u hu, ← hve, hEf j v hv'] at h1
      simp only [← hve, Homeomorph.symm_apply_apply]
      apply conjSphere.injective
      rw [← hreal _ h' hh', ← h1, Homeomorph.symm_apply_apply]
    intro x
    have hk := key ((Ψ j).symm x)
    rw [Homeomorph.apply_symm_apply] at hk
    show Ψ _ (E j ((Ψ j).symm (sphereMap h x))) = _
    rw [hk, Homeomorph.apply_symm_apply]
    rfl

end GluingData

end Kleinian.Gluing
