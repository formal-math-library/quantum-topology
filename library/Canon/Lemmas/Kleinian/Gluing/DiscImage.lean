/-
The discs in a deformed domain of the gluing setting and their stabilisers.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscSum
import Canon.Lemmas.Kleinian.Gluing.SetupDomain

/-!
# The discs in a deformed domain

A deformation `z` of a group of the gluing setting carries each disc of that group to an open part
of the deformed domain, invariant under the deformed stabiliser; the complementary part of the
domain is open as well, and the translates of these parts cover the domain, each meeting no other.

## Main definitions

* `Kleinian.Gluing.Setup.discImage`: the image of a disc in the deformed plane.
* `Kleinian.Gluing.Setup.discGroup`: the deformed stabiliser.
* `Kleinian.Gluing.Setup.discReps`: representatives of its cosets.

## Main results

* `Kleinian.Gluing.Setup.isOpen_domain_diff_discImage`: the complementary part is open.
* `Kleinian.Gluing.Setup.isPartition_discImage`: the partition of the domain.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {A : Frame} {i : I} {j : J}

/-- The image of the disc `j` under a deformation. -/
def discImage (S : Setup I J) (j : J) (z : Deformation A) : Set ℂ :=
  (↑) ⁻¹' (z.map.onePointCongr '' S.translate j 1)

/-- The deformed elements of the stabiliser of the disc `j`. -/
def discGroup (S : Setup I J) (j : J) (z : Deformation A) : Subgroup z.deformedGroup where
  carrier := {b | ∃ a, S.chart j * a * (S.chart j)⁻¹ ∈ (S.glued j).group ∧
    Conjugates z.map a (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)}
  one_mem' := ⟨1, by simp, fun u => by simp⟩
  mul_mem' := by
    rintro b b' ⟨a, ha, h⟩ ⟨a', ha', h'⟩
    refine ⟨a * a', ?_, fun u => ?_⟩
    · simpa [mul_assoc] using mul_mem ha ha'
    · rw [Subgroup.coe_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, h']
  inv_mem' := by
    rintro b ⟨a, ha, h⟩
    refine ⟨a⁻¹, ?_, fun u => ?_⟩
    · simpa [mul_assoc] using inv_mem ha
    · rw [Subgroup.coe_inv, map_inv, map_inv, Equiv.Perm.eq_inv_iff_eq, ← h, Equiv.Perm.coe_inv,
        Equiv.apply_symm_apply]

/-- Representatives of the cosets of the deformed stabiliser. -/
def discReps (S : Setup I J) (j : J) (z : Deformation A) : Set z.deformedGroup :=
  (Subgroup.exists_isComplement_right (S.discGroup j z) 1).choose

/-- They represent each coset once. -/
theorem isComplement_discReps (S : Setup I J) (j : J) (z : Deformation A) :
    Subgroup.IsComplement (S.discGroup j z : Set z.deformedGroup) (S.discReps j z) :=
  (Subgroup.exists_isComplement_right (S.discGroup j z) 1).choose_spec.1

variable {z : Deformation A}

/-- The image of a disc is open. -/
theorem isOpen_discImage (hS : S.IsValid) : IsOpen (S.discImage j z) :=
  (z.map.onePointCongr.isOpenMap _ (S.isOpen_translate hS j 1)).preimage OnePoint.continuous_coe

/-- The stabiliser preserves the translate. -/
theorem mem_translate_of_mem (hS : S.IsValid) {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : S.chart j * a * (S.chart j)⁻¹ ∈ (S.glued j).group) {u : OnePoint ℂ}
    (hu : u ∈ S.translate j 1) : sphereMoebius a u ∈ S.translate j 1 := by
  simp only [translate, mem_preimage, mul_one] at hu ⊢
  have h := hS.mapsTo j _ ha hu
  dsimp only at h
  rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
    Equiv.Perm.mul_apply] at h

/-- On the domain the maps of the deformed group are those of the sphere. -/
theorem coe_planeMap_deformedGroup (b : z.deformedGroup) {w : ℂ} (hw : w ∈ z.domain) :
    ((planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w : ℂ) : OnePoint ℂ) =
      sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (w : OnePoint ℂ) :=
  coe_planeMap _ (z.sphereMoebius_ne_infty b.2 hw)

/-- The deformed stabiliser preserves the image of its disc. -/
theorem mem_discImage_iff (hS : S.IsValid) {b : z.deformedGroup} (hb : b ∈ S.discGroup j z)
    {w : ℂ} (hw : w ∈ z.domain) :
    planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w ∈ S.discImage j z ↔
      w ∈ S.discImage j z := by
  have key : ∀ {b : z.deformedGroup}, b ∈ S.discGroup j z → ∀ u,
      u ∈ z.map.onePointCongr '' S.translate j 1 →
      sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈
        z.map.onePointCongr '' S.translate j 1 := by
    rintro b ⟨a, ha, h⟩ _ ⟨u, hu, rfl⟩
    exact ⟨_, mem_translate_of_mem hS ha hu, h u⟩
  simp only [discImage, mem_preimage, coe_planeMap_deformedGroup b hw]
  refine ⟨fun h => ?_, key hb _⟩
  simpa using key (inv_mem hb) _ h

section Frame

variable {z : Deformation (S.frame i)}

/-- The images of the discs of the group lie in the domain. -/
theorem discImage_subset (hS : S.IsValid) (hj : S.piece j = i) :
    S.discImage j z ⊆ z.domain := by
  obtain rfl := hj
  rintro w ⟨u, hu, hw⟩
  show (w : OnePoint ℂ) ∉ _
  rw [← hw, z.map.onePointCongr.injective.mem_set_image]
  exact notMem_boundary_of_mem_translate hS (one_mem _) hu

/-- The rest of the domain is open. -/
theorem isOpen_domain_diff_discImage [Countable J] (hS : S.IsValid) (hj : S.piece j = i) :
    IsOpen (z.domain \ S.discImage j z) := by
  obtain rfl := hj
  have hcl : IsClosed ((S.frame (S.piece j)).boundary ∪ S.translate j 1) := by
    refine isClosed_iff_frequently.2 fun u hu => by_contra fun hn => hu ?_
    simp only [mem_union, not_or] at hn
    obtain ⟨k, hk, g, hg, hmem⟩ := hS.cover _ u hn.1
    refine eventually_of_mem ((S.isOpen_translate hS k g).mem_nhds hmem) fun v hv hv' => ?_
    rcases hv' with h | h
    · rw [← hk] at hg h
      exact notMem_boundary_of_mem_translate hS hg hv h
    · exact hn.2 (translate_eq_of_nonempty_inter hS hk.symm (one_mem _) hg ⟨v, h, hv⟩ ▸ hmem)
  have : z.domain \ S.discImage j z =
      (↑) ⁻¹' (z.map.onePointCongr ''
        ((S.frame (S.piece j)).boundary ∪ S.translate j 1))ᶜ := by
    ext w
    simp only [Set.mem_sdiff, image_union, compl_union, preimage_inter, mem_inter_iff]
    exact Iff.rfl
  rw [this]
  exact (z.map.onePointCongr.isClosedMap _ hcl).isOpen_compl.preimage OnePoint.continuous_coe

/-- **The translates of the images of the discs partition the domain.** -/
theorem isPartition_discImage (hS : S.IsValid) (z : Deformation (S.frame i)) :
    IsPartition (fun b : z.deformedGroup => planeMap b) z.domain
      (fun j : {j // S.piece j = i} => S.discImage j z) (fun j => S.discGroup j z)
      fun j => S.discReps j z where
  isOpen _ := isOpen_discImage hS
  subset j := discImage_subset hS j.2
  mapsTo j b hb w hw := (mem_discImage_iff hS hb (discImage_subset hS j.2 hw)).2 hw
  isComplement _ := isComplement_discReps _ _ _
  precise := by
    rintro ⟨j, hj⟩ ⟨k, hk⟩ b ⟨_, ⟨w, hw, rfl⟩, hwk⟩
    obtain rfl := hj
    obtain ⟨a, ha, hab⟩ := b.2
    have hdom := discImage_subset hS rfl hw
    obtain ⟨u, hu, hu'⟩ := hw
    rw [discImage, mem_preimage, coe_planeMap_deformedGroup b hdom, ← hu', ← hab u,
      z.map.onePointCongr.injective.mem_set_image] at hwk
    obtain ⟨rfl, hg⟩ := hS.precise j k hk.symm a ha
      ⟨u, hu, by simpa using (S.mem_translate_mul (g := 1)).2 hwk⟩
    exact ⟨rfl, a, hg, hab⟩
  cover := ae_of_all _ fun w hw => by
    obtain ⟨u, hu⟩ := z.map.onePointCongr.surjective (w : OnePoint ℂ)
    have hnb : u ∉ (S.frame i).boundary := fun h => hw (hu ▸ mem_image_of_mem _ h)
    obtain ⟨j, hj, g, hg, hmem⟩ := hS.cover i u hnb
    obtain ⟨c, hc⟩ := z.exists_conjugates g hg
    set b : z.deformedGroup := ⟨c, g, hg, hc⟩
    refine ⟨⟨j, hj⟩, b⁻¹, planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w, ?_, ?_⟩
    · show _ ∈ _ '' _
      rw [coe_planeMap_deformedGroup b hw, ← hu, ← hc]
      exact mem_image_of_mem _ (S.mem_translate_mul.1 (by rwa [one_mul]))
    · refine OnePoint.coe_injective ?_
      have hbw : planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w ∈ z.domain := by
        obtain ⟨a, ha, hab⟩ := b.2
        show ((planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) w : ℂ) :
          OnePoint ℂ) ∉ _
        rw [coe_planeMap_deformedGroup b hw, ← hu, ← hab,
          z.map.onePointCongr.injective.mem_set_image]
        intro h
        refine hnb ?_
        simpa using (S.frame i).mapsTo a⁻¹ (inv_mem ha) _ h
      rw [coe_planeMap_deformedGroup _ hbw, coe_planeMap_deformedGroup b hw, Subgroup.coe_inv,
        map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

end Frame

end Kleinian.Gluing.Setup
