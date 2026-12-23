/-
Radial and bounded parabolic points of the group of a tile.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileConical
import Canon.Lemmas.Hyperbolic.Reflection.TileFilled
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Kleinian.GeometricallyFinite.NearestOrbit

/-!
# Radial and bounded parabolic points of a tile

The chords of a set of points at infinity lying in no translate of a cap of a forgotten plane lie in
the tile, where the orbit of the group of the kept planes and the symmetries is nearest. So at such
a point, if it is not isolated in the set, being radial or bounded parabolic on the sphere for the
whole group passes to the group of the tile and the set. The frontier of the translates of a filled
domain is such a set.

## Main results

* `Hyperbolic.RightAngledWalls.IsPermutedBy.isRadialPoint_or_isBoundedParabolicPoint_comap`: the
  inheritance.
* `Hyperbolic.RightAngledWalls.IsForgottenClass.sphereMap_notMem_cap_of_mem_frontier`: the
  frontier of the translates.
-/

open Set Filter Topology
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

/-- A plane nonnegative on a set at infinity is nonnegative on its chords. -/
theorem Wall.value_nonneg_of_mem_chords {J : Set (OnePoint ℂ)} {u : Wall}
    (h : ∀ y ∈ J, 0 ≤ u.idealValue y) {p : UpperHalfSpace} (hp : p ∈ Kleinian.chords J) :
    0 ≤ u.value p := by
  obtain ⟨g, t, ht, h0, h1, rfl⟩ := hp
  obtain ⟨v, hv⟩ := exists_value_apply_eq (moebius g)⁻¹ u
  have hend : ∀ y, moebiusAtInfinity g y ∈ J → 0 ≤ v.idealValue y := fun y hy => by
    have := (idealValue_sphereMap_nonneg_iff hv _).2 (h _ hy)
    rwa [← sphereMap_moebius, sphereMap_inv_apply] at this
  have ha := hend ∞ h1
  have hd := hend ((0 : ℂ) : OnePoint ℂ) h0
  simp only [idealValue_infty] at ha
  simp [idealValue_coe, boundaryValue] at hd
  have e : u.value (g • UpperHalfSpace.mk 0 t ht) = v.value (UpperHalfSpace.mk 0 t ht) := by
    rw [← hv]
    congr 1
    exact (moebius g).inv_apply_self _
  rw [e]
  simp [value, coordN, coordW, coordD]
  positivity

namespace RightAngledWalls

variable {ι : Type*} {P : RightAngledWalls ι} {K A : Set ι}
  {π πA : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

namespace IsPermutedBy

variable (hπ : P.IsPermutedBy π)
include hπ

/-- **Over the set the orbit of the group of the tile is nearest.** -/
theorem exists_dist_smul_base_le (hP : P.IsLocallyFinite) {Λ : Set (OnePoint ℂ)}
    (hcap : ∀ y ∈ Λ, ∀ h ∈ π ⊔ (P.restrict K).group, ∀ i ∉ K,
      sphereMap h y ∉ (P.wall i).cap) :
    ∃ D, ∀ p ∈ Kleinian.chords Λ, ∀ γ ∈ (π ⊔ P.group).comap moebius,
      ∃ h ∈ (π ⊔ (P.restrict K).group).comap moebius,
        dist (h • P.base) p ≤ dist (γ • P.base) p + D := by
  obtain ⟨D, hD⟩ := exists_orientationPreserving_dist_le (π ⊔ (P.restrict K).group) P.base
  refine ⟨D, fun p hp γ hγ => ?_⟩
  obtain ⟨h, hh, hd⟩ := hπ.exists_dist_apply_base_le hP (p := p) (fun h hh i hi => by
    obtain ⟨v, hv⟩ := hπ.exists_wall_value_eq ((sup_le_sup_left (P.restrict_group_le K) π) hh) i
    rw [hv]
    exact v.value_nonneg_of_mem_chords (fun y hy =>
      (Wall.idealValue_sphereMap_nonneg_iff hv _).1 (not_lt.1 (hcap y hy h hh i hi))) hp) hγ
  obtain ⟨h', hh', ⟨B, rfl⟩, hd'⟩ := hD h hh
  refine ⟨B, hh', (dist_triangle _ (h P.base) _).trans ?_⟩
  show dist (moebius B P.base) (h P.base) + _ ≤ dist (moebius γ P.base) p + D
  linarith

/-- **Radial and bounded parabolic points are inherited by the group of a tile.** -/
theorem isRadialPoint_or_isBoundedParabolicPoint_comap (hP : P.IsLocallyFinite)
    [DiscreteTopology ((π ⊔ P.group).comap moebius)] {Λ : Set (OnePoint ℂ)} (htwo : Λ.Nontrivial)
    (hcap : ∀ y ∈ Λ, ∀ h ∈ π ⊔ (P.restrict K).group, ∀ i ∉ K,
      sphereMap h y ∉ (P.wall i).cap)
    {x : OnePoint ℂ} (hx : x ∈ Λ) (hacc : AccPt x (𝓟 Λ))
    (h : Kleinian.IsRadialPoint ((π ⊔ P.group).comap moebius) x ∨
      Kleinian.IsBoundedParabolicPoint ((π ⊔ P.group).comap moebius) univ x) :
    Kleinian.IsRadialPoint ((π ⊔ (P.restrict K).group).comap moebius) x ∨
      Kleinian.IsBoundedParabolicPoint ((π ⊔ (P.restrict K).group).comap moebius) Λ x := by
  obtain ⟨D, hnear⟩ := hπ.exists_dist_smul_base_le hP hcap
  refine h.imp (Kleinian.isRadialPoint_of_near hx htwo hnear) fun hb => ?_
  exact Kleinian.isBoundedParabolicPoint_of_near
    (Subgroup.comap_mono (sup_le_sup_left (P.restrict_group_le K) π)) hx hacc hnear
    ⟨hb.1, hb.2.choose, hb.2.choose_spec.1, hb.2.choose_spec.2.1,
      fun y _ => hb.2.choose_spec.2.2 y (mem_univ y)⟩

end IsPermutedBy

/-- The reflections in planes orthogonal to one keep its cap. -/
theorem sphereMap_mem_cap_iff_of_mem_orthogonal {i : ι}
    {h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hh : h ∈ (P.restrict (P.orthogonalPlanes K {i})).group) (w : OnePoint ℂ) :
    sphereMap h w ∈ (P.wall i).cap ↔ w ∈ (P.wall i).cap := by
  rw [restrict_group] at hh
  induction hh using Subgroup.closure_induction_left generalizing w with
  | one => rw [sphereMap_one]
  | mul_left a ha b _ ih =>
    obtain ⟨k, ⟨-, _, rfl, hk⟩, rfl⟩ := ha
    rw [sphereMap_mul, Wall.sphereMap_refl_mem_cap_iff (by rwa [Wall.inner_comm]), ih]
  | inv_mul_cancel a ha b _ ih =>
    obtain ⟨k, ⟨-, _, rfl, hk⟩, rfl⟩ := ha
    rw [inv_eq_of_mul_eq_one_right (Wall.refl_mul_refl _), sphereMap_mul,
      Wall.sphereMap_refl_mem_cap_iff (by rwa [Wall.inner_comm]), ih]

namespace IsForgottenClass

variable (hA : P.IsForgottenClass π K A πA)
include hA

/-- **The frontier of the translates** of a filled domain lies in no translate of a cap of a
forgotten plane. -/
theorem sphereMap_notMem_cap_of_mem_frontier (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) {y : OnePoint ℂ}
    (hy : y ∈ frontier (⋃ γ : (π ⊔ (P.restrict K).group).comap moebius,
      moebiusAtInfinity γ.1 '' P.filledDomain K A πA))
    {h : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hh : h ∈ π ⊔ (P.restrict K).group) {i : ι}
    (hi : i ∉ K) : sphereMap h y ∉ (P.wall i).cap := fun hc => by
  set U := P.filledDomain K A πA
  have hopen : ∀ γ : SL(2, ℂ), IsOpen (moebiusAtInfinity γ '' U) := fun γ =>
    (Kleinian.Deformation.moebiusHomeomorph γ).isOpenMap _ isOpen_filledDomain
  rw [(isOpen_iUnion fun γ : ((π ⊔ (P.restrict K).group).comap moebius) => hopen γ.1).frontier_eq]
    at hy
  obtain ⟨hcl, hyΩ⟩ := hy
  obtain ⟨_, hN, hmem⟩ := mem_closure_iff.1 hcl _
    ((P.wall i).isOpen_cap.preimage (continuous_sphereMap h)) hc
  obtain ⟨⟨γ, hγ⟩, u, hu, rfl⟩ := mem_iUnion.1 hmem
  -- a point of a translated cap of the class in the cap
  obtain ⟨w, hwN, hw⟩ := mem_closure_iff.1 (filledDomain_subset_closure hu) _
    (((P.wall i).isOpen_cap.preimage (continuous_sphereMap h)).preimage
      (Kleinian.Deformation.moebiusHomeomorph γ).continuous) hN
  obtain ⟨g, hg, c, hc', rfl⟩ := mem_iUnion₂.1 hw
  obtain ⟨j, hj, hcj⟩ := mem_iUnion₂.1 hc'
  have hmove : sphereMap (h * (moebius γ * g)) c ∈ (P.wall i).cap := by
    rw [sphereMap_mul, sphereMap_mul, sphereMap_moebius]
    exact hwN
  obtain ⟨a, ha, i', hi'K, hi', hval, f, hf, f', hf', e⟩ := P.exists_eq_mul_of_mem_cap hP hπ hK
    (hA.notMem j hj) hi (mul_mem hh (mul_mem hγ (hA.tileStab_le hg))) hcj hmove
  have hi'A : i' ∈ A := by
    rcases hi' with rfl | hi'
    · exact hj
    · exact hA.mem_of_inner j hj i' hi'K hi'
  have hfstab : f ∈ P.tileStab K A πA := by
    refine (show (P.restrict (P.orthogonalPlanes K {j})).group ≤ P.tileStab K A πA from ?_) hf
    refine le_trans ?_ le_sup_right
    rw [restrict_group, restrict_group]
    refine Subgroup.closure_mono (image_mono ?_)
    rintro k ⟨hk, _, rfl, hjk⟩
    exact ⟨hk, _, hj, hjk⟩
  refine hyΩ (mem_iUnion.2 ⟨⟨γ, hγ⟩, sphereMap (g * f⁻¹) (sphereMap (a⁻¹ * f'⁻¹) (sphereMap h y)),
    ?_, ?_⟩)
  · refine (sphereMap_image_filledDomain (mul_mem hg (inv_mem hfstab))).subset
      (mem_image_of_mem _ (tileDomain_subset_filledDomain (caps_subset_tileDomain
        (mem_iUnion₂.2 ⟨i', hi'A, ?_⟩))))
    rw [sphereMap_mul, ← Wall.sphereMap_mem_cap_iff hval, sphereMap_apply_inv,
      ← sphereMap_mem_cap_iff_of_mem_orthogonal hf', sphereMap_apply_inv]
    exact hc
  · show moebiusAtInfinity γ _ = y
    rw [← sphereMap_moebius, ← sphereMap_mul, ← sphereMap_mul, ← sphereMap_mul]
    conv_rhs => rw [← sphereMap_one y]
    congr 1
    calc moebius γ * (g * f⁻¹) * (a⁻¹ * f'⁻¹) * h
        = h⁻¹ * (h * (moebius γ * g)) * (f' * a * f)⁻¹ * h := by group
      _ = 1 := by rw [e]; group

end IsForgottenClass

end RightAngledWalls

end Hyperbolic
