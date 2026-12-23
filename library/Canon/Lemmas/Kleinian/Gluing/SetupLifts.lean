/-
The deformed matrices over the stabilisers of the discs of a setting.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupLengths

/-!
# The lifts of the curve model in the plane

The stabilisers of the data are all of the stabilisers of the setting.  So, for any homomorphism
`r` that follows a deformation on a group of matrices `K` over the group, the liftable elements go
under `r` exactly to the part of its range over the deformed stabiliser of the disc; these
matrices move the deformed disc as the elements act in its chart, and that part has at most the
index of `K` in its group.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.stabHom_surjective`: all of the stabiliser.
* `Kleinian.Gluing.Setup.IsNormalisation.range_comp_liftHom`: the range.
* `Kleinian.Gluing.Setup.IsNormalisation.moebiusMap_comp_liftHom`: the action in the chart.
* `Kleinian.Gluing.Setup.index_deformed_le`: the bound on the index.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- **The index of the deformed part.**  A subgroup `R` of finite index in a group of the setting
has, deformed, in the deformed stabiliser of a disc at most that index. -/
theorem index_deformed_le (hS : S.IsValid) {y : J} (z : Deformation (S.frame (S.piece y)))
    {R R' : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)}
    (hR : R.relIndex (S.frame (S.piece y)).group ≠ 0)
    (hRR' : ∀ a ∈ R, ∀ b, Conjugates z.map a b → b ∈ R') :
    (R'.comap (z.deformedGroup.subtype.comp (S.discGroup y z).subtype)).index ∈
      Icc 1 (R.relIndex (S.frame (S.piece y)).group) := by
  choose f hf using fun a : S.discStab y => z.exists_conjugates _ (discStab_le hS y a.2)
  let θ : S.discStab y →* S.discGroup y z := MonoidHom.mk'
    (fun a => ⟨⟨f a, a, discStab_le hS y a.2, hf a⟩, a, a.2, hf a⟩) fun a a' =>
    Subtype.ext <| Subtype.ext <| (hf (a * a')).unique fun u => by
      simp only [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hf a _, hf a' _]
  have hθ : Surjective θ := fun b => by
    obtain ⟨a, ha, hab⟩ := b.2
    exact ⟨⟨a, ha⟩, Subtype.ext (Subtype.ext ((hf ⟨a, ha⟩).unique hab))⟩
  set T := R'.comap (z.deformedGroup.subtype.comp (S.discGroup y z).subtype)
  have hle : R.subgroupOf (S.discStab y) ≤ T.comap θ := fun a ha => hRR' _ ha _ (hf a)
  have hne : R.relIndex (S.discStab y) ≠ 0 := fun h =>
    hR (Subgroup.relIndex_eq_zero_of_le_right (discStab_le hS y) h)
  have hdvd : T.index ∣ R.relIndex (S.discStab y) := by
    rw [← Subgroup.index_comap_of_surjective T hθ]
    exact Subgroup.index_dvd_of_le hle
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hne.bot_lt, (Nat.le_of_dvd hne.bot_lt hdvd).trans
    (Subgroup.relIndex_le_of_le_right (discStab_le hS y) hR)⟩

namespace IsNormalisation

variable {ℋ : GluingData I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
  {K : I → Subgroup SL(2, ℂ)} (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ)
  (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hK : S.IsLiftFamily K) {y : J}

/-- **The stabilisers of the data are all of the stabilisers of the setting.** -/
theorem stabHom_surjective (y : J) : Surjective (stabHom hS hN hop y) := by
  rintro ⟨a, ha⟩
  have hag := discStab_le hS y ha
  rw [hN.piece_eq] at hag
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective a
  set m := n (ℋ.piece y)
  have hA : moebius (m⁻¹ * B * m) ∈ ℋ.G (ℋ.piece y) := by
    refine (hN.mem_group _ _).1 ?_
    simpa [m, mul_assoc] using hag
  have hmove : ∀ (a' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ), a' ∈ S.discStab y →
      ∀ u ∈ ℋ.U y, sphereMoebius a' (moebiusAtInfinity m u) ∈
        moebiusAtInfinity m '' ℋ.U y := fun a' ha' u hu => by
    have h := mem_translate_of_mem hS ha' (u := moebiusAtInfinity m u)
      (by rw [hN.translate_one y, hN.piece_eq]; exact mem_image_of_mem _ hu)
    rwa [hN.translate_one y, hN.piece_eq] at h
  have hU : moebius (m⁻¹ * B * m) ∈ setStabiliser (ℋ.U y) := by
    rw [mem_setStabiliser]
    refine subset_antisymm ?_ fun u hu => ?_
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨v, hv, he⟩ := hmove _ ha u hu
      rw [sphereMoebius_mk] at he
      rwa [sphereMap_moebius, moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← he,
        moebiusAtInfinity_inv_apply]
    · obtain ⟨v, hv, he⟩ := hmove _ (inv_mem ha) u hu
      rw [← QuotientGroup.mk_inv, sphereMoebius_mk] at he
      refine ⟨v, hv, ?_⟩
      rw [sphereMap_moebius, moebiusAtInfinity_mul, moebiusAtInfinity_mul, he,
        ← moebiusAtInfinity_mul B, mul_inv_cancel, moebiusAtInfinity_one,
        moebiusAtInfinity_inv_apply]
  refine ⟨⟨_, hA, hU⟩, Subtype.ext (sphereMoebius_injective (Equiv.ext fun p => ?_))⟩
  obtain ⟨u, rfl⟩ := (moebiusHomeomorph m).surjective p
  simp only [moebiusHomeomorph_apply]
  show sphereMoebius (stabMatrix n hop y _) (moebiusAtInfinity m u) = _
  rw [sphereMoebius_stabMatrix, sphereMap_moebius, sphereMoebius_mk, ← moebiusAtInfinity_mul,
    ← moebiusAtInfinity_mul]
  simp [m, mul_assoc]

/-- The lift lies over the element. -/
theorem coe_liftHom (g : liftable hS hN hop K y) :
    ((liftHom hS hN hop hK y g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      stabHom hS hN hop y g := by
  rw [liftHom, MonoidHom.comp_apply, hK.coe_coeInv]
  rfl

variable {z : Deformation (S.frame (S.piece y))} {r : K (S.piece y) →* SL(2, ℂ)}
  (hr : ∀ a : K (S.piece y), Conjugates z.map
    ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (r a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))

include hr in
/-- **The range**: the liftable elements go to the matrices of the range over the deformed
stabiliser. -/
theorem range_comp_liftHom :
    (r.comp (liftHom hS hN hop hK y)).range = r.range ⊓
      ((S.discGroup y z).map z.deformedGroup.subtype).comap
        (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    refine ⟨⟨_, rfl⟩, mem_map_discGroup hS (stabHom hS hN hop y g).2 ?_⟩
    have h := hr (liftHom hS hN hop hK y g)
    rwa [coe_liftHom hS hN hop hK] at h
  · rintro _ ⟨⟨k, rfl⟩, b, ⟨a, ha, hab⟩, hb⟩
    have hka : ((k : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a := by
      refine (hr k).symm.unique (Conjugates.symm ?_)
      rwa [show ((b : z.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        (r k : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from hb] at hab
    obtain ⟨g, hg⟩ := stabHom_surjective hS hN hop y ⟨a, ha⟩
    have hgl : g ∈ liftable hS hN hop K y := ⟨k, by
      rw [Subgroup.coe_subtype, hg]
      exact hka⟩
    refine ⟨⟨g, hgl⟩, congrArg r (hK.injective_coe (S.piece y) ?_)⟩
    show ((liftHom hS hN hop hK y ⟨g, hgl⟩ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = _
    rw [coe_liftHom hS hN hop hK, hg]
    exact hka.symm

include hr in
/-- **The lifted elements move the deformed disc as the elements act in its chart.** -/
theorem moebiusMap_comp_liftHom (g : liftable hS hN hop K y) (v : ℍ) :
    moebiusMap (r (liftHom hS hN hop hK y g)) ((discChart hS hQ y z).toFun v) =
      (discChart hS hQ y z).toFun ↑(discAct hS hQ z (stabHom hS hN hop y g) v) := by
  set c := discChart hS hQ y z
  have hb := hr (liftHom hS hN hop hK y g)
  rw [coe_liftHom hS hN hop hK] at hb
  obtain ⟨w, hw, he⟩ := sphereMoebius_mem_discImage hS (stabHom hS hN hop y g).2 hb
    (c.mapsTo v.im_pos)
  rw [sphereMoebius_mk] at he
  have hd := denom_ne_zero_of_ne_infty (he ▸ OnePoint.coe_ne_infty w)
  refine OnePoint.coe_injective ?_
  rw [toFun_discAct hS hQ _ hb, (planeMap_mem (map_discGroup_mapsTo hS)
    (mem_map_discGroup hS (stabHom hS hN hop y g).2 hb) (c.mapsTo v.im_pos)).2.2, sphereMoebius_mk,
    moebiusAtInfinity_coe_of_ne hd]

end IsNormalisation

end Kleinian.Gluing.Setup
