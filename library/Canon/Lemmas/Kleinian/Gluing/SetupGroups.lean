/-
The torsion-free groups of the short curves in a normalisation of atoroidal gluing data.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupShort
import Canon.Lemmas.Kleinian.Gluing.StepGroups
import Canon.Lemmas.Kleinian.Gluing.SetupCurves

/-!
# The groups of the short curves

In a normalisation of valid atoroidal data with finitely generated groups one family of
torsion-free matrix groups over the groups is deformed, at every point, to discrete torsion-free
groups that are normal over the deformed groups and in which the part over the stabiliser of a
disc never lies wholly in that of another translate.

## Main results

* `Kleinian.Gluing.Setup.IsTorsionFreePart.isLiftFamily`: the parts form a lift family.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_stepGroups`: the groups.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- Torsion-free parts form a lift family. -/
theorem IsTorsionFreePart.isLiftFamily {K : I → Subgroup SL(2, ℂ)}
    (hK : ∀ i, S.IsTorsionFreePart i (K i)) : S.IsLiftFamily K where
  mem i g hg := (hK i).le hg
  torsionFree i := (hK i).torsionFree
  relIndex_ne_zero i h := by
    set π := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
    have hM : (S.matrices i).map π = (S.frame i).group :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
    have hker : π.ker ≤ S.matrices i := fun a ha => by
      show π a ∈ (S.frame i).group
      rw [MonoidHom.mem_ker.1 ha]
      exact one_mem _
    rw [MonoidHom.range_comp, Subgroup.range_subtype, ← hM, Subgroup.relIndex_map_map,
      sup_eq_left.2 hker] at h
    exact (hK i).relIndex_ne_zero (Nat.eq_zero_of_zero_dvd
      (h ▸ Subgroup.relIndex_dvd_of_le_left _ le_sup_left))

variable {i : I} {z : Deformation (S.frame i)} {R : S.matrices i →* SL(2, ℂ)}

/-- A matrix over the deformed group is a deformed matrix up to sign. -/
theorem IsDeformationHom.exists_eq_or_eq_neg (hR : IsDeformationHom z R) {m : SL(2, ℂ)}
    (hm : (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ z.deformedGroup) :
    ∃ g : S.matrices i, m = R g ∨ m = -R g := by
  obtain ⟨a, ha, hab⟩ := hm
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨⟨A, ha⟩, eq_or_eq_neg_of_coe_eq (hab.unique (hR.conjugates ⟨A, ha⟩))⟩

variable {ℋ : GluingData I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- **Another translate is not stabilised** by all of the deformed part of a stabiliser. -/
theorem IsNormalisation.exists_notMem_stabiliserLift (hN : S.IsNormalisation ℋ n Φ)
    (hS : S.IsValid) (hv : ℋ.IsValid) (hat : ℋ.IsAtoroidal) {j k : J}
    (hop : ℋ.G (S.piece j) ≤ orientationPreserving) {K : Subgroup SL(2, ℂ)}
    (hK : S.IsTorsionFreePart (S.piece j) K) {z : Deformation (S.frame (S.piece j))}
    {R₀ : S.matrices (S.piece j) →* SL(2, ℂ)} (hR₀ : IsDeformationHom z R₀)
    (hk : S.piece k = S.piece j) (b : z.deformedGroup) {u : ℂ}
    (hu : u ∈ z.domain \ S.discImage j z)
    (hbu : planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈ S.discImage k z) :
    ∃ a ∈ stabiliserLift z ((K.subgroupOf (S.matrices (S.piece j))).map R₀) j,
      (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out * a *
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out⁻¹ ∉
          stabiliserLift z ((K.subgroupOf (S.matrices (S.piece j))).map R₀) k := by
  obtain ⟨hud, huj⟩ := hu
  set B := (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out
  obtain ⟨g, hg⟩ := hR₀.exists_eq_or_eq_neg (m := B) (by rw [QuotientGroup.out_eq']; exact b.2)
  have hBg : (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (R₀ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    rw [← QuotientGroup.out_eq' (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)]
    rcases hg with h | h <;> rw [show (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out = B
      from rfl, h]
    exact coe_neg_eq _
  -- the translate of `k` that meets the exterior of `j`
  obtain ⟨p, hp⟩ := z.map.onePointCongr.surjective (u : OnePoint ℂ)
  have hne : S.translate k ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ≠
      S.translate j 1 := fun e => huj <| by
    refine ⟨p, e ▸ ?_, hp⟩
    rw [← one_mul ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S.mem_translate_mul]
    have h := hbu
    rwa [discImage, mem_preimage, coe_planeMap_deformedGroup b hud, hBg, ← hp,
      ← hR₀.conjugates g p, z.map.onePointCongr.injective.mem_set_image] at h
  obtain ⟨a, ⟨haK, haj⟩, hna⟩ := hN.exists_notMem hS hv hat hop rfl hk hK g.2 hne
  set a₀ : S.matrices (S.piece j) := ⟨a, hK.le haK⟩
  refine ⟨R₀ a₀, ⟨⟨a₀, haK, rfl⟩,
    ⟨⟨_, hR₀.mem_deformedGroup a₀⟩, ⟨_, haj, hR₀.conjugates a₀⟩, rfl⟩⟩, fun hmem => hna ?_⟩
  have hconj : B * R₀ a₀ * B⁻¹ = R₀ (g * a₀ * g⁻¹) := by
    rw [map_mul, map_mul, map_inv]
    rcases hg with h | h <;> rw [h]
    simp
  rw [hconj] at hmem
  obtain ⟨-, d, ⟨a', ha', hd⟩, hd'⟩ := hmem
  have he : a' = (((g * a₀ * g⁻¹ : S.matrices (S.piece j)) : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
    refine (Conjugates.symm hd).unique (Conjugates.symm ?_)
    rw [show ((d : z.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (R₀ (g * a₀ * g⁻¹) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from hd']
    exact hR₀.conjugates _
  subst he
  exact ha'


/-- **The groups of the short curves.** -/
theorem IsNormalisation.exists_stepGroups (hN : S.IsNormalisation ℋ n Φ) (hS : S.IsValid)
    (hv : ℋ.IsValid) (hat : ℋ.IsAtoroidal) (hop : ∀ i, ℋ.G i ≤ orientationPreserving)
    (hfg : ∀ i, (ℋ.G i).FG) :
    ∃ K : I → Subgroup SL(2, ℂ), S.IsLiftFamily K ∧
      ∃ r : (∀ i, Space (S.frame i)) → ∀ i, K i →* SL(2, ℂ),
        (∀ w i (a : K i), Conjugates (w i).rep.map
          ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (r w i a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
        (∀ w i, DiscreteTopology (r w i).range) ∧
        (∀ w i, ∀ g ∈ (r w i).range, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) ∧
        (∀ w i, ∀ g ∈ (r w i).range,
          (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w i).rep.deformedGroup) ∧
        (∀ w i (m : SL(2, ℂ)),
          (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w i).rep.deformedGroup →
            ∀ g ∈ (r w i).range, m * g * m⁻¹ ∈ (r w i).range) ∧
        ∀ w j k (b : (w (S.piece j)).rep.deformedGroup), S.piece k = S.piece j →
          (∃ u ∈ (w (S.piece j)).rep.domain \ S.discImage j (w (S.piece j)).rep,
            planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈
              S.discImage k (w (S.piece j)).rep) →
          ∃ a ∈ stabiliserLift (w (S.piece j)).rep (r w (S.piece j)).range j,
            (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out * a *
              (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out⁻¹ ∉
                stabiliserLift (w (S.piece j)).rep (r w (S.piece j)).range k := by
  choose K hK using fun i => hN.exists_torsionFreePart hv (hop i) (hfg i)
  choose R hR using fun (w : ∀ i, Space (S.frame i)) i => exists_deformationHom (w i).rep
  set r := fun (w : ∀ i, Space (S.frame i)) i =>
    (R w i).comp (Subgroup.inclusion (hK i).le)
  have hrange : ∀ w i, (r w i).range = ((K i).subgroupOf (S.matrices i)).map (R w i) :=
      fun w i => by
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  have hr : ∀ w i (a : K i), Conjugates (w i).rep.map
      ((a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (r w i a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun w i a =>
    (hR w i).conjugates (Subgroup.inclusion (hK i).le a)
  refine ⟨K, IsTorsionFreePart.isLiftFamily hK, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro w i
    rw [hrange]
    exact (hR w i).discreteTopology (hK i)
  · intro w i
    rw [hrange]
    exact (hR w i).torsionFree (hK i)
  · intro w i g hg
    obtain ⟨a, rfl⟩ := hg
    exact (hR w i).mem_deformedGroup _
  · intro w i m hm g hg
    rw [hrange] at hg ⊢
    obtain ⟨g₀, h | h⟩ := (hR w i).exists_eq_or_eq_neg hm <;> rw [h]
    · exact (hK i).conj_mem_map g₀ hg
    · simpa using (hK i).conj_mem_map g₀ hg
  intro w j k b hk ⟨u, hu, hbu⟩
  rw [hrange]
  exact hN.exists_notMem_stabiliserLift hS hv hat (hop _) (hK _) (hR w _) hk b hu hbu

end Kleinian.Gluing.Setup
