/-
The operator form of the quantum representation and the mapping cylinders of a field theory.
-/
import Canon.Lemmas.Bordism.MappingCylinderMap
import Canon.Lemmas.FurtherNotions.CylinderAction.MovedLink
import Canon.Lemmas.FurtherNotions.CylinderAction.Slice
import Canon.Lemmas.FurtherNotions.OperatorAgreement

/-!
# The quantum representation and the mapping cylinders of a field theory

Let `Z` be a theory with framed links and `S` an extended surface.  Where the maps of the cylinder
over `S` with framed links in it come from a linear map `Φ` on the operator space, `Φ` carries the
action of a mapping class on operators to the conjugation by the map of its mapping cylinder.

## Main results

* `FurtherNotions.CylinderAction.apply_rep_comp_map_mappingCylinder`
* `FurtherNotions.CylinderAction.exists_monoidHom_apply_rep_eq_conj`: the same for the action of the
  extended mapping class group on the state space.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold QuantumRep Set Skein

noncomputable section

namespace FurtherNotions.CylinderAction

/-- The map `id × f` of the cylinders moves the thickened surface inside them by `f × id`. -/
theorem cylinderMap_slice {M N : ClosedOrientedManifold 2}
    (f : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier) (h : ℝ → ℝ) (q : M.carrier × ℝ) :
    cylinderMap f (slice M h q) = slice N h (f q.1, q.2) :=
  (cylinderDiffeomorph N).injective (by simp [slice, CGP.cylinderPoint, cylinderMap])

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedLinkTQFT V) {S : ExtendedSurface} {A : ℂˣ}
  {c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ} {d : S.surface.carrier → ℕ}

/-- **The action on operators and the mapping cylinders.**  Let `Φ` send the class of every framed
link `K` of `S × ℝ` to the map of the cylinder `S × [0, 1]` with the link `L`, which is `K` with its
heights read through the sigmoid function.  Then the map of the mapping cylinder of `f`, with any
weight, intertwines `Φ x` with the value of `Φ` at the image of `x` under the class of `f`. -/
theorem apply_rep_comp_map_mappingCylinder
    {Φ : OperatorSpace S.surface.orientation ∅ A c d →ₗ[ℂ] Module.End ℂ (V S)}
    (hΦ : ∀ K (L : FramedLink (𝓡∂ (2 + 1)) (cylinder S.surface).carrier),
      (fun w => ((cylinderDiffeomorph S.surface w).2, ((cylinderDiffeomorph S.surface w).1 : ℝ))) ''
        (L : Set (cylinder S.surface).carrier) = Prod.map id Real.sigmoid '' shadow K →
      Φ (OperatorSpace.mk S.surface.orientation ∅ A c d K) =
        Z.linkMap (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) L)
    {f : OrientedDiffeo S.surface S.surface}
    {φ : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    (hφ : ∀ y, (φ : S.surface.carrier ≃ₜ S.surface.carrier) y = f.1 y)
    (hd : PreservesColours d (QuotientGroup.mk φ : Surface.Mod S.surface.orientation ∅)) (n : ℤ)
    (x : OperatorSpace S.surface.orientation ∅ A c d) :
    Φ (rep S.surface.orientation ∅ A c d (QuotientGroup.mk φ) hd x) ∘ₗ
        Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } =
      Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } ∘ₗ Φ x := by
  have hσ := isHeight_sigmoid
  have hL : ∀ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S.surface.carrier) × ℝ),
      ∃ L : FramedLink (𝓡∂ (2 + 1)) (cylinder S.surface).carrier,
        (L : Set (cylinder S.surface).carrier) = slice S.surface Real.sigmoid '' shadow K ∧
        Φ (OperatorSpace.mk S.surface.orientation ∅ A c d K) =
          Z.linkMap (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) L := by
    intro K
    obtain ⟨K₀, hK₀⟩ := exists_coe_eq_shadow (o := S.surface.orientation) K
    have h := FramedLink.coe_map (contMDiff_slice S.surface hσ) (injective_slice S.surface hσ)
      (preserves_slice S.surface hσ) K₀
    rw [hK₀] at h
    refine ⟨_, h, hΦ K _ ?_⟩
    rw [h, image_image]
    refine image_congr fun q _ => Prod.ext ?_ ?_
    · simp [slice, CGP.cylinderPoint]
    · simp only [slice, CGP.cylinderPoint, Diffeomorph.apply_symm_apply, Prod.map_snd]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hσ.mem_Ioo q.2))]
  have e : (LinearMap.lcomp ℂ _ (Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with
        weight := n })) ∘ₗ Φ ∘ₗ
        (rep S.surface.orientation ∅ A c d (QuotientGroup.mk φ) hd).toLinearMap =
      (LinearMap.llcomp ℂ _ _ _ (Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with
        weight := n })) ∘ₗ Φ := by
    refine LinearMap.ext_on_range (span_range_operatorSpace_mk S.surface.orientation ∅ A c d)
      fun K => ?_
    obtain ⟨K', hK'⟩ := exists_shadow_eq_image φ.2 K
    obtain ⟨L, hL₁, hL₂⟩ := hL K
    obtain ⟨L', hL₁', hL₂'⟩ := hL K'
    have h := linkMap_comp_map_mappingCylinder Z f.1 f.2 n L L' (by
      rw [hL₁', hL₁, hK', image_image, image_image]
      exact image_congr fun q _ => (congrArg (fun y => slice S.surface Real.sigmoid (y, q.2))
        (hφ q.1)).trans (cylinderMap_slice f.1 _ q).symm)
    show Φ (rep S.surface.orientation ∅ A c d (QuotientGroup.mk φ) hd
      (OperatorSpace.mk S.surface.orientation ∅ A c d K)) ∘ₗ _ = _ ∘ₗ Φ _
    rw [rep_mk_of_shadow hd φ rfl hK', hL₂, hL₂']
    exact h
  exact LinearMap.congr_fun e x

/-- **The action on operators and the action on the state space.**  In a theory with framed links
the extended mapping class group acts on the state space by the mapping cylinders; where the maps
of the cylinder with framed links come from a linear map `Φ` on the operator space, `Φ` carries the
quantum representation of a mapping class to the conjugation by its action. -/
theorem exists_monoidHom_apply_rep_eq_conj (S : ExtendedSurface) :
    ∃ ρ : S.extendedMappingClassGroup →* (V S ≃ₗ[ℂ] V S),
      (∀ (f : OrientedDiffeo S.surface S.surface) (n : ℤ), (ρ (IsotopyClass.mk f, n)).toLinearMap =
        Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n }) ∧
      ∀ (A : ℂˣ) (Φ : OperatorSpace S.surface.orientation ∅ A 0 0 →ₗ[ℂ] Module.End ℂ (V S)),
        (∀ K (L : FramedLink (𝓡∂ (2 + 1)) (cylinder S.surface).carrier),
          (fun w => ((cylinderDiffeomorph S.surface w).2,
            ((cylinderDiffeomorph S.surface w).1 : ℝ))) '' (L : Set (cylinder S.surface).carrier) =
              Prod.map id Real.sigmoid '' shadow K →
          Φ (OperatorSpace.mk S.surface.orientation ∅ A 0 0 K) =
            Z.linkMap (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) L) →
        ∀ (f : OrientedDiffeo S.surface S.surface)
          (φ : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)),
          (∀ y, (φ : S.surface.carrier ≃ₜ S.surface.carrier) y = f.1 y) → ∀ (n : ℤ) x,
            Φ (rep S.surface.orientation ∅ A 0 0 (QuotientGroup.mk φ)
                (preservesColours_empty 0 _) x) =
              (ρ (IsotopyClass.mk f, n)).toLinearMap ∘ₗ Φ x ∘ₗ
                (ρ (IsotopyClass.mk f, n)).symm.toLinearMap := by
  obtain ⟨ρ, hρ⟩ := Z.toExtendedTQFTB.exists_monoidHom_mappingCylinder (S := S)
  refine ⟨ρ, hρ, fun A Φ hΦ f φ hφ n x => ?_⟩
  have h := apply_rep_comp_map_mappingCylinder Z hΦ hφ (preservesColours_empty 0 _) n x
  rw [← hρ] at h
  rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc, LinearEquiv.comp_coe,
    LinearEquiv.symm_trans_self]
  rfl

end FurtherNotions.CylinderAction

end
