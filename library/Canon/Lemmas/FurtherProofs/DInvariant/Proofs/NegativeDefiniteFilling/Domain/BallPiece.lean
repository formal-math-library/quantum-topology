import Canon.Lemmas.NegativeDefiniteFilling.Domain.Excision
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Canon.Lemmas.SingularCohomology.Chains

/-!
# A contractible piece

Let `W` be a gluing of a contractible bordism and of `V` along a seam without rational classes
of degree one and two.  Then the rational classes of degree two of `W` are those of `V`, and
`W` has classes of degree one only if `V` has them, the other way round when the seam is
connected.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.forget_injective_one`: degree one
  relative to a path-connected set.
* `FurtherProofs.DInvariant.FloerAnalysis.bijective_map_right_of_contractible`: classes of degree
  two.
* `FurtherProofs.DInvariant.FloerAnalysis.subsingleton_right_of_seam`,
  `FurtherProofs.DInvariant.FloerAnalysis.subsingleton_of_contractible`: classes of degree one. -/

open scoped Manifold ContDiff

open Set Function Topology AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant

/-- Relative to a path-connected set, forgetting is injective in degree one. -/
theorem AlgebraicTopology.relativeCohomology.forget_injective_one {R A : Type} [CommRing R]
    [AddCommGroup A] [Module R A] {X : Type} [TopologicalSpace X] {S : Set X}
    [PathConnectedSpace ↥S] : Injective (relativeCohomology.forget R X A S 1) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨g, hg⟩ := mem_singularCoboundaries_succ_iff.1
    ((singularCohomologyB.mk_eq_zero_iff (φ := ⟨φ.1, φ.2.2⟩)).1 hc)
  replace hg : singularCoboundary R X A 0 g = φ.1 := hg
  obtain ⟨s₀⟩ : Nonempty ↥S := inferInstance
  let a := g (SingularSimplex.vertexAt s₀.1)
  have hS : ∀ x ∈ S, g (SingularSimplex.vertexAt x) = a := fun x hx => by
    let γ : Path s₀.1 x :=
      (PathConnectedSpace.somePath s₀ (⟨x, hx⟩ : ↥S)).map continuous_subtype_val
    have h0 : φ.1 (SingularSimplex.ofPath γ) = 0 :=
      mem_relativeCochains_iff_forall.1 φ.2.1 _ fun t => by
        rw [SingularSimplex.toMap_ofPath]
        exact (PathConnectedSpace.somePath s₀ (⟨x, hx⟩ : ↥S) _).2
    rw [← hg, singularCoboundary_zero_ofPath, sub_eq_zero] at h0
    exact h0
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show φ.1 ∈ relativeCoboundaries R X A S 1
  refine mem_relativeCoboundaries_succ_iff.2 ⟨g - fun _ => a, ?_, ?_⟩
  · refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hx : x ∈ S := by simpa [SingularSimplex.vertexAt] using hσ default
    exact sub_eq_zero.2 (hS x hx)
  · have hc0 : (fun _ => a : singularCochain X A 0) ∈ singularCocyclesB R X A 0 :=
      mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl
    rw [map_sub, hg, mem_singularCocycles_iff.1 hc0, sub_zero]

end FurtherProofs.DInvariant

namespace FurtherProofs.DInvariant.FloerAnalysis

variable {A S P : BordismB.ClosedOrientedManifold 3} {B : BordismB A S} {V : BordismB S P}
  {W : BordismB A P} {j₁ : B.carrier → W.carrier} {j : V.carrier → W.carrier}

variable (h : BordismB.IsGluing B V W j₁ j) [ContractibleSpace B.carrier]
  [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 1)]

omit [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 1)] in
include h in
/-- The image of a contractible piece has no classes in positive degrees. -/
private theorem subsingleton_range (k : ℕ) :
    Subsingleton (singularCohomologyB ℚ ↥(range j₁) ℚ (k + 1)) := by
  have : ContractibleSpace ↥(range j₁) :=
    (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding.toHomeomorph.symm
      |>.contractibleSpace
  exact subsingleton_singularCohomology_of_contractibleSpace ℚ _ ℚ (Nat.succ_ne_zero k)

include h

omit [ContractibleSpace B.carrier] [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 1)] in
/-- The seam lies in the image of the first piece. -/
private theorem mapsTo_seam :
    MapsTo (⟨j, h.continuous_right⟩ : C(V.carrier, W.carrier)) (range V.inEnd) (range j₁) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨_, DFunLike.congr_fun h.comp_outEnd_eq_comp_inEnd y⟩

omit h [ContractibleSpace B.carrier] [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 1)] in
/-- Excised classes and absolute classes. -/
private theorem forget_map_comp {U U' : Type} [TopologicalSpace U] [TopologicalSpace U']
    {T : Set U} {T' : Set U'} (f : C(U, U')) (hf : MapsTo f T T') (k : ℕ)
    (d : relativeCohomology ℚ U' ℚ T' k) :
    relativeCohomology.forget ℚ U ℚ T k (relativeCohomology.map ℚ ℚ k f hf d) =
      singularCohomologyB.map ℚ ℚ k f (relativeCohomology.forget ℚ U' ℚ T' k d) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  rfl

/-- **Classes of degree two**: those of the gluing are those of the other piece. -/
theorem bijective_map_right_of_contractible [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 2)] :
    Bijective (singularCohomologyB.map ℚ ℚ 2 (⟨j, h.continuous_right⟩ : C(_, W.carrier))) := by
  let e : S.carrier ≃ₜ ↥(range V.inEnd) :=
    V.isClosedEmbedding_inCollar_zero.isEmbedding.toHomeomorph
  have : Subsingleton (singularCohomologyB ℚ ↥(range V.inEnd) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton (singularCohomologyB ℚ ↥(range V.inEnd) ℚ (1 + 1)) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2 e.toHomotopyEquiv).toEquiv.subsingleton
  have := subsingleton_range h 0
  have : Subsingleton (singularCohomologyB ℚ ↥(range j₁) ℚ (1 + 1)) := subsingleton_range h 1
  refine (Bijective.of_comp_iff _ (relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ
    (X := W.carrier) (S := range j₁) (n := 1))).1 ?_
  rw [show (singularCohomologyB.map ℚ ℚ 2 (⟨j, h.continuous_right⟩ : C(_, W.carrier))) ∘
      relativeCohomology.forget ℚ W.carrier ℚ (range j₁) (1 + 1) =
      relativeCohomology.forget ℚ V.carrier ℚ (range V.inEnd) (1 + 1) ∘
        relativeCohomology.map ℚ ℚ 2 ⟨j, h.continuous_right⟩ (mapsTo_seam h) from
    funext fun d => (forget_map_comp _ _ _ d).symm]
  exact (relativeCohomology.forget_bijective_of_subsingleton ℚ ℚ).comp
    (h.bijective_relativeCohomology_right ℚ 2 (mapsTo_seam h))

omit [ContractibleSpace B.carrier] in
/-- **Classes of degree one of the other piece**, whatever the first one is. -/
theorem subsingleton_right_of_seam [Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1)] :
    Subsingleton (singularCohomologyB ℚ V.carrier ℚ 1) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨v, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set V.carrier) = ∅) 1).2 v
  let e : S.carrier ≃ₜ ↥(range V.inEnd) :=
    V.isClosedEmbedding_inCollar_zero.isEmbedding.toHomeomorph
  have : Subsingleton (singularCohomologyB ℚ ↥(range V.inEnd) ℚ 1) :=
    (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1 e.toHomotopyEquiv).toEquiv.subsingleton
  have : Subsingleton (relativeCohomology ℚ ↥(range V.inEnd) ℚ
      (Subtype.val ⁻¹' (∅ : Set V.carrier)) 1) :=
    (relativeCohomology.forget_injective_of_eq_empty ℚ ℚ preimage_empty 1).subsingleton
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ 1
    (mapsTo_empty _ (range V.inEnd)) (fun _ hx => hx) v (Subsingleton.elim _ _)
  obtain ⟨d, rfl⟩ := (h.bijective_relativeCohomology_right ℚ 1 (mapsTo_seam h)).2 d
  rw [relativeCohomology.forget_map_id, forget_map_comp,
    Subsingleton.elim (relativeCohomology.forget ℚ W.carrier ℚ (range j₁) 1 d) 0, map_zero]

omit [Subsingleton (singularCohomologyB ℚ S.carrier ℚ 1)] in
/-- **Classes of degree one of the gluing**, when the seam is path connected. -/
theorem subsingleton_of_contractible [PathConnectedSpace S.carrier]
    [Subsingleton (singularCohomologyB ℚ V.carrier ℚ 1)] :
    Subsingleton (singularCohomologyB ℚ W.carrier ℚ 1) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨c, rfl⟩ := (relativeCohomology.forget_empty_bijective ℚ ℚ
    (rfl : (∅ : Set W.carrier) = ∅) 1).2 c
  have := subsingleton_range h 0
  have : Subsingleton (relativeCohomology ℚ ↥(range j₁) ℚ
      (Subtype.val ⁻¹' (∅ : Set W.carrier)) 1) :=
    (relativeCohomology.forget_injective_of_eq_empty ℚ ℚ preimage_empty 1).subsingleton
  obtain ⟨d, rfl⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ 1
    (mapsTo_empty _ (range j₁)) (fun _ hx => hx) c (Subsingleton.elim _ _)
  have : PathConnectedSpace ↥(range V.inEnd) :=
    (V.isClosedEmbedding_inCollar_zero.isEmbedding.toHomeomorph).surjective.pathConnectedSpace
      V.isClosedEmbedding_inCollar_zero.isEmbedding.toHomeomorph.continuous
  have hd : d = 0 := (h.bijective_relativeCohomology_right ℚ 1 (mapsTo_seam h)).1
    (relativeCohomology.forget_injective_one (by
      rw [map_zero, forget_map_comp, Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 _ _) 0,
        map_zero]))
  rw [hd, map_zero, map_zero]

end FurtherProofs.DInvariant.FloerAnalysis

end
