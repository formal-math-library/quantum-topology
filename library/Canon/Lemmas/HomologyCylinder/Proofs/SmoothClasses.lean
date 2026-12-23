/-
The mapping classes of a surface with one boundary circle by diffeomorphisms.
-/
import Canon.Lemmas.Checks.Surface.Proofs.BorderedSmoothing
import Canon.Lemmas.Checks.Surface.Proofs.MarkedIsotopy
import Canon.Lemmas.Links2.Proofs.Surface.BoundaryAction

/-!
# Mapping classes of `Σ_{g,1}` by diffeomorphisms

The mapping class group of a surface with one boundary circle is made of its homeomorphisms.  For
every smooth structure it is the group of the diffeomorphisms which fix the boundary pointwise,
modulo smooth isotopies through such diffeomorphisms.

## Main results

* `Checks.SmoothClasses.exists_surjective_diffeomorph_class`.
-/

open Set Filter Function Topology Surface
open scoped Manifold ContDiff unitInterval

namespace Checks.SmoothClasses

variable {g : ℕ} (S : OneBoundary g) [ChartedSpace (EuclideanHalfSpace 2) S.carrier]
  [IsManifold (𝓡∂ 2) ∞ S.carrier] (o : Manifold.Orientation (𝓡∂ 2) S.carrier)

/-- Every homeomorphism that fixes the boundary circle becomes a diffeomorphism that does so and
preserves the orientation, after an isotopy of the surface that fixes the circle. -/
theorem exists_mul_mem_diffeoGroup {f : S.carrier ≃ₜ S.carrier} (hf : ∀ x ∈ S.boundary, f x = x) :
    ∃ e ∈ Surface.homeoGroup o (∅ : Set S.carrier),
      Homeomorph.IsotopicThrough (Homeomorph.fixing S.boundary) 1 e ∧
        f * e ∈ diffeoGroup o (∅ : Set S.carrier) := by
  have := S.isOfType.t2Space
  have := S.isOfType.compactSpace
  have := S.isOfType.connectedSpace
  have hb := Published2.Links.Surface.boundary_eq S
  obtain ⟨e, he, hl, hid⟩ := Checks.BorderedSmoothing.exists_isotopic_isLocalDiffeomorph
    (P := (∅ : Set S.carrier)) finite_empty (by simp) f (fun x hx => hf x (hb.subset hx))
    (image_empty _)
  obtain ⟨K, hK, hKb⟩ := he.exists_homotopy
  let F : I → S.carrier ≃ₜ S.carrier := fun t => (show Continuous fun x => K (t, x) from
    K.continuous.comp (by fun_prop)).homeoOfEquivCompactToT2 (f := .ofBijective _ (hK t))
  have hF0 : F 0 = 1 := Homeomorph.ext K.apply_zero
  have hF1 : F 1 = e := Homeomorph.ext K.apply_one
  have hfix : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S.carrier, F t x = x := fun t x hx => hKb t x (.inl hx)
  refine ⟨e, hF1 ▸ mem_homeoGroup_of_isotopy (o := o) K.continuous hF0 hfix 1,
    Homeomorph.isotopicThrough_iff.2 ⟨K.toContinuousMap, K.apply_zero, K.apply_one,
      fun t => ⟨F t, fun x hx => hfix t x (hb.symm.subset hx), fun _ => rfl⟩⟩, ?_⟩
  let Φ : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier :=
    hl.diffeomorphOfBijective (f.bijective.comp e.bijective)
  have hΦ : Φ.toHomeomorph = f * e := Homeomorph.ext fun _ => rfl
  have hx₀ := Published2.Links.Surface.basepoint_mem_boundary S
  exact ⟨⟨⟨Φ.contMDiff, hΦ ▸ Φ.symm.contMDiff, fun x =>
    ((o.preservesAt_id _).congr_of_eventuallyEq
      (hid _ hx₀).symm).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => hl y) (mem_univ _) (mem_univ x)⟩,
    fun x hx => (hid x hx).eq_of_nhds⟩, image_empty _⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S.carrier] [IsManifold (𝓡∂ 2) ∞ S.carrier] in
/-- Every homeomorphism that fixes the boundary circle has a mapping class. -/
theorem fixing_le_homeoGroup : Homeomorph.fixing S.boundary ≤ S.homeoGroup := fun _ hf =>
  ⟨hf, AlgebraicTopology.relativeHomology.map_apply_eq_self_of_eqOn
    ((AlgebraicTopology.subsingleton_homology_univ_iff 2).2 S.subsingleton_homology_two) _ _
    (fun x hx => hf x hx) S.fundamentalClass⟩

/-- A diffeomorphism that fixes the boundary circle preserves the orientation. -/
theorem toHomeomorph_mem_diffeoGroup (φ : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (hφ : ∀ x ∈ S.boundary, φ x = x) : φ.toHomeomorph ∈ diffeoGroup o (∅ : Set S.carrier) := by
  have := S.isOfType.t2Space
  have := S.isOfType.connectedSpace
  obtain ⟨e, he, -, hd⟩ := exists_mul_mem_diffeoGroup S o (f := φ.toHomeomorph) hφ
  have h := mul_mem (diffeoGroup_le_homeoGroup (∅ : Set S.carrier) hd) (inv_mem he)
  rw [mul_inv_cancel_right] at h
  have : Nonempty S.carrier := ⟨S.basepoint⟩
  obtain ⟨x₀, hx₀⟩ := ((𝓡∂ 2).dense_interior (M := S.carrier)).nonempty
  exact ⟨⟨⟨φ.contMDiff, φ.symm.contMDiff, fun x =>
    (BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves h.1 hx₀
      (φ.mdifferentiable (by simp) x₀) (φ.mfderivToContinuousLinearEquiv (by simp)
        x₀).injective).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        isPreconnected_univ (fun y _ => φ.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)⟩,
    h.2.1⟩, image_empty _⟩

include o in
/-- **Mapping classes of `Σ_{g,1}` by diffeomorphisms.**  Let the surface be smooth and oriented.
Every mapping class is the class of a diffeomorphism which fixes the boundary pointwise, and two
such diffeomorphisms have the same class exactly when a smooth family of them joins the two. -/
theorem exists_surjective_diffeomorph_class :
    ∃ c : {φ : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier // ∀ x ∈ S.boundary, φ x = x} →
        S.MappingClassGroup,
      (∀ φ (f : S.homeoGroup), (∀ x, φ.1 x = (f : S.carrier ≃ₜ S.carrier) x) →
        c φ = S.mappingClass f) ∧ Surjective c ∧
      ∀ φ ψ, c φ = c ψ ↔ ∃ F : ℝ → {φ : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier //
          ∀ x ∈ S.boundary, φ x = x},
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.carrier => (F p.1).1 p.2) ∧
          F 0 = φ ∧ F 1 = ψ := by
  have hb := Published2.Links.Surface.boundary_eq S
  let D (f : S.carrier ≃ₜ S.carrier) (hf : f ∈ diffeoGroup o (∅ : Set S.carrier)) :
      {φ : S.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier // ∀ x ∈ S.boundary, φ x = x} :=
    ⟨⟨f.toEquiv, contMDiff_of_mem_diffeoGroup hf, contMDiff_symm_of_mem_diffeoGroup hf⟩,
      fun x hx => hf.1.2 x (hb.symm.subset hx)⟩
  refine ⟨fun φ => S.mappingClass ⟨φ.1.toHomeomorph, fixing_le_homeoGroup S φ.2⟩,
    fun φ f h => congrArg S.mappingClass (Subtype.ext (Homeomorph.ext h)), fun c => ?_,
    fun φ ψ => Homeomorph.mk_eq_mk_iff_isotopicThrough.trans ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨e, -, he, hd⟩ := exists_mul_mem_diffeoGroup S o f.2.1
    refine ⟨D _ hd, Homeomorph.mk_eq_mk_iff_isotopicThrough.2 ?_⟩
    have h := (Homeomorph.IsotopicThrough.refl f.2).mul (he.symm.of_le (fixing_le_homeoGroup S))
    rwa [mul_one] at h
  · have hφ := toHomeomorph_mem_diffeoGroup S o φ.1 φ.2
    have hψ := toHomeomorph_mem_diffeoGroup S o ψ.1 ψ.2
    have h1 := h.mul (.refl (inv_mem h.mem_right))
    rw [mul_inv_cancel] at h1
    have h2 := (Checks.MarkedIsotopy.smoothIsotopicThrough_one_of_isotopic S.isOfType finite_empty
      (empty_subset _) (mul_mem hφ (inv_mem hψ)) (h1.of_le fun m hm =>
        ⟨fun x hx => hm.1 x (hb.subset hx), image_empty _⟩)).mul
          (.refl hψ (contMDiff_of_mem_diffeoGroup hψ))
    rw [inv_mul_cancel_right, one_mul] at h2
    obtain ⟨F, hF, hs, h0, h1⟩ := h2
    exact ⟨fun t => D (F t) (hF t), hs, Subtype.ext (Diffeomorph.ext fun x => congr($h0 x)),
      Subtype.ext (Diffeomorph.ext fun x => congr($h1 x))⟩
  · rintro ⟨F, hs, rfl, rfl⟩
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => (F p.1).1 p.2, hs.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩, fun x => by simp,
      fun x => by simp, fun t => ⟨(F t).1.toHomeomorph, fixing_le_homeoGroup S (F t).2,
        fun _ => rfl⟩⟩

end Checks.SmoothClasses
