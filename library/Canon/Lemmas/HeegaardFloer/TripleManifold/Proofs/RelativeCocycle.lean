/-
Relative cocycles of the four-manifold of a Heegaard triple with given periods.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.RelativePairing
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported

/-!
# Relative cocycles with given periods

A homomorphism on the two-cycles of the four-manifold of a Heegaard triple which is zero on the
boundaries and on the cycles over the vertices of the triangle is the evaluation of a rational
cocycle relative to the boundary.  So every pair `A`, `B` of combinations of the circles of the
first two families whose difference is one of the circles of the third family comes from a relative
class.

## Main results

All names are in the namespace `FloerAnalysis.TripleManifold`.

* `exists_relativeCocycle_eval`: relative cocycles with given periods.
* `IsRelationPair.exists_hasRelation`: the relative class of a pair.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer Bruschlinsky Module SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- **Periods of relative cocycles**: a homomorphism on the two-cycles which is zero on boundaries
and on the cycles over the vertices is the evaluation of a rational cocycle relative to the
boundary. -/
theorem exists_relativeCocycle_eval {S : Type} [TopologicalSpace S] {d : ℕ}
    {ι : Fin 3 → S → Manifold3.handlebody d} {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}
    {T : Set X} (hT : ∀ x, x ∈ T ↔ ∃ m, shadow h x = vertex m)
    (l : relativeCycles X (∅ : Set X) 2 →ₗ[ℤ] ℚ)
    (hB : ∀ (w : singularChain X 3) (ζ : relativeCycles X (∅ : Set X) 2),
      (ζ : singularChain X 2) = singularChainBoundary X 3 w → l ζ = 0)
    (hF : ∀ m, ∀ ζ : relativeCycles X (∅ : Set X) 2,
      (ζ : singularChain X 2) ∈ singularChainsIn X {x | shadow h x = vertex m} 2 → l ζ = 0) :
    ∃ φ : relativeCocycles ℚ X ℚ T 2, ∀ ζ : relativeCycles X (∅ : Set X) 2,
      Finsupp.linearCombination ℤ φ.1 (ζ : singularChain X 2) = l ζ := by
  have hA : Module.Baer ℤ ℚ := Module.Baer.of_divisible ℚ
  obtain ⟨φ, -, hφ, hl⟩ := exists_isVanishingOn_cocycle_eq (R := ℚ) hA l
    (fun ζ hζ => hF 0 ζ (singularChainsIn_mono (empty_subset _) 2 hζ)) hB
  have hφ' : φ ∈ relativeCocycles ℚ X ℚ (∅ : Set X) 2 :=
    StableMappingClass.mem_relativeCocycles_empty (mem_singularCocycles_iff.2 hφ)
  obtain ⟨w, hw⟩ := exists_map_id_eq_of_map_fibre_eq_zero (h := h) hT
    (Submodule.Quotient.mk ⟨φ, hφ'⟩) fun m => by
      obtain ⟨χ, hχ, hd⟩ := exists_isVanishingOn_coboundary_eq (R := ℚ) (S := (∅ : Set (Fibre h m)))
        (φ := singularCochainMap ℚ ℚ 2 (fibreIncl h m) φ) hA fun x hx => by
          rw [linearCombination_singularCochainMap_eq (R := ℚ)]
          refine (hl ⟨singularChainPush 2 (fibreIncl h m) x, mem_relativeCycles_empty ?_⟩).trans
            (hF m _ (singularChainPush_mem_singularChainsIn_of_forall 2 (fibreIncl h m)
              (fun y => y.2) x))
          rw [singularChainBoundary_singularChainPush,
            singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ⟨x, hx⟩, map_zero]
      rw [relativeCohomology.map_mk, Submodule.Quotient.mk_eq_zero]
      exact mem_relativeCoboundaries_succ_iff.2
        ⟨χ, mem_relativeCochains_iff_isVanishingOn.2 hχ, hd⟩
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact ⟨ψ, fun ζ => (linearCombination_eq_of_mk_eq hw
    (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ζ)).trans (hl ζ)⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {hT : IsPointedTriple a b c z}
  {Q : LinearMap.BilinForm ℚ (H1 S →ₗ[ℤ] ℚ)} {A B : H1 S →ₗ[ℤ] ℚ}
  {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X} {h : Space ι ≃ₜ X}

omit [ChartedSpace ℂ S] [RiemannSurface S] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] in
/-- The fibre over a vertex is off the piece of the opposite side. -/
theorem mem_part_of_shadow_eq {m : Fin 3} {x : X} (hx : shadow h x = vertex m) :
    x ∈ part h {m}ᶜ := by
  rcases (part_univ h).symm ▸ mem_univ x with hx' | hx'
  · exact Or.inl hx'
  · obtain ⟨k, -, ⟨t, u⟩, rfl⟩ := mem_iUnion₂.1 hx'
    rw [shadow_handle] at hx
    refine Or.inr (mem_iUnion₂.2 ⟨k, fun hk => ?_, _, rfl⟩)
    have h2 := t.2.2
    rw [hx, coord_vertex, if_pos (mem_singleton_iff.1 hk)] at h2
    exact one_ne_zero h2

/-- **Every pair is that of a relative class.** -/
theorem IsRelationPair.exists_hasRelation (hX : IsTripleManifold a b c o h)
    (hQ : IsIntersectionForm ℚ Q) (halt : Q.IsAlt) (hAB : IsRelationPair hT A B) :
    ∃ φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2, HasRelation Q h hT φ.1 A B := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have hι := hX.isHandlebodyOf
  obtain ⟨J, hJ⟩ := exists_linearMap_hasCircleBoundary (h := h) hT hι
  let l : relativeCycles X (∅ : Set X) 2 →ₗ[ℤ] ℚ :=
    (AddMonoidHom.mk' (fun ζ => Q B (familySum hT 2 (J ζ 2))) fun ζ ζ' => by
      simp [familySum, add_smul, Finset.sum_add_distrib]).toIntLinearMap
  have hl : ∀ ζ j, HasCircleBoundary h (circles hT) (ζ : relativeCycles X (∅ : Set X) 2) j →
      l ζ = Q B (familySum hT 2 (j 2)) := fun ζ j hj => by
    rw [← (hJ ζ).unique hT hι hj]
    rfl
  obtain ⟨φ, hφ⟩ := exists_relativeCocycle_eval (h := h) hX.mem_boundary_iff_shadow l
    (fun w ζ hζ => by
      have h1 : HasCircleBoundary h (circles hT) (ζ : singularChain X 2) 0 :=
        ⟨0, 0, w, by simp, by simp, by simp, by simp [hζ]⟩
      rw [hl ζ 0 h1]
      simp [familySum]) fun m ζ hζ => by
      have h1 := (hJ ζ).eq_zero_of_mem hT hι (i := m)
        (singularChainsIn_mono (fun x hx => mem_part_of_shadow_eq hx) 2 hζ)
      obtain ⟨h2, h3⟩ := (hJ ζ).isRelationPair
      have h0 : familySum hT m (J ζ m) = 0 := by
        rw [h1]
        simp [familySum]
      rw [hl ζ _ (hJ ζ), ← h3, map_sub, hQ.systemSpan_isotropic hT.2.2.1 _ hAB.2.1 _ h2.2.1,
        sub_zero]
      fin_cases m
      · exact (congrArg (fun x => Q B (-x)) h0).trans (by simp)
      · exact (hAB.apply_comm hQ halt h2).trans ((congrArg (fun x => Q x A) h0).trans (by simp))
      · rw [sub_eq_zero.1 (h3.trans h0)]
        exact hQ.systemSpan_isotropic hT.2.2.1 _ hAB.2.1 _ h2.2.1
  refine ⟨φ, hAB, fun ζ j hj => ?_⟩
  have hζ : singularChainBoundary X 2 ζ = 0 := hj.boundary_eq_zero
  exact (hφ ⟨ζ, mem_relativeCycles_empty hζ⟩).trans (hl _ j hj)

end FloerAnalysis.TripleManifold
