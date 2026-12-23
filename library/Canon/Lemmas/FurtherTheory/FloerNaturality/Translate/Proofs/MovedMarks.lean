/-
Lemmas only: finitely many points of a surface moved into an open set off a closed set.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold.MovePoints

/-!
# Marked points moved off a closed set

Finitely many points of a surface off a closed set, the components of which meet an open set, are
carried into the open set by a diffeomorphism that fixes the closed set and preserves orientation.

## Main result

* `FurtherTheory.FloerNaturality.exists_diffeomorph_mapsTo`: the diffeomorphism.
-/

open Set Function Topology FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {Γ F B O : Set S}

/-- **Points are moved into an open set** that meets their components off a closed set, by an
orientation preserving diffeomorphism that fixes the closed set and finitely many further points. -/
theorem exists_diffeomorph_mapsTo (hΓ : IsClosed Γ) (hF : F.Finite) (hB : B.Finite)
    (hO : IsOpen O) (hBΓ : Disjoint B Γ) (hBF : Disjoint B F)
    (hmeet : ∀ b ∈ B, (connectedComponentIn Γᶜ b ∩ O).Nonempty) :
    ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsOrientationPreservingOn φ univ ∧
      (∀ x ∈ Γ ∪ F, φ x = x) ∧ MapsTo φ B O := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation S
  suffices key : ∃ φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, o.Preserves o φ ∧
      (∀ x ∈ Γ ∪ F, φ x = x) ∧ (∀ x ∉ Γ, φ x ∈ connectedComponentIn Γᶜ x) ∧ MapsTo φ B O by
    obtain ⟨φ, hφ, hfix, -, hmap⟩ := key
    exact ⟨φ, fun x _ => Surgery.det_mfderiv_pos_of_preserves ho ho (hφ x), hfix, hmap⟩
  induction B, hB using Set.Finite.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id o, fun _ _ => rfl,
      fun x hx => mem_connectedComponentIn hx, mapsTo_empty _ _⟩
  | @insert b B hb hB ih =>
    obtain ⟨φ, hφ, hfix, hcomp, hmap⟩ := ih (hBΓ.mono_left (subset_insert _ _))
      (hBF.mono_left (subset_insert _ _)) fun b hb => hmeet b (mem_insert_of_mem _ hb)
    have hbΓ : b ∈ Γᶜ := disjoint_left.1 hBΓ (mem_insert _ _)
    set R := connectedComponentIn Γᶜ b with hR
    have hRo : IsOpen R := hΓ.isOpen_compl.connectedComponentIn
    have hφb : φ b ∉ F ∪ φ '' B := by
      rintro (h | ⟨b', hb', h⟩)
      · exact disjoint_left.1 hBF (mem_insert _ _) (φ.injective (hfix _ (Or.inr h)) ▸ h)
      · exact hb (φ.injective h ▸ hb')
    have hFB : (F ∪ φ '' B).Finite := hF.union (hB.image _)
    obtain ⟨p, hp⟩ := hmeet b (mem_insert _ _)
    obtain ⟨y, hy, hyF⟩ := (infinite_of_mem_nhds _ ((chartAt ℂ p).image_mem_nhds
      (mem_chart_source ℂ p) ((hRo.inter hO).mem_nhds hp))).of_image.exists_notMem_finite hFB
    obtain ⟨e, he, hefix, heF, heo, -⟩ :=
      Manifold.exists_diffeomorph_apply_eq_of_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.finrank_real_complex]; norm_num) hRo isPreconnected_connectedComponentIn
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hFB (a := φ b) (b := y)
        ⟨hcomp b hbΓ, hφb⟩ ⟨hy.1, hyF⟩
    have heR : ∀ x ∈ R, e x ∈ R := fun x hx => by
      by_contra h
      have h' : e x = x := e.injective (hefix _ h)
      exact h (h'.symm ▸ hx)
    refine ⟨φ.trans e, (heo o).comp hφ (e.contMDiff.mdifferentiable (by simp))
      (φ.contMDiff.mdifferentiable (by simp)), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · show e (φ x) = x
      rw [hfix x hx]
      rcases hx with h | h
      · exact hefix x fun h' => connectedComponentIn_subset _ _ h' h
      · exact heF x (Or.inl h)
    · show e (φ x) ∈ connectedComponentIn Γᶜ x
      by_cases h : φ x ∈ R
      · rw [connectedComponentIn_eq (hcomp x hx), ← connectedComponentIn_eq h]
        exact heR _ h
      · rw [hefix _ h]
        exact hcomp x hx
    · show e (φ x) ∈ O
      rcases mem_insert_iff.1 hx with rfl | hx
      · rw [he]
        exact hy.2
      · rw [heF _ (Or.inr (mem_image_of_mem φ hx))]
        exact hmap hx

end FurtherTheory.FloerNaturality

end
