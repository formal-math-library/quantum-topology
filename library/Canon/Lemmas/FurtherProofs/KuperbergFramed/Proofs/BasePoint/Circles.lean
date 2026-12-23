/-
The scalar of a framed Heegaard diagram depends on the images of its circles only.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.LowerMove

/-!
# Diagrams with the same circles

If a framing is presented by a diagram with some scalar, then every diagram with the same circles,
but with other numbers, parameters and base points, presents a homotopic framing with this scalar.

## Main results

* `IsLooseElement.exists_of_range_range_eq`: the scalar for the same circles.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Manifold
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β α' β' : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {z : End (𝟙_ C)}

section Dual

attribute [local instance] opHopfObj

/-- **Other base points on the upper circles**: the scalar for the same circles with other
parameters, where the base points of the upper circles may move. -/
theorem IsLooseElement.exists_of_upper_range_forall_eq (hz : IsLooseElement P o F h α β χ z)
    (hβ' : ∀ j, IsBasedCircle (𝓡 3) (β' j)) (hr : ∀ j, range (β' j) = range (β j))
    (hα : ∀ j i w, α i w ≠ β' j 1) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α β' χ z := by
  have hfr : ∀ {F} {a b : Fin g → Circle → M}, IsLooseElement P o F h a b χ z → IsFraming o F :=
    fun ⟨_, _, _, _, _, _, _, hc, _⟩ => hc.isFraming
  obtain ⟨F', hF', hz'⟩ :=
    (isLooseElement_op_iff.2 hz).exists_of_lower_range_forall_eq hβ' hr hα
  rw [← turnFrame_turnFrame (F := F')] at hz'
  have hz'' := isLooseElement_op_iff.1 hz'
  refine ⟨turnFrame F', (framingHomotopic_turnFrame (hfr hz)).trans (hF'.trans ?_), hz''⟩
  simpa only [turnFrame_turnFrame] using (framingHomotopic_turnFrame (hfr hz'')).symm

end Dual

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Disjoint circles with the same images are the same up to their numbers. -/
theorem exists_perm_of_range_range_eq
    (hd : Pairwise fun i i' => Disjoint (range (α i)) (range (α i')))
    (hr : (range fun i => range (α' i)) = range fun i => range (α i)) :
    ∃ ρ : Equiv.Perm (Fin g), ∀ i, range (α' i) = range (α (ρ i)) := by
  choose ρ hρ using fun i => hr.le (mem_range_self i)
  have hsurj : Function.Surjective ρ := fun i => by
    obtain ⟨i', hi'⟩ := hr.ge (mem_range_self i)
    refine ⟨i', ?_⟩
    by_contra h1
    have h2 : range (α (ρ i')) = range (α i) := (hρ i').trans hi'
    exact disjoint_left.1 (hd h1) (mem_range_self 1) (h2 ▸ mem_range_self 1)
  exact ⟨.ofBijective ρ ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, fun i => (hρ i).symm⟩

/-- **The scalar for the same circles**, otherwise numbered and parametrised, with any base points
off the circles of the other side. -/
theorem IsLooseElement.exists_of_range_range_eq (hz : IsLooseElement P o F h α β χ z)
    (hα' : ∀ i, IsBasedCircle (𝓡 3) (α' i)) (hβ' : ∀ j, IsBasedCircle (𝓡 3) (β' j))
    (hα : (range fun i => range (α' i)) = range fun i => range (α i))
    (hβ : (range fun j => range (β' j)) = range fun j => range (β j))
    (hαβ : ∀ i j w, α' i 1 ≠ β' j w) (hβα : ∀ i j w, β' j 1 ≠ α' i w) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α' β' χ z := by
  obtain ⟨-, _, _, _, _, _, _, hC, -⟩ := id hz
  obtain ⟨ρ, hρ⟩ := exists_perm_of_range_range_eq hC.isHeegaardDiagram.lower_disjoint hα
  obtain ⟨ρ', hρ'⟩ := exists_perm_of_range_range_eq hC.isHeegaardDiagram.upper_disjoint hβ
  obtain ⟨F₁, hF₁, hz₁⟩ := hz.exists_of_lower_range_forall_eq (fun i => hα' (ρ.symm i))
    (fun i => by rw [hρ, Equiv.apply_symm_apply]) fun i j w e => by
      obtain ⟨w', hw'⟩ : β j w ∈ range (β' (ρ'.symm j)) := by
        rw [hρ', Equiv.apply_symm_apply]
        exact mem_range_self w
      exact hαβ _ _ w' (e.symm.trans hw'.symm)
  obtain ⟨F₂, hF₂, hz₂⟩ := hz₁.exists_of_upper_range_forall_eq (fun j => hβ' (ρ'.symm j))
    (fun j => by rw [hρ', Equiv.apply_symm_apply]) fun j i w e => hβα _ _ w e.symm
  obtain ⟨F₃, hF₃, hz₃⟩ := hz₂.exists_of_range_eq ρ ρ' hα' hβ'
    (fun i => by rw [Equiv.symm_apply_apply]) (fun j => by rw [Equiv.symm_apply_apply])
    (fun i => by rw [Equiv.symm_apply_apply]) fun j => by rw [Equiv.symm_apply_apply]
  exact ⟨F₃, hF₁.trans (hF₂.trans hF₃), hz₃⟩

end FurtherProofs.KuperbergFramed
