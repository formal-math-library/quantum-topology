/-
The quantum representation of a surface group at one colour, as a homomorphism into `PGL(V)`.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ProjectiveImage
import Canon.QuantumRep.SurfaceGroupHom

/-!
# The quantum representation of a surface group in `PGL(V)`

The quantum representation `QuantumRep.surfaceGroupRep` of the fundamental group of a surface acts,
at each colour of the base point, by automorphisms of an operator space.  For a closed connected
surface it is the restriction, along the point push, of the quantum representation of the mapping
class group on the space `V_p` of the universal construction, seen as a homomorphism into the group
of projective automorphisms of `V_p`.

## Main result

* `FurtherNotions.PointAction.exists_monoidHom_surfaceGroupRep_eq`
-/

open scoped Manifold ContDiff
open BordismB Function FurtherNotions.MarkedPoints Set StatementNotions WRT

noncomputable section

namespace FurtherNotions.PointAction

open LinearEquiv (ProjGenLinGroup quotientCenterEquivAlgAut)
open QuantumRep (PreservesColours surfaceGroupHom surfaceGroupRep)

/-- **The quantum representation of a surface group in `PGL(V)`.**  Let `Σ` be a connected closed
surface with one banded point, centred at the base point `x₀` and of colour `i ≤ r - 2`, and let `ρ`
be the quantum representation, at level `2 r`, of its extended mapping class group on the space
`V_p(Σ, i)`.  Under an isomorphism of the operator space with the endomorphisms of `V_p(Σ, i)`, the
quantum representation of the fundamental group at the colour `i` is a homomorphism `q` from the
fundamental group to `PGL(V_p(Σ, i))` that acts by conjugation, and `q` sends a loop to the class of
the operators `ρ` of the diffeomorphisms that push `x₀` once around the loop, of any weight. -/
theorem exists_monoidHom_surfaceGroupRep_eq {S : ExtendedSurface} [ConnectedSpace S.surface.carrier]
    {r : ℕ} (A : {A : ℂˣ // IsPrimitiveRoot A (4 * r)}) (i : Fin (r - 1)) {x₀ : S.surface.carrier}
    {P : BandedPoints S} (hP : markedPoints P = {x₀}) (hi : ∀ j, P.colour j = i)
    {ρ : RibbonExtendedClass P →* (PointStateSpace (2 * r) A P ≃ₗ[ℂ] PointStateSpace (2 * r) A P)}
    (hρ : IsRibbonQuantumRepresentation (2 * r) A P ρ) :
    ∃ (Ψ : QuantumRep.OperatorSpace S.surface.orientation {x₀} A 0 (fun _ => (i : ℕ)) ≃ₗ[ℂ]
        Module.End ℂ (PointStateSpace (2 * r) A P))
      (q : FundamentalGroup S.surface.carrier x₀ →*
        ProjGenLinGroup ℂ (PointStateSpace (2 * r) A P)),
      (∀ γ x, Ψ (surfaceGroupRep S.surface.orientation x₀ r A γ i x) =
        quotientCenterEquivAlgAut ℂ _ (q γ) (Ψ x)) ∧
      ∀ γ, (∃ (f : Surface.diffeoGroup S.surface.orientation {x₀}) (g : PreservingDiffeo P),
          Surface.Mod.pointPush S.surface.orientation x₀ BoundarylessManifold.isInteriorPoint γ =
            QuotientGroup.mk f ∧ ∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
        ∀ (f : Surface.diffeoGroup S.surface.orientation {x₀}) (g : PreservingDiffeo P),
          Surface.Mod.pointPush S.surface.orientation x₀ BoundarylessManifold.isInteriorPoint γ =
            QuotientGroup.mk f → (∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
              ∀ n : ℤ, q γ = QuotientGroup.mk (ρ (RibbonClass.mk g, n)) := by
  have hr := i.2
  have hA : orderOf (A : ℂˣ) = 2 * (2 * r) := A.2.eq_orderOf.symm.trans (by ring)
  have hc : ∀ j, P.colour j ∈ theoryColours (2 * r) := fun j => by
    rw [hi, theoryColours, if_pos (even_two_mul r), Nat.mul_div_cancel_left r two_pos]
    exact QuantumRep.mem_colours.2 (by omega)
  have key : ∀ C : Set S.surface.carrier, markedPoints P = C → C.Nonempty →
      ∃ Ψ : QuantumRep.OperatorSpace S.surface.orientation C A 0 (fun _ => (i : ℕ)) ≃ₗ[ℂ]
          Module.End ℂ (PointStateSpace (2 * r) A P),
        ∀ φ : Surface.Mod S.surface.orientation C, ∀ hφ : PreservesColours (fun _ => (i : ℕ)) φ,
          (∃ (f : Surface.diffeoGroup S.surface.orientation C) (g : PreservingDiffeo P),
            φ = QuotientGroup.mk f ∧
              ∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
          ∀ (f : Surface.diffeoGroup S.surface.orientation C) (g : PreservingDiffeo P),
            φ = QuotientGroup.mk f →
              (∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) → ∀ (n : ℤ) x,
                Ψ (QuantumRep.rep S.surface.orientation C A 0 (fun _ => (i : ℕ)) φ hφ x) =
                  (ρ (RibbonClass.mk g, n)).conj (Ψ x) := by
    rintro _ rfl hC
    obtain ⟨Ψ, -, h⟩ := exists_equiv_end_rep_eq_conj (by omega) hA hC hc 0
      (d := fun _ => (i : ℕ)) fun j => (hi j).symm
    exact ⟨Ψ, fun φ hφ => ⟨(h φ hφ).1, fun f g hf hg n x => (h φ hφ).2 f g hf hg ρ hρ n x⟩⟩
  obtain ⟨Ψ, hΨ⟩ := key {x₀} hP ⟨x₀, rfl⟩
  have hpush := fun γ => hΨ (Surface.Mod.pointPush S.surface.orientation x₀
    BoundarylessManifold.isInteriorPoint γ)
      (QuantumRep.preservesColours_of_forall_eq (fun _ _ _ _ => rfl) _)
  let R := (Pi.evalMonoidHom _ i).comp (surfaceGroupHom S.surface.orientation x₀ r A)
  obtain ⟨e, -, he⟩ := exists_injective_projGenLinGroup Ψ R.range (by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨⟨f, g, hf, hg⟩, h⟩ := hpush γ
    exact ⟨_, h f g hf hg 0⟩)
  refine ⟨Ψ, e.comp R.rangeRestrict, fun γ x => ?_, fun γ => ⟨(hpush γ).1, fun f g hf hg n =>
    he ⟨R γ, γ, rfl⟩ _ ((hpush γ).2 f g hf hg n)⟩⟩
  obtain ⟨⟨f, g, hf, hg⟩, h⟩ := hpush γ
  refine (h f g hf hg 0 x).trans ?_
  exact congrArg (fun t => quotientCenterEquivAlgAut ℂ _ t (Ψ x))
    (he ⟨R γ, γ, rfl⟩ _ (h f g hf hg 0)).symm

end FurtherNotions.PointAction
