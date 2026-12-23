/-
Lemmas only: a stage on a surface with a complex structure generic near given points.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureNear
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageAnalytic
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.NearSpheres

/-!
# Stages on generic surfaces

The surface of a stage has a diffeomorphism to a Riemann surface on which no holomorphic sphere
passes through a generator near given points.  The points are given first, so that one complex
structure serves all small moves of the circles.

## Main results

* `FurtherProofs.ContactClass.exists_generic_surface`: the surface.
-/

open Set Function Topology Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A generic surface for small moves.** -/
theorem exists_generic_surface {M : Canon.ClosedOrientedManifold 3} (A : Stage M)
    (hA : IsSide A.side) {a : Fin A.diagram.d → Circle → A.diagram.Surface}
    (ha : ∀ i, Continuous (a i)) (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    {P : Set A.diagram.Surface} (hP : P.Finite) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S),
      IsOrientationPreservingOn ψ univ ∧ ∃ U : Set A.diagram.Surface, IsOpen U ∧ P ⊆ U ∧
        ∀ b : Fin A.diagram.d → Circle → A.diagram.Surface,
          (∀ i j, range (a i) ∩ range (b j) ⊆ U) → ∀ f f' : ℂ → SymmetricProductSpace S A.diagram.d,
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin A.diagram.d → ℂ) f →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin A.diagram.d → ℂ) f' → (∀ z : ℂ, z ≠ 0 → f z = f' z⁻¹) →
            f 0 ∈ torus (fun i => range (ψ ∘ a i)) ∩ torus (fun i => range (ψ ∘ b i)) →
            ∀ z, f z = f 0 := by
  have := SmoothEmbedding.isManifold_real A.diagram.Surface
  obtain ⟨X, _, _, _, oX, C, d, hlev, hsm⟩ := A.exists_isSmoothDiagram hA
  have hd : A.diagram.d = A.diagram.genus := by
    have := A.d_eq_genus_add_one_sub_one
    omega
  have hX : _root_.Surface.IsOfType X A.diagram.d 0 0 := hd ▸ hsm.isOfType
  have : ConnectedSpace A.diagram.Surface := A.diagram.isOfType.connectedSpace
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation A.diagram.Surface
  obtain ⟨oX', hoX'⟩ : ∃ oX' : _root_.Manifold.Orientation (𝓡 2) X, oS.Preserves oX' d :=
    (oS.preserves_or_neg_of_diffeomorph oX d).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨S, _, _, _, _, _, _, _, oS', Φ, hoS', -, hΦ, W, hW, hWP, hgen⟩ :=
    Diag.exists_generic_complexStructure_near hX oX' (hP.image d)
  let ψ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := d.trans Φ.symm
  have := SmoothEmbedding.isManifold_real S
  have hpos : IsOrientationPreservingOn ψ univ := fun x _ =>
    Surgery.det_mfderiv_pos_of_preserves hoS hoS' ((hΦ.diffeomorph_symm (d x)).comp (hoX' x)
      (Φ.symm.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _))
  have hΦψ : ∀ x, Φ (ψ x) = d x := fun x => Φ.apply_symm_apply _
  obtain ⟨U, hU, hPU, hsph⟩ := exists_isOpen_sphere_eq (A := fun i => range (ψ ∘ a i))
    (fun i j hij => by
      simp only [Function.onFun, range_comp]
      exact disjoint_image_of_injective ψ.injective (had hij))
    (fun i => (isCompact_range (ψ.continuous.comp (ha i))).isClosed) (P := ψ '' P)
    (W := fun c => Φ ⁻¹' W (Φ c)) (fun c => (hW _).preimage Φ.continuous)
    (fun c ⟨x, hx, e⟩ => hWP _ ⟨x, hx, by rw [← e, hΦψ]⟩)
    fun c hc hcP q hq f f' => hgen (Φ ∘ c) (Φ.injective.comp hc) (fun i => by
      obtain ⟨x, hx, e⟩ := hcP i
      exact ⟨x, hx, by rw [comp_apply, ← e, hΦψ]⟩) q hq f f'
  refine ⟨S, _, _, _, ‹_›, ψ, hpos, ψ ⁻¹' U, hU.preimage ψ.continuous,
    fun x hx => hPU (mem_image_of_mem _ hx), fun b hb f f' => hsph _ (fun i j => ?_) f f'⟩
  rw [range_comp, range_comp, ← image_inter (f := ⇑ψ) ψ.injective]
  exact image_subset_iff.2 (hb i j)

end FurtherProofs.ContactClass

end
