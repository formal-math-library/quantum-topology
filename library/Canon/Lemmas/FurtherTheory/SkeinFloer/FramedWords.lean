/-
Words which give free bases of the groups of the handlebodies, and the topology of the framed
Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.SquareRoot
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Mathlib.Topology.Homotopy.Product

/-!
# Words of handlebodies and the topology of framed Lagrangians

For every base point on the surface of a Heegaard splitting and all standard generators of its
group there are words in them which give free bases of the groups of the handlebodies.  So the
tuples of matrices which factor through a handlebody are a power of `SL₂(ℂ)`, a simply connected
and locally path connected space.

## Main results

* `FurtherTheory.SkeinFloer.exists_words`
* `FurtherTheory.SkeinFloer.simplyConnectedSpace_factoringTuples`
-/

open Set Topology Manifold3 CharacterVariety FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- **Words exist** for every base point and all standard generators. -/
theorem exists_words (h : IsHeegaardSplitting g U₀ U₁) (z : ↥(U₀ ∩ U₁))
    (σ : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
      FundamentalGroup ↥(U₀ ∩ U₁) z) :
    ∃ w₀ w₁ : Fin g → FreeGroup (Fin g ⊕ Fin g),
      Function.Bijective (FreeGroup.lift fun j =>
        inclusionMap inter_subset_left z (σ (surfaceClass g (w₀ j)))) ∧
      Function.Bijective (FreeGroup.lift fun j =>
        inclusionMap inter_subset_right z (σ (surfaceClass g (w₁ j)))) := by
  obtain ⟨b₀⟩ : Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup U₀ ⟨z, z.2.1⟩)) := by
    obtain ⟨e₀, -⟩ := h.exists_homeomorph_fst
    exact nonempty_freeGroupBasis_of_homeomorph_handlebody e₀ _
  obtain ⟨b₁⟩ : Nonempty (FreeGroupBasis (Fin g) (FundamentalGroup U₁ ⟨z, z.2.2⟩)) := by
    obtain ⟨e₁, -⟩ := h.exists_homeomorph_snd
    exact nonempty_freeGroupBasis_of_homeomorph_handlebody e₁ _
  have h₀ : Function.Surjective ((inclusionMap inter_subset_left z).comp
      (σ.toMonoidHom.comp (surfaceClass g))) :=
    (Splitting.surjective_map_surface_fst h z).comp
      (σ.surjective.comp (PresentedGroup.mk_surjective _))
  have h₁ : Function.Surjective ((inclusionMap inter_subset_right z).comp
      (σ.toMonoidHom.comp (surfaceClass g))) :=
    (Splitting.surjective_map_surface_snd h z).comp
      (σ.surjective.comp (PresentedGroup.mk_surjective _))
  choose w₀ hw₀ using fun j => h₀ (b₀ j)
  choose w₁ hw₁ using fun j => h₁ (b₁ j)
  refine ⟨w₀, w₁, ?_, ?_⟩
  · rw [show (FreeGroup.lift fun j => inclusionMap inter_subset_left z
        (σ (surfaceClass g (w₀ j)))) = b₀.repr.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of.trans (hw₀ j)]
    exact b₀.repr.symm.bijective
  · rw [show (FreeGroup.lift fun j => inclusionMap inter_subset_right z
        (σ (surfaceClass g (w₁ j)))) = b₁.repr.symm.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of.trans (hw₁ j)]
    exact b₁.repr.symm.bijective

/-- **Framed Lagrangians are powers of `SL₂(ℂ)`.**  When the images of `g` words are a free basis
of a group, the tuples which factor through it are parametrised by `g` matrices. -/
theorem nonempty_homeomorph_factoringTuples {π : Type*} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
    (hb : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w j)))) :
    Nonempty ((Fin g → SL(2, ℂ)) ≃ₜ ↥(factoringTuples ι)) := by
  let φ := (MulEquiv.ofBijective _ hb).symm
  have hι : Function.Surjective ι := fun x => by
    obtain ⟨u, rfl⟩ := hb.2 x
    exact ⟨surfaceClass g (FreeGroup.lift w u), by
      rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply]
      exact congrArg (fun f : FreeGroup (Fin g) →* π => f u)
        (FreeGroup.ext_hom _ _ fun j => by simp)⟩
  have hgen : Subgroup.closure (range fun s => φ (ι (PresentedGroup.of s))) = ⊤ := by
    rw [show (fun s => φ (ι (PresentedGroup.of s))) = (φ.toMonoidHom.comp ι) ∘ PresentedGroup.of
      from rfl, range_comp, ← MonoidHom.map_closure, PresentedGroup.closure_range_of]
    exact Subgroup.map_top_of_surjective _ (φ.surjective.comp hι)
  have he : IsEmbedding (tupleArray ∘ fun (y : Fin g → SL(2, ℂ)) s =>
      FreeGroup.lift y (φ (ι (PresentedGroup.of s)))) :=
    isClosedEmbedding_tupleArray.isEmbedding.comp
      (Splitting.isClosedEmbedding_pullback _ hgen).isEmbedding
  refine ⟨he.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  rw [range_comp, ← range_rep_eq_range_lift φ, ← range_comp]
  exact (factoringTuples_eq_range ι).symm

/-- Framed Lagrangians are simply connected and locally path connected. -/
theorem simplyConnectedSpace_factoringTuples {π : Type*} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
    (hb : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w j)))) :
    SimplyConnectedSpace ↥(factoringTuples ι) ∧ LocallyPathConnectedSpace ↥(factoringTuples ι) := by
  obtain ⟨e⟩ := nonempty_homeomorph_factoringTuples ι hb
  have := simplyConnectedSpace_sl
  have := locallyPathConnectedSpace_sl
  have : SimplyConnectedSpace (Fin g → SL(2, ℂ)) := by
    rw [simply_connected_iff_paths_homotopic]
    refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
    rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
    exact congrArg _ (funext fun i => Subsingleton.elim _ _)
  exact ⟨e.symm.toHomotopyEquiv.simplyConnectedSpace, e.isQuotientMap.locallyPathConnectedSpace⟩

end FurtherTheory.SkeinFloer

end
