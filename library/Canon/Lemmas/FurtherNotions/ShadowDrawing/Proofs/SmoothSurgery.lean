/-
Fundamental shadow links as smooth links: surgery on the circles of a drawing.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Models.Agreement
import Canon.Lemmas.Topology.FiniteComponents
import Canon.Lemmas.WRT.TubeSurgery

/-!
# Smooth surgery on a drawing

When the circles and the strands of a drawing of a fundamental shadow link are components of a
smooth link in the 3-sphere, surgery along the circles gives a closed oriented smooth 3-manifold and
the strands a smooth link in it: the fundamental shadow link.

## Main result

* `FurtherNotions.SurgeryDrawing.Draws.exists_isSurgeryAlong`
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace FurtherNotions.SurgeryDrawing

variable {g n k : ℕ} {P : SurgeryDrawing g} {D : FundamentalShadowLink g}

/-- **The fundamental shadow link as a smooth link.**  Let the first components of a link in the
3-sphere be the circles of a drawing of `D` and the others its strands.  Surgery along solid tori
around the circles gives a closed oriented smooth 3-manifold which is the space of `D`, and carries
the strands to the link of `D`. -/
theorem Draws.exists_isSurgeryAlong (hD : P.Draws D)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k)} (T : Knot.Tube L)
    (i : {e : P.Edge // e.1 ∉ P.tree} ≃ Fin n)
    (hT : ∀ e (z : Circle) w, P.circle (e, z, w) = T (Fin.castAdd k (i e)) (Complex.arg z, w))
    (hL : P.link = ⋃ j, range (L (Fin.natAdd n j))) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
      (K : Knot.Link (𝓡 3) M.carrier k) (TK : Knot.Tube K) (F : M.carrier ≃ₜ D.Space)
      (e : Fin k ≃ ConnectedComponents D.link),
      WRT.IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) M.orientation f ∧
        (∀ j p, TK j p = f (T (Fin.natAdd n j) p)) ∧ F '' K.carrier = D.link ∧
          ∀ j t, ∃ h, e j = ConnectedComponents.mk ⟨F (K j t), h⟩ := by
  obtain ⟨M, f, hf⟩ := WRT.exists_isSurgeryAlong (T.sublink (Fin.castAddEmb k))
  obtain ⟨K, TK, hK⟩ := hf.exists_tube
  obtain ⟨F, hF⟩ := hf.exists_homeomorph_dehnFilling P.injective_circle i hT
  obtain ⟨G, hG⟩ := hD.presents
  have hx j t : L (Fin.natAdd n j) t ∈ LinkTubularNeighborhood.exterior P.circle := by
    rintro ⟨⟨e, z, w⟩, -, h⟩
    rw [hT, ← T.core] at h
    have h' := congrArg Fin.val (T.injective h).1
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
    omega
  have hFK j t : F (K j t) = DehnFilling.ofSpace _ ⟨_, hx j t⟩ := by
    rw [← hF, ← TK.core, hK, T.core]
  have hlink : F.trans G '' K.carrier = D.link := by
    rw [← hG]
    refine (image_comp G F _).trans (congrArg (G '' ·) ?_)
    ext y
    simp only [Knot.Link.carrier, mem_image, mem_iUnion, mem_range, surgeryLink, mem_ofPred_eq, hL]
    constructor
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      exact ⟨⟨_, hx j t⟩, ⟨j, t, rfl⟩, (hFK j t).symm⟩
    · rintro ⟨⟨_, _⟩, ⟨j, t, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, t, rfl⟩, hFK j t⟩
  have := (F.trans G).t2Space
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv_connectedComponents
    (C := fun j => F.trans G '' range (K j))
    (fun j => (isConnected_range (K.contMDiff j).continuous).image _
      (F.trans G).continuous.continuousOn)
    (fun j => ((K.isCompact_range_component j).image (F.trans G).continuous).isClosed)
    (fun j j' hj => (disjoint_image_iff (F.trans G).injective).2 (disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨t, h⟩
      exact hj (K.injective h).1.symm)))
    (hlink.symm.trans image_iUnion)
  exact ⟨M, f, K, TK, F.trans G, e, hf, hK, hlink, fun j t =>
    ⟨hlink.subset ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩, he j _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩⟩

end FurtherNotions.SurgeryDrawing
