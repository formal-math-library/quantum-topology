/-
The image of a clasper under a surgery away from it.
-/
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The image of a clasper under a surgery away from it

Let `f : M → N` present `N` as the result of the surgery on `M` along framed solid tori, and let `G`
be a clasper for a knot `K`, with a neighbourhood which does not meet the cores of these.  Then `f`
carries `G` to a clasper for the image of the knot, and the solid tori of `G` to solid tori of the
image.

## Main results

* `FurtherTheory.NullMove.exists_clasper_image`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Clasper TopologicalSpace

namespace FurtherTheory.NullMove

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ι : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {κ₁ : ι → ℝ × ℂ → M} {f : M → N} {ν₁ : ι → ℝ × ℂ → N}
  {K : Knot.Link (𝓡 3) M 1} {K₁ : Knot.Link (𝓡 3) N 1}

/-- **The image of a clasper** under a surgery away from it: its surface is the image of the
surface, and its solid tori are the images of the solid tori. -/
theorem exists_clasper_image (h : IsFramedSurgery o κ₁ oN f ν₁)
    (hK : ∀ t, K 0 t ∉ GraphClasper.tubeCores κ₁) (hK₁ : ∀ t, K₁ 0 t = f (K 0 t))
    {G : GraphClasper o K.carrier} {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hU : G.IsSurgeryTube U κ) (hd : U ⊆ (GraphClasper.tubeCores κ₁)ᶜ) :
    ∃ (C : GraphClasper oN K₁.carrier) (e : Fin C.numEdges × Bool ≃ Fin G.numEdges × Bool),
      C.IsSurgeryTube (f '' U) (fun x => f ∘ κ (e x)) ∧ C.carrier = f '' G.carrier ∧
        C.numLeaves = G.numLeaves ∧ C.numDiskLeaves = G.numDiskLeaves ∧
          C.numNodes = G.numNodes := by
  have hc : IsOpen (GraphClasper.tubeCores κ₁)ᶜ := h.1.isCompact_tubeCores.isClosed.isOpen_compl
  let W : Opens M := ⟨(GraphClasper.tubeCores κ₁)ᶜ, hc⟩
  have hW : U ⊆ W := hd
  have : Nonempty W := ⟨⟨K 0 0, hK 0⟩⟩
  have hf : ∀ x : W, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f x := fun x => h.2.1.contMDiffAt (hc.mem_nhds x.2)
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ (Subtype.val : W → M)) := fun x =>
    (hf x).comp x (contMDiff_subtype_val x)
  have hinj : Function.Injective (f ∘ (Subtype.val : W → M)) := fun x y e =>
    Subtype.ext (h.2.2.1 x.2 y.2 e)
  have hor : (o.restrictOpens W).Preserves oN (f ∘ (Subtype.val : W → M)) := fun x =>
    Manifold.Orientation.PreservesAt.comp (h.2.2.2.1 x x.2) (o.restrictOpens_preserves W x)
      ((hf x).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hint : ∀ x : W, (f ∘ (Subtype.val : W → M)) x ∈ (𝓡 3).interior N := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact mem_univ _
  have hγ : ∀ x : W, (f ∘ (Subtype.val : W → M)) x ∈ K₁.carrier ↔
      x ∈ (Subtype.val ⁻¹' K.carrier : Set W) := fun x => by
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_preimage, Function.comp_apply]
    refine exists_congr fun i => exists_congr fun t => ?_
    obtain rfl := Subsingleton.elim i 0
    rw [hK₁]
    exact ⟨fun e => h.2.2.1 (hK t) x.2 e, congrArg f⟩
  obtain ⟨ends, twist, χ, h1, h2, h3⟩ := (hU.restrictOpens hW).map (o' := oN) (hj := hj)
    (hinj := hinj) (hor := hor) (hint := hint) (hγ := hγ)
  have himage : ∀ s : Set M, s ⊆ W → (f ∘ (Subtype.val : W → M)) '' (Subtype.val ⁻¹' s) = f '' s :=
    fun s hs => by
      rw [image_comp, image_preimage_eq_of_subset (by simpa using hs)]
  refine ⟨_, Equiv.refl _, ⟨ends, twist, χ, h1, (himage U hW).symm.trans h2, fun x t w hw =>
    Eq.trans ?_ (h3 x t w hw)⟩, ?_, rfl, rfl, rfl⟩
  · exact congrArg f (coe_opensLift (hW (hU.apply_mem _ t hw))).symm
  · rw [GraphClasper.carrier_map, GraphClasper.carrier_restrictOpens,
      himage _ (hU.carrier_subset_tube.trans hW)]

end FurtherTheory.NullMove
