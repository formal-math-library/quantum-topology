/-
Smooth curves for a basis of the first homology of a surface with several components.
-/
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.StandardForms.Blanchfield.SurfaceLoop
import Canon.Lemmas.Surface.FirstHomology

/-!
# Curves of a surface with several components

A compact surface in `ℝ³`, connected or not, has smooth closed curves such that at every point the
classes of those in its component form a basis of the abelianised fundamental group.

## Main results

* `Knot.isOpen_pathComponent_of_surface`: the path components of a surface are open in it.
* `Knot.exists_curves_of_components`: the curves.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- The path components of a smooth surface in `ℝ³`, with or without boundary, are open in it. -/
theorem isOpen_pathComponent_of_surface (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) (x : F) : IsOpen (pathComponent x) := by
  refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
  obtain ⟨N, hN, hyN, hj⟩ := exists_isOpen_forall_joinedIn_of_surface hint hedge y.2
  exact ⟨Subtype.val ⁻¹' N, fun z hz => Joined.trans hy
    ((joinedIn_iff_joined y.2 z.2).1 (hj z ⟨hz, z.2⟩)), hN.preimage continuous_subtype_val, hyN⟩

/-- **Curves for a basis, component by component.**  A compact surface in `ℝ³` whose components have
boundary has smooth closed curves such that at every point the classes of those that can be joined
to it form a basis of the abelianised fundamental group. -/
theorem exists_curves_of_components (hC : IsClosed C) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hT : ∀ p ∈ F, ∃ g b : ℕ, Surface.IsOfType (connectedComponentIn F p) g b 0) :
    ∃ (ι : Type) (a : ι → C(Circle, F)),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ x₀ : F, ∃ b : Module.Basis {i // Joined x₀ (a i 1)} ℤ
          (Additive (Abelianization (FundamentalGroup F x₀))),
        ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i.1) ∧
          b i = Additive.ofMul (Abelianization.of g) := by
  classical
  let x : ConnectedComponents F → F := Quotient.out
  let W : ConnectedComponents F → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun c => connectedComponentIn F (x c)
  have hxW : ∀ c, (x c : EuclideanSpace ℝ (Fin 3)) ∈ W c :=
    fun c => mem_connectedComponentIn (x c).2
  choose g b hgb using fun c => hT (x c) (x c).2
  have hpc : ∀ c, PathConnectedSpace (W c) := fun c => (hgb c).pathConnectedSpace
  have hWF : ∀ c, W c ⊆ F := fun c => connectedComponentIn_subset F (x c)
  let j : ∀ c, C(W c, F) := fun c => ⟨inclusion (hWF c), continuous_inclusion (hWF c)⟩
  -- curves of the components
  choose r hr using fun c => (hgb c).exists_addEquiv_abelianization ⟨x c, hxW c⟩
  let B : ∀ c, Module.Basis (Fin (r c)) ℤ
      (Additive (Abelianization (FundamentalGroup (W c) ⟨x c, hxW c⟩))) := fun c =>
    (Pi.basisFun ℤ (Fin (r c))).map (hr c).1.some.symm.toIntLinearEquiv
  choose γ hγ using fun c (i : Fin (r c)) => QuotientGroup.mk_surjective (B c i).toMul
  choose a ha hrep using fun c (i : Fin (r c)) =>
    StandardForms.Blanchfield.exists_smooth_representsLoop_surface (F := W c) hC
      (fun p hp => (hint p ⟨hWF c hp.1, hp.2⟩).connectedComponentIn hp.1) (hgb c)
      (fun p hpl hp => ((hedge p hp).connectedComponentIn p.2).not_isPlanarAt hp hpl) (γ c i)
  refine ⟨Σ c, Fin (r c), fun i => (j i.1).comp (a i.1 i.2), fun i => ha i.1 i.2, fun x₀ => ?_⟩
  -- the component of the base point
  have hcomp : ∀ (y : F) (c),
      ConnectedComponents.mk y = c ↔ (y : EuclideanSpace ℝ (Fin 3)) ∈ W c := by
    intro y c
    have h1 : c = ConnectedComponents.mk (x c) := (Quotient.out_eq c).symm
    rw [h1, ConnectedComponents.coe_eq_coe', ← h1]
    show _ ↔ (y : EuclideanSpace ℝ (Fin 3)) ∈ connectedComponentIn F (x c)
    rw [connectedComponentIn_eq_image (x c).2]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, h⟩ => Subtype.ext h ▸ hz⟩
  obtain ⟨c, hc⟩ : ∃ c, ConnectedComponents.mk x₀ = c := ⟨_, rfl⟩
  let y₀ : W c := ⟨x₀, (hcomp x₀ c).1 hc⟩
  have hclopen : IsClopen (range (j c)) := by
    have h : range (j c) = connectedComponent (x c) := by
      ext y
      refine (Set.ext_iff.1 (range_inclusion (hWF c)) y).trans ((hcomp y c).symm.trans ?_)
      rw [← ConnectedComponents.coe_eq_coe']
      exact ⟨fun h => h.trans (Quotient.out_eq c).symm, fun h => h.trans (Quotient.out_eq c)⟩
    rw [h]
    refine ⟨isClosed_connectedComponent, isOpen_iff_forall_mem_open.2 fun y hy =>
      ⟨pathComponent y, ?_, isOpen_pathComponent_of_surface hint hedge y, mem_pathComponent_self y⟩⟩
    rw [connectedComponent_eq hy]
    exact pathComponent_subset_component y
  obtain ⟨b₁, hb₁⟩ := FundamentalGroup.exists_basis_joined_of_basis (a c) (B c)
    (fun i => ⟨γ c i, hrep c i, congrArg Additive.ofMul (hγ c i).symm⟩) y₀
  obtain ⟨b₂, hb₂⟩ := FundamentalGroup.exists_basis_of_bijective (j c) (y₀ := y₀)
    (FundamentalGroup.map_bijective_of_isClopen_range (j c) (IsEmbedding.inclusion (hWF c))
      hclopen y₀) b₁ (fun i => a c i.1) hb₁
  let E : {i // Joined y₀ (a c i 1)} ≃
      {i : Σ c, Fin (r c) // Joined x₀ ((j i.1).comp (a i.1 i.2) 1)} :=
    Equiv.ofBijective (fun i => ⟨⟨c, i.1⟩, i.2.map (j c).continuous⟩) ⟨fun i i' h => by
      simpa [Subtype.ext_iff] using h, by
      rintro ⟨⟨c', i⟩, hi⟩
      obtain rfl : c' = c := by
        rw [← (hcomp (j c' (a c' i 1)) c').2 (a c' i 1).2, ← hc, ConnectedComponents.coe_eq_coe']
        exact pathComponent_subset_component _ hi
      exact ⟨⟨i, PathConnectedSpace.joined _ _⟩, rfl⟩⟩
  refine ⟨b₂.reindex E, fun i => ?_⟩
  obtain ⟨i, rfl⟩ := E.surjective i
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  exact hb₂ i

end Knot
