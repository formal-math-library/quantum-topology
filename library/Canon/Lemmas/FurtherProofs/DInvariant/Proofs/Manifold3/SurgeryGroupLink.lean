import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.LinkFilling
import Canon.Manifold3.OrientedSurgery

/-!
# The fundamental group of a surgery along a link

For the gluing data of a Dehn surgery along a link with any number of components
(`Manifold3.IsOrientedDehnSurgery`), the embedding `e` of the link complement into the new
manifold is onto on fundamental groups, because the loops of the new manifold can be pushed off
the cores of the new solid tori; and it kills the slopes, which bound the meridian discs of the
new solid tori.  For the coefficient `0 / 1` the slopes are the parallels of the tube.  The
statements on loops are free of base points (`FundamentalGroup.KillsLoop`), as is needed for
links with several components.

## Main statements

* `FurtherProofs.DInvariant.Manifold3.SurgeryData.pathConnectedSpace_of_isPathConnected`,
  `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.pathConnectedSpace`: the new manifold
  is path-connected.
* `FurtherProofs.DInvariant.Manifold3.SurgeryData.map_surjective_of_pathConnectedSpace`: `e` is
  onto on fundamental groups. -/

open scoped Manifold ContDiff Topology

open Set unitInterval FundamentalGroup TopologicalSpace

namespace FurtherProofs.DInvariant.Manifold3.SurgeryData

open _root_.Manifold3.SurgeryData

open FurtherProofs.DInvariant

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The result of a surgery is path-connected** when the complement of the link is: every
point of the image of the complement, and every point of a new solid torus, is joined to one
point of the image of the complement. -/
theorem pathConnectedSpace_of_isPathConnected (he : Continuous e) (hh : ∀ i, Continuous (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hL : IsPathConnected (L.complement : Set Y)) : PathConnectedSpace M := by
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 hL
  let y₀ : L.complement := Classical.arbitrary _
  have hj : ∀ m : M, Joined (e y₀) m := by
    intro m
    have hm : m ∈ range e ∪ ⋃ i, range (h i) := hcov ▸ mem_univ m
    rcases hm with ⟨y, rfl⟩ | hm
    · exact ⟨(PathConnectedSpace.somePath y₀ y).map he⟩
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨y, hy⟩ := apply_mem_range hglue i 0 (one_ne_zero (α := ℂ))
      have h1 : Joined (e y₀) (h i (0, 1)) :=
        hy ▸ ⟨(PathConnectedSpace.somePath y₀ y).map he⟩
      have h2 : Joined (h i (0, 1)) (h i x) :=
        ⟨(PathConnectedSpace.somePath ((0 : ℝ), (1 : ℂ)) x).map (hh i)⟩
      exact h1.trans h2
  exact ⟨⟨e y₀⟩, fun a b => (hj a).symm.trans (hj b)⟩

/-- **Every loop of a surgered manifold comes from the link complement.**  For gluing data of a
surgery along a link, with a path-connected new manifold, the embedding of the link complement
into the new manifold induces a surjection of fundamental groups at every base point. -/
theorem map_surjective_of_pathConnectedSpace [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (y : L.complement) :
    Function.Surjective
      (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y) := by
  obtain ⟨K, T', hT'⟩ := exists_tube he hhs hbh hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue hK
  have hr' : range e = (K.complementOf Finset.univ : Set M) := by
    rw [K.complementOf_univ]
    exact hr
  let Φ : L.complement ≃ₜ K.complementOf Finset.univ :=
    he.toHomeomorph.trans (Homeomorph.setCongr hr')
  have hsurj := T'.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) (Φ y)
  let Ψ : K.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr K.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  intro g
  obtain ⟨c₁, hc₁⟩ := (map_homeomorph_bijective Ψ
    (K.inclusionOf (Finset.empty_subset Finset.univ) (Φ y))).2 g
  obtain ⟨c₂, rfl⟩ := hsurj c₁
  obtain ⟨c₃, rfl⟩ := (map_homeomorph_bijective Φ y).2 c₂
  refine ⟨c₃, ?_⟩
  rw [← hc₁]
  induction c₃ using Quotient.inductionOn with
  | _ l => rfl

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A free loop of the link complement whose image in the new manifold is a circle around the
core in a meridian disc of a new solid torus is killed in the new manifold: the disc is a
null-homotopy. -/
theorem killsLoop_map_of_forall_apply_eq (he : Continuous e) (hh : ∀ i, Continuous (h i))
    (i : Fin n) (t : ℝ) (c : ℂ) (γ : C(Circle, L.complement))
    (hγ : ∀ z : Circle, e (γ z) = h i (t, c * z)) (y : L.complement) :
    KillsLoop (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y) γ := by
  let g : C(ℂ, M) := ⟨fun w => h i (t, c * w), (hh i).comp (by fun_prop)⟩
  let ι : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  have h1 : (⟨e, he⟩ : C(L.complement, M)).comp γ = g.comp ((ContinuousMap.id ℂ).comp ι) :=
    ContinuousMap.ext fun z => hγ z
  have h2 : ((⟨e, he⟩ : C(L.complement, M)).comp γ).Nullhomotopic := by
    rw [h1]
    exact ((id_nullhomotopic ℂ).comp_left ι).comp_right g
  intro a ha
  exact killsLoop_of_nullhomotopic (MonoidHom.id _) h2 _ (ha.map _)

end FurtherProofs.DInvariant.Manifold3.SurgeryData

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The complement of a link with a tube in a path-connected Hausdorff 3-manifold is
path-connected. -/
theorem isPathConnected_complement_of_tube [PathConnectedSpace Y] {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) : IsPathConnected (L.complement : Set Y) := by
  have h := T.isPathConnected_complementOf Finset.univ
  rwa [L.complementOf_univ] at h

/-- **The result of an oriented surgery on a path-connected manifold is path-connected.** -/
theorem IsOrientedDehnSurgery.pathConnectedSpace [PathConnectedSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T p q oM) : PathConnectedSpace M := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  exact SurgeryData.pathConnectedSpace_of_isPathConnected he.continuous
    (fun i => (hhs i).continuous) hcov hglue (isPathConnected_complement_of_tube T)

end FurtherProofs.DInvariant.Manifold3
