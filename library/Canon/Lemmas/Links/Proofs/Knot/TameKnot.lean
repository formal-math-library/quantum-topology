import Canon.Lemmas.SharedLemmasB.Proofs.TameKnot

/-!
# Tame knots as cores of tubes and as polygons up to isotopy

Two predicates of the library say that a knot is tame. `Canon.IsTameKnot` is about the subsets of
any space: the subset is the core circle of an embedded solid torus with an open collar.
`Knot.IsTameKnot` is about the subsets of the 3-sphere: the subset is ambient isotopic to a
polygonal knot. In the 3-sphere they are equivalent, and so they are in every space with an open
embedding into the 3-sphere, such as `ℝ³` or an open solid torus.

## Main results

* `Published.Links.TameKnot.isTameKnot_iff`: the predicates agree on the subsets of the 3-sphere.
* `Published.Links.TameKnot.isTameKnot_iff_image`: a subset of a space with an open embedding into
  the 3-sphere is a tame knot exactly when its image is one.
-/

open Set Topology

namespace Published.Links.TameKnot

/-- **The tame knots of the 3-sphere agree.** A subset of the 3-sphere is the core of an embedded
solid torus with an open collar, `Canon.IsTameKnot`, exactly when it is ambient isotopic to a
polygonal knot, `Knot.IsTameKnot`. -/
theorem isTameKnot_iff {C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Canon.IsTameKnot C ↔ Knot.IsTameKnot C :=
  SharedLemmasB.isTameKnot_iff_isTameKnot

/-- A subset of a space is the core of a tube if its image under an open embedding is one: the
tube of the image becomes a tube of the subset when its radius is made small. -/
theorem isTameKnot_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) {K : Set X} (h : Canon.IsTameKnot (f '' K)) : Canon.IsTameKnot K := by
  obtain ⟨τ, ⟨F, hF, hτ⟩, hK⟩ := h
  have hcore : ∀ z, F (z, 0) ∈ f '' K := fun z => hK ▸ ⟨z, hτ (Canon.SolidTorus.core z)⟩
  obtain ⟨a, b, -, hb, ha, h0, hab⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hf.isOpen_range.preimage hF.continuous) <| by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact image_subset_range f K (hcore z)
  obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hb 0 (h0 rfl)
  let u := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hu : IsOpenEmbedding u := u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hmem : ∀ p : Circle × ℂ, F (p.1, u p.2) ∈ range f := fun p => hab ⟨ha (mem_univ _), hrb <|
    OpenPartialHomeomorph.univBall_target (0 : ℂ) hr ▸
      u.map_source (OpenPartialHomeomorph.univBall_source (0 : ℂ) r ▸ mem_univ p.2)⟩
  choose G hG using hmem
  have hGo : IsOpenEmbedding G := by
    rw [← hf.of_comp_iff, show f ∘ G = F ∘ Prod.map id u from funext hG]
    exact hF.comp (IsOpenEmbedding.id.prodMap hu)
  refine ⟨fun p => G (p.1, p.2), ⟨G, hGo, fun _ => rfl⟩, hf.injective.image_injective ?_⟩
  rw [← hK, Canon.tubeCore, Canon.tubeCore, ← range_comp]
  refine congrArg range (funext fun z => (hG _).trans ?_)
  simp [u, hτ, Canon.SolidTorus.core]

/-- **Tame knots in a space that lies in the 3-sphere.** If `f` is an open embedding of a space `X`
into the 3-sphere, then a subset `K` of `X` is a tame knot, `Canon.IsTameKnot`, exactly when its
image under `f` is ambient isotopic to a polygonal knot, `Knot.IsTameKnot`. -/
theorem isTameKnot_iff_image {X : Type*} [TopologicalSpace X]
    {f : X → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hf : IsOpenEmbedding f) {K : Set X} :
    Canon.IsTameKnot K ↔ Knot.IsTameKnot (f '' K) :=
  ⟨fun h => isTameKnot_iff.1 (h.image hf), fun h => isTameKnot_of_image hf (isTameKnot_iff.2 h)⟩

end Published.Links.TameKnot
