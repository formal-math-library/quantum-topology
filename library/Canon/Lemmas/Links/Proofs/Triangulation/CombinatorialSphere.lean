import Canon.Bridge.Proofs.Pachner.PLEquiv
import Canon.Bridge.Proofs.Triangulation.PLEquiv
import Canon.Other.Proofs.Lemmas.Manifold.RelabelledComplex
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# Combinatorial spheres

A combinatorial sphere is in the library a geometric simplicial complex, by
`Geometry.SimplicialComplex.IsCombinatorialSphere`, and a finite abstract simplicial complex, by
`Canon.SimplicialComplex.IsCombinatorialSphere`. A geometric complex whose simplices are those of
an abstract complex, the vertices being placed at points of a vector space, is a combinatorial
sphere in the first sense exactly when the abstract complex is one in the second.

## Main results

* `Published.Links.Triangulation.nonempty_plHomeomorph_iff`: piecewise linear homeomorphisms.
* `Published.Links.Triangulation.isCombinatorialSphere_iff`: combinatorial spheres.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex

universe u

namespace Published.Links.Triangulation

section Homeomorph

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W] {K : AbstractSimplicialComplex U}
  {L : AbstractSimplicialComplex V} {M : AbstractSimplicialComplex W}

/-- The inverse of a piecewise linear homeomorphism of realisations in coordinates. -/
def plHomeomorphSymm (g : Canon.PLHomeomorph K L) : Canon.PLHomeomorph L K where
  toFun := g.invFun
  invFun := g.toFun
  mapsTo := g.mapsTo_inv
  mapsTo_inv := g.mapsTo
  leftInvOn := g.rightInvOn
  rightInvOn := g.leftInvOn
  isPiecewiseAffineOn := g.isPiecewiseAffineOn_inv
  isPiecewiseAffineOn_inv := g.isPiecewiseAffineOn

/-- The composite of two piecewise linear homeomorphisms of realisations in coordinates. -/
def plHomeomorphTrans (g : Canon.PLHomeomorph K L) (h : Canon.PLHomeomorph L M) :
    Canon.PLHomeomorph K M where
  toFun := h.toFun ∘ g.toFun
  invFun := g.invFun ∘ h.invFun
  mapsTo := h.mapsTo.comp g.mapsTo
  mapsTo_inv := g.mapsTo_inv.comp h.mapsTo_inv
  leftInvOn := g.leftInvOn.comp h.leftInvOn g.mapsTo
  rightInvOn := g.rightInvOn.comp h.rightInvOn h.mapsTo_inv
  isPiecewiseAffineOn := h.isPiecewiseAffineOn.comp g.isPiecewiseAffineOn g.mapsTo
  isPiecewiseAffineOn_inv := g.isPiecewiseAffineOn_inv.comp h.isPiecewiseAffineOn_inv h.mapsTo_inv

/-- A finite abstract complex can be relabelled by the numbers below a natural number, up to a
piecewise linear homeomorphism. -/
theorem exists_relabelled (K : AbstractSimplicialComplex U) :
    ∃ (n : ℕ) (K' : AbstractSimplicialComplex (Fin n)) (e : U ≃ Fin n),
      K'.faces = (fun s : Finset U => s.image e) '' K.faces ∧
        Nonempty (Canon.PLHomeomorph K K') := by
  let e := Fintype.equivFin U
  refine ⟨_, { K.map e with singleton_mem := fun v => ⟨{e.symm v}, K.singleton_mem _, by simp⟩ },
    e, rfl, ⟨Canon.PLHomeomorph.ofVertexEquiv e fun s => ?_⟩⟩
  rw [Finset.map_eq_image]
  exact (Finset.image_injective e.injective).mem_set_image

variable [DecidableEq U] [DecidableEq V]

/-- Finite abstract complexes are piecewise linearly homeomorphic in the sense of
`Canon.PLHomeomorph` exactly when their standard realisations are so in the sense of
`Geometry.SimplicialComplex.PLEquiv`. -/
theorem nonempty_plHomeomorph_iff (K : AbstractSimplicialComplex U)
    (L : AbstractSimplicialComplex V) : Nonempty (Canon.PLHomeomorph K L) ↔
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
        (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex)) := by
  constructor
  · rintro ⟨h⟩
    obtain ⟨m, K', e, hK, ⟨k⟩⟩ := exists_relabelled K
    obtain ⟨n, L', f, hL, ⟨l⟩⟩ := exists_relabelled L
    obtain ⟨g⟩ := nonempty_plEquiv_of_plHomeomorph
      (plHomeomorphTrans (plHomeomorphTrans (plHomeomorphSymm k) h) l)
    obtain ⟨k'⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_injOn (Set.toFinite _)
      e.injective.injOn hK
    obtain ⟨l'⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_injOn (Set.toFinite _)
      f.injective.injOn hL
    exact ⟨(k'.trans g).trans l'.symm⟩
  · rintro ⟨h⟩
    have := Fintype.ofFinite {i // ({i} : Finset U) ∈ K.faces}
    have := Fintype.ofFinite {i // ({i} : Finset V) ∈ L.faces}
    obtain ⟨g⟩ := PreAbstractSimplicialComplex.nonempty_plHomeomorph h
    exact ⟨plHomeomorphTrans (plHomeomorphTrans (plHomeomorphSymm
      (Canon.PLHomeomorph.ofVertexEquiv (Equiv.subtypeUnivEquiv K.singleton_mem) fun s => by
        rw [Finset.map_eq_image]; rfl)) g)
      (Canon.PLHomeomorph.ofVertexEquiv (Equiv.subtypeUnivEquiv L.singleton_mem) fun s => by
        rw [Finset.map_eq_image]; rfl)⟩

end Homeomorph

variable {W : Type u} [Fintype W] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The combinatorial spheres `Canon.SimplicialComplex.IsCombinatorialSphere` are the combinatorial
spheres `Geometry.SimplicialComplex.IsCombinatorialSphere`: if the simplices of the geometric
complex `K` are those of the finite abstract complex `L`, with the vertices placed by `a`, then `K`
is a combinatorial `n`-sphere exactly when `L` is one. -/
theorem isCombinatorialSphere_iff (L : AbstractSimplicialComplex W) (K : SimplicialComplex ℝ E)
    (a : W ↪ E) (hK : K.faces = (fun s : Finset W => s.map a) '' L.faces) (n : ℕ) :
    Canon.SimplicialComplex.IsCombinatorialSphere n L ↔ K.IsCombinatorialSphere n := by
  classical
  obtain ⟨g⟩ := PreAbstractSimplicialComplex.nonempty_plEquiv_of_image (Set.toFinite L.faces) a K
    a.injective.injOn (by simpa only [Finset.map_eq_image] using hK)
  exact (nonempty_plHomeomorph_iff _ _).trans
    ⟨fun ⟨h⟩ => ⟨g.symm.trans h⟩, fun ⟨h⟩ => ⟨g.trans h⟩⟩

/-- A finite abstract complex is a combinatorial `n`-sphere exactly when its standard realisation
is one. -/
theorem isCombinatorialSphere_onFinsupp_iff [DecidableEq W] (L : AbstractSimplicialComplex W)
    (n : ℕ) : (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).IsCombinatorialSphere n ↔
      Canon.SimplicialComplex.IsCombinatorialSphere n L :=
  (isCombinatorialSphere_iff L _ ⟨_, single_one_injective⟩ (by
    simp only [faces_onFinsupp, Finset.map_eq_image]; rfl) n).symm

/-- A geometric complex is a combinatorial `n`-sphere exactly when it has finitely many vertices
and the abstract complex on its vertices is a combinatorial `n`-sphere. -/
theorem isCombinatorialSphere_iff_vertexComplex [DecidableEq E] (K : SimplicialComplex ℝ E)
    (n : ℕ) : K.IsCombinatorialSphere n ↔ ∃ _ : Fintype {x : E // ({x} : Finset E) ∈ K.faces},
      Canon.SimplicialComplex.IsCombinatorialSphere n
        K.toPreAbstractSimplicialComplex.vertexComplex := by
  have key (_ : Fintype {x : E // ({x} : Finset E) ∈ K.faces}) :
      Canon.SimplicialComplex.IsCombinatorialSphere n
        K.toPreAbstractSimplicialComplex.vertexComplex ↔ K.IsCombinatorialSphere n :=
    isCombinatorialSphere_iff _ K (.subtype _) (by
      conv_lhs => rw [← K.toPreAbstractSimplicialComplex.map_val_vertexComplex]
      simp only [Finset.map_eq_image]; rfl) n
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => (key h).1 h'⟩
  have := (h.some.isPLMap_toFun.1.preimage Finset.singleton_injective.injOn).fintype
  exact ⟨this, (key this).2 h⟩

end Published.Links.Triangulation
