/-
The curves that are put together along one graph, with their parts.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Existence
import Canon.Lemmas.GromovWitten.CurveGraph.Representation
import Canon.Lemmas.GromovWitten.CurveGraph.Uniqueness

/-!
# Joined curves

The curves that are put together along one graph are made of the stable curves at its vertices.
Every family of stable curves occurs, and isomorphisms of these curves give isomorphisms of the
joined curves.

## Main definitions

* `GromovWitten.CurveGraph.JoinedCurve`: the curves, with their parts.
* `GromovWitten.CurveGraph.JoinedCurve.Iso`: their isomorphisms.
* `GromovWitten.CurveGraph.JoinedCurve.extend`: maps of the curves at the vertices, extended to the
  joined curves.
* `GromovWitten.CurveGraph.joinedCurves`: the joined curves as a kind of objects.

## Main result

* `GromovWitten.CurveGraph.isFull_joinedCurves`
-/

open Canon.Models.RiemannSphereOnePoint Function Set Topology StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ}

/-- A curve that is **put together along a graph**, with its parts. -/
structure JoinedCurve (Γ : CurveGraph V E n) where
  /-- The curves at the vertices. -/
  part : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)
  /-- The curve. -/
  domain : NodalCurve n
  /-- The curves of the vertices in the curve. -/
  curve : ∀ v, (part v).carrier → domain.carrier
  /-- The spheres in the curve. -/
  cover : E → OnePoint ℂ → domain.carrier
  isJoined : Γ.IsJoined part domain curve cover

variable {Γ : CurveGraph V E n}

namespace JoinedCurve

/-- An **isomorphism** of curves that are put together along the same graph: it respects the nodes,
the marked points and the spheres, and comes from isomorphisms of the curves at the vertices. -/
structure Iso (A A' : JoinedCurve Γ) where
  /-- The isomorphism of the curves. -/
  domain : RiemannSurface.Biholomorph A.domain.carrier A'.domain.carrier
  /-- The isomorphisms of the curves at the vertices. -/
  part : ∀ v, RiemannSurface.Biholomorph (A.part v).carrier (A'.part v).carrier
  image_nodePairs : Sym2.map domain.toEquiv '' A.domain.nodePairs = A'.domain.nodePairs
  domain_mark : ∀ y, domain.toEquiv (A.domain.mark y) = A'.domain.mark y
  isNodalIso : ∀ v, IsNodalIso (A.part v) (A'.part v) (part v)
  domain_curve : ∀ v, ¬ Γ.IsPoint v → ∀ x,
    domain.toEquiv (A.curve v x) = A'.curve v ((part v).toEquiv x)
  domain_cover : ∀ k z, domain.toEquiv (A.cover k z) = A'.cover k z

variable {A A' : JoinedCurve Γ}

/-- The **inverse** of an isomorphism. -/
def Iso.symm (I : A.Iso A') : A'.Iso A where
  domain := biholSymm I.domain
  part v := biholSymm (I.part v)
  image_nodePairs := by
    rw [← I.image_nodePairs, ← image_comp]
    simp [biholSymm, Sym2.map_map, comp_def]
  domain_mark y := I.domain.toEquiv.symm_apply_eq.2 (I.domain_mark y).symm
  isNodalIso v := (I.isNodalIso v).symm
  domain_curve v hv x := I.domain.toEquiv.symm_apply_eq.2 ((I.domain_curve v hv _).trans
    (congrArg _ ((I.part v).toEquiv.apply_symm_apply x))).symm
  domain_cover k z := I.domain.toEquiv.symm_apply_eq.2 (I.domain_cover k z).symm

theorem Iso.isOpenEmbedding (I : A.Iso A') : IsOpenEmbedding I.domain.toEquiv :=
  (biholHomeomorph I.domain).isOpenEmbedding

variable (A A') (h : ∀ v, (A.part v).carrier → (A'.part v).carrier)

/-- Maps of the curves at the vertices, **extended to the joined curves** by the identity on the
spheres. -/
def extend (x : A.domain.carrier) : A'.domain.carrier :=
  Sum.elim (fun p => A'.curve p.1 (h p.1 p.2)) (fun p => A'.cover p.1 p.2)
    ((Equiv.ofBijective _ A.isJoined.bijective).symm x)

theorem extend_curve {v : V} (hv : ¬ Γ.IsPoint v) (x : (A.part v).carrier) :
    A.extend A' h (A.curve v x) = A'.curve v (h v x) :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isJoined.bijective).symm_apply_apply
    (.inl ⟨⟨v, hv⟩, x⟩))

theorem extend_cover (k : E) (z : OnePoint ℂ) : A.extend A' h (A.cover k z) = A'.cover k z :=
  congrArg (Sum.elim _ _) ((Equiv.ofBijective _ A.isJoined.bijective).symm_apply_apply
    (.inr (k, z)))

end JoinedCurve

variable (Γ) in
/-- The **joined curves** as objects that are made of the curves at the vertices. -/
@[simps]
def joinedCurves : CurveObjects Γ.genus Γ.numPoints where
  Obj := JoinedCurve Γ
  part := JoinedCurve.part
  Iso := JoinedCurve.Iso
  isoPart := JoinedCurve.Iso.part
  isNodalIso := JoinedCurve.Iso.isNodalIso

/-- **Every family of stable curves is joined to a curve**, and isomorphisms of the stable curves
give isomorphisms of the joined curves. -/
theorem isFull_joinedCurves [Fintype V] [Fintype E] [Nonempty V] (hΓ : Γ.IsConnected)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) {g : ℕ}
    (hg : (∑ v, Γ.genus v) + Fintype.card E + 1 = g + Fintype.card V) :
    Γ.joinedCurves.IsFull where
  exists_part_eq C := by
    obtain ⟨D, i, j, h, -⟩ := exists_isJoined hΓ hp hg C
    exact ⟨⟨C, D, i, j, h⟩, rfl⟩
  exists_isoPart_eq {A A'} e he := by
    obtain ⟨H, h1, h2, h3, h4⟩ := A.isJoined.exists_isIso A'.isJoined hp
      (φ := fun v => (e v).toEquiv) (fun v _ => ⟨e v, he v, rfl⟩) (fun _ => biholRefl _)
      fun _ _ => rfl
    exact ⟨⟨H, e, h1, h2, he, h3, h4⟩, rfl⟩

end GromovWitten.CurveGraph
