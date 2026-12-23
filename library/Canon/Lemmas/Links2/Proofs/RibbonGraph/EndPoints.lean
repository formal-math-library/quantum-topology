import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.StraightEnds
import Canon.RibbonGraph.Surface.Boundary

/-!
# End points of ribbon graphs on a surface

`Canon.EndPoints` lists the framed, directed and coloured points of a closed oriented surface at
which a ribbon graph may end.  The official `RibbonGraphB.SurfaceBoundary` is the set of such
points.  So the first is the second together with a numbering of the points.

The first kind of points lies on the outgoing surface, the top, and says whether the arc starts
there.  Officially a point is `+` if the arc runs upwards there, hence if it does not start there.

## Main results

* `Published2.Links.RibbonGraph.endPointsEquiv`: the bijection.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace Published2.Links.RibbonGraph

universe u

variable {κ : Type u} {Y : Canon.ClosedOrientedManifold 2}

/-- The official description of a point: its framing vector, its colour and its direction, which is
`+` where the arc ends at the point. -/
def endPoint (P : Canon.EndPoints κ Y) (j : Fin P.num) :
    TangentBundle (𝓡 2) Y.carrier × κ × Bool :=
  (⟨P.point j, P.vector j⟩, P.colour j, !P.starts j)

/-- Different numbers give different points. -/
theorem injective_endPoint (P : Canon.EndPoints κ Y) : Injective (endPoint P) := fun _ _ h =>
  P.injective_point (congrArg (fun a => a.1.proj) h)

/-- The set of the end points. -/
def boundary (P : Canon.EndPoints κ Y) :
    RibbonGraphB.SurfaceBoundary (𝓡 2) (⊤ : TopologicalSpace.Opens Y.carrier) κ where
  pts := range (endPoint P)
  finite := finite_range _
  mem_surface _ _ := trivial
  framing_ne_zero := by
    rintro _ ⟨j, rfl⟩
    exact P.vector_ne_zero j
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg (endPoint P) (P.injective_point h)

/-- The end points listed by a numbering of a set of points. -/
def ofNumbering (B : RibbonGraphB.SurfaceBoundary (𝓡 2) (⊤ : TopologicalSpace.Opens Y.carrier) κ)
    {n : ℕ} (e : Fin n ≃ B.pts) : Canon.EndPoints κ Y where
  num := n
  point j := (e j).1.1.proj
  injective_point i j h :=
    e.injective (Subtype.ext (B.position_injective _ (e i).2 _ (e j).2 h))
  vector j := (e j).1.1.2
  vector_ne_zero j := B.framing_ne_zero _ (e j).2
  starts j := !(e j).1.2.2
  colour j := (e j).1.2.1

/-- The official description of a listed point is that point. -/
theorem endPoint_ofNumbering
    (B : RibbonGraphB.SurfaceBoundary (𝓡 2) (⊤ : TopologicalSpace.Opens Y.carrier) κ)
    {n : ℕ} (e : Fin n ≃ B.pts) (j : Fin n) : endPoint (ofNumbering B e) j = e j :=
  Prod.ext rfl (Prod.ext rfl (Bool.not_not _))

/-- **End points of ribbon graphs agree.**  For every closed oriented surface and all colours, the
lists `Canon.EndPoints` are the official boundaries of ribbon graphs over the whole surface together
with a numbering of their points. -/
def endPointsEquiv : Canon.EndPoints κ Y ≃
    Σ B : RibbonGraphB.SurfaceBoundary (𝓡 2) (⊤ : TopologicalSpace.Opens Y.carrier) κ,
      Σ n, Fin n ≃ B.pts where
  toFun P := ⟨boundary P, P.num, Equiv.ofInjective _ (injective_endPoint P)⟩
  invFun B := ofNumbering B.1 B.2.2
  left_inv := by
    rintro ⟨n, x, hx, v, hv, s, c⟩
    have hs : (fun j => !!s j) = s := funext fun j => Bool.not_not _
    change Canon.EndPoints.mk n x hx v hv (fun j => !!s j) c = _
    rw [hs]
  right_inv := by
    rintro ⟨⟨S, h₁, h₂, h₃, h₄⟩, n, e⟩
    change Fin n ≃ S at e
    obtain ⟨f, hf, rfl, rfl⟩ : ∃ (f : Fin n → _) (hf : Injective f) (hS : range f = S),
        e = (Equiv.ofInjective f hf).trans (Equiv.setCongr hS) :=
      ⟨fun j => (e j).1, Subtype.val_injective.comp e.injective,
        (e.surjective.range_comp Subtype.val).trans Subtype.range_coe, Equiv.ext fun _ => rfl⟩
    have key (g : Fin n → _) (hg : Injective g) (h : g = f) : ∀ a₁ a₂ a₃ a₄,
        (⟨⟨range g, a₁, a₂, a₃, a₄⟩, n, Equiv.ofInjective g hg⟩ : Σ B :
          RibbonGraphB.SurfaceBoundary (𝓡 2) (⊤ : TopologicalSpace.Opens Y.carrier) κ,
            Σ n, Fin n ≃ B.pts) = ⟨⟨range f, h₁, h₂, h₃, h₄⟩, n, Equiv.ofInjective f hf⟩ := by
      subst h
      exact fun _ _ _ _ => rfl
    exact key _ _ (funext fun j => endPoint_ofNumbering ⟨range f, h₁, h₂, h₃, h₄⟩
      (Equiv.ofInjective f hf) j) _ _ _ _

/-- The bijection lists the points with their framings, colours and directions. -/
theorem endPointsEquiv_apply (P : Canon.EndPoints κ Y) (j : Fin P.num) :
    ((endPointsEquiv P).2.2 j : TangentBundle (𝓡 2) Y.carrier × κ × Bool) =
      (⟨P.point j, P.vector j⟩, P.colour j, !P.starts j) :=
  rfl

end Published2.Links.RibbonGraph
