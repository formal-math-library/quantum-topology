import Canon.Lemmas.SharedLemmasB.PLBoundary
import Canon.Lemmas.BlobComplex.SkeinRelations

/-!
# Balls, disjoint unions and gluings of piecewise-linear and of topological manifolds

The topological manifold underlying a compact piecewise-linear manifold is given by
`SharedLemmasB.toTopological`.  Here balls, disjoint unions, gluings and gluing decompositions of
piecewise-linear manifolds are translated into those of the underlying topological manifolds.

## Main definitions

* `Published.Links.BlobSkein.gluing`, `Published.Links.BlobSkein.gluingSequence`: the
  topological gluings and gluing decompositions given by piecewise-linear ones.
* `Published.Links.BlobSkein.sumHomeo`: disjoint unions.
* `Published.Links.BlobSkein.sumGluing`: gluing decompositions of a disjoint union.

## Main results

* `Published.Links.BlobSkein.isBall`: balls.
-/

open Set Topology SharedLemmasB

noncomputable section

namespace Published.Links.BlobSkein

variable {k : ℕ}

/-- The cube is homeomorphic to the standard ball. -/
theorem nonempty_cube_homeomorph (k : ℕ) :
    Nonempty (PLBlob.cube k ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  let L := EuclideanSpace.equiv (Fin k) ℝ
  let S : Set (EuclideanSpace ℝ (Fin k)) := L ⁻¹' PLBlob.cube k
  have hc : Convex ℝ S := (convex_Icc _ _).linear_preimage L.toLinearMap
  have hs : IsCompact S := L.toHomeomorph.isCompact_preimage.2 isCompact_Icc
  have hne : (interior S).Nonempty := by
    rw [show interior S = L ⁻¹' interior (PLBlob.cube k) from
      (L.toHomeomorph.preimage_interior _).symm, PLBlob.interior_Icc_pi]
    exact ⟨L.symm fun _ => 1 / 2, fun i => by norm_num⟩
  obtain ⟨h, -, h₂, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hs.isBounded
  rw [hs.isClosed.closure_eq] at h₂
  exact ⟨((L.toHomeomorph.image S).trans
    (Homeomorph.setCongr (image_preimage_eq _ L.toHomeomorph.surjective))).symm.trans
      ((h.image S).trans (Homeomorph.setCongr h₂))⟩

/-- A piecewise-linear ball is a topological ball. -/
theorem isBall {X : PLBlob.Manifold k} (h : X.IsBall) : (toTopological X).IsBall := by
  obtain ⟨e⟩ := h
  exact (nonempty_cube_homeomorph k).map fun f => e.toHomeomorph.trans f

/-- A disjoint union of piecewise-linear manifolds is one of topological manifolds. -/
def sumHomeo {X Y Z : PLBlob.Manifold k} {i : X → Z} {j : Y → Z} (h : PLBlob.Manifold.IsSum i j) :
    (toTopological X).sum (toTopological Y) ≃ₜ toTopological Z :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Sum.elim i j : X ⊕ Y → Z)
      ⟨h.injective_left.sumElim h.injective_right fun x y hxy =>
        disjoint_left.1 h.isCompl_range.disjoint ⟨x, rfl⟩ ⟨y, hxy.symm⟩,
      fun z => (h.isCompl_range.codisjoint.top_le (mem_univ z)).elim
        (fun ⟨x, hx⟩ => ⟨.inl x, hx⟩) fun ⟨y, hy⟩ => ⟨.inr y, hy⟩⟩)
    (continuous_sumElim.2 ⟨h.isPL_left.continuous, h.isPL_right.continuous⟩)

/-- A gluing of piecewise-linear manifolds is one of topological manifolds. -/
def gluing {X W : PLBlob.Manifold (k + 1)} (g : PLBlob.Gluing X W) :
    BlobComplex.Gluing (toTopological X) (toTopological W) where
  seam := toTopological g.seam
  fst := ⟨fun p => boundaryHomeo X (g.fst p),
    (boundaryHomeo X).continuous.comp g.isPL_fst.continuous⟩
  snd := ⟨fun p => boundaryHomeo X (g.snd p),
    (boundaryHomeo X).continuous.comp g.isPL_snd.continuous⟩
  fst_injective := (boundaryHomeo X).injective.comp g.fst_injective
  snd_injective := (boundaryHomeo X).injective.comp g.snd_injective
  disjoint_range := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 g.disjoint_range ⟨p, rfl⟩ ⟨q, (boundaryHomeo X).injective hq⟩
  proj := ⟨g.proj, g.isPL_proj.continuous⟩
  proj_surjective := g.proj_surjective
  proj_eq_iff := g.proj_eq_iff

/-- A gluing decomposition of piecewise-linear manifolds is one of topological manifolds. -/
def gluingSequence : ∀ {k : ℕ} {X W : PLBlob.Manifold k}, PLBlob.GluingSequence X W →
    BlobComplex.GluingSequence (toTopological X) (toTopological W)
  | _, _, _, .homeo e => .homeo e.toHomeomorph
  | _, _, _, .glue g h => .glue (gluing g) (gluingSequence h)

theorem gluingSequence_proj : ∀ {k : ℕ} {X W : PLBlob.Manifold k} (h : PLBlob.GluingSequence X W)
    (x : X), (gluingSequence h).proj x = h.proj x
  | _, _, _, .homeo _, _ => rfl
  | _, _, _, .glue g h, x => gluingSequence_proj h (g.proj x)

variable {X Y Z W : PLBlob.Manifold k} {i : X → Z} {j : Y → Z} (hij : PLBlob.Manifold.IsSum i j)
  (h : PLBlob.GluingSequence Z W)

/-- A gluing decomposition of piecewise-linear manifolds that starts at a disjoint union. -/
def sumGluing : BlobComplex.GluingSequence ((toTopological X).sum (toTopological Y))
    (toTopological W) :=
  (BlobComplex.GluingSequence.homeo (sumHomeo hij)).append (gluingSequence h)

theorem sumGluing_proj (x : X ⊕ Y) : (sumGluing hij h).proj x = h.proj (Sum.elim i j x) :=
  (BlobComplex.GluingSequence.proj_homeo_append (sumHomeo hij) (gluingSequence h) x).trans
    (gluingSequence_proj h (sumHomeo hij x))

end Published.Links.BlobSkein

end
