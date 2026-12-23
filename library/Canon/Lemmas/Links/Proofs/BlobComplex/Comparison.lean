import Canon.BlobComplex.SkeinModule
import Canon.Lemmas.Links.Proofs.BlobComplex.GluedRelations
import Canon.Lemmas.Links.Proofs.BlobComplex.PLGluing

/-!
# Comparing skein modules of topological and of piecewise-linear manifolds

A system of fields on piecewise-linear manifolds is compared with one on topological manifolds by
maps of the fields that respect boundary values and gluings.  If they also respect local relations,
then they induce a natural map of the skein modules `PLBlob.LocalRelations.SkeinModule` and
`BlobComplex.SystemOfFields.LocalRelations.SkeinModule`.

## Main definitions

* `Published.Links.BlobSkein.Comparison S' S`: the comparisons of systems of fields.
* `Published.Links.BlobSkein.Comparison.skeinMap`: the map of skein modules.
-/

open Set SharedLemmasB

universe w

noncomputable section

namespace Published.Links.BlobSkein

/-- A **comparison** of a system of fields `S'` on piecewise-linear manifolds with a system `S` on
topological manifolds: each field of the first kind gives one of the second kind on the underlying
topological manifold, with the same boundary value, and gluing becomes gluing. -/
structure Comparison {N : ℕ} (S' : PLBlob.SystemOfFields N) (S : BlobComplex.SystemOfFields N) where
  /-- The field on the underlying topological manifold. -/
  toFun : ∀ {k : ℕ} {X : PLBlob.Manifold k}, S'.Field X → S.Field (toTopological X)
  bd_toFun : ∀ {k : ℕ} {X : PLBlob.Manifold (k + 1)} (x : S'.Field X),
    S.bd (toFun x) = S.map (boundaryHomeo X) (toFun (S'.bd x))
  glueAlong_toFun : ∀ {k : ℕ} {X Y Z W : PLBlob.Manifold k} {i : X → Z} {j : Y → Z}
    (hij : PLBlob.Manifold.IsSum i j) (h : PLBlob.GluingSequence Z W) {w x y},
      S'.Restricts (h.proj ∘ i) w x → S'.Restricts (h.proj ∘ j) w y →
        S.glueAlong (sumGluing hij h) (S.sumEquiv _ _ (toFun x, toFun y)) = some (toFun w)

namespace Comparison

variable {n : ℕ} {S' : PLBlob.SystemOfFields (n + 1)} {S : BlobComplex.SystemOfFields (n + 1)}
  (α : Comparison S' S) {K : Type w} [CommRing K] {U' : PLBlob.LocalRelations S' K}
  {U : S.LocalRelations K}

/-- The comparison takes local relations to local relations. -/
def RespectsRelations (U' : PLBlob.LocalRelations S' K) (U : S.LocalRelations K) : Prop :=
  ∀ (B : PLBlob.Manifold (n + 1)) (hB : B.IsBall) (b), ∀ u ∈ U'.rel B hB b,
    u.mapDomain α.toFun ∈ U.rel (toTopological B) (isBall hB)
      (S.map (boundaryHomeo B) (α.toFun b))

variable {α} (hα : α.RespectsRelations U' U) {X : PLBlob.Manifold (n + 1)}
  (c : S'.Field X.boundary)

variable (α K) in
/-- A combination of fields with boundary value `c`, as a combination of fields on the underlying
topological manifold. -/
def toWithBoundary : ({x : S'.Field X // S'.bd x = c} →₀ K) →ₗ[K]
    S.withBoundary K (toTopological X) (S.map (boundaryHomeo X) (α.toFun c)) :=
  (Finsupp.lmapDomain K K fun x : {x : S'.Field X // S'.bd x = c} => α.toFun x.1).codRestrict _
    fun w => (Finsupp.mem_supported K _).2 fun x hx => by
      classical
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      exact (α.bd_toFun x.1).trans (congrArg (fun b => S.map (boundaryHomeo X) (α.toFun b)) x.2)

include hα in
/-- The local relations on a piecewise-linear manifold are local relations on the underlying
topological manifold. -/
theorem relations_le : U'.relations c ≤ (U.skeinRelations (toTopological X)
    (S.map (boundaryHomeo X) (α.toFun c))).comap (Submodule.subtype _ ∘ₗ α.toWithBoundary K c) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨B, R, M, i, j, g, hB, b, u, r, glued, hij, hi, -, hu, h, rfl⟩
  refine Submodule.subset_span ⟨Subtype.coe_prop _, toTopological B, toTopological R, isBall hB,
    sumGluing hij (.glue g (.homeo (.refl _))), fun p q hpq => hi ?_, _, u.mapDomain α.toFun,
      α.toFun r, hα B hB b u hu, ?_⟩
  · exact (sumGluing_proj hij _ (.inl p)).symm.trans (hpq.trans (sumGluing_proj hij _ (.inl q)))
  · exact Finsupp.mapDomain_comp.symm.trans (glueLinear_withField_mapDomain _ _ fun y hy =>
      α.glueAlong_toFun hij (.glue g (.homeo (.refl _))) (h y hy).1 (h y hy).2).symm

/-- **The map of skein modules**: the class of a field on a piecewise-linear manifold goes to the
class of the field on the underlying topological manifold. -/
def skeinMap : U'.SkeinModule c →ₗ[K]
    U.SkeinModule (toTopological X) (S.map (boundaryHomeo X) (α.toFun c)) :=
  (U'.relations c).mapQ _ (α.toWithBoundary K c) (relations_le hα c)

theorem skeinMap_mkQ (w : {x : S'.Field X // S'.bd x = c} →₀ K) :
    skeinMap hα c ((U'.relations c).mkQ w) = U.skeinMk _ _ (α.toWithBoundary K c w) :=
  rfl

end Comparison

end Published.Links.BlobSkein

end
