import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseLine
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints

/-!
# The affine line with its origin

The affine line over the algebraic closure of a finite field is connected, and the complement of the
origin is an open part that is neither empty nor everything.

## Main results

* `WebsterWilliamson.QuotientStack.IsSmooth.nonempty_hom_scheme`: the universal scheme over a
  quotient stack.
* `WebsterWilliamson.QuotientStack.baseLine.geometricPoint_mem_iff`: the complement of the origin.
-/

open CategoryTheory Polynomial TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- If all points of the space of a quotient stack are images of a smooth point, then all schemes
over the stack have maps to the scheme of this point. -/
theorem IsSmooth.nonempty_hom_scheme {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {x : S.Points A} (hx : IsSmooth x) (h : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : S.Points B), ∃ f : A →ₐ[k] B, QuotientStack.mapPoint f x = y) (p : LisseEtale S F) :
    Nonempty (p ⟶ hx.scheme F) := by
  obtain ⟨f, hf⟩ := h p.ring p.point
  let g : F ⊗[k] A →ₐ[k] p.ring := Algebra.TensorProduct.lift p.structureMap f fun _ _ ↦ .all _ _
  have hg : g.comp Algebra.TensorProduct.includeRight = f := AlgHom.ext fun a ↦
    (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ .all _ _) 1 a).trans
      ((congrArg (· * f a) (map_one p.structureMap)).trans (one_mul _))
  refine ⟨.mk (q := hx.scheme F) g (Algebra.TensorProduct.lift_comp_includeLeft ..) 1
    ((one_smul _ _).trans (Eq.trans ?_ (mapPoint_comp ..)))⟩
  exact hf.symm.trans (congrArg (QuotientStack.mapPoint · x) hg.symm)

namespace baseLine

variable (k)

/-- The affine line over the field `F`, as a scheme over the affine line. -/
abbrev scheme : LisseEtale (baseLine k) F := (isAtlas_point k).1.scheme F

theorem nonempty_hom_scheme (p : LisseEtale (baseLine k) F) : Nonempty (p ⟶ scheme k F) :=
  (isAtlas_point k).1.nonempty_hom_scheme F (fun B _ _ (y : B) ↦ ⟨aeval y, aeval_X y⟩) p

instance : ConnectedSpace (PrimeSpectrum (scheme k F).ring) := by
  have : IsDomain (scheme k F).ring := (polyEquivTensor k F).symm.toMulEquiv.isDomain _
  infer_instance

/-- The affine line without the origin. -/
abbrev punctured : OpenPart (baseLine k) := (coordinate k).openPart

variable {F}

/-- The points of the affine line. -/
abbrev geometricPoint (a : F) : GeometricPoint (baseLine k) F :=
  atlasPoint F (isAtlas_point k).1 (aeval a)

theorem geometricPoint_mem_iff {a : F} :
    (geometricPoint k a).point ∈ (punctured k).1 F ↔ a ≠ 0 := by
  rw [mem_openPart_iff, semiValue_atlasPoint]
  exact (aeval_X a).congr_left.not

theorem geometricPoint_notMem : (geometricPoint k (0 : F)).point ∉ (punctured k).1 F :=
  fun h ↦ (geometricPoint_mem_iff k).1 h rfl

theorem geometricPoint_mem : (geometricPoint k (1 : F)).point ∈ (punctured k).1 F :=
  (geometricPoint_mem_iff k).2 one_ne_zero

end baseLine

end WebsterWilliamson.QuotientStack
