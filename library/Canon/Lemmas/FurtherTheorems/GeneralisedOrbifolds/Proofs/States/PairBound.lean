/-
The number of independent pairs of a coloured system.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairLinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The number of independent pairs

The pair of a coloured system is a multilinear function of the morphisms at the tetrahedra.  So
there are at most as many independent pairs as there are independent families of morphisms.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_multilinear_isStrandPair`: the multilinear map.
* `FurtherTheorems.GeneralisedOrbifolds.finrank_span_le_sum`: the bound.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Module Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open scoped Manifold

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The values of a multilinear map are combinations of those on bases. -/
theorem mem_span_range_multilinear {k ι N : Type*} {M : ι → Type*} [CommRing k] [Fintype ι]
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [AddCommGroup N]
    [Module k N] (F : MultilinearMap k M N) {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, Basis (κ i) k (M i)) (f : ∀ i, M i) :
    F f ∈ Submodule.span k (range fun r : ∀ i, κ i => F fun i => b i (r i)) := by
  classical
  rw [show f = fun i => ∑ j, (b i).repr (f i) j • b i j from
    funext fun i => ((b i).sum_repr _).symm, F.map_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [F.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable {Z : RTTheory k θ r} {Z' : RTTheory k (orbifoldTwist D) r'}
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- The morphisms at a tetrahedron with given colours. -/
abbrev Coupon (d : T.DualData D.CrossingObject) (t : Fin T.card) : Type v :=
  d.obj (t, T.port t false 0) ⊗ d.obj (t, T.port t false 1) ⟶
    d.obj (t, T.port t true 0) ⊗ d.obj (t, T.port t true 1)

variable (Z Z' n) in
/-- **The pairs of the morphisms with given colours** are a multilinear map. -/
theorem exists_multilinear_isStrandPair (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {d : T.DualData D.CrossingObject}
    (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d) :
    ∃ F : MultilinearMap k (Coupon d)
        ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')),
      ∀ f, IsStrandPair Z Z' n ⟨d.obj, d.obj_mate, f⟩ (F f) := by
  choose F hF using fun f => exists_isStrandPair (S := S) (S' := S') (V := V) Z Z' hor
    (d := ⟨d.obj, d.obj_mate, f⟩)
    ⟨hd.free_smooth, hd.marksMatch.free, hd.marksMatch.bottom, hd.marksMatch.top⟩ n
  have key (f : ∀ t, Coupon d t) (t : Fin T.card) {ι : Type} [Fintype ι] (c : ι → k)
      (x : ι → Coupon d t) (h : ∑ i, c i • x i = 0) :
      ∑ i, c i • F (Function.update f t (x i)) = 0 :=
    sum_smul_isStrandPair (S := S) (S' := S') (V := V) hθ hr hglue
      (d := ⟨d.obj, d.obj_mate, f⟩) h fun i => hF _
  refine ⟨⟨F, fun {inst} f t x y => ?_, fun {inst} f t c x => ?_⟩, hF⟩ <;>
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
  · refine neg_add_eq_zero.1 ?_
    simpa [Fin.sum_univ_three, add_assoc] using
      key f t ![-1, 1, 1] ![x + y, x, y] (by simp [Fin.sum_univ_three])
  · refine neg_add_eq_zero.1 ?_
    simpa [Fin.sum_univ_two] using key f t ![-1, c] ![c • x, x] (by simp [Fin.sum_univ_two])

/-- **The number of independent pairs** is at most that of the morphisms at the tetrahedra, for
finitely many colourings whose pairs span. -/
theorem finrank_span_le_sum (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued) {ι : Type*} [Fintype ι]
    {d : ι → T.DualData D.CrossingObject}
    (hd : ∀ i, HasSmoothEnds (S := S) (S' := S') (V := V) (d i))
    (hfin : ∀ X Y : D.CrossingObject, Module.Finite k (X ⟶ Y))
    {L : Submodule k ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) ×
      (Z'.obj S ⟶ Z'.obj S'))}
    (hL : L ≤ Submodule.span k {p | ∃ i f, IsStrandPair Z Z' n ⟨(d i).obj, (d i).obj_mate, f⟩ p}) :
    finrank k L ≤ ∑ i, ∏ t, finrank k (Coupon (d i) t) := by
  choose F hF using fun i => exists_multilinear_isStrandPair Z Z' n hθ hr hor hglue (hd i)
  let b (x : Σ i, ∀ t, Fin (finrank k (Coupon (d i) t))) := F x.1 fun t => finBasis k _ (x.2 t)
  have hb : L ≤ Submodule.span k (range b) := by
    refine hL.trans (Submodule.span_le.2 ?_)
    rintro p ⟨i, f, hp⟩
    rw [hp.eq hθ hr hglue (hF i f)]
    refine Submodule.span_mono ?_ (mem_span_range_multilinear (F i) (fun t => finBasis k _) f)
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨i, x⟩, rfl⟩
  have := FiniteDimensional.span_of_finite k (finite_range b)
  refine (Submodule.finrank_mono hb).trans ((finrank_range_le_card b).trans (le_of_eq ?_))
  simp [Fintype.card_sigma]

end FurtherTheorems.GeneralisedOrbifolds

end
