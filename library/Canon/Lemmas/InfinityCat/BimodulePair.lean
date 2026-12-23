import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.InfinityCat.DeltaCut
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# A pair of modules over a commutative algebra as a pair of bimodules

An object of `Mod_A(C)^⊗` over `⟨2⟩` stands for a pair `(M, N)` of `A`-modules.  A cellular
morphism `[a] ⟶ [2]` gives, by the cut functor, a semi-inert map `⟨2⟩ ⟶ ⟨a⟩`, and the values
of the object at these maps form an algebra over the cellular objects over `[2]` in the monoidal
infinity-category underlying `C`: the right module `M` and the left module `N` over `A`.

## Main definitions

* `InfinityCat.DeltaN.cutArrow`: the semi-inert map of a cellular object over `[2]`.
* `InfinityCat.bimodulePair q A X`: the pair of bimodules of an object `X` over `⟨2⟩`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace DeltaN

/-- The cut functor takes a cellular morphism to a semi-inert map: two steps of the target that
are covered by one step of the source are equal. -/
theorem isSemiInert_cut_map {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (hf : IsCellular f) :
    FinPtd.IsSemiInert ((cut.{u} 1).map f.op) := by
  intro i i' h hi
  obtain ⟨c, rfl⟩ := (cellEquiv Y.shape).surjective i
  obtain ⟨c', rfl⟩ := (cellEquiv Y.shape).surjective i'
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨d, rfl⟩ := (cellEquiv X.shape).surjective j
  have h₁ := (cut_map_eq_some_iff f c d).1 hj
  have h₂ := (cut_map_eq_some_iff f c' d).1 (h ▸ hj)
  refine congrArg _ (funext fun k => Fin.ext ?_)
  have h₃ := hf k (d k)
  have h₁' := h₁ k
  have h₂' := h₂ k
  simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
  omega

/-- The functor that sends a cellular object `[a] ⟶ [2]` over `[2]` to its semi-inert map
`⟨2⟩ ⟶ ⟨a⟩`, which sends a step of `[2]` to the step of `[a]` over it. -/
def cutArrow : (CellOver.{u} two)ᵒᵖ ⥤ FinPtd.SemiInertArrow.{u} where
  obj X := FinPtd.SemiInertArrow.mk ((cut.{u} 1).map X.unop.obj.hom.op)
    (isSemiInert_cut_map _ X.unop.property)
  map {X Y} g := ObjectProperty.homMk (Arrow.homMk (𝟙 _) ((cut.{u} 1).map g.unop.hom.left.op)
    (by
      change 𝟙 _ ≫ (cut.{u} 1).map Y.unop.obj.hom.op =
        (cut.{u} 1).map X.unop.obj.hom.op ≫ (cut.{u} 1).map g.unop.hom.left.op
      rw [Category.id_comp, ← Functor.map_comp, ← op_comp, Over.w]))
  map_id X := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · rfl
    · exact (cut.{u} 1).map_id (op X.unop.obj.left)
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    apply Arrow.hom_ext
    · exact (Category.id_comp _).symm
    · exact (cut.{u} 1).map_comp f.unop.hom.left.op g.unop.hom.left.op

end DeltaN

variable {C : SSet.{u}} (q : C ⟶ NFin.{u}) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
  (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)

/-- The semi-inert maps of the cellular objects over `[2]`, as points over the vertex `⟨2⟩`. -/
noncomputable def bimodulePairShape :
    NDelta.cellOver.{u} DeltaN.two ⟶
      (matchedPairs X.1.1.chain semiInertArrows.source : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (nerveMap DeltaN.cutArrow.{u}))
    (by
      have hchain : X.1.1.chain = SSet.const (NFin.pt 2) :=
        yonedaEquiv.injective (((vertex_mem_fibre_iff _ _ _).1 X.2).trans (yonedaEquiv_const _).symm)
      rintro Δ _ ⟨s, rfl⟩
      change X.1.1.chain.app Δ _ = semiInertArrows.source.app Δ ((nerveMap DeltaN.cutArrow.{u}).app Δ s)
      rw [hchain]
      exact ComposableArrows.ext (fun _ => rfl) fun _ _ => rfl)

/-- The *pair of bimodules* of an object `X` of `Mod_A(C)^⊗` over `⟨2⟩`: at a cellular object
`[a] ⟶ [2]` its value is the value of `X` at the semi-inert map `⟨2⟩ ⟶ ⟨a⟩`, a family over
`[a]` in the monoidal infinity-category underlying `C`.  At the cells `{0, 1}` and `{1, 2}` it
has the two modules of `X`, and at the object `[a + 2] ⟶ [2]` of the bar construction the family
`(M, A, …, A, N)`. -/
noncomputable def bimodulePair :
    NDelta.cellOver.{u} DeltaN.two ⟶ pullback (NDelta.cut.{u} 1) q :=
  pullback.lift (NDelta.cellOverProj DeltaN.two) (bimodulePairShape q A X ≫ X.1.1.map)
    (by
      rw [Category.assoc, X.1.1.map_proj]
      rfl)

end InfinityCat
