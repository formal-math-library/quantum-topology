/-
Points of the affine Grassmannian of a torus over reduced algebras.
-/
import Canon.ClassicalLanglands.TwistedProduct
import Canon.LanglandsStatement.TorusGrassmannian
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.SheafCocharacter

/-!
# The reduced affine Grassmannian of a torus and the locally constant maps to the cocharacters

Over a reduced algebra `R` a point of `Gr_T` is given by one locally constant map from `Spec R` to
the cocharacters, and every such map gives one point.

## Main results

* `LanglandsStatement.isCocharacterValued_iff`: a point is given by its degree function and by no
  other map.
* `LanglandsStatement.existsUnique_isCocharacterValued`: the bijection.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {R : CommAlgCat.{u} k} [_root_.IsReduced R]

/-- A point is given by a map exactly when that map is its degree function. -/
theorem isCocharacterValued_iff (y : TorusGrassmannianAt k M R)
    (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) :
    IsCocharacterValued y l ↔ torusQuotientEquiv k M R y = l := by
  have key : ∀ (f : R) (lam : M →+ ℤ),
      ((loopQuotient k (AddMonoidAlgebra k M)).map
          (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))) y =
        (loopQuotient k (AddMonoidAlgebra k M)).map
          (CommAlgCat.ofHom (Algebra.ofId k (Localization.Away f)))
          (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
            (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
              (AddMonoidAlgebra.mapDomainBialgHom k lam)))) ↔
        ∀ p : PrimeSpectrum R, f ∉ p.asIdeal → torusQuotientEquiv k M R y p = lam := by
    intro f lam
    have : _root_.IsReduced (Localization.Away f) := inferInstance
    rw [loopQuotientPoint_map]
    refine (torusQuotientEquiv k M
      (CommAlgCat.of k (Localization.Away f))).injective.eq_iff.symm.trans ?_
    erw [torusQuotientEquiv_map k M (R := R),
      torusQuotientEquiv_tPow k (CommAlgCat.of k (Localization.Away f)) lam]
    constructor
    · intro h p hp
      have hp' : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
        exact hp
      obtain ⟨q, rfl⟩ := hp'
      exact LocallyConstant.congr_fun h q
    · intro h
      refine LocallyConstant.ext fun q => h _ ?_
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).subset
        (Set.mem_range_self q)
  constructor
  · intro h
    refine LocallyConstant.ext fun p => ?_
    obtain ⟨_, ⟨f, rfl⟩, hp, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ {q | l q = l p} from rfl) (l.isLocallyConstant.isOpen_fiber (l p))
    exact (key f (l p)).1 (h f (l p) fun q hq => hle hq) p hp
  · rintro rfl f lam hl
    exact (key f lam).2 hl

/-- The points at a reduced algebra are the locally constant maps to the cocharacters. -/
theorem existsUnique_isCocharacterValued :
    (∀ y : TorusGrassmannianAt k M R, ∃! l, IsCocharacterValued y l) ∧
      ∀ l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ),
        ∃! y : TorusGrassmannianAt k M R, IsCocharacterValued y l := by
  refine ⟨fun y => ⟨_, (isCocharacterValued_iff y _).2 rfl,
    fun l hl => ((isCocharacterValued_iff y l).1 hl).symm⟩, fun l => ?_⟩
  refine ⟨(torusQuotientEquiv k M R).symm l,
    (isCocharacterValued_iff _ l).2 ((torusQuotientEquiv k M R).apply_symm_apply l), fun y hy => ?_⟩
  exact (torusQuotientEquiv k M R).eq_symm_apply.2 ((isCocharacterValued_iff y l).1 hy)

end LanglandsStatement
