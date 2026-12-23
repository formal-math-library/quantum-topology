import Canon.Lemmas.FurtherNotions.Chromatographic.Weights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.WeightHomology

/-!
# The Frobenius map of a closed braid is diagonalisable

The hypercohomology of the weight pieces of a closed braid comes from that of the levels of a tower,
where the Frobenius map acts by diagonalisable operators.

## Main results

* `FurtherNotions.isDiagonalisable_closure`
-/

open CategoryTheory Limits Pretriangulated Polynomial WebsterWilliamson
open StatementNotions.WebsterWilliamson

namespace FurtherNotions

universe v u

section Tower

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {E : C} {n : ℕ}
  {N : C ⥤ CochainComplex (ModuleCat.{0} ℂ) ℤ} [∀ c, (position N c).IsHomological]
  [∀ c, (position N c).ShiftSequence ℤ] {Φ : C ⥤ C} [Φ.CommShift ℤ] {η : N ⟶ Φ ⋙ N}
  {b₀ : Φ.obj E ⟶ E} {r : ℂ} (hr : r ^ 2 = 2) {m : ℤ}
  (hη : ∀ s c, (η.app (E⟦s⟧)).f c ≫ (position N c).map (shiftBack b₀ s) = r ^ (s - m) • 𝟙 _)
  {K : ClassFamily E n} {U : C} {b : Φ.obj U ⟶ U}
  (hb : HasKoszulTower b₀ (koszulD (K.xl - K.xr)) b)
  {H : CochainComplex (Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) ℤ}
  (i : ((Endofunctor.Coalgebra.forget _).mapHomologicalComplex _).obj H ≅ N.obj U)
  (hi : ∀ c, (H.X c).str ≫ i.hom.f c = i.hom.f c ≫ (η.app U).f c ≫ (position N c).map b)

include hr hη hb hi

/-- If the transformation acts on the shifts of an object by scalars, then it acts by diagonalisable
operators on the first object of a Koszul tower. -/
theorem isDiagonalisable_of_hasKoszulTower (c : ℤ) : IsDiagonalisable (H.X c) := by
  obtain ⟨T, hT, e, S, hb, hS⟩ := hb
  obtain ⟨O, hO, hF⟩ := exists_operator hr hη S hS e hb
  let L := (O c).layered hT
  let φ : (H.X c).V →ₗ[ℂ] L.N 0 (0 : ℕ) := start (position N c) e ∘ₗ (i.hom.f c).hom
  have h1 (x) : φ (operator (H.X c) x) = L.op 0 (0 : ℕ) (φ x) :=
    (congrArg (start (position N c) e) (ConcreteCategory.congr_hom (hi c) x)).trans (hF c _)
  have h3 : Function.Injective φ := (start_bijective e).1.comp
    ((HomologicalComplex.eval _ _ c).mapIso i).toLinearEquiv.injective
  obtain ⟨m, hm⟩ := L.exists_aeval_eq_zero 0 (0 : ℕ)
  refine ⟨(Finset.range m).image fun j : ℕ ↦ L.μ ((0 : ℕ) + j), ?_⟩
  rw [Finset.prod_image fun _ _ _ _ h ↦ by simpa using L.μ_injective h]
  exact aeval_eq_zero_of_injective φ h3 (LinearMap.ext fun x ↦ (h1 x).symm) (LinearMap.ext hm)

end Tower

section Braid

open TopCat.Sheaf.Microlocal WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear
  endGRing endGAlgebra

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : List (InvariantClosed (TopCat.ofHom (OpenBraid.frobenius (w := w))) × Bool)}

/-- **The Frobenius map of a closed braid is diagonalisable** on the hypercohomology of the weight
pieces. -/
theorem isDiagonalisable_closure (hL : L.map (fun Z ↦ (Z.1.1, Z.2)) = OpenBraid.letters w)
    (h : TopCat.ofHom (ClosedBraid.frobenius (w := w)) ≫ TopCat.ofHom ClosedBraid.cut =
      TopCat.ofHom ClosedBraid.cut ≫ TopCat.ofHom OpenBraid.frobenius) (t c : ℤ) :
    IsDiagonalisable ((FrobeniusSheaf.hypercohomology _ t).obj (((FrobeniusSheaf.localComplex L).obj
      ((directImage _ h).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant _)))).X c)) := by
  have hr : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt two_pos.le
  obtain ⟨x, hx⟩ := exists_hasEulerClass_line (k := ℂ)
  obtain ⟨y⟩ := OpenBraid.exists_operatorLift hL t
  have (c : ℤ) := OpenBraid.isHomological_wordFunctor t w c
  let (c : ℤ) : (position (OpenBraid.wordFunctor t w) c).ShiftSequence ℤ :=
    Functor.ShiftSequence.tautological _ _
  exact isDiagonalisable_of_hasKoszulTower hr (fun s c ↦ isPure_wordFunctor hx hr hL y s c)
    (ChainSpace.exists_conjugationTower hx h) (y.iso.app _) (y.str_comp _) c

end Braid

end FurtherNotions
