import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreCycle
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# The derived invariants in form degree zero

The derived invariants of the Borel subgroup in a factorization of zero are cochains.  In form
degree zero their differential is that of the factorization, and constants that the torus fixes are
cochains.

## Main definitions

* `FurtherTheory.DerivedInvariants.cochain`: the cochain that an element is.
* `FurtherTheory.DerivedInvariants.constant`: the constant cochain of a vector fixed by the torus.
* `FurtherTheory.DerivedInvariants.mapCochain`: the action of a linear map that commutes with the
  torus.

## Main results

* `FurtherTheory.DerivedInvariants.differential_apply_empty`: the differential in form degree zero.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory.DerivedInvariants

open FreeTriple

variable {n : ℕ} {S : BorelSpace Unit unitFunctions n 1} {π : TripleMap S}
  {P Q : MixedFactorization S fun _ => 0}

/-- An element of the derived invariants, as a cochain. -/
abbrev cochain (m : (descendedComplex π P).carrier) :
    Finset (Root n 1) → (productSpace S).Point → P.carrier :=
  (show invariantCochains (productPullback P) from m).1

/-- In form degree zero the differential of the derived invariants is that of the factorization. -/
theorem differential_apply_empty (m : (descendedComplex π P).carrier)
    (z : (productSpace S).Point) :
    cochain ((descendedComplex π P).differential m) ∅ z = P.diff ∅ z.2 (cochain m ∅ z) := by
  refine ((productPullback P).total_apply_empty _ z).trans ?_
  exact LinearMap.congr_fun (congrFun (Forms.comap_apply_map
    (e := Root.mapCopy (productSnd S).copies) (productSnd S).toFun P.diff ∅) z) _

/-- The constant cochain of a vector that the torus fixes. -/
def constant (w : P.carrier) (hw : ∀ t, P.rep (strongIncl Unit n 1 ((), t, 1)) w = w) :
    (descendedComplex π P).carrier :=
  ⟨Forms.single ∅ fun _ => w, BorelSpace.single_mem_cochains _ (const_mem_regularMaps _), by
    intro t
    funext T z
    show (monomialWeight Unit T ((), t, 1) : ℂ) • P.rep (strongIncl Unit n 1 ((), t, 1))
      (Forms.single ∅ (fun _ => w) T _) = Forms.single ∅ (fun _ => w) T z
    by_cases hT : T = ∅
    · subst hT
      rw [Forms.single_apply_self, hw, monomialWeight_empty]
      exact one_smul ℂ w
    · rw [Forms.single_apply_ne hT]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)⟩

/-- A linear map between two factorizations that commutes with the torus acts on the derived
invariants. -/
def mapCochain (L : P.carrier →ₗ[ℂ] Q.carrier)
    (hL : ∀ t w, Q.rep (strongIncl Unit n 1 ((), t, 1)) (L w) =
      L (P.rep (strongIncl Unit n 1 ((), t, 1)) w)) (m : (descendedComplex π P).carrier) :
    (descendedComplex π Q).carrier :=
  ⟨fun T z => L (cochain m T z), fun T => linearMap_comp_mem_regularMaps L
      ((show invariantCochains (productPullback P) from m).2.1 T), fun t => by
    funext T z
    have hm := congrFun (congrFun ((show invariantCochains (productPullback P) from m).2.2 t) T) z
    refine Eq.trans ?_ (congrArg L hm)
    refine Eq.trans ?_ (L.map_smul (monomialWeight Unit T ((), t, 1) : ℂ) _).symm
    exact congrArg _ (hL t _)⟩

/-- A class that vanishes near a triple is a boundary after multiplication with a function that does
not vanish there. -/
theorem exists_boundary {C : PeriodicComplex n} {m : C.carrier} (hm : C.differential m = 0)
    {p : FreeTriple n} (h : ∀ x : LocalizedModule (nonvanishing p) C.Homology, x = 0) :
    ∃ f : functions n, (f : FreeTriple n → ℂ) p ≠ 0 ∧ ∃ m', C.differential m' = f • m := by
  obtain ⟨⟨f, hf⟩, hu⟩ := LocalizedModule.mk_eq.1 ((h (LocalizedModule.mk
    (Submodule.Quotient.mk ⟨m, LinearMap.mem_ker.2 hm⟩) 1)).trans (LocalizedModule.zero_mk 1).symm)
  rw [one_smul, smul_zero, smul_zero] at hu
  obtain ⟨m', hm'⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
  exact ⟨f, IsUnit.ne_zero hf, m', hm'⟩

end FurtherTheory.DerivedInvariants
