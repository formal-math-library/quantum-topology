/-
A simple stabilization from linear equivalences that commute with the differentials.
-/
import Canon.Lemmas.KTheory.ScaledSimple

/-!
# Simple stabilizations from linear equivalences

A family of linear equivalences
`f n : R^{k n} × R^{k (n + 1)} ≃ C_n × (R^{l n} × R^{l (n + 1)})` that commutes with the
differentials (`BasedModule.SimpleType.IsStabChain`) and satisfies the equality of ranks is a
simple stabilization of the based complex `C`
(`BasedChainComplex.SimpleStabilization.ofStabChain`), and its linear equivalences are the
`f n`.  This is the converse of `BasedChainComplex.SimpleStabilization.isStabChain_equiv`.
-/

universe u

open CategoryTheory

namespace BasedChainComplex

variable {R : Type u} [Ring R]

namespace SimpleStabilization

/-- The simple stabilization of a based complex `C` given by linear equivalences
`f n : R^{k n} × R^{k (n + 1)} ≃ C_n × (R^{l n} × R^{l (n + 1)})` that commute with the
differentials and by the equality of ranks. -/
noncomputable def ofStabChain (C : BasedChainComplex R) (k l : ℤ → ℕ)
    (hk : (Function.support k).Finite) (hl : (Function.support l).Finite)
    (f : ∀ n, ((Fin (k n) → Rᵐᵒᵖ) × (Fin (k (n + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ]
      (C.complex.X n × ((Fin (l n) → Rᵐᵒᵖ) × (Fin (l (n + 1)) → Rᵐᵒᵖ))))
    (hf : BasedModule.SimpleType.IsStabChain (fun n => (C.complex.d (n + 1) n).hom) f)
    (hr : ∀ n, k n + k (n + 1) = C.rank n + (l n + l (n + 1))) : C.SimpleStabilization where
  k := k
  k_finite := hk
  l := l
  l_finite := hl
  iso := HomologicalComplex.Hom.isoOfComponents (fun n => (f n).toModuleIso) (fun i j hij => by
    obtain rfl : i = j + 1 := hij.symm
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, y⟩ := x
    have h1 := simple_d_apply (R := R) k hk j x y
    have h3 := simple_d_apply (R := R) l hl j (f (j + 1) (x, y)).2.1 (f (j + 1) (x, y)).2.2
    show ((C.complex.d (j + 1) j).hom (f (j + 1) (x, y)).1,
      ((simple (R := R) l hl).complex.d (j + 1) j).hom (f (j + 1) (x, y)).2) =
      f j (((simple (R := R) k hk).complex.d (j + 1) j).hom (x, y))
    rw [h1, hf j x y]
    exact congrArg (Prod.mk _) h3)
  rank_eq := hr

variable (C : BasedChainComplex R) (k l : ℤ → ℕ)
    (hk : (Function.support k).Finite) (hl : (Function.support l).Finite)
    (f : ∀ n, ((Fin (k n) → Rᵐᵒᵖ) × (Fin (k (n + 1)) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ]
      (C.complex.X n × ((Fin (l n) → Rᵐᵒᵖ) × (Fin (l (n + 1)) → Rᵐᵒᵖ))))
    (hf : BasedModule.SimpleType.IsStabChain (fun n => (C.complex.d (n + 1) n).hom) f)
    (hr : ∀ n, k n + k (n + 1) = C.rank n + (l n + l (n + 1)))

/-- The ranks of the first simple complex of the stabilization given by linear
equivalences. -/
@[simp] theorem ofStabChain_k : (ofStabChain C k l hk hl f hf hr).k = k := rfl

/-- The ranks of the second simple complex of the stabilization given by linear
equivalences. -/
@[simp] theorem ofStabChain_l : (ofStabChain C k l hk hl f hf hr).l = l := rfl

/-- The linear equivalences of the stabilization given by linear equivalences are the given
ones. -/
theorem ofStabChain_equiv (n : ℤ) : (ofStabChain C k l hk hl f hf hr).equiv n = f n :=
  LinearEquiv.ext fun _ => rfl

end SimpleStabilization

end BasedChainComplex
