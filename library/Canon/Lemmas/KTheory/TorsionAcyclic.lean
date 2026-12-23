/-
A based complex with a simple stabilization is acyclic.
-/
import Canon.Lemmas.KTheory.TorsionUnique
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A based complex with a simple stabilization is acyclic

If simple complexes `E`, `F` and a chain isomorphism `E ≅ C ⊕ F` exist, then every cycle of `C`
is a boundary (`BasedChainComplex.SimpleStabilization.exists_d_eq`): the simple complexes are
acyclic and `C` is a summand of one.  In Mathlib's terms the complex is exact in every degree
(`BasedChainComplex.SimpleStabilization.acyclic`).
-/

universe u

open CategoryTheory

namespace BasedChainComplex

variable {R : Type u} [Ring R]

namespace SimpleStabilization

variable {C : BasedChainComplex R}

/-- A based complex with a simple stabilization is acyclic: every cycle is a boundary. -/
theorem exists_d_eq (s : C.SimpleStabilization) (n : ℤ) (x : C.complex.X (n + 1))
    (hx : (C.complex.d (n + 1) n).hom x = 0) :
    ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x := by
  have h1 := s.isStabChain_equiv.symm_apply n x 0 0
  have h0 : ((fun n => (C.complex.d (n + 1) n).hom) n) x = 0 := hx
  rw [h0] at h1
  have h2 : (s.equiv n).symm (0, (0, 0)) = 0 := map_zero _
  rw [h2] at h1
  have h3 : ((s.equiv (n + 1)).symm (x, (0, 0))).1 = 0 := (Prod.mk.inj h1).2.symm
  have h4 : s.equiv (n + 1) (0, ((s.equiv (n + 1)).symm (x, (0, 0))).2) = (x, (0, 0)) := by
    rw [← h3, Prod.mk.eta, LinearEquiv.apply_symm_apply]
  have h5 := s.isStabChain_equiv (n + 1) ((s.equiv (n + 1)).symm (x, (0, 0))).2 0
  rw [h4] at h5
  exact ⟨_, (Prod.mk.inj h5).1.symm⟩

/-- A based complex with a simple stabilization is acyclic, in every pair of consecutive
degrees. -/
theorem exists_d_eq' (s : C.SimpleStabilization) (i j k : ℤ) (hij : i = j + 1) (hjk : j = k + 1) (x : C.complex.X j)
    (hx : (C.complex.d j k).hom x = 0) : ∃ y : C.complex.X i, (C.complex.d i j).hom y = x := by
  subst hij
  subst hjk
  exact s.exists_d_eq k x hx

/-- A based complex with a simple stabilization is acyclic: it is exact in every degree. -/
theorem acyclic (s : C.SimpleStabilization) : C.complex.Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff' _ (j + 1) j (j - 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact s.exists_d_eq' (j + 1) j (j - 1) rfl (by ring) x hx

end SimpleStabilization

end BasedChainComplex
