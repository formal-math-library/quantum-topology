/-
Complexes of modules given by linear maps.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy

/-!
# Complexes of modules given by linear maps

## Main definitions

* `FurtherProofs.BlobAction.complexMk`, `FurtherProofs.BlobAction.homMk`,
  `FurtherProofs.BlobAction.homotopyMk`: nonnegatively graded complexes of modules, their maps and
  homotopies, from linear maps in each degree.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FurtherProofs.BlobAction

variable {k : Type u} [CommRing k]

variable {X Y : ℕ → ModuleCat.{v} k} {d : ∀ n, X (n + 1) →ₗ[k] X n} {e : ∀ n, Y (n + 1) →ₗ[k] Y n}
  {hd : ∀ n x, d n (d (n + 1) x) = 0} {he : ∀ n y, e n (e (n + 1) y) = 0}

variable (X d hd) in
/-- A complex of modules. -/
def complexMk : ChainComplex (ModuleCat.{v} k) ℕ :=
  ChainComplex.of X (fun n => ModuleCat.ofHom (d n)) fun n =>
    ModuleCat.hom_ext (LinearMap.ext (hd n))

theorem complexMk_d (n : ℕ) : (complexMk X d hd).d (n + 1) n = ModuleCat.ofHom (d n) :=
  ChainComplex.of_d X (fun n => ModuleCat.ofHom (d n)) n

/-- A map of complexes of modules. -/
def homMk (f : ∀ n, X n →ₗ[k] Y n) (hf : ∀ n x, e n (f (n + 1) x) = f n (d n x)) :
    complexMk X d hd ⟶ complexMk Y e he :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (f n)) fun n => by
    rw [complexMk_d, complexMk_d]
    exact ModuleCat.hom_ext (LinearMap.ext (hf n))

/-- A homotopy of maps of complexes of modules. -/
def homotopyOfLinear {C D : ChainComplex (ModuleCat.{v} k) ℕ} (f g : C ⟶ D)
    (h : ∀ n, C.X n →ₗ[k] D.X (n + 1))
    (h0 : ∀ x, (D.d 1 0).hom (h 0 x) = (f.f 0).hom x - (g.f 0).hom x)
    (h1 : ∀ n x, (D.d (n + 2) (n + 1)).hom (h (n + 1) x) + h n ((C.d (n + 1) n).hom x) =
      (f.f (n + 1)).hom x - (g.f (n + 1)).hom x) : Homotopy f g where
  hom i j := if hij : i + 1 = j then ModuleCat.ofHom (h i) ≫ eqToHom (by rw [hij]) else 0
  zero i j hij := dif_neg hij
  comm i := by
    rw [Homotopy.prevD_chainComplex, dif_pos rfl, eqToHom_refl, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, zero_add]
      exact sub_eq_iff_eq_add.1 (h0 x).symm
    | succ i =>
      rw [Homotopy.dNext_succ_chainComplex, dif_pos rfl, eqToHom_refl, Category.comp_id]
      exact (sub_eq_iff_eq_add.1 (h1 i x).symm).trans (congrArg (· + _) (add_comm _ _))

/-- A homotopy of maps of complexes of modules. -/
def homotopyMk (f g : complexMk X d hd ⟶ complexMk Y e he) (h : ∀ n, X n →ₗ[k] Y (n + 1))
    (h0 : ∀ x, e 0 (h 0 x) = (f.f 0).hom x - (g.f 0).hom x)
    (h1 : ∀ n x, e (n + 1) (h (n + 1) x) + h n (d n x) =
      (f.f (n + 1)).hom x - (g.f (n + 1)).hom x) : Homotopy f g :=
  homotopyOfLinear f g h (by rw [complexMk_d]; exact h0)
    (by
      intro n
      rw [complexMk_d, complexMk_d]
      exact h1 n)

end FurtherProofs.BlobAction

end
