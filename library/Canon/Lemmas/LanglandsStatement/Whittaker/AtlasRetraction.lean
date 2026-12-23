import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Algebras
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# An atlas with free coproducts reaches every point

If a point `a₀` of a prestack in groupoids has with every point `a` a coproduct over a free
extension of the algebra of `a`, then setting the variables to zero maps the coproduct back to `a`,
so `a₀` maps to every point.  A free extension of a polynomial algebra is a polynomial algebra.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_hom_of_freePairs`;
* `BunUnipotent.IsFreeExtension.exists_iso_mvPolynomial_append`.
-/

noncomputable section

universe u

open CategoryTheory

namespace BunUnipotent

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}

/-- A free extension of a polynomial algebra is a polynomial algebra in more variables, and the
extension is the inclusion of the variables. -/
theorem IsFreeExtension.exists_iso_mvPolynomial_append {n m : ℕ} {j : A ⟶ B} {x : Fin m → B}
    (hj : IsFreeExtension j x) (σ : A ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) :
    ∃ e : B ≅ CommAlgCat.of k (MvPolynomial (Fin (n + m)) k),
      j ≫ e.hom = σ.hom ≫ CommAlgCat.ofHom (MvPolynomial.rename (Fin.castAdd m)) := by
  let v : Fin n → B := fun t => (σ.inv ≫ j) (MvPolynomial.X t)
  let g : CommAlgCat.of k (MvPolynomial (Fin (n + m)) k) ⟶ B :=
    CommAlgCat.ofHom (MvPolynomial.aeval (Fin.append v x))
  let i : A ⟶ CommAlgCat.of k (MvPolynomial (Fin (n + m)) k) :=
    σ.hom ≫ CommAlgCat.ofHom (MvPolynomial.rename (Fin.castAdd m))
  obtain ⟨h, ⟨hh, hx⟩, -⟩ := hj _ i fun t => MvPolynomial.X (Fin.natAdd n t)
  refine ⟨⟨h, g, ?_, ?_⟩, hh⟩
  · obtain ⟨r, -, hr⟩ := hj B j x
    refine (hr (h ≫ g) ⟨?_, fun t => ?_⟩).trans (hr (𝟙 B) ⟨Category.comp_id j, fun t => rfl⟩).symm
    · have e : CommAlgCat.ofHom (MvPolynomial.rename (Fin.castAdd m)) ≫ g = σ.inv ≫ j :=
        CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => by
          simp [g, v])
      rw [← Category.assoc, hh, Category.assoc, e, σ.hom_inv_id_assoc]
    · rw [CommAlgCat.comp_apply, hx]
      simp [g]
  · refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun t => ?_)
    induction t using Fin.addCases with
    | left t =>
      have e := congrArg (fun f : A ⟶ _ => f (σ.inv (MvPolynomial.X t))) hh
      simpa [g, v, i] using e
    | right t => simpa [g] using hx t

end BunUnipotent

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

open BunUnipotent (IsFreeExtension)

/-- **An atlas with free coproducts reaches every point.** -/
theorem nonempty_hom_of_freePairs {a₀ a b : X.obj} (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) {N : ℕ}
    {x : Fin N → X.p.obj b} (hx : IsFreeExtension (X.p.map m₁) x) : Nonempty (a₀ ⟶ a) := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := hx (X.p.obj a) (𝟙 _) fun _ => 0
  obtain ⟨χ, -, -⟩ := existsUnique_factor X m₁ (𝟙 a) h (hh.trans (X.p.map_id a).symm)
  exact ⟨m₀ ≫ χ⟩

end DerivedGeometry.ClassicalPrestack

end
