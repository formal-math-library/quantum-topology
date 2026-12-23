/-
Maps of state spaces from slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamDegree

/-!
# Maps of slab foams over the integers

When the lattice of a web is dual to its covectors, a matrix between colourings that pairs
integrally carries lattice into it.  The colour matrix of a slab foam pairs integrally, its values
being evaluations of closed foams, so it gives a map of state spaces although the foam need not
lie in space.

* `GlFoam.LatticeIsDual`: a vector that pairs integrally with the covectors is in the lattice.
* `GlFoam.carriesLattice_of_pairing`: matrices that pair integrally carry lattices.
* `GlFoam.SlabFoam.carriesLattice_colourMatrix`: so do the colour matrices of slab foams.
-/

namespace GlFoam

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- A vector on the colourings of the web that pairs to symmetric polynomials with every covector
lies in the lattice. -/
def LatticeIsDual (N : ℕ) (Γ : PlaneWeb) : Prop :=
  ∀ x : ColourFunction N Γ, (∀ γ, ¬ Γ.IsColouring γ → x γ = 0) →
    (∀ G : FoamBetween Γ PlaneWeb.empty, ∃ p : SymPoly N ℤ,
      algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        x ⬝ᵥ FoamBetween.colourCovector N G) →
    x ∈ colourLattice N Γ

/-- A matrix on colourings that pairs integrally carries lattices into a dual lattice. -/
theorem carriesLattice_of_pairing (hd : LatticeIsDual N Γ')
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h0 : ∀ γ γ', ¬ Γ'.IsColouring γ' → M γ γ' = 0)
    (hM : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      ∃ p : SymPoly N ℤ, algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        Matrix.vecMul (FoamBetween.colourVector N F) M ⬝ᵥ
          FoamBetween.colourCovector N G) :
    CarriesLattice M := fun F =>
  hd _ (fun γ' hγ' => Finset.sum_eq_zero fun γ _ => by
    beta_reduce
    rw [h0 γ γ' hγ', mul_zero]) (hM F)

/-- **The map of a slab foam.**  Between fillable colourings, into a dual lattice, the colour
matrix of a slab foam carries lattices. -/
theorem SlabFoam.carriesLattice_colourMatrix (W : SlabFoam Γ Γ') (hd : LatticeIsDual N Γ')
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    CarriesLattice (SlabFoam.colourMatrix N W) :=
  carriesLattice_of_pairing hd (fun _ _ h => colourMatrix_eq_zero W fun hh => h hh.2)
    fun F G => ⟨_, algebraMap_integralValue_stack_stack F W G hΓ hΓ'⟩

end GlFoam
