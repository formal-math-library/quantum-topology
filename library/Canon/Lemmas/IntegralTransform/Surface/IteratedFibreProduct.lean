import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Squares that are iterated fibre products

Maps `b i : A' i ⟶ A i` and a map `q : W' ⟶ W` with compatible maps `W ⟶ A i` and `W' ⟶ A' i`
form an iterated fibre product if `W'` has the sheaves of the fibre product by paths obtained from
`W` by pulling back along `b 0`, then along `b 1`, and so on, by the map given by constant paths.

## Main definitions

* `DerivedGeometry.Prestack.IsIteratedFibreProduct b q f f'`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The square of the families over `q` is an iterated fibre product, up to equivalence on
sheaves. -/
def IsIteratedFibreProduct : ∀ {n : ℕ} {A A' : Fin n → Prestack k} (_ : ∀ i, A' i ⟶ A i)
    {W W' : Prestack k} (_ : W' ⟶ W) (_ : ∀ i, W ⟶ A i) (_ : ∀ i, W' ⟶ A' i), Prop
  | 0, _, _, _, _, _, q, _, _ =>
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback q) (qcPullback_proj q))
  | _ + 1, _, _, b, _, _, q, f, f' =>
    ∃ h : q ≫ f 0 = f' 0 ≫ b 0,
      IsIteratedFibreProduct (fun i => b i.succ) (fibreProduct.lift q (f' 0) h)
        (fun i => fibreProduct.fst (f 0) (b 0) ≫ f i.succ) fun i => f' i.succ

end DerivedGeometry.Prestack
