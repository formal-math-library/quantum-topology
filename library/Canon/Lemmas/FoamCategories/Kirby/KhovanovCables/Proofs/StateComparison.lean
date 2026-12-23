/-
Comparison of a complex of closed smoothings with the labelled states of a diagram.
-/
import Canon.Bridge.Proofs.LevineZemke.HeightParts
import Canon.Lemmas.BarNatan.DottedDegreePart
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Spots

/-!
# Closed smoothings and labelled states

The maps from the empty smoothing to the summands of a complex of closed smoothings are its chains.
A comparison identifies them with the labelled states of a diagram.  It takes a crossing of the
complex to a crossing of the diagram if the smoothings there agree, and a point to a marked point if
the dots there agree.

## Main definitions

* `FoamCat.EmptyChains`, `FoamCat.emptyMap`: the chains and the maps between them.
* `FoamCat.HasDegree`: chains of one quantum degree.
* `FoamCat.IsStateComparison`: comparisons with labelled states.
* `FoamCat.IsCrossingAt`, `FoamCat.IsPointUnder`: crossings and points under a comparison.
-/

open CategoryTheory BarNatan
open Canon (LinkDiagram)
open Canon.LinkHomology (Chains MarkedPoint heightChains khovanovDifferential pointDot)

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- The chains of a complex of closed smoothings in one degree: the maps from the empty smoothing to
its summands there, of any quantum degree. -/
abbrev EmptyChains (K : TangleKom k 0) (i : ℤ) : Type :=
  ∀ x : (K.1.X i).ι,
    Cob3Dotl.of k (Smoothing.circles 0) ⟶ Cob3Dotl.of k ((K.1.X i).X x).smoothing

/-- An entry of a map of formal sums of smoothings, without the degrees. -/
def cobEntry {n : ℕ} {M N : Mat_ (ShiftedDotted k n)} (f : M ⟶ N) (x : M.ι) (y : N.ι) :
    Cob3Dotl.of k (M.X x).smoothing ⟶ Cob3Dotl.of k (N.X y).smoothing :=
  (f x y).hom

/-- A matrix of cobordisms acts on the chains. -/
def emptyMap {K L : TangleKom k 0} {i j : ℤ} (f : K.1.X i ⟶ L.1.X j) :
    EmptyChains K i →ₗ[k] EmptyChains L j where
  toFun v y := ∑ x, v x ≫ cobEntry f x y
  map_add' v w := funext fun y => by
    simp only [Pi.add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
  map_smul' r v := funext fun y => by
    simp only [Pi.smul_apply, Linear.smul_comp, Finset.smul_sum, RingHom.id_apply]

/-- Dotted cobordisms on the summands act on the chains. -/
def spotMap {K : TangleKom k 0} (A : SpotDot K) (i : ℤ) :
    EmptyChains K i →ₗ[k] EmptyChains K i where
  toFun v x := v x ≫ Cob3Dotl.homMk k (A i x)
  map_add' _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  map_smul' r v := funext fun y => Linear.smul_comp (C := Cob3Dotl k 0) _ _ _ r (v y) _

/-- The chain `v` has the quantum degree `j`: a disc counts `1`, a dot `-2`, and the shifts of the
summands are added. -/
def HasDegree {K : TangleKom k 0} {i : ℤ} (v : EmptyChains K i) (j : ℤ) : Prop :=
  ∀ x, v x ∈ Cob3Dotl.homDeg k (Smoothing.circles 0) ((K.1.X i).X x).smoothing
    (j - ((K.1.X i).X x).shift)

/-- The maps `φ` **compare** the complex `K` with the labelled states of the diagram `D`: they are
isomorphisms of the chains in each degree that respect the differentials and the quantum degrees up
to the shift `d`. -/
structure IsStateComparison (K : TangleKom k 0) (D : LinkDiagram) (d : ℤ)
    (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) : Prop where
  injective : ∀ i, Function.Injective (φ i)
  range_eq : ∀ i, LinearMap.range (φ i) = heightChains k D i
  comm : ∀ i v, khovanovDifferential k D (φ i v) = φ (i + 1) (emptyMap (K.1.d i (i + 1)) v)
  quantumDegree : ∀ i j v, HasDegree v j → ∀ g, φ i v g ≠ 0 → g.quantumDegree = j + d

variable {K : TangleKom k 0} {D : LinkDiagram}

open scoped Classical in
/-- Under the maps `φ` the crossing `s` of the complex is the crossing `c` of the diagram. -/
def IsCrossingAt (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) (s : SpotState K)
    (c : Fin D.numCrossings) : Prop :=
  ∀ i x v g, φ i (Pi.single x v) g ≠ 0 → (c ∈ g.state ↔ s i x = true)

/-- Under the maps `φ` the dot `A` of the complex is the dot at the marked point `q`. -/
def IsPointUnder (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) (A : SpotDot K)
    (q : MarkedPoint D.toUnorientedDiagram) : Prop :=
  ∀ i v, φ i (spotMap A i v) = pointDot k D q (φ i v)

end FoamCat

end
