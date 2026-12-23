/-
Calculations with foams modulo the relations.
-/
import Canon.FoamCategories.Foam.Relations
import Canon.Lemmas.FoamCategories.FoamCalculus.Pieces

/-!
# Equality of foams modulo the relations

* `FoamCat.FoamEq`: two spans of foams differ by a relation of `FoamCat.foamRel`.
* `FoamCat.FoamEq.mul`, `FoamCat.FoamEq.whisk`: it is a congruence.
* `FoamCat.FoamEq.of_rel`: the given relations hold.
* `FoamCat.FoamEq.exchange`: foams side by side commute.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- Two combinations of layers differ by a relation between the webs `x` and `y` out of `o`. -/
def FoamEq (o : Option (List ℕ)) (x y : List WebStep) (m m' : FoamCell k) : Prop :=
  m - m' ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n) o x y

variable {k n} {o o' : Option (List ℕ)} {x y z X Y : List WebStep}
  {m m' m'' p p' : FoamCell k}

namespace FoamEq

/-- Every combination of layers is equal to itself. -/
@[refl]
theorem refl (m : FoamCell k) : FoamEq k n o x y m m := by
  simp [FoamEq]

/-- Equal combinations are equal modulo the relations. -/
theorem of_eq (h : m = m') : FoamEq k n o x y m m' :=
  h ▸ refl m

/-- Equality modulo the relations is symmetric. -/
@[symm]
theorem symm (h : FoamEq k n o x y m m') : FoamEq k n o x y m' m := by
  have e := Submodule.neg_mem _ h
  rwa [neg_sub] at e

/-- Equality modulo the relations is transitive. -/
@[trans]
theorem trans (h : FoamEq k n o x y m m') (h' : FoamEq k n o x y m' m'') :
    FoamEq k n o x y m m'' := by
  have e := add_mem h h'
  rwa [sub_add_sub_cancel] at e

/-- Sums of equal foams are equal. -/
theorem add (h : FoamEq k n o x y m m') (h' : FoamEq k n o x y p p') :
    FoamEq k n o x y (m + p) (m' + p') := by
  have e := add_mem h h'
  rwa [← add_sub_add_comm] at e

/-- Differences of equal foams are equal. -/
theorem sub (h : FoamEq k n o x y m m') (h' : FoamEq k n o x y p p') :
    FoamEq k n o x y (m - p) (m' - p') := by
  have e := sub_mem h h'
  rwa [← sub_sub_sub_comm] at e

/-- Scalar multiples of equal foams are equal. -/
theorem smul (r : k) (h : FoamEq k n o x y m m') : FoamEq k n o x y (r • m) (r • m') := by
  have e := Submodule.smul_mem _ r h
  rwa [smul_sub] at e

/-- Sums over a finite set of equal foams are equal. -/
theorem sum {ι : Type*} (s : Finset ι) {f g : ι → FoamCell k}
    (h : ∀ i ∈ s, FoamEq k n o x y (f i) (g i)) :
    FoamEq k n o x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have e := Submodule.sum_mem _ h
  rwa [Finset.sum_sub_distrib] at e

/-- A combination equal to a foam is a foam. -/
theorem mem_cells (h : FoamEq k n o x y m m') (hm : m ∈ foamCells k n o x y) :
    m' ∈ foamCells k n o x y := by
  have e := sub_mem hm (ideal_le_cells _ _ _ h)
  rwa [sub_sub_cancel] at e

/-- A foam above equal foams. -/
theorem mul_left (hp : p ∈ foamCells k n o x y) (h : FoamEq k n o y z m m') :
    FoamEq k n o x z (p * m) (p * m') := by
  have e := mul_mem_ideal_of_mem_cells' hp h
  rwa [mul_sub] at e

/-- A foam below equal foams. -/
theorem mul_right (h : FoamEq k n o x y m m') (hp : p ∈ foamCells k n o y z) :
    FoamEq k n o x z (m * p) (m' * p) := by
  have e := mul_mem_ideal_of_mem_cells h hp
  rwa [sub_mul] at e

/-- Vertical composites of equal foams are equal. -/
theorem mul (h : FoamEq k n o x y m m') (hm : m ∈ foamCells k n o x y)
    (h' : FoamEq k n o y z p p') (hp : p ∈ foamCells k n o y z) :
    FoamEq k n o x z (m * p) (m' * p') :=
  (h.mul_right hp).trans (mul_left (h.mem_cells hm) h')

/-- Equal foams with words on both sides are equal. -/
theorem whisk (u v : List WebStep) (h : FoamEq k n o' x y m m')
    (ho : wordAct (webAct n) v o = o') (hX : u ++ x ++ v = X) (hY : u ++ y ++ v = Y) :
    FoamEq k n o X Y (PresentedBicategory.whisk k u v m) (PresentedBicategory.whisk k u v m') := by
  subst ho hX hY
  have e := whisk_mem_ideal u v h
  rwa [map_sub] at e

/-- A given relation that is a foam is zero. -/
theorem of_rel (h : m ∈ foamRel k n o x y) (hm : m ∈ foamCells k n o x y) :
    FoamEq k n o x y m 0 := by
  simpa [FoamEq] using mem_ideal_of_mem (k := k) (R := foamRel k n) h hm

/-- The two sides of a given relation between foams are equal. -/
theorem of_rel_sub (h : m - m' ∈ foamRel k n o x y) (hm : m ∈ foamCells k n o x y)
    (hm' : m' ∈ foamCells k n o x y) : FoamEq k n o x y m m' :=
  mem_ideal_of_mem h (sub_mem hm hm')

/-- Foams side by side commute: `m` stands to the right of `p`. -/
theorem exchange {q r : List WebStep} (hm : m ∈ foamCells k n o x y)
    (ho : wordAct (webAct n) x o = o') (hp : p ∈ foamCells k n o' q r) :
    FoamEq k n o (q ++ x) (r ++ y)
      (PresentedBicategory.whisk k [] x p * PresentedBicategory.whisk k r [] m)
      (PresentedBicategory.whisk k q [] m * PresentedBicategory.whisk k [] y p) := by
  subst ho
  exact exchange_mem_ideal hm hp

end FoamEq

end FoamCat
