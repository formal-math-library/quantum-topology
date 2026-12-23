/-
The relations between the values of webs with different tangles over one face.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.FurtherTheorems.SLnInjective.NestedCups
import Canon.Lemmas.FurtherTheorems.SLnInjective.SkeinFunctional

/-!
# Functions of the tangle over one face

The values of the webs with a given tangle over one face, modulo webs with fewer points on the
edges, satisfy relations for crossings, kinks and circles, for the vertices, and for arcs and forks
at the sides.

## Main definitions

* `FurtherTheorems.SLnInjective.twoCaps`: two nested caps.
* `FurtherTheorems.SLnInjective.IsFaceFunctional`: the relations.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The class of two nested caps. -/
def twoCaps (x : Bool) : FT.of [x, x, !x, !x] ⟶ FT.of [] :=
  put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) [x] [!x] rfl rfl ≫
    (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])

variable {n : ℕ} {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]

attribute [local instance] FT.strandPairing FT.strandPairing'

/-- The places of `d`, after the word `a`, belong to one side of a face with the directions `c` at
its sides. -/
def IsInSide (c : Fin 3 → List Bool) (a d : List Bool) : Prop :=
  ∃ k, ∑ l ∈ Finset.Iio k, (c l).length ≤ a.length ∧
    a.length + d.length ≤ ∑ l ∈ Finset.Iic k, (c l).length

/-- The relations between the values of webs with different tangles over one face, modulo webs with
fewer points on the edges. -/
structure IsFaceFunctional (p : Rˣ) (c : Fin 3 → List Bool)
    (L : FaceTangle n (portWord c) → Q) : Prop where
  /-- The relations for crossings, kinks and circles. -/
  skein (v : List Bool) (s : Bool) : IsSkeinFunctional (FT.of [s]) (FT.of [!s]) p
    (((p ^ n : Rˣ) : R) - (((p ^ n)⁻¹ : Rˣ) : R)) ((-1) ^ (n - 1) * ((p ^ (n ^ 2 - 1) : Rˣ) : R))
    ((-1) ^ (n - 1) * ∑ k ∈ Finset.range n, (((p ^ n) ^ ((n : ℤ) - 1 - 2 * k) : Rˣ) : R))
    fun f => L ⟨v, f⟩
  /-- A crossing of two neighbouring legs of a vertex. -/
  legs (v v' : List Bool) (s : Bool) (i j : ℕ)
    (h : portWord c ++ fans n (v ++ s :: v') =
      portWord c ++ fans n v ++ List.replicate i s ++ [s, s] ++ (List.replicate j s ++ fans n v'))
    (f : FT.of (portWord c ++ fans n (v ++ s :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: v', put (fanCrossing s) _ _ h h ≫ f⟩ =
      (-(((p ^ (n + 1))⁻¹ : Rˣ) : R)) • L ⟨v ++ s :: v', f⟩
  /-- A vertex passes in front of its neighbour. -/
  exchange (v v' : List Bool) (s t : Bool)
    (f : FT.of (portWord c ++ fans n (v ++ t :: s :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: t :: v', put (front (List.replicate n s) (List.replicate n t))
      (portWord c ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ f⟩ =
        L ⟨v ++ t :: s :: v', f⟩
  /-- A sink next to a source. -/
  sinkSource (v v' : List Bool) (s : Bool)
    (f : FT.of (portWord c ++ fans n (v ++ s :: (!s) :: v')) ⟶ FT.of []) :
    L ⟨v ++ s :: (!s) :: v', f⟩ = ∑ σ : Equiv.Perm (Fin n),
      ((-((p ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-((p ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          L ⟨v ++ v', put (nestedCups s n ≫ putRight (permBraid s σ) (List.replicate n (!s)))
            (portWord c ++ fans n v) (fans n v') (by simp [fans]) (by simp [fans]) ≫ f⟩
  /-- A cap in one side. -/
  cap (v a b : List Bool) (x : Bool)
    (h : portWord c ++ fans n v = a ++ [x, !x] ++ (b ++ fans n v)) (hs : IsInSide c a [x, !x])
    (f : FT.of (a ++ (b ++ fans n v)) ⟶ FT.of []) :
    L ⟨v, put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) a _ h (by simp) ≫ f⟩ = 0
  /-- A vertex that is brought in front of the other strands to one side, with two legs capped
  there. -/
  fork (v a b : List Bool) (x : Bool) (i : ℕ) (hi : i + 2 = n)
    (h : portWord c ++ fans n ((!x) :: v) =
      a ++ [x, x] ++ (b ++ List.replicate (i + 2) (!x)) ++ fans n v) (hs : IsInSide c a [x, x])
    (f : FT.of (a ++ (List.replicate i (!x) ++ (b ++ fans n v))) ⟶ FT.of []) :
    L ⟨(!x) :: v, put (back (List.replicate (i + 2) (!x)) b) (a ++ [x, x]) (fans n v) h rfl ≫
      put (twoCaps x) a (List.replicate i (!x) ++ (b ++ fans n v))
        (by simp [List.replicate_succ]) (by simp) ≫ f⟩ = 0

end FurtherTheorems.SLnInjective
