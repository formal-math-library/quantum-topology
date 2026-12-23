/-
The classes of a double complex that vanish in the first columns.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.QuasiIso

/-!
# Classes that vanish in the first columns

The filtration of a double complex by its columns gives one of the cohomology of the total complex:
the classes that are represented by cocycles which vanish in the columns below `r`.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.vanishing K n r`: these classes.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.mk_mem_vanishing`: a cocycle represents such a class if
  and only if it is a coboundary in the columns below `r`.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsQuasiIso.map_mem_vanishing_iff`
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v v'

variable {k : Type u} [CommRing k] {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

variable (K) in
/-- The cocycles of degree `n` that vanish in the columns below `r`. -/
def lateCocycles (n r : ℕ) : Submodule k K.Total where
  carrier := {x | x ∈ K.cocycles n ∧ ∀ p < r, x p = 0}
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun p h => by
    rw [Pi.add_apply, hx.2 p h, hy.2 p h, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, fun p h => by
    rw [Pi.smul_apply, hx.2 p h, smul_zero]⟩

variable (K) in
/-- The classes of degree `n` that vanish in the columns below `r`. -/
def vanishing (n r : ℕ) : Submodule k (K.Cohomology n) :=
  ((K.lateCocycles n r).submoduleOf (K.cocycles n)).map (Submodule.mkQ _)

/-- A map of double complexes keeps families that are coboundaries in the columns below `r`. -/
theorem VanishesBelow.map {r : ℕ} {x : K.Total} (hx : K.VanishesBelow r x) (φ : Hom K L) :
    L.VanishesBelow r (φ.total x) := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨φ.total z, fun p hp => by
    rw [← Hom.total_totalD]
    exact congrArg (φ.column p) (hz p hp)⟩

/-- A class that vanishes in the columns below `r` is represented by a cocycle that does so. -/
theorem VanishesBelow.exists_mem_lateCocycles {n r : ℕ} {x : K.Total} (hx : x ∈ K.cocycles n)
    (h : K.VanishesBelow r x) : ∃ y ∈ K.lateCocycles n r, x - y ∈ K.coboundaries n := by
  obtain ⟨y, hy⟩ := h
  let y' : K.Total := fun p q => if p + q + 1 = n then y p q else 0
  have hy' : K.totalD y' ∈ K.coboundaries n := ⟨y', fun p q h => if_neg h, rfl⟩
  refine ⟨x - K.totalD y', ⟨sub_mem hx (coboundaries_le_cocycles n hy'), fun p' h => ?_⟩, ?_⟩
  · funext q'
    rw [Pi.sub_apply, Pi.sub_apply, totalD_ite, hy p' h]
    split_ifs with hn'
    · exact sub_self _
    · rw [hx.1 p' q' hn', sub_zero]
      rfl
  · rwa [sub_sub_cancel]

/-- A cocycle of degree `n` is a coboundary if it vanishes in the columns up to `n`. -/
theorem vanishesBelow_succ_iff_mem_coboundaries {n : ℕ} {x : K.Total} (hx : x ∈ K.cocycles n) :
    K.VanishesBelow (n + 1) x ↔ x ∈ K.coboundaries n := by
  refine ⟨fun ⟨y, hy⟩ => ⟨fun p q => if p + q + 1 = n then y p q else 0, fun p q h => if_neg h,
    funext fun p => funext fun q => ?_⟩, fun ⟨y, _, hy⟩ => ⟨y, fun p _ => congrFun hy p⟩⟩
  rw [totalD_ite]
  split_ifs with h
  · rw [hy p (by omega)]
  · exact (hx.1 p q h).symm

/-- A class vanishes below `r` exactly when its cocycle is a coboundary in the columns below `r`. -/
theorem mk_mem_vanishing {n r : ℕ} (x : K.cocycles n) :
    Submodule.Quotient.mk x ∈ K.vanishing n r ↔ K.VanishesBelow r x.1 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨z, -, hz⟩ := (Submodule.Quotient.eq _).1 hyx
    refine ⟨-z, fun p hp => ?_⟩
    have h : K.totalD z = y.1 - x.1 := hz
    have h' : y.1 p = 0 := hy.2 p hp
    rw [map_neg, h, neg_sub, Pi.sub_apply, h', sub_zero]
  · intro h
    obtain ⟨y, hy, hxy⟩ := h.exists_mem_lateCocycles x.2
    exact ⟨⟨y, hy.1⟩, hy, ((Submodule.Quotient.eq ((K.coboundaries n).submoduleOf _)).2 hxy).symm⟩

/-- Every class vanishes in the columns below `0`. -/
theorem mem_vanishing_zero {n : ℕ} (x : K.Cohomology n) : x ∈ K.vanishing n 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (mk_mem_vanishing x).2 ⟨0, fun p hp => absurd hp p.not_lt_zero⟩

/-- A class of degree `n` vanishes if it does so in the columns up to `n`. -/
theorem mem_vanishing_iff_of_lt {n r : ℕ} (h : n < r) {x : K.Cohomology n} :
    x ∈ K.vanishing n r ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun hx => hx ▸ zero_mem _⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, hy⟩ := (mk_mem_vanishing x).1 hx
  exact (mk_eq_zero x).2 ((vanishesBelow_succ_iff_mem_coboundaries x.2).1
    ⟨y, fun p hp => hy p (by omega)⟩)

/-- Maps of double complexes respect the classes that vanish in the first columns. -/
theorem Hom.map_mem_vanishing (φ : Hom K L) {n r : ℕ} {x : K.Cohomology n}
    (hx : x ∈ K.vanishing n r) : φ.map n x ∈ L.vanishing n r := by
  induction x using Submodule.Quotient.induction_on with | _ x
  rw [mk_mem_vanishing] at hx
  exact (mk_mem_vanishing _).2 (hx.map φ)

/-- For a quasi-isomorphism on the columns a class vanishes in the first columns if its image
does. -/
theorem Hom.IsQuasiIso.map_mem_vanishing_iff {φ : Hom K L} (hφ : φ.IsQuasiIso) {n r : ℕ}
    {x : K.Cohomology n} : φ.map n x ∈ L.vanishing n r ↔ x ∈ K.vanishing n r := by
  induction x using Submodule.Quotient.induction_on with | _ x
  rw [mk_mem_vanishing, Hom.map_mk, mk_mem_vanishing]
  exact hφ.vanishesBelow_iff x.2.2

end FurtherNotions.WeightFiltration.DoubleComplex
