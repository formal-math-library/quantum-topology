/-
Kernels of maps of double complexes, and exactness in low degrees.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.QuasiIso

/-!
# Exactness in low degrees and kernels

If two of the three terms of a short exact sequence of double complexes have exact total complexes
in the degrees below `N`, one of them the quotient, so has the third.  So the exactness passes along
a square of double complexes whose two kernels are quasi-isomorphic on the columns.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.IsExactBelow K N`: the total complex is exact in the
  degrees below `N`.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.ker φ`: the kernel of a map of double complexes.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.isExactBelow_of_square`
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v v' w w'

variable {k : Type u} [CommRing k]

/-- The total complex of `K` is **exact in the degrees below `N`**. -/
def IsExactBelow (K : DoubleComplex.{u, v} k) (N : ℕ) : Prop :=
  ∀ n < N, ∀ x ∈ K.cocycles n, ∃ y, K.totalD y = x

namespace Hom

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k} {N : ℕ}

/-- Exactness passes to a double complex with a quasi-isomorphism on the columns. -/
theorem IsQuasiIso.isExactBelow {φ : Hom K L} (hφ : φ.IsQuasiIso) (hL : L.IsExactBelow N) :
    K.IsExactBelow N := by
  intro n hn x hx
  obtain ⟨y, hy⟩ := hL n hn _ (φ.total_mem_cocycles hx)
  obtain ⟨v, -, hv, -⟩ := hφ.exists_total isLowerSet_univ (x := x) (u := y)
    (fun p _ => congrFun hx.2 p) fun p _ => (congrFun hy p).symm
  exact ⟨v, funext fun p => hv p trivial⟩

variable (φ : Hom K L)

/-- The **kernel** of a map of double complexes. -/
def ker : DoubleComplex.{u, v} k where
  X p q := LinearMap.ker (φ.f p q)
  d p q := (K.d p q).restrict fun x hx => by
    rw [LinearMap.mem_ker, φ.f_d, LinearMap.mem_ker.1 hx, map_zero]
  δ p q := (K.δ p q).restrict fun x hx => by
    rw [LinearMap.mem_ker, φ.f_δ, LinearMap.mem_ker.1 hx, map_zero]
  d_d p q x := Subtype.ext (K.d_d p q x)
  δ_δ p q x := Subtype.ext (K.δ_δ p q x)
  δ_d p q x := Subtype.ext (K.δ_d p q x)

/-- The inclusion of the kernel. -/
def kerHom : Hom φ.ker K where
  f p q := (LinearMap.ker (φ.f p q)).subtype
  f_d _ _ _ := rfl
  f_δ _ _ _ := rfl

/-- A family with the image zero comes from the kernel. -/
theorem exists_kerHom_total {x : K.Total} (hx : φ.total x = 0) : ∃ y, φ.kerHom.total y = x :=
  ⟨fun p q => ⟨x p q, congrFun (congrFun hx p) q⟩, rfl⟩

/-- The inclusion of the kernel is injective on families. -/
theorem kerHom_total_injective : Function.Injective φ.kerHom.total := fun _ _ h =>
  funext fun p => funext fun q => Subtype.ext (congrFun (congrFun h p) q)

variable {φ} (hφ : ∀ p q, Function.Surjective (φ.f p q))

include hφ in
/-- A homogeneous family lifts to a homogeneous one. -/
theorem exists_total_eq {z : L.Total} {P : ℕ → ℕ → Prop} (hz : ∀ p q, ¬P p q → z p q = 0) :
    ∃ x, φ.total x = z ∧ ∀ p q, ¬P p q → x p q = 0 := by
  classical
  choose g hg using hφ
  refine ⟨fun p q => if P p q then g p q (z p q) else 0, funext fun p => funext fun q => ?_,
    fun p q h => if_neg h⟩
  rw [total_apply]
  split_ifs with h
  · exact hg p q _
  · rw [map_zero, hz p q h]

include hφ in
/-- The kernel of a surjective map of exact double complexes is exact. -/
theorem isExactBelow_ker (hK : K.IsExactBelow N) (hL : L.IsExactBelow N) :
    φ.ker.IsExactBelow N := by
  intro n hn x hx
  obtain ⟨y, hy, hyx⟩ := mem_coboundaries_of_eq (φ.kerHom.total_mem_cocycles hx).1
    (hK n hn _ (φ.kerHom.total_mem_cocycles hx))
  have hφx : φ.total (φ.kerHom.total x) = 0 := funext fun p => funext fun q => (x p q).2
  obtain ⟨z, hz⟩ : ∃ z, L.totalD z = φ.total y := by
    rcases n with _ | n
    · refine ⟨0, ?_⟩
      rw [map_zero, show y = 0 from funext fun p => funext fun q => hy p q (by omega), map_zero]
    · refine hL n (by omega) _ ⟨fun p q h => ?_, ?_⟩
      · rw [total_apply, hy p q (by omega), map_zero]
      · exact (φ.total_totalD y).symm.trans ((congrArg φ.total hyx).trans hφx)
  obtain ⟨z, rfl, -⟩ := exists_total_eq hφ (z := z) (P := fun _ _ => True)
    fun _ _ h => (h trivial).elim
  obtain ⟨w, hw⟩ := φ.exists_kerHom_total (x := y - K.totalD z) (by
    rw [map_sub, total_totalD, hz, sub_self])
  exact ⟨w, φ.kerHom_total_injective (by
    rw [total_totalD, hw, map_sub, totalD_totalD, sub_zero, hyx])⟩

include hφ in
/-- If a surjective map of double complexes has an exact kernel and an exact target, its source is
exact. -/
theorem isExactBelow_of_ker (hK : φ.ker.IsExactBelow N) (hL : L.IsExactBelow N) :
    K.IsExactBelow N := by
  intro n hn x hx
  obtain ⟨z, hz, hzx⟩ := mem_coboundaries_of_eq (φ.total_mem_cocycles hx).1
    (hL n hn _ (φ.total_mem_cocycles hx))
  obtain ⟨z, rfl, hz'⟩ := exists_total_eq hφ (z := z) (P := fun p q => p + q + 1 = n) hz
  obtain ⟨w, hw⟩ := φ.exists_kerHom_total (x := x - K.totalD z) (by
    rw [map_sub, total_totalD, hzx, sub_self])
  have hw' : w ∈ φ.ker.cocycles n := by
    refine ⟨fun p q h => Subtype.ext ?_, φ.kerHom_total_injective ?_⟩
    · refine (congrFun (congrFun hw p) q).trans ?_
      exact sub_eq_zero.2 ((hx.1 p q h).trans (totalD_mem_homogeneous hz' p q h).symm)
    · rw [total_totalD, hw, map_sub, hx.2, totalD_totalD, sub_zero, map_zero]
  obtain ⟨v, hv⟩ := hK n hn w hw'
  exact ⟨φ.kerHom.total v + z, by rw [map_add, ← total_totalD, hv, hw, sub_add_cancel]⟩

variable {K' : DoubleComplex.{u, w} k} {L' : DoubleComplex.{u, w'} k} {φ' : Hom K' L'}

/-- The map of the kernels in a commutative square. -/
def kerMap (φ' : Hom K' L') (a : Hom K K') (b : Hom L L')
    (hab : ∀ p q x, φ'.f p q (a.f p q x) = b.f p q (φ.f p q x)) : Hom φ.ker φ'.ker where
  f p q := (a.f p q).restrict fun x hx => by
    rw [LinearMap.mem_ker, hab, LinearMap.mem_ker.1 hx, map_zero]
  f_d p q x := Subtype.ext (a.f_d p q x.1)
  f_δ p q x := Subtype.ext (a.f_δ p q x.1)

include hφ in
/-- Let a square of double complexes have surjective maps `φ : K → L` and `φ' : K' → L'` whose
kernels are quasi-isomorphic on the columns.  If `L`, `K'` and `L'` are exact, so is `K`. -/
theorem isExactBelow_of_square (hφ' : ∀ p q, Function.Surjective (φ'.f p q)) {a : Hom K K'}
    {b : Hom L L'} (hab : ∀ p q x, φ'.f p q (a.f p q x) = b.f p q (φ.f p q x))
    (h : (kerMap φ' a b hab).IsQuasiIso) (hL : L.IsExactBelow N) (hK' : K'.IsExactBelow N)
    (hL' : L'.IsExactBelow N) : K.IsExactBelow N :=
  isExactBelow_of_ker hφ (h.isExactBelow (isExactBelow_ker hφ' hK' hL')) hL

end Hom

end FurtherNotions.WeightFiltration.DoubleComplex
