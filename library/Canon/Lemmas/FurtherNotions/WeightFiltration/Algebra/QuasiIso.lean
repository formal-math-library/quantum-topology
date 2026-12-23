/-
Maps of double complexes that are quasi-isomorphisms on the columns.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Cochain
import Canon.Lemmas.FurtherNotions.WeightFiltration.DoubleComplex
import Mathlib.Order.UpperLower.Basic

/-!
# Quasi-isomorphisms on the columns of a double complex

A map of double complexes that is a quasi-isomorphism on each column induces isomorphisms on the
cohomology of the total complexes, and it respects the classes that vanish in the first columns.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsQuasiIso`: quasi-isomorphisms on the columns.
* `FurtherNotions.WeightFiltration.DoubleComplex.VanishesBelow`: a cocycle is a coboundary in the
  columns below `r`.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsQuasiIso.map_bijective`: the map on the
  cohomology of the total complexes is bijective.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsQuasiIso.vanishesBelow_iff`: a cocycle vanishes
  in the columns below `r` if and only if its image does.
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v v'

variable {k : Type u} [CommRing k]

section

variable (K : DoubleComplex.{u, v} k)

/-- The differential of the column `p`. -/
def columnD (p : ℕ) : (∀ q, K.X p q) →ₗ[k] ∀ q, K.X p q where
  toFun x q := match q with
    | 0 => 0
    | q + 1 => K.d p q (x q)
  map_add' x y := by
    funext q
    cases q <;> simp
  map_smul' c x := by
    funext q
    cases q <;> simp

/-- The horizontal differential from the column `p` to the next one. -/
def columnδ (p : ℕ) : (∀ q, K.X p q) →ₗ[k] ∀ q, K.X (p + 1) q :=
  LinearMap.piMap (K.δ p)

variable {K}

/-- In degree zero the differential of a column is zero. -/
@[simp] theorem columnD_apply_zero {p : ℕ} (x : ∀ q, K.X p q) : K.columnD p x 0 = 0 := rfl

/-- In a positive degree the differential of a column is that of the double complex. -/
@[simp] theorem columnD_apply_succ {p : ℕ} (x : ∀ q, K.X p q) (q : ℕ) :
    K.columnD p x (q + 1) = K.d p q (x q) := rfl

/-- The horizontal differential of a column is that of the double complex in each degree. -/
@[simp] theorem columnδ_apply {p : ℕ} (x : ∀ q, K.X p q) (q : ℕ) :
    K.columnδ p x q = K.δ p q (x q) := rfl

/-- A family in a column is a cocycle exactly when each of its members is one. -/
theorem columnD_eq_zero {p : ℕ} {x : ∀ q, K.X p q} : K.columnD p x = 0 ↔ ∀ q, K.d p q (x q) = 0 :=
  ⟨fun h q => congrFun h (q + 1), fun h => funext fun q => by cases q <;> simp [h]⟩

/-- A family in a column is a coboundary exactly when each of its members is one. -/
theorem exists_columnD_eq {p : ℕ} {x : ∀ q, K.X p q} :
    (∃ y, K.columnD p y = x) ↔ ∀ q, x q ∈ FilteredCohomology.coboundaries (K.d p) q := by
  constructor
  · rintro ⟨y, rfl⟩ q
    rcases q with _ | q
    · simp
    · exact ⟨y q, rfl⟩
  · intro h
    have h' q : ∃ y, K.d p q y = x (q + 1) := h (q + 1)
    choose y hy using h'
    refine ⟨y, funext fun q => ?_⟩
    rcases q with _ | q
    · exact (h 0).symm
    · exact hy q

/-- Two differentials of a column in a row are zero. -/
@[simp] theorem columnD_columnD {p : ℕ} (x : ∀ q, K.X p q) : K.columnD p (K.columnD p x) = 0 := by
  funext q
  rcases q with _ | _ | q <;> simp [K.d_d]

/-- Two horizontal differentials in a row are zero. -/
@[simp] theorem columnδ_columnδ {p : ℕ} (x : ∀ q, K.X p q) :
    K.columnδ (p + 1) (K.columnδ p x) = 0 := by
  funext q
  simp [K.δ_δ]

/-- The horizontal differential commutes with the differentials of the columns. -/
theorem columnδ_columnD {p : ℕ} (x : ∀ q, K.X p q) :
    K.columnδ p (K.columnD p x) = K.columnD (p + 1) (K.columnδ p x) := by
  funext q
  rcases q with _ | q <;> simp [K.δ_d]

/-- In the first column the total differential is that of the column. -/
theorem totalD_zero (x : K.Total) : K.totalD x 0 = K.columnD 0 (x 0) := by
  funext q
  rcases q with _ | q <;> simp

/-- In a later column the total differential has a vertical and a horizontal part. -/
theorem totalD_succ (x : K.Total) (p : ℕ) :
    K.totalD x (p + 1) =
      (-1 : k) ^ (p + 1) • K.columnD (p + 1) (x (p + 1)) + K.columnδ p (x p) := by
  funext q
  rcases q with _ | q <;> simp

end

namespace Hom

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

/-- A map of double complexes is a **quasi-isomorphism on the columns** if it is bijective on the
cohomology of each column. -/
def IsQuasiIso (φ : Hom K L) : Prop :=
  ∀ p, WeightFiltration.IsQuasiIso (K.d p) (L.d p) (φ.f p)

/-- The map from column to column. -/
def column (φ : Hom K L) (p : ℕ) : (∀ q, K.X p q) →ₗ[k] ∀ q, L.X p q :=
  LinearMap.piMap (φ.f p)

/-- The map of a column is the given map in each degree. -/
@[simp] theorem column_apply (φ : Hom K L) {p : ℕ} (x : ∀ q, K.X p q) (q : ℕ) :
    φ.column p x q = φ.f p q (x q) := rfl

/-- The map from column to column commutes with the differentials of the columns. -/
theorem column_columnD (φ : Hom K L) {p : ℕ} (x : ∀ q, K.X p q) :
    φ.column p (K.columnD p x) = L.columnD p (φ.column p x) := by
  funext q
  rcases q with _ | q <;> simp [φ.f_d]

/-- The map from column to column commutes with the horizontal differentials. -/
theorem column_columnδ (φ : Hom K L) {p : ℕ} (x : ∀ q, K.X p q) :
    φ.column (p + 1) (K.columnδ p x) = L.columnδ p (φ.column p x) := by
  funext q
  simp [φ.f_δ]

/-- In the cone of a quasi-isomorphism each column is exact. -/
theorem IsQuasiIso.exists_column {φ : Hom K L} (hφ : φ.IsQuasiIso) {p : ℕ} {a : ∀ q, K.X p q}
    {b : ∀ q, L.X p q} (ha : K.columnD p a = 0) (hab : φ.column p a = L.columnD p b) :
    ∃ v w, K.columnD p v = a ∧ L.columnD p w = b - φ.column p v := by
  obtain ⟨v, rfl⟩ := exists_columnD_eq.2 fun q => (hφ p).mem_coboundaries q (a q)
    (columnD_eq_zero.1 ha q) (exists_columnD_eq.1 ⟨b, hab.symm⟩ q)
  have hb : L.columnD p (b - φ.column p v) = 0 := by
    rw [map_sub, ← hab, column_columnD, sub_self]
  choose z hz hz' using fun q => (hφ p).exists_lift q _ (columnD_eq_zero.1 hb q)
  obtain ⟨w, hw⟩ := exists_columnD_eq (x := b - φ.column p v - φ.column p z) |>.2 hz'
  exact ⟨v + z, w, by rw [map_add, columnD_eq_zero.2 hz, add_zero], by rw [hw, map_add, sub_sub]⟩

/-- In the cone of a quasi-isomorphism on the columns the total complex is exact; the columns may be
restricted to an initial segment. -/
theorem IsQuasiIso.exists_total {φ : Hom K L} (hφ : φ.IsQuasiIso) {I : Set ℕ} (hI : IsLowerSet I)
    {x : K.Total} {u : L.Total} (hx : ∀ p ∈ I, K.totalD x p = 0)
    (hxu : ∀ p ∈ I, φ.total x p = L.totalD u p) :
    ∃ v w, (∀ p ∈ I, K.totalD v p = x p) ∧ ∀ p ∈ I, L.totalD w p = u p - φ.total v p := by
  have hε p : (-1 : k) ^ p * (-1) ^ p = 1 := by rw [← pow_add, Even.neg_one_pow ⟨p, rfl⟩]
  let S p := (∀ q, K.X p q) × ∀ q, L.X p q
  let P p (s : S p) : Prop := p ∈ I →
    K.columnδ p (x p) = (-1 : k) ^ p • K.columnδ p (K.columnD p s.1) ∧
      L.columnδ p (u p) =
        L.columnδ p (φ.column p s.1) + (-1 : k) ^ p • L.columnδ p (L.columnD p s.2)
  have step p (s : S p) : ∃ s' : S (p + 1), P p s → p + 1 ∈ I →
      (-1 : k) ^ (p + 1) • K.columnD (p + 1) s'.1 + K.columnδ p s.1 = x (p + 1) ∧
        (-1 : k) ^ (p + 1) • L.columnD (p + 1) s'.2 + L.columnδ p s.2 =
          u (p + 1) - φ.column (p + 1) s'.1 := by
    by_cases h : P p s ∧ p + 1 ∈ I
    swap
    · exact ⟨0, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
    obtain ⟨hs, hp⟩ := h
    obtain ⟨hs₁, hs₂⟩ := hs (hI p.le_succ hp)
    have hx' := hx _ hp
    have hu' := hxu _ hp
    rw [totalD_succ] at hx' hu'
    obtain ⟨v, w, hv, hw⟩ := hφ.exists_column (p := p + 1)
      (a := (-1 : k) ^ (p + 1) • (x (p + 1) - K.columnδ p s.1)) (b := u (p + 1) - L.columnδ p s.2)
      (by
        rw [map_smul, map_sub, smul_sub, eq_neg_of_add_eq_zero_left hx', hs₁, columnδ_columnD,
          pow_succ]
        module)
      (by
        rw [map_smul, map_sub, column_columnδ, map_sub, smul_sub]
        have : φ.column (p + 1) (x (p + 1)) = φ.total x (p + 1) := rfl
        rw [this, hu', hs₂, columnδ_columnD, smul_add, smul_add, smul_smul, smul_smul, hε, pow_succ,
          mul_assoc, mul_comm (-1 : k), ← mul_assoc, hε]
        module)
    refine ⟨(v, (-1 : k) ^ (p + 1) • w), fun _ _ => ⟨?_, ?_⟩⟩
    · simp only
      rw [hv, smul_smul, hε, one_smul, sub_add_cancel]
    · simp only
      rw [map_smul, hw, smul_smul, hε, one_smul]
      module
  choose next hnext using step
  obtain ⟨s₀, hs₀⟩ : ∃ s : S 0, 0 ∈ I →
      K.columnD 0 s.1 = x 0 ∧ L.columnD 0 s.2 = u 0 - φ.column 0 s.1 := by
    by_cases h : 0 ∈ I
    · obtain ⟨v, w, h'⟩ := hφ.exists_column (p := 0) (a := x 0) (b := u 0)
        (by rw [← totalD_zero, hx 0 h]) (by rw [← totalD_zero, ← hxu 0 h]; rfl)
      exact ⟨(v, w), fun _ => h'⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  let s : ∀ p, S p := fun p => Nat.rec s₀ next p
  have hP p : P p (s p) := by
    induction p with
    | zero =>
      intro h
      obtain ⟨h₁, h₂⟩ := hs₀ h
      rw [eq_sub_iff_add_eq] at h₂
      change K.columnδ 0 (x 0) = (-1 : k) ^ 0 • K.columnδ 0 (K.columnD 0 s₀.1) ∧
        L.columnδ 0 (u 0) = L.columnδ 0 (φ.column 0 s₀.1) +
          (-1 : k) ^ 0 • L.columnδ 0 (L.columnD 0 s₀.2)
      rw [h₁, ← h₂, pow_zero, one_smul, one_smul, map_add]
      exact ⟨rfl, add_comm _ _⟩
    | succ p ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := hnext p (s p) ih h
      rw [eq_sub_iff_add_eq] at h₂
      rw [← h₁, ← h₂]
      simp only [map_add, map_smul, columnδ_columnδ, add_zero]
      exact ⟨rfl, add_comm _ _⟩
  refine ⟨fun p => (s p).1, fun p => (s p).2, fun p hp => ?_, fun p hp => ?_⟩
  · rcases p with _ | p
    · rw [totalD_zero]
      exact (hs₀ hp).1
    · rw [totalD_succ]
      exact (hnext p (s p) (hP p) hp).1
  · rcases p with _ | p
    · rw [totalD_zero]
      exact (hs₀ hp).2
    · rw [totalD_succ]
      exact (hnext p (s p) (hP p) hp).2

end Hom

section

variable (K : DoubleComplex.{u, v} k)

/-- The family `x` agrees in the columns below `r` with a coboundary of the total complex. -/
def VanishesBelow (r : ℕ) (x : K.Total) : Prop :=
  ∃ y, ∀ p < r, K.totalD y p = x p

variable {K}

/-- The differential of the part of degree `n - 1` is the part of degree `n` of the differential. -/
theorem totalD_ite (n : ℕ) (x : K.Total) (p q : ℕ) :
    K.totalD (fun p q => if p + q + 1 = n then x p q else 0) p q =
      if p + q = n then K.totalD x p q else 0 := by
  rcases p with _ | p <;> rcases q with _ | q
  · simp
  · simp only [totalD_zero_succ, zero_add]
    split_ifs <;> simp
  · simp only [totalD_succ_zero, add_zero]
    split_ifs <;> simp
  · have h : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    simp only [totalD_succ_succ, h, ← add_assoc]
    split_ifs <;> simp

/-- The class of a cocycle is zero exactly when the cocycle is a coboundary. -/
theorem mk_eq_zero {n : ℕ} (x : K.cocycles n) :
    (Submodule.Quotient.mk x : K.Cohomology n) = 0 ↔ x.1 ∈ K.coboundaries n :=
  Submodule.Quotient.mk_eq_zero _

/-- A family of degree `n` is a coboundary if it is the differential of any family. -/
theorem mem_coboundaries_of_eq {n : ℕ} {x : K.Total} (hx : x ∈ K.homogeneous n)
    (h : ∃ y, K.totalD y = x) : x ∈ K.coboundaries n := by
  obtain ⟨y, hy⟩ := h
  refine ⟨fun p q => if p + q + 1 = n then y p q else 0, fun p q h => if_neg h, ?_⟩
  funext p q
  rw [totalD_ite, hy]
  split_ifs with h
  · rfl
  · exact (hx p q h).symm

end

namespace Hom

variable {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

/-- The map on the cohomology takes the class of a cocycle to that of its image. -/
theorem map_mk (φ : Hom K L) {n : ℕ} (x : K.cocycles n) :
    φ.map n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨φ.total x, φ.total_mem_cocycles x.2⟩ := rfl

/-- The image of a class is zero exactly when the image of its cocycle is a coboundary. -/
theorem map_mk_eq_zero (φ : Hom K L) {n : ℕ} (x : K.cocycles n) :
    φ.map n (Submodule.Quotient.mk x) = 0 ↔ φ.total x ∈ L.coboundaries n :=
  mk_eq_zero _

/-- A quasi-isomorphism on the columns is bijective on the cohomology of the total complexes. -/
theorem IsQuasiIso.map_bijective {φ : Hom K L} (hφ : φ.IsQuasiIso) (n : ℕ) :
    Function.Bijective (φ.map n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using Submodule.Quotient.induction_on with | _ x
    obtain ⟨u, -, hu⟩ := (φ.map_mk_eq_zero x).1 ha
    obtain ⟨v, -, hv, -⟩ := hφ.exists_total isLowerSet_univ (x := x.1) (u := u)
      (fun p _ => congrFun x.2.2 p) fun p _ => (congrFun hu p).symm
    exact (mk_eq_zero _).2 (mem_coboundaries_of_eq x.2.1 ⟨v, funext fun p => hv p trivial⟩)
  · intro b
    induction b using Submodule.Quotient.induction_on with | _ u
    obtain ⟨v, w, hv, hw⟩ := hφ.exists_total isLowerSet_univ (x := 0) (u := u.1)
      (fun p _ => congrFun (map_zero _) p) fun p _ => by rw [map_zero, u.2.2]
    have hv' : (fun p q => if p + q + 1 = n + 1 then v p q else 0) ∈ K.cocycles n := by
      refine ⟨fun p q h => if_neg (by omega), funext fun p => funext fun q => ?_⟩
      rw [totalD_ite, hv p trivial]
      exact ite_self 0
    refine ⟨Submodule.Quotient.mk ⟨_, hv'⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    refine ⟨fun p q => if p + q + 1 = n then w p q else 0, fun p q h => if_neg h, ?_⟩
    funext p q
    rw [totalD_ite, hw p trivial]
    split_ifs with h
    · simp [h]
    · simp [h, u.2.1 p q h]

/-- A quasi-isomorphism on the columns respects the classes that vanish in the columns below `r`. -/
theorem IsQuasiIso.vanishesBelow_iff {φ : Hom K L} (hφ : φ.IsQuasiIso) {r : ℕ} {x : K.Total}
    (hx : K.totalD x = 0) : L.VanishesBelow r (φ.total x) ↔ K.VanishesBelow r x := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, -, hv, -⟩ := hφ.exists_total (isLowerSet_Iio r) (x := x) (u := u)
      (fun p _ => congrFun hx p) fun p hp => (hu p hp).symm
    exact ⟨v, hv⟩
  · rintro ⟨y, hy⟩
    refine ⟨φ.total y, fun p hp => ?_⟩
    rw [← total_totalD]
    exact congrArg (φ.column p) (hy p hp)

end Hom

end FurtherNotions.WeightFiltration.DoubleComplex
