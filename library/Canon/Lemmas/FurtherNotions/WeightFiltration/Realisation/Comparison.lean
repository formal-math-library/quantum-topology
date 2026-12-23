/-
The cohomology of the realisation of a truncated semi-simplicial space.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Cochains
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.LastLevel
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.SimplexPair

/-!
# The cohomology of the realisation

The comparison map from the singular cochains of the realisation of a truncated semi-simplicial
space to the total complex of the singular cochains of its levels is an isomorphism on cohomology.
The proof is by induction on the number of levels.

## Main results

* `FurtherNotions.WeightFiltration.TruncatedSpace.comparisonMap_bijective`: the isomorphism.
-/

open AlgebraicTopology Topology Set
open FilteredCohomology (coboundaries)

universe u v w

namespace FurtherNotions.WeightFiltration.TruncatedSpace

noncomputable section

variable (k : Type w) [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-! ### The last column -/

section

variable {s : ℕ} (D : TruncatedSpace.{u} (s + 1))

/-- The boundaries of the simplices of the last level belong to the lower levels. -/
theorem mapsTo_lastCell : MapsTo D.lastCell (boundary _ s) (range D.incl) := fun x hx =>
  (D.lastCell_mem_range_iff x).2 hx

/-- The realisation relative to the levels below the last one. -/
theorem bijective_map_lastCell (n : ℕ) :
    Function.Bijective (relativeCohomology.map k A n D.lastCell D.mapsTo_lastCell) :=
  bijective_map_of_attach k A (cofibred_boundary s) D.lastCell D.isQuotientMap_incl_lastCell
    D.lastCell_mem_range_iff (fun _ _ => lastCell_eq_imp) n D.mapsTo_lastCell

variable {D}

/-- A cocycle relative to the lower levels is exact if its slant product with the simplex is. -/
theorem mem_relativeCoboundaries_of_slant_lastCell {n : ℕ} {φ : singularCochain D.Realisation A n}
    (hφ : φ ∈ relativeCocycles k _ A (range D.incl) n)
    (h : ∀ q, s + q = n → slant k n s q D.lastCell φ ∈ singularCoboundariesB k _ A q) :
    φ ∈ relativeCoboundaries k _ A (range D.incl) n :=
  mem_relativeCoboundaries_of_bijective k (D.bijective_map_lastCell k n) hφ <|
    mem_relativeCoboundaries_of_slant k s
      (singularCochainMap_mem_relativeCocycles k D.mapsTo_lastCell hφ) fun q hq => by
        rw [slant_singularCochainMap]
        exact h q hq

/-- Each cocycle of the last level is, up to a coboundary, the slant product of a cocycle relative
to the lower levels. -/
theorem exists_slant_lastCell_sub_mem {n q : ℕ} (h : s + q = n)
    {ξ : singularCochain (D.obj ⟨s, s.lt_succ_self⟩) A q} (hξ : ξ ∈ singularCocyclesB k _ A q) :
    ∃ φ ∈ relativeCocycles k _ A (range D.incl) n,
      slant k n s q D.lastCell φ - ξ ∈ singularCoboundariesB k _ A q := by
  obtain ⟨ψ, hψ, hψξ⟩ := exists_slant_sub_mem k s h hξ
  obtain ⟨φ, hφ, hφψ⟩ := exists_sub_mem_of_bijective k (D.bijective_map_lastCell k n) hψ
  refine ⟨φ, hφ, ?_⟩
  have h1 := slant_mem_of_mem_relativeCoboundaries k h (ContinuousMap.id _) (fun _ hx => hx) hφψ
  rw [map_sub, slant_singularCochainMap] at h1
  have h2 := Submodule.add_mem _ h1 hψξ
  rwa [sub_add_sub_cancel] at h2

variable (D A) in
/-- The restriction of the cochains of the levels to the levels below the last one. -/
def restrict :
    DoubleComplex.Hom (D.cochains k A).doubleComplex (D.init.cochains k A).doubleComplex :=
  ((D.firstLevelsHom s.le_succ).cochains k A).doubleHom

/-- The restriction to the lower levels, column by column. -/
theorem restrict_total_apply (x : (D.cochains k A).doubleComplex.Total) (p q : ℕ)
    (h : PLift (p < s)) :
    (D.restrict k A).total x p q h = x p q ⟨h.down.trans_le s.le_succ⟩ :=
  LinearMap.congr_fun (singularCochainMap_id k A q) (x p q ⟨h.down.trans_le s.le_succ⟩)

/-- Families on the lower levels extend by zero. -/
theorem exists_restrict_total_eq (y : (D.init.cochains k A).doubleComplex.Total) :
    ∃ x, (D.restrict k A).total x = y ∧ ∀ p q, y p q = 0 → x p q = 0 := by
  refine ⟨fun p q h => if hp : p < s then y p q ⟨hp⟩ else 0, funext fun p => funext fun q =>
    funext fun h => (restrict_total_apply k _ p q h).trans (dif_pos h.down), fun p q hy => ?_⟩
  refine funext fun h => ?_
  by_cases hp : p < s
  · exact (dif_pos hp).trans (congrFun hy ⟨hp⟩)
  · exact dif_neg hp

/-- A family that restricts to zero vanishes below the last column. -/
theorem column_eq_zero {x : (D.cochains k A).doubleComplex.Total}
    (h : (D.restrict k A).total x = 0) {p : ℕ} (hp : p < s) : x p = 0 := by
  funext q i
  rw [← restrict_total_apply k x p q ⟨hp⟩, h]
  rfl

/-- The differential of a family that vanishes below the last column. -/
theorem totalD_last {x : (D.cochains k A).doubleComplex.Total}
    (h : (D.restrict k A).total x = 0) :
    (D.cochains k A).doubleComplex.totalD x s =
      (D.cochains k A).doubleComplex.columnD s ((-1 : k) ^ s • x s) := by
  rw [map_smul]
  rcases s with _ | s
  · rw [DoubleComplex.totalD_zero, pow_zero, one_smul]
  · rw [DoubleComplex.totalD_succ, column_eq_zero k h s.lt_succ_self, map_zero, add_zero]

/-- The two definitions of singular coboundaries agree. -/
theorem coboundaries_singularCoboundary (X : Type u) [TopologicalSpace X] (q : ℕ) :
    coboundaries (fun q => singularCoboundary k X A q) q = singularCoboundariesB k X A q := by
  cases q <;> rfl

/-- The coboundaries of the last column. -/
theorem mem_coboundaries_last {q : ℕ} {x : (D.cochains k A).doubleComplex.X s q} :
    x ∈ coboundaries ((D.cochains k A).doubleComplex.d s) q ↔
      x ⟨s.lt_succ_self⟩ ∈ singularCoboundariesB k (D.obj ⟨s, s.lt_succ_self⟩) A q := by
  rw [← coboundaries_singularCoboundary]
  exact (mem_coboundaries_pi (d := fun (h : PLift (s < s + 1)) q =>
    singularCoboundary k (D.obj ⟨s, h.down⟩) A q)).trans ⟨fun h => h _, fun h _ => h⟩

/-- A cocycle relative to the lower levels is exact if its last column is. -/
theorem mem_relativeCoboundaries_of_comparison {n : ℕ} {φ : singularCochain D.Realisation A n}
    (hφ : φ ∈ relativeCocycles k _ A (range D.incl) n)
    (h : ∃ c, (D.cochains k A).doubleComplex.columnD s c = D.comparison k n φ s) :
    φ ∈ relativeCoboundaries k _ A (range D.incl) n := by
  refine mem_relativeCoboundaries_of_slant_lastCell k hφ fun q hq => ?_
  have h1 := (mem_coboundaries_last k).1 (DoubleComplex.exists_columnD_eq.1 h q)
  rwa [comparison_apply hq] at h1

/-- Each cocycle of the last column is, up to a coboundary, that of a cocycle relative to the lower
levels. -/
theorem exists_comparison_eq (n : ℕ) {c : ∀ q, (D.cochains k A).doubleComplex.X s q}
    (hc : ∀ q, s + q ≠ n → c q = 0) (hc' : (D.cochains k A).doubleComplex.columnD s c = 0) :
    ∃ φ ∈ relativeCocycles k _ A (range D.incl) n,
      ∃ e, (D.cochains k A).doubleComplex.columnD s e = D.comparison k n φ s - c := by
  rcases le_or_gt s n with h | h
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := congrFun (DoubleComplex.columnD_eq_zero.1 hc' q) ⟨s.lt_succ_self⟩
    obtain ⟨φ, hφ, hφc⟩ := exists_slant_lastCell_sub_mem (D := D) k rfl
      (show c q ⟨s.lt_succ_self⟩ ∈ singularCocyclesB k _ A q from h1)
    refine ⟨φ, hφ, DoubleComplex.exists_columnD_eq.2 fun q' => ?_⟩
    by_cases hq : s + q' = s + q
    · obtain rfl : q' = q := by omega
      rw [mem_coboundaries_last]
      change D.comparison k _ φ s q' ⟨s.lt_succ_self⟩ - c q' ⟨s.lt_succ_self⟩ ∈ _
      rw [comparison_apply rfl φ ⟨s.lt_succ_self⟩]
      exact hφc
    · rw [Pi.sub_apply, comparison_apply_of_ne hq, hc q' hq, sub_zero]
      exact zero_mem _
  · refine ⟨0, Submodule.zero_mem _, 0, ?_⟩
    rw [map_zero, map_zero]
    funext q
    rw [Pi.sub_apply, hc q (by omega)]
    exact (sub_zero _).symm

end

/-! ### The induction -/

variable (A) in
/-- The comparison map is bijective on cohomology, element by element. -/
structure IsComparisonIso {m : ℕ} (D : TruncatedSpace.{u} m) : Prop where
  mem_coboundaries : ∀ (n : ℕ) (φ : singularCochain D.Realisation A n),
    singularCoboundary k _ A n φ = 0 →
      (∃ y, (D.cochains k A).doubleComplex.totalD y = D.comparison k n φ) →
        φ ∈ singularCoboundariesB k _ A n
  exists_cocycle : ∀ (n : ℕ), ∀ x ∈ (D.cochains k A).doubleComplex.cocycles n,
    ∃ φ, singularCoboundary k _ A n φ = 0 ∧
      ∃ y, (D.cochains k A).doubleComplex.totalD y = x - D.comparison k n φ

/-- Without levels there is nothing to compare. -/
theorem isComparisonIso_zero (D : TruncatedSpace.{u} 0) : D.IsComparisonIso k A where
  mem_coboundaries n φ _ _ := by
    have h : φ = 0 := funext fun σ => by
      obtain ⟨p, hp, -⟩ := D.exists_cell_eq (SingularSimplex.toMap σ (stdSimplex.vertex 0))
      exact absurd hp (Nat.not_lt_zero p)
    rw [h]
    exact Submodule.zero_mem _
  exists_cocycle n x _ := by
    refine ⟨0, map_zero _, 0, funext fun p => funext fun q => funext fun h => ?_⟩
    exact absurd h.down (Nat.not_lt_zero p)

section

variable {s : ℕ} {D : TruncatedSpace.{u} (s + 1)}

/-- The comparison map and the restriction to the lower levels. -/
theorem restrict_comparison {n : ℕ} (φ : singularCochain D.Realisation A n) :
    (D.restrict k A).total (D.comparison k n φ) =
      D.init.comparison k n (singularCochainMap k A n D.incl φ) :=
  (comparison_map (D.firstLevelsHom s.le_succ) n φ).symm

/-- A cochain that vanishes on the lower levels is a relative one. -/
theorem mem_relativeCocycles_of_map_incl {n : ℕ} {φ : singularCochain D.Realisation A n}
    (h : singularCochainMap k A n D.incl φ = 0) (h' : singularCoboundary k _ A n φ = 0) :
    φ ∈ relativeCocycles k _ A (range D.incl) n :=
  mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_range_of_singularCochainMap_eq_zero
    D.isClosedEmbedding_incl.isEmbedding h, h'⟩

/-- Cochains of the lower levels extend to the realisation. -/
theorem exists_map_incl_eq {n : ℕ} (φ : singularCochain D.init.Realisation A n) :
    ∃ ψ, singularCochainMap k A n D.incl ψ = φ :=
  ⟨_, singularCochainMap_singularCochainExtend (R := k) n D.incl D.incl_injective φ⟩

/-- A relative coboundary is a coboundary. -/
theorem relativeCoboundaries_le {X : Type u} [TopologicalSpace X] (B : Set X) (n : ℕ) :
    relativeCoboundaries k X A B n ≤ singularCoboundariesB k X A n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rintro _ ⟨η, -, rfl⟩
    exact ⟨η, rfl⟩

/-- The induction step, injectivity. -/
theorem IsComparisonIso.mem_coboundaries_succ (h : D.init.IsComparisonIso k A) (n : ℕ)
    (φ : singularCochain D.Realisation A n) (hφ : singularCoboundary k _ A n φ = 0)
    (hy : ∃ y, (D.cochains k A).doubleComplex.totalD y = D.comparison k n φ) :
    φ ∈ singularCoboundariesB k _ A n := by
  obtain ⟨y, hy⟩ := hy
  -- the restriction to the lower levels is exact
  have h1 : singularCochainMap k A n D.incl φ ∈ singularCoboundariesB k _ A n := by
    refine h.mem_coboundaries n _ ?_ ⟨(D.restrict k A).total y, ?_⟩
    · rw [← singularCochainMap_singularCoboundary, hφ, map_zero]
    · rw [← DoubleComplex.Hom.total_totalD, hy, restrict_comparison]
  rcases n with _ | n
  · have h2 := mem_relativeCocycles_of_map_incl k h1 hφ
    refine relativeCoboundaries_le k _ 0 (mem_relativeCoboundaries_of_comparison k h2 ?_)
    refine DoubleComplex.exists_columnD_eq.2 fun q => ?_
    by_cases hq : s + q = 0
    · obtain ⟨rfl, rfl⟩ : s = 0 ∧ q = 0 := by omega
      rw [← hy, DoubleComplex.totalD_zero_zero]
      exact zero_mem _
    · rw [comparison_apply_of_ne hq]
      exact zero_mem _
  obtain ⟨η', hη'⟩ := h1
  obtain ⟨η, rfl⟩ := exists_map_incl_eq k η'
  -- the family `y₁` of degree `n` with the differential `φ₁ = φ - δ η`
  set φ₁ := φ - singularCoboundary k _ A n η with hφ₁
  have h2 : singularCochainMap k A (n + 1) D.incl φ₁ = 0 := by
    rw [hφ₁, map_sub, singularCochainMap_singularCoboundary, hη', sub_self]
  have h3 : singularCoboundary k _ A (n + 1) φ₁ = 0 := by
    rw [hφ₁, map_sub, hφ, singularCoboundary_sq_apply, sub_zero]
  have h4 : D.comparison k (n + 1) φ₁ ∈ (D.cochains k A).doubleComplex.coboundaries (n + 1) :=
    DoubleComplex.mem_coboundaries_of_eq (comparison_mem_homogeneous _ _)
      ⟨y - D.comparison k n η, by rw [map_sub, hy, hφ₁, map_sub, comparison_coboundary]⟩
  obtain ⟨y₁, hy₁, hy₁'⟩ := h4
  -- on the lower levels it is a cocycle
  obtain ⟨ψ', hψ', z', hz'⟩ := h.exists_cocycle n ((D.restrict k A).total y₁)
    ⟨fun p q hpq => by rw [DoubleComplex.Hom.total_apply, hy₁ p q (by omega), map_zero], by
      change DoubleComplex.totalD _ _ = 0
      rw [← DoubleComplex.Hom.total_totalD, hy₁', restrict_comparison, h2, map_zero]⟩
  obtain ⟨ψ, rfl⟩ := exists_map_incl_eq k ψ'
  obtain ⟨z, rfl, -⟩ := exists_restrict_total_eq k z'
  have h5 : φ₁ - singularCoboundary k _ A n ψ ∈ relativeCocycles k _ A (range D.incl) (n + 1) := by
    refine mem_relativeCocycles_of_map_incl k ?_ ?_
    · rw [map_sub, h2, singularCochainMap_singularCoboundary, hψ', sub_zero]
    · rw [map_sub, h3, singularCoboundary_sq_apply, sub_zero]
  have h6 : (D.restrict k A).total (y₁ - D.comparison k n ψ -
      (D.cochains k A).doubleComplex.totalD z) = 0 := by
    rw [map_sub, map_sub, restrict_comparison, DoubleComplex.Hom.total_totalD, hz', sub_self]
  have h7 := relativeCoboundaries_le k _ _ (mem_relativeCoboundaries_of_comparison k h5
    ⟨_, by rw [← totalD_last k h6, map_sub, map_sub, hy₁', DoubleComplex.totalD_totalD, sub_zero,
      ← comparison_coboundary, ← map_sub]⟩)
  have h8 := Submodule.add_mem _ h7 (⟨ψ + η, map_add _ _ _⟩ : singularCoboundary k _ A n ψ +
    singularCoboundary k _ A n η ∈ singularCoboundariesB k _ A (n + 1))
  rwa [← add_assoc, sub_add_cancel, hφ₁, sub_add_cancel] at h8

/-- A relative cochain restricts to zero on the lower levels. -/
theorem map_incl_eq_zero {n : ℕ} {φ : singularCochain D.Realisation A n}
    (h : φ ∈ relativeCochains k _ A (range D.incl) n) : singularCochainMap k A n D.incl φ = 0 := by
  funext σ
  rw [singularCochainMap_apply]
  refine mem_relativeCochains_iff_forall.1 h _ fun t => ?_
  rw [toMap_toSSet_map]
  exact ⟨_, rfl⟩

/-- Two families of the total complex agree if they agree below the last column and on it. -/
theorem total_ext {x y : (D.cochains k A).doubleComplex.Total}
    (h : (D.restrict k A).total (x - y) = 0) (h' : x s = y s) : x = y := by
  funext p
  rcases lt_trichotomy p s with hp | rfl | hp
  · have h1 := column_eq_zero k h hp
    exact sub_eq_zero.1 h1
  · exact h'
  · exact funext fun q => funext fun i => absurd i.down (by omega)

/-- The induction step, surjectivity. -/
theorem IsComparisonIso.exists_cocycle_succ (h : D.init.IsComparisonIso k A) (n : ℕ)
    (x : (D.cochains k A).doubleComplex.Total)
    (hx : x ∈ (D.cochains k A).doubleComplex.cocycles n) :
    ∃ φ, singularCoboundary k _ A n φ = 0 ∧
      ∃ y, (D.cochains k A).doubleComplex.totalD y = x - D.comparison k n φ := by
  -- a cocycle of the lower levels
  obtain ⟨φ', hφ', y', hy'⟩ := h.exists_cocycle n _ ((D.restrict k A).total_mem_cocycles hx)
  obtain ⟨φ, rfl⟩ := exists_map_incl_eq k φ'
  have h1 : (D.restrict k A).total x - D.init.comparison k n (singularCochainMap k A n D.incl φ) ∈
      (D.init.cochains k A).doubleComplex.coboundaries n :=
    DoubleComplex.mem_coboundaries_of_eq (Submodule.sub_mem _
      ((D.restrict k A).total_mem_cocycles hx).1 (comparison_mem_homogeneous _ _)) ⟨y', hy'⟩
  obtain ⟨z', hz₀, hz'⟩ := h1
  obtain ⟨z, rfl, hz⟩ := exists_restrict_total_eq k z'
  have hz₁ : (D.cochains k A).doubleComplex.totalD z ∈
      (D.cochains k A).doubleComplex.homogeneous n :=
    DoubleComplex.totalD_mem_homogeneous fun p q hpq => hz p q (hz₀ p q hpq)
  -- the coboundary of its extension is exact relative to the lower levels
  have h2 : singularCoboundary k _ A n φ ∈ relativeCocycles k _ A (range D.incl) (n + 1) :=
    mem_relativeCocycles_of_map_incl k (by rw [singularCochainMap_singularCoboundary, hφ'])
      (singularCoboundary_sq_apply _ _ _ _ _)
  have h3 : (D.restrict k A).total (D.comparison k n φ - x +
      (D.cochains k A).doubleComplex.totalD z) = 0 := by
    rw [map_add, map_sub, restrict_comparison, DoubleComplex.Hom.total_totalD, hz',
      sub_add_sub_cancel, sub_self]
  obtain ⟨ψ, hψ, hψφ⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_of_comparison k h2 ⟨_, by
      rw [← totalD_last k h3, map_add, map_sub, hx.2, DoubleComplex.totalD_totalD, sub_zero,
        add_zero, comparison_coboundary]⟩)
  have h4 : singularCoboundary k _ A n (φ - ψ) = 0 := by rw [map_sub, hψφ, sub_self]
  -- what is left is a cocycle of the last column
  set x₂ := x - D.comparison k n (φ - ψ) - (D.cochains k A).doubleComplex.totalD z with hx₂
  have h5 : (D.restrict k A).total x₂ = 0 := by
    rw [hx₂, map_sub, map_sub, restrict_comparison, DoubleComplex.Hom.total_totalD, hz',
      map_sub (singularCochainMap k A n D.incl), map_incl_eq_zero k hψ, sub_zero, sub_self]
  have h6 : (D.cochains k A).doubleComplex.totalD x₂ = 0 := by
    rw [hx₂, map_sub, map_sub, hx.2, ← comparison_coboundary, h4, map_zero,
      DoubleComplex.totalD_totalD, sub_zero, sub_zero]
  have h7 : x₂ ∈ (D.cochains k A).doubleComplex.homogeneous n :=
    Submodule.sub_mem _ (Submodule.sub_mem _ hx.1 (comparison_mem_homogeneous _ _)) hz₁
  have hs : ∀ {M : Type (max u v)} [AddCommGroup M] [Module k M] (a : M),
      (-1 : k) ^ s • (-1 : k) ^ s • a = a := fun a => by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h8 : (D.cochains k A).doubleComplex.columnD s (x₂ s) = 0 := by
    have h := totalD_last k h5
    rw [h6, map_smul] at h
    rw [← hs ((D.cochains k A).doubleComplex.columnD s (x₂ s)), ← h]
    exact smul_zero _
  obtain ⟨φ₂, hφ₂, e, he⟩ := exists_comparison_eq k n (fun q hq => h7 s q hq) h8
  -- the family with the column `e`
  obtain ⟨w, hw₀, hw₁⟩ : ∃ w : (D.cochains k A).doubleComplex.Total,
      (∀ p, p ≠ s → w p = 0) ∧ w s = (-1 : k) ^ s • e :=
    ⟨Pi.single s _, fun p hp => Pi.single_eq_of_ne hp _, Pi.single_eq_same _ _⟩
  have hw : (D.restrict k A).total w = 0 := by
    refine funext fun p => funext fun q => funext fun i => ?_
    rw [restrict_total_apply, hw₀ p i.down.ne]
    rfl
  have hw' : (D.cochains k A).doubleComplex.totalD w s = D.comparison k n φ₂ s - x₂ s := by
    rw [totalD_last k hw, hw₁, hs, he]
  refine ⟨φ - ψ + φ₂, by rw [map_add, h4, (mem_relativeCocycles_iff.1 hφ₂).2, add_zero], z - w, ?_⟩
  refine total_ext k ?_ ?_
  · rw [map_sub, DoubleComplex.Hom.total_totalD, map_sub, hw, sub_zero, hz', map_sub,
      restrict_comparison, map_add (singularCochainMap k A n D.incl),
      map_sub (singularCochainMap k A n D.incl), map_incl_eq_zero k hψ, map_incl_eq_zero k hφ₂.1,
      sub_zero, add_zero, sub_self]
  · rw [map_sub, Pi.sub_apply, hw', hx₂, map_add (D.comparison k n)]
    simp only [Pi.sub_apply, Pi.add_apply]
    abel

end

variable (A) in
/-- The comparison map is bijective on cohomology, element by element. -/
theorem isComparisonIso {m : ℕ} (D : TruncatedSpace.{u} m) : D.IsComparisonIso k A := by
  induction m with
  | zero => exact isComparisonIso_zero k D
  | succ s ih => exact ⟨(ih D.init).mem_coboundaries_succ k, (ih D.init).exists_cocycle_succ k⟩

/-! ### The map on cohomology -/

section

variable {m r : ℕ} (D : TruncatedSpace.{u} m)

/-- The comparison map takes cocycles to cocycles. -/
theorem comparison_mem_cocycles {n : ℕ} {φ : singularCochain D.Realisation A n}
    (hφ : φ ∈ singularCocyclesB k _ A n) :
    D.comparison k n φ ∈ (D.cochains k A).doubleComplex.cocycles n := by
  refine ⟨comparison_mem_homogeneous n φ, ?_⟩
  change DoubleComplex.totalD _ _ = 0
  rw [← comparison_coboundary, show singularCoboundary k _ A n φ = 0 from hφ, map_zero]

/-- The comparison map takes coboundaries to coboundaries. -/
theorem comparison_mem_coboundaries {n : ℕ} {φ : singularCochain D.Realisation A n}
    (hφ : φ ∈ singularCoboundariesB k _ A n) :
    D.comparison k n φ ∈ (D.cochains k A).doubleComplex.coboundaries n := by
  refine DoubleComplex.mem_coboundaries_of_eq (comparison_mem_homogeneous n φ) ?_
  rcases n with _ | n
  · rw [show φ = 0 from hφ, map_zero]
    exact ⟨0, map_zero _⟩
  · obtain ⟨η, rfl⟩ := hφ
    exact ⟨_, (comparison_coboundary n η).symm⟩

variable (A) in
/-- The **comparison map** from the cohomology of the realisation to that of the total complex of
the singular cochains of the levels. -/
def comparisonMap (n : ℕ) :
    singularCohomologyB k D.Realisation A n →ₗ[k] (D.cochains k A).doubleComplex.Cohomology n :=
  Submodule.mapQ _ _ ((D.comparison k n).restrict fun _ hφ => D.comparison_mem_cocycles k hφ)
    fun _ hφ => D.comparison_mem_coboundaries k hφ

variable (A) in
/-- **The cohomology of the realisation** of a truncated semi-simplicial space is that of the total
complex of the singular cochains of its levels. -/
theorem comparisonMap_bijective (n : ℕ) : Function.Bijective (D.comparisonMap k A n) := by
  have h := D.isComparisonIso k A
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨y, -, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    exact (Submodule.Quotient.mk_eq_zero _).2 (h.mem_coboundaries n φ φ.2 ⟨y, hy⟩)
  · intro c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨φ, hφ, y, hy⟩ := h.exists_cocycle n x x.2
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    exact DoubleComplex.mem_coboundaries_of_eq
      (Submodule.sub_mem _ x.2.1 (comparison_mem_homogeneous n φ)) ⟨y, hy⟩

variable {D} in
/-- The comparison map is natural, also for maps to the first levels. -/
theorem comparisonMap_map {h : r ≤ m} {D' : TruncatedSpace.{u} r} (f : Hom h D' D) (n : ℕ)
    (c : singularCohomologyB k D.Realisation A n) :
    D'.comparisonMap k A n (singularCohomologyB.map k A n f.realisation c) =
      (f.cochains k A).doubleHom.map n (D.comparisonMap k A n c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact congrArg Submodule.Quotient.mk (Subtype.ext (comparison_map f n φ.1))

end

end

end FurtherNotions.WeightFiltration.TruncatedSpace
