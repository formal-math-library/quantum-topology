/-
The second page of the spectral sequence of a double complex that degenerates there.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Degeneration
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The second page and the cohomology

If the spectral sequence of a double complex degenerates at the second page, this page consists of
the factors of the filtration of the cohomology by the classes that vanish in the first columns.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.secondCocycles K p q`,
  `FurtherNotions.WeightFiltration.DoubleComplex.secondBoundaries K p q`: the elements that represent a
  member of the second page, and those that represent zero.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Degenerates.nonempty_linearEquiv`
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v w w'

variable {k : Type u} [CommRing k] {K : DoubleComplex.{u, v} k}

variable (K) in
/-- The elements of bidegree `(p, q)` that represent a member of the second page. -/
def secondCocycles (p q : ℕ) : Submodule k (K.X p q) :=
  LinearMap.ker (K.d p q) ⊓ (FilteredCohomology.coboundaries (K.d (p + 1)) q).comap (K.δ p q)

variable (K) in
/-- The elements of bidegree `(p, q)` that represent zero on the second page. -/
def secondBoundaries : ∀ p q, Submodule k (K.X p q)
  | 0, q => FilteredCohomology.coboundaries (K.d 0) q
  | p + 1, q => FilteredCohomology.coboundaries (K.d (p + 1)) q ⊔
      (LinearMap.ker (K.d p q)).map (K.δ p q)

/-- The members of the differential of a family are coboundaries. -/
theorem columnD_mem_coboundaries {p : ℕ} (x : ∀ q, K.X p q) (q : ℕ) :
    K.columnD p x q ∈ FilteredCohomology.coboundaries (K.d p) q :=
  exists_columnD_eq.1 ⟨x, rfl⟩ q

/-- The sign of a number, taken twice, changes nothing. -/
theorem neg_one_pow_smul_smul {M : Type*} [AddCommGroup M] [Module k M] (p : ℕ) (x : M) :
    (-1 : k) ^ p • (-1 : k) ^ p • x = x := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨p, rfl⟩, one_smul]

/-- The differential in the first column where a family does not vanish. -/
theorem columnD_of_eq_zero {p : ℕ} {x : K.Total} (hx : ∀ p' < p, x p' = 0) :
    K.columnD p (x p) = (-1 : k) ^ p • K.totalD x p := by
  rcases p with _ | p
  · rw [totalD_zero, pow_zero, one_smul]
  · rw [totalD_succ, hx p p.lt_succ_self, map_zero, add_zero, neg_one_pow_smul_smul]

/-- A cocycle `c` of the column `p` and a family `e` in the next column give a family of the total
complex. -/
theorem exists_totalD_succ_eq {p : ℕ} {c : ∀ q, K.X p q} (hc : K.columnD p c = 0)
    (e : ∀ q, K.X (p + 1) q) :
    ∃ y : K.Total, (∀ p' < p, y p' = 0) ∧ y p = c ∧ (∀ p' < p + 1, K.totalD y p' = 0) ∧
      K.totalD y (p + 1) = K.columnD (p + 1) e + K.columnδ p c := by
  let y : K.Total := Function.update (Function.update 0 p c) (p + 1) ((-1 : k) ^ (p + 1) • e)
  have h₀ : y p = c := (Function.update_of_ne p.lt_succ_self.ne ..).trans (Function.update_self ..)
  have h₁ : ∀ p' < p, y p' = 0 := fun p' h =>
    (Function.update_of_ne (h.trans p.lt_succ_self).ne ..).trans (Function.update_of_ne h.ne ..)
  refine ⟨y, h₁, h₀, fun p' hp' => ?_, ?_⟩
  · have h := columnD_of_eq_zero fun p'' h => h₁ p'' (h.trans_le (Nat.le_of_lt_succ hp'))
    rw [← neg_one_pow_smul_smul (k := k) p' (K.totalD y p'), ← h]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | rfl
    · rw [h₁ p' hp', map_zero, smul_zero]
    · rw [h₀, hc, smul_zero]
  · rw [totalD_succ, h₀, show y (p + 1) = _ from Function.update_self .., map_smul,
      neg_one_pow_smul_smul]

/-- In the first column where it does not vanish a cocycle represents a member of the second
page. -/
theorem apply_mem_secondCocycles {n p : ℕ} {x : K.Total} (hx : x ∈ K.lateCocycles n p) (q : ℕ) :
    x p q ∈ K.secondCocycles p q := by
  refine ⟨columnD_eq_zero.1 ?_ q, ?_⟩
  · rw [columnD_of_eq_zero hx.2, hx.1.2]
    exact smul_zero _
  · have := congrFun hx.1.2 (p + 1)
    rw [totalD_succ, ← map_smul] at this
    change K.columnδ p (x p) q ∈ FilteredCohomology.coboundaries (K.d (p + 1)) q
    rw [eq_neg_of_add_eq_zero_right this, ← map_neg]
    exact columnD_mem_coboundaries _ q

/-- If the double complex degenerates, each member of the second page is represented by a cocycle of
the total complex. -/
theorem Degenerates.exists_mem_lateCocycles (hK : K.Degenerates) {p q : ℕ} {a : K.X p q}
    (ha : a ∈ K.secondCocycles p q) : ∃ x ∈ K.lateCocycles (p + q) p, x p q = a := by
  let c : ∀ q, K.X p q := Pi.single q a
  have hcq : c q = a := Pi.single_eq_same q a
  have hc' {q'} (h : q' ≠ q) : c q' = 0 := Pi.single_eq_of_ne h a
  obtain ⟨e, he⟩ := exists_columnD_eq (x := -K.columnδ p c) |>.2 fun q' => neg_mem <| by
    rcases eq_or_ne q' q with rfl | h
    · rw [columnδ_apply, hcq]
      exact ha.2
    · rw [columnδ_apply, hc' h, map_zero]
      exact zero_mem _
  obtain ⟨x, hx, hxp, hxD, hxD'⟩ := exists_totalD_succ_eq (c := c) (columnD_eq_zero.2 fun q' => by
    rcases eq_or_ne q' q with rfl | h
    · rw [hcq]
      exact ha.1
    · rw [hc' h, map_zero]) e
  obtain ⟨y, hy, z, hz⟩ := hK (p + 1) x fun p' hp' => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | rfl
    · exact hxD p' hp'
    · rw [hxD', he, neg_add_cancel]
  have hx' : ∀ p' < p + 1, (y - K.totalD z) p' = x p' := fun p' h => by
    rw [Pi.sub_apply, hz p' h, Pi.sub_apply, sub_sub_cancel]
  refine ⟨fun p' q' => if p' + q' + 1 = p + q + 1 then (y - K.totalD z) p' q' else 0,
    ⟨⟨fun p' q' h => if_neg (by omega), funext fun p' => funext fun q' => ?_⟩,
      fun p' h => funext fun q' => ?_⟩, ?_⟩
  · rw [totalD_ite, map_sub, hy, totalD_totalD, sub_zero]
    exact ite_self 0
  · simp only [hx' p' (Nat.lt_succ_of_lt h), hx p' h]
    exact ite_self 0
  · simp only [hx' p p.lt_succ_self, hxp]
    exact (if_pos trivial).trans hcq

/-- A cocycle that vanishes in the columns below `p` vanishes also in the column `p`, up to a
coboundary, if and only if it represents zero on the second page. -/
theorem Degenerates.vanishesBelow_succ_iff (hK : K.Degenerates) {n p q : ℕ} (hn : p + q = n)
    {x : K.Total} (hx : x ∈ K.lateCocycles n p) :
    K.VanishesBelow (p + 1) x ↔ x p q ∈ K.secondBoundaries p q := by
  constructor
  · rintro ⟨y, hy⟩
    rcases p with _ | p
    · rw [← hy 0 Nat.zero_lt_one, totalD_zero]
      exact columnD_mem_coboundaries _ q
    · obtain ⟨w, hw, z, hz⟩ := hK p y fun p' hp' => by
        rw [hy p' (Nat.lt_succ_of_lt hp'), hx.2 p' hp']
      have h₀ : ∀ p' < p, (y - w + K.totalD z) p' = 0 := fun p' h => by
        rw [Pi.add_apply, hz p' h, Pi.sub_apply, Pi.sub_apply, sub_add_sub_cancel, sub_self]
      have hD : K.totalD (y - w + K.totalD z) = K.totalD y := by
        rw [map_add, map_sub, hw, totalD_totalD, sub_zero, add_zero]
      have h₁ : K.columnD p ((y - w + K.totalD z) p) = 0 := by
        rw [columnD_of_eq_zero h₀, hD, hy p (by omega), hx.2 p p.lt_succ_self, smul_zero]
      rw [← hy (p + 1) (p + 1).lt_succ_self, ← hD, totalD_succ, ← map_smul]
      exact Submodule.add_mem_sup (columnD_mem_coboundaries _ q) ⟨_, columnD_eq_zero.1 h₁ q, rfl⟩
  · intro h
    have hx' {q'} (h : q' ≠ q) : x p q' = 0 := hx.1.1 p q' (by omega)
    rcases p with _ | p
    · obtain ⟨e, he⟩ := exists_columnD_eq (x := x 0) |>.2 fun q' => by
        rcases eq_or_ne q' q with rfl | h'
        · exact h
        · rw [hx' h']
          exact zero_mem _
      exact ⟨fun | 0 => e | _ + 1 => 0, fun p' hp' => by
        obtain rfl := Nat.lt_one_iff.1 hp'
        rw [totalD_zero, he]⟩
    · obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, hab⟩ := Submodule.mem_sup.1 h
      let c : ∀ q, K.X p q := Pi.single q a
      have hcq : c q = a := Pi.single_eq_same q a
      have hc' {q'} (h : q' ≠ q) : c q' = 0 := Pi.single_eq_of_ne h a
      obtain ⟨e, he⟩ := exists_columnD_eq (x := x (p + 1) - K.columnδ p c) |>.2 fun q' => by
        rw [Pi.sub_apply, columnδ_apply]
        rcases eq_or_ne q' q with rfl | h'
        · rwa [hcq, ← hab, add_sub_cancel_right]
        · rw [hx' h', hc' h', map_zero, sub_zero]
          exact zero_mem _
      obtain ⟨y, -, -, hy, hy'⟩ := exists_totalD_succ_eq (c := c) (columnD_eq_zero.2 fun q' => by
        rcases eq_or_ne q' q with rfl | h'
        · rwa [hcq]
        · rw [hc' h', map_zero]) e
      refine ⟨y, fun p' hp' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with hp' | rfl
      · rw [hy p' hp', hx.2 p' hp']
      · rw [hy', he, sub_add_cancel]

/-- If the double complex degenerates, the second page consists of the factors of the filtration of
the cohomology by the classes that vanish in the first columns. -/
theorem Degenerates.nonempty_linearEquiv (hK : K.Degenerates) {n p q : ℕ} (hn : p + q = n)
    {M : Type w'} [AddCommGroup M] [Module k M] (e : K.Cohomology n ≃ₗ[k] M) {F₀ F₁ : Submodule k M}
    (h₀ : ∀ x : K.cocycles n, e (Submodule.Quotient.mk x) ∈ F₀ ↔ K.VanishesBelow p x.1)
    (h₁ : ∀ x : K.cocycles n, e (Submodule.Quotient.mk x) ∈ F₁ ↔ K.VanishesBelow (p + 1) x.1)
    {E : Type w} [AddCommGroup E] [Module k E] {π : K.secondCocycles p q →ₗ[k] E}
    (hπ : Function.Surjective π) (hπ' : ∀ a, π a = 0 ↔ a.1 ∈ K.secondBoundaries p q) :
    Nonempty ((F₀ ⧸ F₁.submoduleOf F₀) ≃ₗ[k] E) := by
  have hle : K.lateCocycles n p ≤ K.cocycles n := fun x hx => hx.1
  let α : K.lateCocycles n p →ₗ[k] F₀ ⧸ F₁.submoduleOf F₀ := Submodule.mkQ _ ∘ₗ
    (e.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ Submodule.inclusion hle).codRestrict F₀ fun x =>
      (h₀ ⟨x, x.2.1⟩).2 ⟨0, fun p' h => by
        rw [map_zero, x.2.2 p' h]
        rfl⟩
  let β : K.lateCocycles n p →ₗ[k] E := π ∘ₗ
    { toFun x := ⟨x.1 p q, apply_mem_secondCocycles x.2 q⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hα : Function.Surjective α := by
    intro c
    induction c using Submodule.Quotient.induction_on with | _ c
    obtain ⟨c, hc⟩ := c
    obtain ⟨c, rfl⟩ := e.surjective c
    induction c using Submodule.Quotient.induction_on with | _ x
    obtain ⟨y, hy, hxy⟩ := ((h₀ x).1 hc).exists_mem_lateCocycles x.2
    exact ⟨⟨y, hy⟩, congrArg Submodule.Quotient.mk (Subtype.ext (congrArg e
      ((Submodule.Quotient.eq ((K.coboundaries n).submoduleOf _)).2 hxy).symm))⟩
  have hβ : Function.Surjective β := by
    intro e
    obtain ⟨a, rfl⟩ := hπ e
    obtain ⟨x, hx, hxa⟩ := hK.exists_mem_lateCocycles a.2
    exact ⟨⟨x, hn ▸ hx⟩, congrArg π (Subtype.ext hxa)⟩
  have hker : LinearMap.ker α = LinearMap.ker β := by
    ext x
    refine (Submodule.Quotient.mk_eq_zero _).trans ((h₁ ⟨x, x.2.1⟩).trans ?_)
    rw [hK.vanishesBelow_succ_iff hn x.2]
    exact (hπ' ⟨x.1 p q, apply_mem_secondCocycles x.2 q⟩).symm
  exact ⟨(α.quotKerEquivOfSurjective hα).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    β.quotKerEquivOfSurjective hβ⟩

end FurtherNotions.WeightFiltration.DoubleComplex
