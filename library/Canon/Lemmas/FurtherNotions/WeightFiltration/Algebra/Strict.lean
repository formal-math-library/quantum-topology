/-
Maps of double complexes that are strict for the filtration by the columns.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Vanishing

/-!
# Strict maps of double complexes

A map of double complexes is strict if an image of a class that vanishes in the first `r` columns is
the image of a class that does so.  All maps are strict when the vertical differentials vanish, and
strictness does not change along quasi-isomorphisms on the columns.

## Main definitions

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsStrict f n`.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.IsTruncation ρ r`: the map `ρ` forgets the columns
  from `r` on.

## Main results

* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.isStrict_of_d_eq_zero`: the case without vertical
  differential.
* `FurtherNotions.WeightFiltration.DoubleComplex.Hom.isStrict_iff_of_isQuasiIso`: the change along
  quasi-isomorphisms.
-/

namespace FurtherNotions.WeightFiltration.DoubleComplex

universe u v v' w w'

variable {k : Type u} [CommRing k] {K : DoubleComplex.{u, v} k} {L : DoubleComplex.{u, v'} k}

/-- The columns of the total differential below `r` depend only on the columns below `r`. -/
theorem totalD_congr {r : ℕ} {x y : K.Total} (h : ∀ p < r, x p = y p) :
    ∀ p < r, K.totalD x p = K.totalD y p := by
  intro p hp
  rcases p with _ | p
  · rw [totalD_zero, totalD_zero, h 0 hp]
  · rw [totalD_succ, totalD_succ, h _ hp, h p (p.lt_succ_self.trans hp)]

namespace Hom

/-- The map `ρ` **forgets the columns from `r` on**: it is bijective on the columns below `r`, and
its target has no others. -/
structure IsTruncation (ρ : Hom K L) (r : ℕ) : Prop where
  bijective : ∀ p < r, ∀ q, Function.Bijective (ρ.f p q)
  eq_zero : ∀ p, r ≤ p → ∀ q (x : L.X p q), x = 0

/-- A class vanishes after the columns from `r` on are forgotten if and only if it vanishes in the
columns below `r`. -/
theorem IsTruncation.map_mk_eq_zero_iff {ρ : Hom K L} {r : ℕ} (hρ : ρ.IsTruncation r) {n : ℕ}
    (x : K.cocycles n) :
    ρ.map n (Submodule.Quotient.mk x) = 0 ↔ K.VanishesBelow r x := by
  rw [map_mk_eq_zero]
  constructor
  · rintro ⟨u, -, hu⟩
    choose! y hy using fun p (hp : p < r) q => (hρ.bijective p hp q).2 (u p q)
    refine ⟨y, fun p hp => funext fun q => (hρ.bijective p hp q).1 ?_⟩
    rw [← total_apply, total_totalD,
      totalD_congr (x := ρ.total y) (y := u) (fun p hp => funext fun q => hy p hp q) p hp, hu,
      total_apply]
  · rintro ⟨y, hy⟩
    refine mem_coboundaries_of_eq (ρ.total_mem_cocycles x.2).1 ⟨ρ.total y, ?_⟩
    funext p q
    rcases lt_or_ge p r with hp | hp
    · rw [← total_totalD, total_apply, hy p hp]
      rfl
    · rw [hρ.eq_zero p hp q (L.totalD _ p q), hρ.eq_zero p hp q (ρ.total _ p q)]

/-- The classes that a truncation kills are those that vanish in the columns which it keeps. -/
theorem IsTruncation.map_eq_zero_iff {ρ : Hom K L} {r : ℕ} (hρ : ρ.IsTruncation r) {n : ℕ}
    {c : K.Cohomology n} : ρ.map n c = 0 ↔ c ∈ K.vanishing n r := by
  induction c using Submodule.Quotient.induction_on with | _ x
  rw [hρ.map_mk_eq_zero_iff, mk_mem_vanishing]

/-- The map `f` is **strict** in degree `n`: an image that vanishes in the columns below `r` is the
image of a class that does so. -/
def IsStrict (f : Hom K L) (n : ℕ) : Prop :=
  ∀ (r : ℕ) (c : K.Cohomology n), f.map n c ∈ L.vanishing n r →
    ∃ b ∈ K.vanishing n r, f.map n b = f.map n c

/-- Without vertical differentials all maps are strict. -/
theorem isStrict_of_d_eq_zero (hK : ∀ p q x, K.d p q x = 0) (hL : ∀ p q x, L.d p q x = 0)
    (f : Hom K L) (n : ℕ) : f.IsStrict n := by
  intro r c hc
  induction c using Submodule.Quotient.induction_on with | _ x
  obtain ⟨u, hu⟩ := (mk_mem_vanishing _).1 hc
  have hK' p (y : ∀ q, K.X p q) : K.columnD p y = 0 := columnD_eq_zero.2 fun q => hK p q _
  have hL' p (y : ∀ q, L.X p q) : L.columnD p y = 0 := columnD_eq_zero.2 fun q => hL p q _
  let y : K.Total := fun p => if p < r then 0 else x.1 p
  let u' : L.Total := fun p => if p + 1 < r then u p else 0
  have hy : y ∈ K.lateCocycles n r := by
    refine ⟨⟨fun p q h => ?_, funext fun p => ?_⟩, fun p hp => if_pos hp⟩
    · change (if p < r then 0 else x.1 p) q = 0
      split_ifs
      · rfl
      · exact x.2.1 p q h
    · rcases p with _ | p
      · rw [totalD_zero, hK']
        rfl
      · have := congrFun x.2.2 (p + 1)
        rw [totalD_succ, hK', smul_zero, zero_add] at this ⊢
        change K.columnδ p (if p < r then 0 else x.1 p) = 0
        split_ifs
        · exact map_zero _
        · exact this
  refine ⟨Submodule.Quotient.mk ⟨y, hy.1⟩, ⟨⟨y, hy.1⟩, hy, rfl⟩, ?_⟩
  refine (Submodule.Quotient.eq _).2 (mem_coboundaries_of_eq (sub_mem (f.total_mem_cocycles hy.1)
    (f.total_mem_cocycles x.2)).1 ⟨-u', funext fun p => ?_⟩)
  change L.totalD (-u') p = f.column p (if p < r then 0 else x.1 p) - f.column p (x.1 p)
  rw [map_neg, Pi.neg_apply]
  split_ifs with hp
  · rw [map_zero, zero_sub, neg_inj, show f.column p (x.1 p) = L.totalD u p from (hu p hp).symm]
    rcases p with _ | p
    · rw [totalD_zero, totalD_zero, hL', hL']
    · rw [totalD_succ, totalD_succ, hL', hL', show u' p = u p from if_pos hp]
  · rw [sub_self, neg_eq_zero]
    rcases p with _ | p
    · rw [totalD_zero, hL']
    · rw [totalD_succ, hL', smul_zero, zero_add, show u' p = 0 from if_neg hp, map_zero]

/-- Strictness does not change along quasi-isomorphisms on the columns. -/
theorem isStrict_iff_of_isQuasiIso {K' : DoubleComplex.{u, w} k} {L' : DoubleComplex.{u, w'} k}
    {α : Hom K K'} {β : Hom L L'} {f : Hom K L} {f' : Hom K' L'} (hα : α.IsQuasiIso)
    (hβ : β.IsQuasiIso) (h : ∀ p q x, β.f p q (f.f p q x) = f'.f p q (α.f p q x)) {n : ℕ} :
    f.IsStrict n ↔ f'.IsStrict n := by
  have hsq (c : K.Cohomology n) : β.map n (f.map n c) = f'.map n (α.map n c) := map_comm h c
  constructor
  · intro hf r c hc
    obtain ⟨c, rfl⟩ := (hα.map_bijective n).2 c
    rw [← hsq, hβ.map_mem_vanishing_iff] at hc
    obtain ⟨b, hb, hbc⟩ := hf r c hc
    exact ⟨α.map n b, α.map_mem_vanishing hb, by rw [← hsq, hbc, hsq]⟩
  · intro hf r c hc
    rw [← hβ.map_mem_vanishing_iff, hsq] at hc
    obtain ⟨b, hb, hbc⟩ := hf r _ hc
    obtain ⟨b, rfl⟩ := (hα.map_bijective n).2 b
    exact ⟨b, hα.map_mem_vanishing_iff.1 hb, (hβ.map_bijective n).1 (by rw [hsq, hbc, hsq])⟩

end Hom

end FurtherNotions.WeightFiltration.DoubleComplex
