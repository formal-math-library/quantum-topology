/-
Quasi-isomorphisms from a matching of generators.
-/
import Canon.ChainFactorization.DGModule

/-!
# Quasi-isomorphisms from a matching

Discrete Morse theory without signs and without bases.  Let `A` be spanned by elements `e i` of a
complex with differential `D`, ranked by a well-founded order, and let `κ` be a linear map such that
`κ (D (e i))` is `± e i` plus elements of lower rank.  Then `κ ∘ D` is injective on `A`.  If
`A + D A` and the image of an injective chain map `ι` with `κ ∘ ι = 0` span the complex, then `ι` is
a quasi-isomorphism.

## Main results

* `FurtherNotions.CircleCap.eq_zero_of_triangular`: triangular maps with signs on the diagonal are
  injective.
* `FurtherNotions.CircleCap.isHomologyIso_of_matching`: the quasi-isomorphism.
-/

namespace FurtherNotions.CircleCap

open Submodule ChainFactorization

variable {K C M : Type*} [CommRing K] [AddCommGroup C] [Module K C] [AddCommGroup M] [Module K M]

/-- A linear map that takes each generator to itself up to sign, plus generators of lower rank, is
injective on their span. -/
theorem eq_zero_of_triangular {I W : Type*} [LinearOrder W] [WellFoundedLT W] {e : I → C}
    {rank : I → W} {f : C →ₗ[K] C}
    (hf : ∀ i, ∃ u : ℤˣ, f (e i) - u • e i ∈ span K (e '' {j | rank j < rank i}))
    {x : C} (hx : x ∈ span K (Set.range e)) (h : f x = 0) : x = 0 := by
  classical
  have mono {w w' : W} (hw : w ≤ w') :
      span K (e '' {j | rank j < w}) ≤ span K (e '' {j | rank j < w'}) :=
    span_mono (Set.image_mono fun j (hj : rank j < w) => hj.trans_le hw)
  have unit {w : W} {y : C} (u : ℤˣ) (hy : y ∈ span K (e '' {j | rank j < w})) :
      u • y ∈ span K (e '' {j | rank j < w}) := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact smul_mem _ _ hy
  have keep (w : W) : ∀ y ∈ span K (e '' {j | rank j < w}),
      f y ∈ span K (e '' {j | rank j < w}) := fun y hy => by
    induction hy using span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      obtain ⟨u, hu⟩ := hf i
      simpa using add_mem (mono (le_of_lt hi) hu) (unit u (subset_span ⟨i, hi, rfl⟩))
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact smul_mem _ _ hy
  have square (i : I) : f (f (e i)) - e i ∈ span K (e '' {j | rank j < rank i}) := by
    obtain ⟨u, hu⟩ := hf i
    have h₁ : f (f (e i)) - e i = f (f (e i) - u • e i) + u • (f (e i) - u • e i) := by
      rw [map_sub, smul_sub, smul_smul, Int.units_mul_self, one_smul, Units.smul_def, map_zsmul,
        ← Units.smul_def]
      abel
    rw [h₁]
    exact add_mem (keep _ _ hu) (unit u hu)
  have bound {c : I →₀ K} (hc : c.support.Nonempty) : ∃ i ∈ c.support,
      Finsupp.linearCombination K e c ∈ span K (e '' {j | rank j ≤ rank i}) := by
    obtain ⟨i, hi, him⟩ := c.support.exists_max_image rank hc
    exact ⟨i, hi, (Finsupp.mem_span_image_iff_linearCombination K).2 ⟨c, fun j hj => him j hj, rfl⟩⟩
  have descend (w : W) : ∀ x ∈ span K (e '' {j | rank j ≤ w}), f x = 0 → x = 0 := by
    induction w using WellFoundedLT.induction with
    | ind w ih =>
      intro x hx h
      have h₁ : f (f x) - x ∈ span K (e '' {j | rank j < w}) := by
        clear h
        induction hx using span_induction with
        | mem y hy =>
          obtain ⟨i, hi, rfl⟩ := hy
          exact mono hi (square i)
        | zero => simp
        | add y z _ _ hy hz =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem hy hz
        | smul c y _ hy =>
          rw [map_smul, map_smul, ← smul_sub]
          exact smul_mem _ _ hy
      rw [h, map_zero, zero_sub, neg_mem_iff] at h₁
      obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 h₁
      rcases c.support.eq_empty_or_nonempty with h₂ | h₂
      · rw [Finsupp.support_eq_empty.1 h₂, map_zero]
      · obtain ⟨i, hi, him⟩ := bound h₂
        exact ih (rank i) (hc hi) _ him h
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  rcases c.support.eq_empty_or_nonempty with h₂ | h₂
  · simp [Finsupp.support_eq_empty.1 h₂]
  · obtain ⟨i, -, hi⟩ := bound h₂
    exact descend (rank i) _ hi h

/-- An injective chain map `ι` into a subcomplex `N` is a quasi-isomorphism if `N` is spanned by its
image and by `A + D A`, where some linear map `κ` kills the image and `κ ∘ D` is injective on
`A`. -/
theorem isHomologyIso_of_matching {dM : M →ₗ[K] M} {D : C →ₗ[K] C} (hD : ∀ x, D (D x) = 0)
    {ι : M →ₗ[K] C} (hι : ∀ x, ι (dM x) = D (ι x)) (hi : Function.Injective ι)
    {A N : Submodule K C} (hDN : ∀ x ∈ N, D x ∈ N) (hιN : ∀ x, ι x ∈ N) (hA : A ≤ N)
    (hN : N ≤ A ⊔ A.map D ⊔ LinearMap.range ι) {κ : C →ₗ[K] C} (hκ : ∀ x, κ (ι x) = 0)
    (hκD : ∀ a ∈ A, κ (D a) = 0 → a = 0) :
    IsHomologyIso dM (D.restrict hDN) (ι.codRestrict N hιN) := by
  have split {z : C} (hz : z ∈ N) : ∃ a ∈ A, ∃ b ∈ A, ∃ m, a + D b + ι m = z := by
    obtain ⟨y, hy, _, ⟨m, rfl⟩, h⟩ := mem_sup.1 (hN hz)
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := mem_sup.1 hy
    exact ⟨a, ha, b, hb, m, h⟩
  have kill {a : C} {m : M} {x : M} (ha : a ∈ A) (h : D a + ι m = ι x) : a = 0 ∧ m = x := by
    have h₁ := hκD a ha (by simpa [hκ] using congrArg κ h)
    rw [h₁, map_zero, zero_add] at h
    exact ⟨h₁, hi h⟩
  refine ⟨LinearMap.ext fun x => Subtype.ext (hι x), fun x _ hx => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨r, hr⟩, h⟩ := hx
    obtain ⟨a, ha, b, hb, m, rfl⟩ := split hr
    have h' : D (a + D b + ι m) = ι x := congrArg Subtype.val h
    rw [map_add, map_add, hD, add_zero, ← hι] at h'
    exact ⟨m, (kill ha h').2⟩
  · obtain ⟨z, hzN⟩ := z
    obtain ⟨a, ha, b, hb, m, rfl⟩ := split hzN
    have h' : D (a + D b + ι m) = 0 := congrArg Subtype.val hz
    rw [map_add, map_add, hD, add_zero, ← hι, ← map_zero ι] at h'
    obtain ⟨rfl, h₁⟩ := kill ha h'
    exact ⟨m, h₁, ⟨b, hA hb⟩, Subtype.ext (by simp)⟩

end FurtherNotions.CircleCap
