/-
Projective dimension over an algebra with a basis of sorted monomials.
-/
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Projective dimension over an algebra with a basis of sorted monomials

Let an algebra have a basis of sorted monomials in `m` generators of positive weights whose products
are monomials up to scalars and lighter terms.  Then its modules have projective dimension at most
`m`.  A module is presented by generators `e ξ` of levels `lev ξ` such that the `x ^ a • e ξ` form a
basis where `a` does not involve the first `lev ξ` generators; the relations have smaller levels.

* `FurtherProofs.QuiverAzumaya.IsSortedBasis`: such bases.
* `FurtherProofs.QuiverAzumaya.IsSortedBasis.hasProjectiveDimensionLT`: the theorem.
-/

noncomputable section

open CategoryTheory

namespace FurtherProofs.QuiverAzumaya

section Triangular

variable {k K J : Type*} [Field k] [AddCommGroup K] [Module k K] (τ : K →ₗ[k] J →₀ k) (W : J → ℕ)
  {y : J → K} (h1 : ∀ j, τ (y j) j = 1) (h2 : ∀ j i, τ (y j) i ≠ 0 → i = j ∨ W i < W j)

include h1 h2

/-- A family with triangular coordinates is linearly independent. -/
theorem linearIndependent_of_triangular : LinearIndependent k y := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => g i ≠ 0).exists_max_image W
    ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  rw [Finset.mem_filter] at hj
  have h := DFunLike.congr_fun (congrArg τ hg) j
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j] at h
  · simp [h1, hj.2] at h
  · intro a ha haj
    by_contra hne
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero, not_or] at hne
    rcases h2 a j hne.2 with h | h
    · exact haj h.symm
    · exact (hmax a (Finset.mem_filter.2 ⟨ha, hne.1⟩)).not_gt h
  · exact fun hn => absurd hj.1 hn

/-- A family with triangular coordinates spans what has coordinates in a lower set. -/
theorem mem_span_of_triangular (hτ : Function.Injective τ) {T : Set J}
    (hT : ∀ i ∈ T, ∀ j, W j < W i → j ∈ T) {z : K} (hz : ∀ i, τ z i ≠ 0 → i ∈ T) :
    z ∈ Submodule.span k (y '' T) := by
  classical
  suffices H : ∀ n z, (∀ i, τ z i ≠ 0 → i ∈ T ∧ W i < n) → z ∈ Submodule.span k (y '' T) by
    refine H ((τ z).support.sup W + 1) z fun i hi => ⟨hz i hi, ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (Finsupp.mem_support_iff.2 hi))
  intro n
  induction n with
  | zero =>
    intro z hz
    have : z = 0 := hτ (by
      rw [map_zero]
      ext i
      by_contra hi
      exact absurd (hz i hi).2 (Nat.not_lt_zero _))
    rw [this]
    exact zero_mem _
  | succ n ih =>
    intro z hz
    set s := (τ z).support.filter fun j => W j = n with hs
    have hsT : ∀ j ∈ s, j ∈ T ∧ W j = n := fun j hj => by
      rw [hs, Finset.mem_filter, Finsupp.mem_support_iff] at hj
      exact ⟨(hz j hj.1).1, hj.2⟩
    rw [← sub_add_cancel z (∑ j ∈ s, τ z j • y j)]
    refine add_mem (ih _ fun i hi => ?_) (Submodule.sum_mem _ fun j hj =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (hsT j hj).1, rfl⟩))
    have key : τ (z - ∑ j ∈ s, τ z j • y j) i = τ z i - ∑ j ∈ s, τ z j * τ (y j) i := by
      simp [map_sum]
    rw [key] at hi
    by_cases hlt : W i < n
    · refine ⟨?_, hlt⟩
      by_cases hzi : τ z i = 0
      · rw [hzi, zero_sub, neg_ne_zero] at hi
        obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        exact hT j (hsT j hj).1 i ((hsT j hj).2 ▸ hlt)
      · exact (hz i hzi).1
    · refine absurd ?_ hi
      by_cases his : i ∈ s
      · rw [Finset.sum_eq_single i, h1, mul_one, sub_self]
        · intro j hj hji
          by_contra hne
          rcases h2 j i (right_ne_zero_of_mul hne) with h | h
          · exact hji h.symm
          · exact hlt ((hsT j hj).2 ▸ h)
        · exact fun h => absurd his h
      · have h0 : τ z i = 0 := by
          by_contra hne
          have := (hz i hne).2
          exact his (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, by omega⟩)
        rw [h0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        by_contra hne
        rcases h2 j i (right_ne_zero_of_mul hne) with h | h
        · exact his (h ▸ hj)
        · exact hlt ((hsT j hj).2 ▸ h)

end Triangular

open Matrix

variable {k S : Type*} [Field k] [Ring S] [Algebra k S] {m : ℕ}

/-- A basis of sorted monomials `x ^ a` in `m` generators of positive weights `w`, the first
generator last, whose products are monomials up to scalars and lighter terms. -/
structure IsSortedBasis (w : Fin m → ℕ) (b : Module.Basis (Fin m → ℕ) k S) : Prop where
  pos : ∀ u, 0 < w u
  zero : b 0 = 1
  mul_single : ∀ a u, (∀ v < u, a v = 0) → b a * b (Pi.single u 1) = b (a + Pi.single u 1)
  mul : ∀ a c e, b.repr (b a * b c) e ≠ 0 → e = a + c ∨ w ⬝ᵥ e < w ⬝ᵥ (a + c)

variable {w : Fin m → ℕ} {b : Module.Basis (Fin m → ℕ) k S} (h : IsSortedBasis w b)

include h in
/-- The terms of a multiple of a sorted monomial. -/
theorem IsSortedBasis.exists_of_repr_mul_ne_zero {a e : Fin m → ℕ} {s : S}
    (hs : b.repr (b a * s) e ≠ 0) :
    ∃ c, b.repr s c ≠ 0 ∧ (e = a + c ∨ w ⬝ᵥ e < w ⬝ᵥ (a + c)) := by
  rw [← b.linearCombination_repr s, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    map_sum, Finsupp.finsetSum_apply] at hs
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul] at hc
  exact ⟨c, left_ne_zero_of_mul hc, h.mul a c e (right_ne_zero_of_mul hc)⟩

section Staggered

variable {M X : Type*} [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]

/-- The exponents that do not involve the generators below the level. -/
def reduced (m : ℕ) (lev : X → ℕ) : Set (Σ _ : X, Fin m → ℕ) :=
  {p | ∀ u : Fin m, (u : ℕ) < lev p.1 → p.2 u = 0}

variable (w b) in
/-- Generators `e ξ` of a module, of degrees `deg ξ` and levels `lev ξ`, with a basis of reduced
terms `x ^ a • e ξ`, and relations for the other terms. -/
structure IsStaggered (e : X → M) (deg lev : X → ℕ) : Prop where
  linearIndependent : LinearIndependent k fun p : reduced m lev => b p.1.2 • e p.1.1
  span_eq_top : Submodule.span k ((fun p => b p.2 • e p.1) '' reduced m lev) = ⊤
  exchange : ∀ ξ (u : Fin m), (u : ℕ) < lev ξ → b (Pi.single u 1) • e ξ ∈
    Submodule.span k ((fun p => b p.2 • e p.1) '' {p ∈ reduced m lev |
      w ⬝ᵥ p.2 + deg p.1 < w u + deg ξ ∨ w ⬝ᵥ p.2 + deg p.1 = w u + deg ξ ∧ lev p.1 ≤ u})

include h

omit [IsScalarTower k S M] in
/-- A module is generated by a basis over the field, with the greatest levels. -/
theorem IsSortedBasis.isStaggered {ι : Type*} (c : Module.Basis ι k M) :
    IsStaggered w b c 0 fun _ => m := by
  have hr : ∀ p : Σ _ : ι, Fin m → ℕ, p ∈ reduced m (fun _ : ι => m) ↔ p.2 = 0 := fun p =>
    ⟨fun hp => funext fun u => hp u u.2, fun hp u _ => by rw [hp]; rfl⟩
  have himg : (fun p : Σ _ : ι, Fin m → ℕ => b p.2 • c p.1) '' reduced m (fun _ : ι => m) =
      Set.range c := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, by simp [(hr p).1 hp, h.zero]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, 0⟩, (hr _).2 rfl, by simp [h.zero]⟩
  refine ⟨?_, himg ▸ c.span_eq, fun ξ u hu => ?_⟩
  · refine (linearIndependent_equiv' (e := Equiv.ofBijective
      (fun i => (⟨⟨i, 0⟩, (hr _).2 rfl⟩ : reduced m fun _ : ι => m))
      ⟨fun i j hij => ?_, fun p => ?_⟩) ?_).1 c.linearIndependent
    · exact congrArg (fun p => p.1.1) hij
    · exact ⟨p.1.1, Subtype.ext (Sigma.ext rfl (heq_of_eq ((hr _).1 p.2).symm))⟩
    · funext i
      show b 0 • c i = c i
      rw [h.zero, one_smul]
  · have hset : {p ∈ reduced m (fun _ : ι => m) | w ⬝ᵥ p.2 + (0 : ι → ℕ) p.1 < w u + (0 : ι → ℕ) ξ ∨
        w ⬝ᵥ p.2 + (0 : ι → ℕ) p.1 = w u + (0 : ι → ℕ) ξ ∧ m ≤ u} = reduced m (fun _ : ι => m) := by
      ext p
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hp
      left
      simpa [(hr p).1 hp] using h.pos u
    rw [hset, himg, c.span_eq]
    exact Submodule.mem_top

omit h in
/-- The free module on the generators, in coordinates. -/
abbrev freeBasis (X : Type*) (b : Module.Basis (Fin m → ℕ) k S) :
    Module.Basis (Σ _ : X, Fin m → ℕ) k (X →₀ S) :=
  Finsupp.basis fun _ => b

variable {e : X → M} {deg lev : X → ℕ} (he : IsStaggered w b e deg lev)

omit h in
/-- The generators of the relations: a generator and an index below its level. -/
abbrev Relation (m : ℕ) (lev : X → ℕ) : Type _ := {p : X × Fin m // (p.2 : ℕ) < lev p.1}

include he

omit h in
/-- The relation that moves a generator of the algebra past a generator of the module. -/
theorem IsStaggered.exists_relation (r : Relation m lev) :
    ∃ g ∈ Submodule.span k (freeBasis X b '' {p ∈ reduced m lev |
      w ⬝ᵥ p.2 + deg p.1 < w r.1.2 + deg r.1.1 ∨
        w ⬝ᵥ p.2 + deg p.1 = w r.1.2 + deg r.1.1 ∧ lev p.1 ≤ r.1.2}),
      Finsupp.linearCombination S e g = b (Pi.single r.1.2 1) • e r.1.1 := by
  have h := he.exchange r.1.1 r.1.2 r.2
  have himg : (fun p : Σ _ : X, Fin m → ℕ => b p.2 • e p.1) =
      (Finsupp.linearCombination S e).restrictScalars k ∘ freeBasis X b := by
    funext p
    simp
  rw [himg, Set.image_comp, ← Submodule.map_span] at h
  exact h

omit he in
/-- The exponent of a term of a relation: the index of the relation is its least letter. -/
abbrev shift (p : Σ _ : Relation m lev, Fin m → ℕ) : Σ _ : X, Fin m → ℕ :=
  ⟨p.1.1.1, p.2 + Pi.single p.1.1.2 1⟩

omit he h in
theorem shift_injOn : Set.InjOn shift (reduced m fun r : Relation m lev => (r.1.2 : ℕ)) := by
  rintro ⟨⟨⟨ξ, u⟩, hu⟩, a⟩ ha ⟨⟨⟨η, v⟩, hv⟩, c⟩ hc hac
  obtain rfl : ξ = η := congrArg Sigma.fst hac
  have hac : a + Pi.single u 1 = c + Pi.single v 1 := eq_of_heq (Sigma.ext_iff.1 hac).2
  obtain rfl : u = v := by
    rcases lt_trichotomy u v with huv | huv | huv
    · have h := congrFun hac u
      have h0 : c u = 0 := hc u huv
      simp [Pi.single_eq_of_ne huv.ne, h0] at h
    · exact huv
    · have h := congrFun hac v
      have h0 : a v = 0 := ha v huv
      simp [Pi.single_eq_of_ne huv.ne, h0] at h
  obtain rfl := add_right_cancel hac
  rfl

omit he h in
/-- The terms that are not reduced are those of the relations. -/
theorem exists_shift {p : Σ _ : X, Fin m → ℕ} (hp : p ∉ reduced m lev) :
    ∃ j ∈ reduced m fun r : Relation m lev => (r.1.2 : ℕ), shift j = p := by
  obtain ⟨ξ, a⟩ := p
  have hex : ∃ n, ∃ u : Fin m, (u : ℕ) = n ∧ a u ≠ 0 := by
    simp only [reduced, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨u, -, hu⟩ := hp
    exact ⟨u, u, rfl, hu⟩
  classical
  obtain ⟨u, hu, hau⟩ := Nat.find_spec hex
  have hmin : ∀ v < u, a v = 0 := fun v hv => by
    by_contra hne
    exact Nat.find_min hex (hu ▸ hv : (v : ℕ) < _) ⟨v, rfl, hne⟩
  have hlev : (u : ℕ) < lev ξ := by
    simp only [reduced, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨v, hv, hav⟩ := hp
    exact lt_of_le_of_lt (not_lt.1 fun h => hav (hmin v h)) hv
  refine ⟨⟨⟨⟨ξ, u⟩, hlev⟩, a - Pi.single u 1⟩, fun v hv => ?_, ?_⟩
  · simp [hmin v hv]
  · refine Sigma.ext rfl (heq_of_eq ?_)
    funext v
    by_cases hv : v = u
    · subst hv
      simp
      omega
    · simp [Pi.single_eq_of_ne hv]

omit he in
/-- The coordinates of a multiple of a relation. -/
theorem IsSortedBasis.exists_of_repr_smul_ne_zero {a : Fin m → ℕ} {g : X →₀ S}
    {C : Set (Σ _ : X, Fin m → ℕ)} (hg : g ∈ Submodule.span k (freeBasis X b '' C))
    {p : Σ _ : X, Fin m → ℕ} (hp : (freeBasis X b).repr (b a • g) p ≠ 0) :
    ∃ c, (⟨p.1, c⟩ : Σ _ : X, Fin m → ℕ) ∈ C ∧ (p.2 = a + c ∨ w ⬝ᵥ p.2 < w ⬝ᵥ (a + c)) := by
  rw [Finsupp.basis_repr, Finsupp.smul_apply, smul_eq_mul] at hp
  obtain ⟨c, hc, hac⟩ := h.exists_of_repr_mul_ne_zero hp
  refine ⟨c, ?_, hac⟩
  rw [Module.Basis.mem_span_image] at hg
  exact hg (Finsupp.mem_support_iff.2 (by rwa [Finsupp.basis_repr]))

/-- **The relations between the generators have smaller levels.** -/
theorem IsStaggered.exists_kernel : ∃ r : Relation m lev →
    LinearMap.ker (Finsupp.linearCombination S e),
      IsStaggered w b r (fun j => w j.1.2 + deg j.1.1) fun j => (j.1.2 : ℕ) := by
  choose g hg hge using he.exists_relation
  set K := LinearMap.ker (Finsupp.linearCombination S e)
  let r : Relation m lev → K := fun j =>
    ⟨Finsupp.single j.1.1 (b (Pi.single j.1.2 1)) - g j, by
      rw [LinearMap.mem_ker, map_sub, hge, Finsupp.linearCombination_single, sub_self]⟩
  set R : Set (Σ _ : Relation m lev, Fin m → ℕ) :=
    reduced m fun j : Relation m lev => (j.1.2 : ℕ) with hR
  let τ : K →ₗ[k] R →₀ k := Finsupp.lcomapDomain (fun p : R => shift p.1)
      (Set.injOn_iff_injective.1 shift_injOn) ∘ₗ
    (freeBasis X b).repr.toLinearMap ∘ₗ (K.subtype.restrictScalars k)
  have hτapply : ∀ z i, τ z i = (freeBasis X b).repr (z : X →₀ S) (shift i.1) := fun z i => rfl
  have hτ : Function.Injective τ := by
    refine (injective_iff_map_eq_zero (G := K) τ).2 fun z hz => ?_
    have hmem : (z : X →₀ S) ∈ Submodule.span k (Set.range fun p : reduced m lev =>
        freeBasis X b p.1) := by
      rw [← Set.image_eq_range, Module.Basis.mem_span_image]
      intro p hp
      by_contra hred
      obtain ⟨j, hj, rfl⟩ := exists_shift hred
      exact Finsupp.mem_support_iff.1 hp (DFunLike.congr_fun hz ⟨j, hj⟩)
    have hind : LinearIndependent k ((Finsupp.linearCombination S e).restrictScalars k ∘
        fun p : reduced m lev => freeBasis X b p.1) := by
      convert he.linearIndependent using 1
      funext p
      simp
    exact Subtype.ext (Submodule.disjoint_def.1 (Submodule.range_ker_disjoint hind) _ hmem z.2)
  let y : R → K := fun i => b i.1.2 • r i.1.1
  let W : R → ℕ := fun i => w ⬝ᵥ i.1.2 + (w i.1.1.1.2 + deg i.1.1.1.1)
  have hy : ∀ i : R, (y i : X →₀ S) = freeBasis X b (shift i.1) - b i.1.2 • g i.1.1 := fun i => by
    show b i.1.2 • (Finsupp.single i.1.1.1.1 (b (Pi.single i.1.1.1.2 1)) - g i.1.1) = _
    rw [smul_sub, Finsupp.smul_single, smul_eq_mul, h.mul_single _ _ fun v hv => i.2 v hv]
    simp
  have hW : ∀ j : R, W j = w ⬝ᵥ (shift j.1).2 + deg j.1.1.1.1 := fun j => by
    simp only [W, dotProduct_add, dotProduct_single_one]
    ring
  -- the terms of a multiple of a relation that are not reduced
  have key : ∀ (a : Fin m → ℕ) (i : Relation m lev) (j : R),
      (freeBasis X b).repr (b a • g i) (shift j.1) ≠ 0 → W j < w ⬝ᵥ a + (w i.1.2 + deg i.1.1) ∨
        W j = w ⬝ᵥ a + (w i.1.2 + deg i.1.1) ∧ lev j.1.1.1.1 ≤ i.1.2 ∧ a j.1.1.1.2 ≠ 0 :=
      fun a i j hij => by
    obtain ⟨c, ⟨hred, hc⟩, hac⟩ := h.exists_of_repr_smul_ne_zero (hg i) hij
    rw [hW]
    replace hc : w ⬝ᵥ c + deg j.1.1.1.1 < w i.1.2 + deg i.1.1 ∨
      w ⬝ᵥ c + deg j.1.1.1.1 = w i.1.2 + deg i.1.1 ∧ lev j.1.1.1.1 ≤ i.1.2 := hc
    rw [dotProduct_add w a c] at hac
    rcases hac with hac | hac
    · have hac' : w ⬝ᵥ (shift j.1).2 = w ⬝ᵥ a + w ⬝ᵥ c := by rw [hac, dotProduct_add]
      rcases hc with hc | ⟨hc, hl⟩
      · left
        omega
      · refine .inr ⟨by omega, hl, fun ha => ?_⟩
        have := congrFun hac j.1.1.1.2
        have h0 : c j.1.1.1.2 = 0 := hred _ j.1.1.2
        simp [ha, h0] at this
    · left
      omega
  have key' : ∀ i j : R, (freeBasis X b).repr (b i.1.2 • g i.1.1) (shift j.1) ≠ 0 → W j < W i :=
      fun i j hij => by
    rcases key _ _ _ hij with hlt | ⟨-, hl, hne⟩
    · exact hlt
    · exact absurd (i.2 _ (j.1.1.2.trans_le hl)) hne
  have h1 : ∀ i, τ (y i) i = 1 := fun i => by
    rw [hτapply, hy, map_sub, Finsupp.sub_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      sub_eq_self]
    by_contra hne
    exact lt_irrefl _ (key' _ _ hne)
  have h2 : ∀ i j, τ (y i) j ≠ 0 → j = i ∨ W j < W i := fun i j hij => by
    rw [hτapply, hy, map_sub, Finsupp.sub_apply, Module.Basis.repr_self] at hij
    by_cases hne : shift i.1 = shift j.1
    · exact .inl (Subtype.ext (shift_injOn i.2 j.2 hne)).symm
    · rw [Finsupp.single_eq_of_ne' hne, zero_sub, neg_ne_zero] at hij
      exact .inr (key' _ _ hij)
  refine ⟨r, linearIndependent_of_triangular (K := K) τ W h1 h2, ?_, fun i u hu => ?_⟩
  · refine eq_top_iff.2 fun z _ => ?_
    have := mem_span_of_triangular (K := K) τ W h1 h2 hτ (T := Set.univ) (fun _ _ _ _ => trivial)
      (z := z) fun _ _ => trivial
    rwa [Set.image_univ, Set.image_eq_range] at *
  · let T : Set R := {j | W j < w u + (w i.1.2 + deg i.1.1) ∨
      W j = w u + (w i.1.2 + deg i.1.1) ∧ (j.1.1.1.2 : ℕ) ≤ u}
    have hT : ∀ j ∈ T, ∀ j', W j' < W j → j' ∈ T := fun j hj j' hlt => by
      rcases hj with hj | ⟨hj, -⟩
      · exact .inl (hlt.trans hj)
      · exact .inl (hj ▸ hlt)
    have := mem_span_of_triangular (K := K) τ W h1 h2 hτ hT (z := b (Pi.single u 1) • r i)
      fun j hj => ?_
    · refine Submodule.span_mono ?_ this
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.1, ⟨j.2, hj⟩, rfl⟩
    · have hz : ((b (Pi.single u 1) • r i : K) : X →₀ S) =
          Finsupp.single i.1.1 (b (Pi.single u 1) * b (Pi.single i.1.2 1)) -
            b (Pi.single u 1) • g i := by
        show b (Pi.single u 1) • (Finsupp.single i.1.1 (b (Pi.single i.1.2 1)) - g i) = _
        rw [smul_sub, Finsupp.smul_single, smul_eq_mul]
      rw [hτapply, hz, map_sub, Finsupp.sub_apply] at hj
      by_cases hgj : (freeBasis X b).repr (b (Pi.single u 1) • g i) (shift j.1) = 0
      · rw [hgj, sub_zero, Finsupp.basis_repr] at hj
        obtain ⟨⟨⟨⟨ξ, v⟩, hv⟩, c⟩, hc⟩ := j
        obtain rfl : i.1.1 = ξ := by
          by_contra hne
          exact hj (by simp [Finsupp.single_eq_of_ne' hne])
        rw [Finsupp.single_eq_same] at hj
        have hcv := h.mul _ _ _ hj
        have hWc : W ⟨⟨⟨⟨i.1.1, v⟩, hv⟩, c⟩, hc⟩ = w ⬝ᵥ (c + Pi.single v 1) + deg i.1.1 := hW _
        have huv : w ⬝ᵥ (Pi.single u 1 + Pi.single i.1.2 1) = w u + w i.1.2 := by
          simp [dotProduct_add]
        rcases hcv with hcv | hcv
        · refine .inr ⟨by rw [hWc]; dsimp only at hcv; rw [hcv, huv, add_assoc], ?_⟩
          by_contra hlt
          replace hlt : u < v := not_le.1 hlt
          have h0 : c u = 0 := hc u hlt
          have := congrFun hcv u
          simp only [Pi.add_apply, h0, Pi.single_eq_of_ne hlt.ne, Pi.single_eq_same] at this
          omega
        · left
          dsimp only at hcv
          rw [hWc]
          omega
      · rcases key _ _ _ hgj with hlt | ⟨heq, -, hne⟩
        · left
          simpa using hlt
        · refine .inr ⟨by simpa using heq, ?_⟩
          by_contra hlt
          exact hne (Pi.single_eq_of_ne (fun h => hlt (by rw [h])) _)

omit h in
/-- The generators generate the module. -/
theorem IsStaggered.surjective : Function.Surjective (Finsupp.linearCombination S e) := fun y => by
  have hy : y ∈ Submodule.span k ((fun p : Σ _ : X, Fin m → ℕ => b p.2 • e p.1) '' reduced m lev) :=
    he.span_eq_top ▸ Submodule.mem_top
  refine LinearMap.mem_range.1 ((Submodule.span_le (p :=
    (LinearMap.range (Finsupp.linearCombination S e)).restrictScalars k)).2 ?_ hy)
  rintro _ ⟨p, -, rfl⟩
  exact ⟨Finsupp.single p.1 (b p.2), by simp⟩

omit h in
/-- Generators of level zero are free. -/
theorem IsStaggered.projective (hlev : ∀ ξ, lev ξ = 0) : Module.Projective S M := by
  refine Module.Projective.of_equiv (M := X →₀ S) (LinearEquiv.ofBijective
    (Finsupp.linearCombination S e)
    ⟨(injective_iff_map_eq_zero (G := X →₀ S) _).2 fun z hz => ?_, he.surjective⟩)
  have hind : LinearIndependent k ((Finsupp.linearCombination S e).restrictScalars k ∘
      fun p : reduced m lev => freeBasis X b p.1) := by
    convert he.linearIndependent using 1
    funext p
    simp
  refine Submodule.disjoint_def.1 (Submodule.range_ker_disjoint hind) _ ?_ hz
  rw [← Set.image_eq_range, Module.Basis.mem_span_image]
  exact fun p _ u hu => absurd hu (by simp [hlev])

end Staggered

/-- **Modules over an algebra with a basis of sorted monomials in `m` generators have projective
dimension at most `m`.** -/
theorem IsSortedBasis.hasProjectiveDimensionLT {k S : Type} [Field k] [Ring S] [Algebra k S]
    {w : Fin m → ℕ} {b : Module.Basis (Fin m → ℕ) k S} (h : IsSortedBasis w b) (M : Type)
    [AddCommGroup M] [Module S M] : HasProjectiveDimensionLT (ModuleCat.of S M) (m + 1) := by
  suffices H : ∀ (n : ℕ) (M X : Type) [AddCommGroup M] [Module k M] [Module S M]
      [IsScalarTower k S M] (e : X → M) (deg lev : X → ℕ), (∀ ξ, lev ξ ≤ n) →
        IsStaggered w b e deg lev → HasProjectiveDimensionLT (ModuleCat.of S M) (n + 1) by
    let := Module.compHom M (algebraMap k S)
    have : IsScalarTower k S M := IsScalarTower.of_compHom k S M
    exact H m M _ _ _ _ (fun _ => le_rfl) (h.isStaggered (Module.Basis.ofVectorSpace k M))
  intro n
  induction n with
  | zero =>
    intro M X _ _ _ _ e deg lev hlev he
    have := he.projective fun ξ => Nat.le_zero.1 (hlev ξ)
    infer_instance
  | succ n ih =>
    intro M X _ _ _ _ e deg lev hlev he
    obtain ⟨r, hr⟩ := he.exists_kernel h
    exact (LinearMap.shortExact_shortComplexKer he.surjective).hasProjectiveDimensionLT_X₃ (n + 1)
      (ih _ _ _ _ _ (fun j => by have := j.2.trans_le (hlev j.1.1); omega) hr) inferInstance

end FurtherProofs.QuiverAzumaya
