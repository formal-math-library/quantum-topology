/-
Cycles without annihilator in the quotient of a complex by translations.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The quotient of a complex by translations

Let a complex be free on the points of `ℤᵇ × W`, with a differential that commutes with the
translations of `ℤᵇ`.  Its quotient by them is free on `W`.  When the translations act
unipotently on the homology, a cycle that no polynomial in `U` makes a boundary gives one in the
quotient.

## Main definitions

* `FurtherNotions.PlusHomology.HasFreeCycle U δ`: some cycle has no multiple by a polynomial in `U` that is a
  boundary.

## Main results

* `FurtherNotions.PlusHomology.HasFreeCycle.of_translations`: the quotient.
-/

open Polynomial

namespace FurtherNotions.PlusHomology

/-- Some cycle of `δ` has no multiple by a non-zero polynomial in `U` that is a boundary. -/
def HasFreeCycle {M : Type*} [AddCommGroup M] (U δ : Module.End ℤ M) : Prop :=
  ∃ v, δ v = 0 ∧ ∀ f : ℤ[X], f ≠ 0 → aeval U f v ∉ LinearMap.range δ

section Quotient

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {U δ N : Module.End ℤ M}
  {U' δ' : Module.End ℤ M'} {q : M →ₗ[ℤ] M'}

/-- A polynomial in `U` passes to the quotient. -/
theorem map_aeval (hU : ∀ v, q (U v) = U' (q v)) (f : ℤ[X]) (v : M) :
    q (aeval U f v) = aeval U' f (q v) := by
  induction f using Polynomial.induction_on' generalizing v with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | monomial n a =>
    have hpow : ∀ (n : ℕ) v, q ((U ^ n) v) = (U' ^ n) (q v) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, hU]; rfl
    simp [aeval_monomial, hpow]

/-- **One translation**: `N` is injective, the quotient `q` is that by its image, and `N` acts
nilpotently on the homology. -/
theorem HasFreeCycle.of_quotient (h : HasFreeCycle U δ) (hq : Function.Surjective q)
    (hU : ∀ v, q (U v) = U' (q v)) (hδ : ∀ v, q (δ v) = δ' (q v)) (hδδ : ∀ v, δ (δ v) = 0)
    (hUδ : Commute U δ) (hNδ : Commute N δ) (hNU : Commute N U) (hN : Function.Injective N)
    (hker : ∀ v, q v = 0 → ∃ w, N w = v) {n : ℕ}
    (hn : ∀ v, δ v = 0 → (N ^ n) v ∈ LinearMap.range δ) : HasFreeCycle U' δ' := by
  by_contra hno
  have hδU : ∀ (g : ℤ[X]) v, δ (aeval U g v) = aeval U g (δ v) :=
    map_aeval fun v => (LinearMap.congr_fun hUδ.eq v).symm
  have hNU' : ∀ (g : ℤ[X]) k v, (N ^ k) (aeval U g v) = aeval U g ((N ^ k) v) := fun g k =>
    map_aeval (fun v => LinearMap.congr_fun (hNU.pow_left k).eq v) g
  have hNδ' : ∀ k v, (N ^ k) (δ v) = δ ((N ^ k) v) := fun k v =>
    LinearMap.congr_fun (hNδ.pow_left k).eq v
  have key : ∀ k v, δ v = 0 → ∃ f : ℤ[X], f ≠ 0 ∧ ∃ w, δ w = 0 ∧
      aeval U f v - (N ^ k) w ∈ LinearMap.range δ := by
    intro k v hv
    induction k with
    | zero => exact ⟨1, one_ne_zero, v, hv, by simp⟩
    | succ k ih =>
      obtain ⟨f, hf, w, hw, y, hy⟩ := ih
      obtain ⟨g, hg, u, hu⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ aeval U' g (q w) ∈ LinearMap.range δ' := by
        by_contra! h'
        exact hno ⟨q w, by rw [← hδ, hw, map_zero], h'⟩
      obtain ⟨u, rfl⟩ := hq u
      obtain ⟨w', hw'⟩ := hker (aeval U g w - δ u) (by rw [map_sub, map_aeval hU, hδ, hu, sub_self])
      refine ⟨g * f, mul_ne_zero hg hf, w', hN ?_, ?_⟩
      · rw [map_zero, ← pow_one N, hNδ', pow_one, hw', map_sub, hδU, hw, hδδ, map_zero, sub_zero]
      · refine ⟨(N ^ k) u + aeval U g y, ?_⟩
        rw [map_add, ← hNδ', hδU, hy, map_sub, ← hNU', map_mul, Module.End.mul_apply, pow_succ,
          Module.End.mul_apply, hw', map_sub]
        abel
  obtain ⟨v, hv, hfree⟩ := h
  obtain ⟨f, hf, w, hw, hmem⟩ := key n v hv
  exact hfree f hf (by simpa using add_mem hmem (hn w hw))

/-- An endomorphism `P` that acts nilpotently on the homology does so on that of the quotient. -/
theorem exists_pow_mem_range_of_quotient {P : Module.End ℤ M} {P' : Module.End ℤ M'}
    (hq : Function.Surjective q) (hδ : ∀ v, q (δ v) = δ' (q v)) (hδδ : ∀ v, δ (δ v) = 0)
    (hP : ∀ v, q (P v) = P' (q v)) (hPδ : Commute P δ) (hPN : Commute P N) (hNδ : Commute N δ)
    (hN : Function.Injective N) (hker : ∀ v, q v = 0 → ∃ w, N w = v) (hqN : ∀ v, q (N v) = 0)
    (h : ∃ n, ∀ v, δ v = 0 → (P ^ n) v ∈ LinearMap.range δ) :
    ∃ n, ∀ v, δ' v = 0 → (P' ^ n) v ∈ LinearMap.range δ' := by
  obtain ⟨n, hn⟩ := h
  have hpow : ∀ k v, q ((P ^ k) v) = (P' ^ k) (q v) := fun k v => by
    simpa using map_aeval hP (X ^ k) v
  refine ⟨n + n, fun v' hv' => ?_⟩
  obtain ⟨v, rfl⟩ := hq v'
  obtain ⟨w, hw⟩ := hker (δ v) (by rw [hδ, hv'])
  have hNδ' : ∀ v, N (δ v) = δ (N v) := LinearMap.congr_fun hNδ.eq
  obtain ⟨z, hz⟩ := hn w (hN (by rw [hNδ', hw, hδδ, map_zero]))
  obtain ⟨y, hy⟩ := hn ((P ^ n) v - N z) (by
    rw [map_sub, ← hNδ', hz, ← Module.End.mul_apply, ← (hPδ.pow_left n).eq, Module.End.mul_apply,
      ← hw, ← Module.End.mul_apply, (hPN.pow_left n).eq, Module.End.mul_apply, sub_self])
  exact ⟨q y, by rw [← hδ, hy, hpow, map_sub, hqN, sub_zero, hpow, pow_add, Module.End.mul_apply]⟩

end Quotient

section Translation

variable {B B' : Type*} {t : B → B}

/-- A map that raises a height moves every non-zero combination. -/
theorem injective_lmapDomain_sub_one {h : B → ℤ} (ht : ∀ p, h (t p) = h p + 1) :
    Function.Injective (Finsupp.lmapDomain ℤ ℤ t - 1 : Module.End ℤ (B →₀ ℤ)) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  obtain ⟨p, hp, hmin⟩ := v.support.exists_min_image h (Finsupp.support_nonempty_iff.2 hne)
  have hv' : Finsupp.mapDomain t v = v := sub_eq_zero.1 hv
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (hv'.symm ▸ hp))
  have := hmin p' hp'
  rw [ht] at this
  omega

/-- Where the points of a fibre of `r` are moved to each other, a combination that `r` sends to zero
is a difference of a combination and its translate. -/
theorem exists_lmapDomain_sub_one_eq {r : B → B'} (s : B' → B) (hs : ∀ p, r (s p) = p)
    (hr : ∀ p p', r p = r p' → ∃ k, t^[k] p = p' ∨ t^[k] p' = p) (v : B →₀ ℤ)
    (hv : Finsupp.lmapDomain ℤ ℤ r v = 0) :
    ∃ w, (Finsupp.lmapDomain ℤ ℤ t - 1 : Module.End ℤ (B →₀ ℤ)) w = v := by
  set T : Module.End ℤ (B →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ t - 1
  have hiter : ∀ (k : ℕ) p,
      Finsupp.single (t^[k] p) 1 - Finsupp.single p 1 ∈ LinearMap.range T := by
    intro k p
    induction k with
    | zero => simp
    | succ k ih =>
      have : T (Finsupp.single (t^[k] p) 1) = Finsupp.single (t^[k + 1] p) 1 -
          Finsupp.single (t^[k] p) 1 := by
        simp [T, Function.iterate_succ_apply']
      simpa [this] using add_mem (LinearMap.mem_range_self T (Finsupp.single (t^[k] p) 1)) ih
  have hfib : ∀ p p', r p = r p' →
      Finsupp.single p 1 - Finsupp.single p' 1 ∈ LinearMap.range T := fun p p' h => by
    obtain ⟨k, rfl | rfl⟩ := hr p p' h
    · simpa using neg_mem (hiter k p)
    · exact hiter k p'
  have hall : ∀ v : B →₀ ℤ,
      v - Finsupp.mapDomain s (Finsupp.mapDomain r v) ∈ LinearMap.range T := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, add_sub_add_comm]
      exact add_mem ha hb
    | single p n =>
      have := Submodule.smul_mem _ n (hfib p (s (r p)) (hs _).symm)
      simpa [smul_sub] using this
  have := hall v
  rwa [show Finsupp.mapDomain r v = 0 from hv, Finsupp.mapDomain_zero, sub_zero] at this

/-- The translation of `ℤᵇ × W` in the coordinate `i`. -/
def translate {b : ℕ} {W : Type*} (i : Fin b) (p : (Fin b → ℤ) × W) : (Fin b → ℤ) × W :=
  (p.1 + Pi.single i 1, p.2)

/-- A repeated translation. -/
theorem translate_iterate {b : ℕ} {W : Type*} (i : Fin b) (k : ℕ) (p : (Fin b → ℤ) × W) :
    (translate i)^[k] p = (p.1 + Pi.single i (k : ℤ), p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, translate, add_assoc, ← Pi.single_add]
    push_cast
    rfl

/-- **The quotient by the translations**: a complex on `ℤᵇ × W` that commutes with them, on whose
homology they act unipotently, gives its free cycles to its quotient on `W`. -/
theorem HasFreeCycle.of_translations {b : ℕ} {W : Type*} {u : W → W} {δ' : Module.End ℤ (W →₀ ℤ)}
    {δ : Module.End ℤ ((Fin b → ℤ) × W →₀ ℤ)}
    (h : HasFreeCycle (Finsupp.lmapDomain ℤ ℤ (Prod.map id u)) δ) (hδδ : ∀ v, δ (δ v) = 0)
    (hU : Commute (Finsupp.lmapDomain ℤ ℤ (Prod.map id u)) δ)
    (hT : ∀ i, Commute (Finsupp.lmapDomain ℤ ℤ (translate i)) δ)
    (hn : ∀ i, ∃ n, ∀ v, δ v = 0 →
      ((Finsupp.lmapDomain ℤ ℤ (translate i) - 1 : Module.End ℤ _) ^ n) v ∈ LinearMap.range δ)
    (hδ : ∀ v, Finsupp.lmapDomain ℤ ℤ Prod.snd (δ v) = δ' (Finsupp.lmapDomain ℤ ℤ Prod.snd v)) :
    HasFreeCycle (Finsupp.lmapDomain ℤ ℤ u) δ' := by
  have hcomp : ∀ {A B C : Type _} (f : A → B) (g : B → C) (v : A →₀ ℤ),
      Finsupp.lmapDomain ℤ ℤ g (Finsupp.lmapDomain ℤ ℤ f v) = Finsupp.lmapDomain ℤ ℤ (g ∘ f) v :=
    fun f g v => Finsupp.mapDomain_comp.symm
  induction b with
  | zero =>
    obtain ⟨v, hv, hfree⟩ := h
    refine ⟨Finsupp.lmapDomain ℤ ℤ Prod.snd v, by rw [← hδ, hv, map_zero], ?_⟩
    rintro f hf ⟨w, hw⟩
    refine hfree f hf ⟨Finsupp.lmapDomain ℤ ℤ (Prod.mk 0) w, ?_⟩
    refine Finsupp.mapDomain_injective (f := Prod.snd)
      (fun p p' h => Prod.ext (Subsingleton.elim _ _) h) ?_
    rw [← Finsupp.lmapDomain_apply ℤ ℤ, ← Finsupp.lmapDomain_apply ℤ ℤ, hδ, hcomp,
      map_aeval (U' := Finsupp.lmapDomain ℤ ℤ u) fun v => by rw [hcomp, hcomp]; rfl]
    exact (congrArg δ' Finsupp.mapDomain_id).trans hw
  | succ b ih =>
    let r : (Fin (b + 1) → ℤ) × W → (Fin b → ℤ) × W := fun p => (Fin.tail p.1, p.2)
    let s : (Fin b → ℤ) × W → (Fin (b + 1) → ℤ) × W := fun p => (Fin.cons 0 p.1, p.2)
    have hs : ∀ p, r (s p) = p := fun p => rfl
    have hr : ∀ p p', r p = r p' → ∃ k, (translate 0)^[k] p = p' ∨ (translate 0)^[k] p' = p := by
      have key : ∀ p p', r p = r p' → p.1 0 ≤ p'.1 0 → ∃ k, (translate 0)^[k] p = p' := by
        intro p p' h hle
        refine ⟨(p'.1 0 - p.1 0).toNat, ?_⟩
        rw [translate_iterate, Int.toNat_of_nonneg (by omega)]
        refine Prod.ext (funext fun j => ?_) (congrArg Prod.snd h :)
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simpa [r, Fin.tail] using congrFun (congrArg Prod.fst h) j
      intro p p' h
      rcases le_total (p.1 0) (p'.1 0) with hle | hle
      · exact (key p p' h hle).imp fun k => Or.inl
      · exact (key p' p h.symm hle).imp fun k => Or.inr
    let q := Finsupp.lmapDomain ℤ ℤ r
    let σ := Finsupp.lmapDomain ℤ ℤ s
    have hσ : ∀ v, q (σ v) = v := fun v => by
      rw [hcomp]
      exact Finsupp.mapDomain_id
    set N : Module.End ℤ ((Fin (b + 1) → ℤ) × W →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (translate 0) - 1
    have hqN : ∀ v, q (N v) = 0 := fun v => by
      rw [LinearMap.sub_apply, map_sub, hcomp]
      exact sub_eq_zero.2 (congrArg (fun f => Finsupp.mapDomain f v) (funext fun p =>
        Prod.ext (funext fun j => by simp [r, translate, Fin.tail]) rfl))
    have hker : ∀ v, q v = 0 → ∃ w, N w = v := exists_lmapDomain_sub_one_eq s hs hr
    have hN : Function.Injective N :=
      injective_lmapDomain_sub_one (h := fun p => p.1 0) fun p => by simp [translate]
    have hq : Function.Surjective q := fun v => ⟨σ v, hσ v⟩
    have hNδ : Commute N δ := (hT 0).sub_left (Commute.one_left δ)
    let δ₁ := q ∘ₗ δ ∘ₗ σ
    have hδ₁ : ∀ v, q (δ v) = δ₁ (q v) := fun v => by
      obtain ⟨w, hw⟩ := hker (v - σ (q v)) (by rw [map_sub, hσ, sub_self])
      have := congrArg (fun v => q (δ v)) hw
      simp only [map_sub] at this
      rw [← Module.End.mul_apply, ← hNδ.eq, Module.End.mul_apply, hqN] at this
      exact (sub_eq_zero.1 this.symm)
    have hcommute : ∀ {P : Module.End ℤ ((Fin (b + 1) → ℤ) × W →₀ ℤ)} {P'},
        (∀ v, q (P v) = P' (q v)) → Commute P δ → Commute P' δ₁ := fun {P P'} hP h =>
          LinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := hq v
      rw [Module.End.mul_apply, Module.End.mul_apply, ← hδ₁, ← hP, ← hP, ← hδ₁]
      exact congrArg q (LinearMap.congr_fun h.eq v)
    have hqU : ∀ v, q (Finsupp.lmapDomain ℤ ℤ (Prod.map id u) v) =
        Finsupp.lmapDomain ℤ ℤ (Prod.map id u) (q v) := fun v => by
      rw [hcomp, hcomp]
      rfl
    have hqT : ∀ (i : Fin b) v, q (Finsupp.lmapDomain ℤ ℤ (translate i.succ) v) =
        Finsupp.lmapDomain ℤ ℤ (translate i) (q v) := fun i v => by
      rw [hcomp, hcomp]
      exact congrArg (fun f => Finsupp.mapDomain f v) (funext fun p =>
        Prod.ext (funext fun j => by simp [r, translate, Fin.tail, Pi.single_apply]) rfl)
    have hmap : ∀ {f g : (Fin (b + 1) → ℤ) × W → (Fin (b + 1) → ℤ) × W}, f ∘ g = g ∘ f →
        Commute (Finsupp.lmapDomain ℤ ℤ f) (Finsupp.lmapDomain ℤ ℤ g) := fun {f g} h =>
      LinearMap.ext fun v => by rw [Module.End.mul_apply, Module.End.mul_apply, hcomp, hcomp, h]
    have hNT : ∀ i : Fin b, Commute (Finsupp.lmapDomain ℤ ℤ (translate i.succ) - 1) N := fun i =>
      ((hmap (f := translate i.succ) (g := translate 0) (funext fun p =>
        Prod.ext (add_right_comm _ _ _) rfl)).sub_right
        (Commute.one_right _)).sub_left (Commute.one_left _)
    have hNU : Commute N (Finsupp.lmapDomain ℤ ℤ (Prod.map id u)) :=
      (hmap (f := translate 0) (g := Prod.map id u) rfl).sub_left (Commute.one_left _)
    obtain ⟨n, hn₀⟩ := hn 0
    refine ih (δ := δ₁) (h.of_quotient hq hqU hδ₁ hδδ hU hNδ hNU hN hker hn₀) (fun v => ?_)
      (hcommute hqU hU) (fun i => hcommute (hqT i) (hT i.succ)) (fun i =>
        exists_pow_mem_range_of_quotient hq hδ₁ hδδ
          (fun v => (map_sub q _ _).trans (by rw [hqT]; rfl))
          ((hT i.succ).sub_left (Commute.one_left _)) (hNT i) hNδ hN hker hqN (hn i.succ))
      fun v => ?_
    · obtain ⟨v, rfl⟩ := hq v
      rw [← hδ₁, ← hδ₁, hδδ, map_zero]
    · obtain ⟨v, rfl⟩ := hq v
      rw [← hδ₁, hcomp, hcomp]
      exact hδ v

end Translation

end FurtherNotions.PlusHomology
