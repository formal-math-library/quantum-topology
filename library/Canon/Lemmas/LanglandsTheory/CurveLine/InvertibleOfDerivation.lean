import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PicardGroup

/-!
# Modules with a derivation on a Dedekind domain

Let `A` be a Dedekind domain over a field `k` of characteristic zero and `D` a derivation of `A`
that carries some element of every maximal ideal, finitely many excepted, out of it.  A
torsion-free module of generic rank one with an additive operator satisfying the Leibniz rule for
`D`, whose reduction at every maximal ideal is non-zero, is invertible: such a module has poles at
finitely many points only.  On a smooth affine curve it is a line bundle with connection.

## Main results

* `LanglandsTheory.invertible_of_derivation`
-/

open scoped nonZeroDivisors

namespace LanglandsTheory

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  {M : Type*} [AddCommGroup M] [Module A M] [Module.IsTorsionFree A M]

/-- At a non-zero maximal ideal there is an element dividing all elements of the ideal up to
elements outside it, and non-zero elements have finite order for it. -/
private theorem exists_uniformiser (p : Ideal A) [p.IsMaximal] (hp : p ≠ ⊥) :
    ∃ t ∈ p, t ≠ 0 ∧ (∀ x ∈ p, ∃ u, u ∉ p ∧ ∃ y, u * x = t * y) ∧
      ∀ c : A, c ≠ 0 → ∃ (j : ℕ) (u w : A), u ∉ p ∧ w ∉ p ∧ u * c = t ^ j * w := by
  have hne : p ≠ ⊤ := Ideal.IsMaximal.ne_top ‹_›
  obtain ⟨t, htp, ht2⟩ := SetLike.exists_of_lt (Ideal.pow_right_strictAnti p hp hne Nat.one_lt_two)
  simp only [pow_one] at htp
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem p).2 htp)
  have hJp : ¬ J ≤ p := fun h => ht2 <| by
    simp only [pow_two]
    exact Ideal.mul_mono_right h (hJ ▸ Ideal.mem_span_singleton_self t)
  obtain ⟨v, hvJ, hvp⟩ := SetLike.not_le_iff_exists.1 hJp
  have hdiv : ∀ x ∈ p, ∃ u, u ∉ p ∧ ∃ y, u * x = t * y := by
    intro x hx
    have h : x * v ∈ Ideal.span {t} := hJ ▸ Ideal.mul_mem_mul hx hvJ
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨v, hvp, y, by rw [mul_comm v x, ← hy, mul_comm]⟩
  refine ⟨t, htp, fun h => ht2 (h ▸ zero_mem _), hdiv, fun c hc => ?_⟩
  have hN : ∃ N, c ∉ p ^ N := by
    by_contra! h
    have hc' : c ∈ ⨅ n, p ^ n := Submodule.mem_iInf _ |>.2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain p hne] at hc'
    exact hc hc'
  obtain ⟨N, hN⟩ := hN
  clear hc
  induction N generalizing c with
  | zero => simp at hN
  | succ N ih =>
    by_cases hcp : c ∈ p
    · obtain ⟨u, hu, c', hc'⟩ := hdiv c hcp
      have hc'' : c' ∉ p ^ N := fun h => by
        have h1 : u * c ∈ p ^ (N + 1) := by
          rw [hc', pow_succ']
          exact Ideal.mul_mem_mul htp h
        exact (Ideal.IsMaximal.mul_mem_pow p h1).elim hu hN
      obtain ⟨j, u', w, hu', hw, h⟩ := ih c' hc''
      refine ⟨j + 1, u' * u, w, fun h => (Ideal.IsPrime.mem_or_mem ‹p.IsMaximal›.isPrime h).elim
        hu' hu, hw, ?_⟩
      rw [mul_assoc, hc', mul_left_comm, h]
      ring
    · exact ⟨0, 1, c, fun h => hne ((Ideal.eq_top_iff_one p).2 h), hcp, by simp⟩

/-- In a torsion-free module of generic rank one whose reduction at `p` is non-zero, an element
`m` is not infinitely divisible at `p`, and a power of the uniformiser carries every element to a
multiple of `m` up to an element outside `p`. -/
private theorem exists_pole_bound {m : M} (hrank : ∀ x : M, ∃ c d : A, c ≠ 0 ∧ c • x = d • m)
    (p : Ideal A) [p.IsMaximal]
    (hfibre : p • (⊤ : Submodule A M) ≠ ⊤) {t : A} (htp : t ∈ p) (ht0 : t ≠ 0)
    (hdiv : ∀ x ∈ p, ∃ u, u ∉ p ∧ ∃ y, u * x = t * y)
    (hord : ∀ c : A, c ≠ 0 → ∃ (j : ℕ) (u w : A), u ∉ p ∧ w ∉ p ∧ u * c = t ^ j * w) :
    ∃ E : ℕ, (¬ ∃ u, u ∉ p ∧ ∃ n : M, u • m = t ^ (E + 1) • n) ∧
      (E ≠ 0 → ∃ u, u ∉ p ∧ ∃ n : M, u • m = t ^ 1 • n) ∧
      ∀ x : M, ∃ s, s ∉ p ∧ ∃ a : A, (s * t ^ E) • x = a • m := by
  classical
  have hmul : ∀ {a b : A}, a ∉ p → b ∉ p → a * b ∉ p := fun ha hb h =>
    (Ideal.IsPrime.mem_or_mem ‹p.IsMaximal›.isPrime h).elim ha hb
  have hbound : ∃ E : ℕ, ¬ ∃ u, u ∉ p ∧ ∃ n : M, u • m = t ^ (E + 1) • n := by
    by_contra! h
    refine hfibre (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨c, d, hc, hx⟩ := hrank x
    obtain ⟨j, u, w, hu, hw, hj⟩ := hord c hc
    obtain ⟨u', hu', n, hn⟩ := h j
    have key : (u' * w) • x = t • ((u * d) • n) := by
      refine smul_right_injective M (pow_ne_zero j ht0) ?_
      calc t ^ j • (u' * w) • x = (u' * u) • (c • x) := by
            simp only [smul_smul]; congr 1; linear_combination (-u') * hj
        _ = (u * d) • (u' • m) := by rw [hx]; simp only [smul_smul]; congr 1; ring
        _ = t ^ j • t • ((u * d) • n) := by rw [hn]; simp only [smul_smul]; congr 1; ring
    obtain ⟨r, i, hi, hr⟩ := Ideal.IsMaximal.exists_inv ‹p.IsMaximal› (hmul hu' hw)
    have hxr : x = r • ((u' * w) • x) + i • x := by rw [smul_smul, ← add_smul, hr, one_smul]
    rw [hxr, key]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.smul_mem_smul htp Submodule.mem_top))
      (Submodule.smul_mem_smul hi Submodule.mem_top)
  refine ⟨Nat.find hbound, Nat.find_spec hbound, fun h => not_not.1
    (Nat.find_min hbound (Nat.pos_of_ne_zero h)), fun x => ?_⟩
  have hE := Nat.find_spec hbound
  generalize Nat.find hbound = E at hE ⊢
  obtain ⟨c, d, hc, hx⟩ := hrank x
  obtain ⟨j, u, w, hu, hw, hj⟩ := hord c hc
  have hj' : (t ^ j * w) • x = (u * d) • m := by rw [← hj, mul_smul, hx, smul_smul]
  clear hx hj hord hfibre hc
  induction j generalizing w u d with
  | zero => exact ⟨w, hw, t ^ E * (u * d), by
      rw [show w * t ^ E = t ^ E * (t ^ 0 * w) by ring, mul_smul, hj', smul_smul]⟩
  | succ j ih =>
    by_cases hd : u * d ∈ p
    · obtain ⟨v, hv, d', hd'⟩ := hdiv _ hd
      refine ih d' 1 (v * w) (fun h => ‹p.IsMaximal›.ne_top ((Ideal.eq_top_iff_one p).2 h))
        (hmul hv hw) (smul_right_injective M ht0 ?_)
      calc t • (t ^ j * (v * w)) • x = v • ((t ^ (j + 1) * w) • x) := by
            simp only [smul_smul]; congr 1; ring
        _ = t • (1 * d') • m := by rw [hj', smul_smul, smul_smul, hd', one_mul]
    · have hjE : j + 1 ≤ E := by
        by_contra! h
        refine hE ⟨u * d, hd, (t ^ (j - E) * w) • x, ?_⟩
        rw [← hj', smul_smul, ← mul_assoc, ← pow_add]
        congr 3
        omega
      refine ⟨w, hw, t ^ (E - (j + 1)) * (u * d), ?_⟩
      rw [mul_smul _ (u * d), ← hj', smul_smul]
      congr 1
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjE, mul_comm]

variable {k : Type*} [Field k] [CharZero k] [Algebra k A]

/-- At a prime where the derivation is non-vanishing and the connection has no pole with respect
to `m`, the element `m` is not divisible unless it is infinitely divisible. -/
private theorem divisible_succ (D : Derivation k A A) (nabla : M →+ M)
    (hleib : ∀ (a : A) (x : M), nabla (a • x) = D a • x + a • nabla x) {m : M} {a b : A}
    (hb : b • nabla m = a • m) (p : Ideal A) [p.IsMaximal] (hbp : b ∉ p) {t : A}
    (ht0 : t ≠ 0) (hDt : D t ∉ p) (e : ℕ)
    (h : ∃ u, u ∉ p ∧ ∃ n : M, u • m = t ^ (e + 1) • n) :
    ∃ u, u ∉ p ∧ ∃ n : M, u • m = t ^ (e + 1 + 1) • n := by
  have hmul : ∀ {a b : A}, a ∉ p → b ∉ p → a * b ∉ p := fun ha hb h =>
    (Ideal.IsPrime.mem_or_mem ‹p.IsMaximal›.isPrime h).elim ha hb
  obtain ⟨u, hu, n, hn⟩ := h
  have he : ((e + 1 : ℕ) : A) ∉ p := fun h => ‹p.IsMaximal›.ne_top <|
    Ideal.eq_top_of_isUnit_mem _ h (by
      rw [← map_natCast (algebraMap k A)]
      exact (Nat.cast_ne_zero.2 e.succ_ne_zero).isUnit.map _)
  let v := u * b * ((e + 1 : ℕ) : A) * D t
  have hv : v ∉ p := hmul (hmul (hmul hu hbp) he) hDt
  have hpow : D (t ^ (e + 1)) = ((e + 1 : ℕ) : A) * (t ^ e * D t) := by
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  have h1 := congrArg ((u * b) • ·) (congrArg nabla hn)
  simp only [hleib, hpow] at h1
  have h2 : (u * b) • (D u • m + u • nabla m) = (b * D u + u * a) • (u • m) := by
    rw [smul_add, smul_smul, smul_smul, smul_smul,
      show u * b * u = u * u * b by ring, mul_smul (u * u) b, hb, smul_smul, ← add_smul]
    congr 1
    ring
  rw [h2, hn] at h1
  refine ⟨v * u, hmul hv hu, (b * D u + u * a) • n - (u * b) • nabla n, ?_⟩
  rw [mul_smul, hn, smul_comm v, pow_succ _ (e + 1), mul_smul (t ^ (e + 1)) t]
  refine congrArg ((t ^ (e + 1)) • ·) (smul_right_injective M (pow_ne_zero e ht0) ?_)
  dsimp only
  have h3 : t ^ e • v • n = (b * D u + u * a) • t ^ (e + 1) • n -
      (u * b) • t ^ (e + 1) • nabla n := by
    rw [eq_sub_iff_add_eq, h1, smul_add]
    congr 1
    simp only [smul_smul, v]
    congr 1
    ring
  rw [h3, smul_sub, smul_sub, pow_succ]
  simp only [smul_smul]
  congr 2 <;> ring

/-- A non-zero ideal of a Dedekind domain is an invertible module. -/
private theorem invertible_ideal {I : Ideal A} (hI : I ≠ ⊥) : Module.Invertible A I := by
  let K := FractionRing A
  let J : FractionalIdeal A⁰ K := I
  have hJ : J ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 hI
  let U : (Submodule A K)ˣ :=
    ⟨J, (J⁻¹ : FractionalIdeal A⁰ K),
      by rw [← FractionalIdeal.coe_mul, mul_inv_cancel₀ hJ, FractionalIdeal.coe_one],
      by rw [← FractionalIdeal.coe_mul, inv_mul_cancel₀ hJ, FractionalIdeal.coe_one]⟩
  have hU : (U : Submodule A K) = Submodule.map (Algebra.linearMap A K) I := rfl
  have : Module.Invertible A (U : Submodule A K) :=
    Module.Invertible.left (Submodule.tensorInvEquiv U)
  exact .congr ((LinearEquiv.ofEq _ _ hU).trans
    (Submodule.equivMapOfInjective (Algebra.linearMap A K) (IsFractionRing.injective A K) I).symm)

/-- **A torsion-free module of generic rank one with a derivation and non-zero fibres is a line
bundle.**  On a Dedekind domain over a field of characteristic zero, with a derivation `D` that is
non-vanishing at all but finitely many maximal ideals, such a module is invertible as soon as an
additive operator on it satisfies the Leibniz rule for `D`. -/
theorem invertible_of_derivation (hA : ¬ IsField A) (D : Derivation k A A)
    (hD : {p : MaximalSpectrum A | ∀ t ∈ p.asIdeal, D t ∈ p.asIdeal}.Finite)
    (nabla : M →+ M) (hleib : ∀ (a : A) (x : M), nabla (a • x) = D a • x + a • nabla x)
    (hrank : ∀ m x : M, m ≠ 0 → ∃ c d : A, c ≠ 0 ∧ c • x = d • m)
    (hfibre : ∀ p : Ideal A, p.IsMaximal → p • (⊤ : Submodule A M) ≠ ⊤) :
    Module.Invertible A M := by
  classical
  obtain ⟨q, hq⟩ := Ideal.exists_maximal A
  have : Nontrivial M := by
    refine not_subsingleton_iff_nontrivial.1 fun hsub => hfibre q hq (Subsingleton.elim _ _)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨b, a, hb0, hb⟩ := hrank m (nabla m) hm
  have hp0 : ∀ p : MaximalSpectrum A, p.asIdeal ≠ ⊥ := fun p =>
    Ring.ne_bot_of_isMaximal_of_not_isField p.isMaximal hA
  choose t htp ht0 hdiv hord using fun p : MaximalSpectrum A =>
    exists_uniformiser p.asIdeal (hp0 p)
  choose E hE hone hclear using fun p : MaximalSpectrum A =>
    exists_pole_bound (fun x => hrank m x hm) p.asIdeal (hfibre _ p.isMaximal) (htp p) (ht0 p)
      (hdiv p) (hord p)
  have hfin : {p : MaximalSpectrum A | E p ≠ 0}.Finite := by
    have hbfin : {p : MaximalSpectrum A | b ∈ p.asIdeal}.Finite := by
      have h := Ideal.finite_factors (I := Ideal.span {b})
        (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
      refine Set.Finite.of_finite_image (f := fun p : MaximalSpectrum A =>
        (⟨p.asIdeal, p.isMaximal.isPrime, hp0 p⟩ : IsDedekindDomain.HeightOneSpectrum A))
        (h.subset ?_) fun p _ p' _ e => MaximalSpectrum.ext (congrArg (·.asIdeal) e)
      rintro _ ⟨p, hp, rfl⟩
      exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)
    refine (hbfin.union hD).subset fun p hp => ?_
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall] at hgood
    obtain ⟨hbp, x, hxp, hDx⟩ := hgood
    have hDt : D (t p) ∉ p.asIdeal := fun hDt => by
      obtain ⟨u, hu, y, hy⟩ := hdiv p x hxp
      have h := congrArg D hy
      rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      refine (p.isMaximal.isPrime.mem_or_mem (?_ : u * D x ∈ p.asIdeal)).elim hu hDx
      rw [← eq_sub_iff_add_eq] at h
      rw [h]
      exact sub_mem (add_mem (Ideal.mul_mem_right _ _ (htp p)) (Ideal.mul_mem_left _ _ hDt))
        (Ideal.mul_mem_right _ _ hxp)
    have hall : ∀ e, ∃ u, u ∉ p.asIdeal ∧ ∃ n : M, u • m = t p ^ (e + 1) • n := fun e => by
      induction e with
      | zero => exact hone p hp
      | succ e ih => exact divisible_succ D nabla hleib hb p.asIdeal hbp (ht0 p) hDt e ih
    exact hE p (hall (E p))
  let g : A := ∏ p ∈ hfin.toFinset, t p ^ E p
  have hg : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (ht0 p)
  have hgen : ∀ x : M, ∃ c : A, g • x = c • m := by
    intro x
    let I : Ideal A := (Submodule.span A {m}).comap (LinearMap.toSpanSingleton A M (g • x))
    have hI : I = ⊤ := by
      by_contra hI
      obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
      obtain ⟨s, hs, c, hc⟩ := hclear ⟨p, hp⟩ x
      obtain ⟨r, hr⟩ : t ⟨p, hp⟩ ^ E ⟨p, hp⟩ ∣ g := by
        by_cases h : E ⟨p, hp⟩ = 0
        · simp [h]
        · exact Finset.dvd_prod_of_mem (fun p => t p ^ E p) (hfin.mem_toFinset.2 h)
      refine hs (hIp ?_)
      change s • g • x ∈ Submodule.span A {m}
      rw [hr, smul_smul, show s * (t ⟨p, hp⟩ ^ E ⟨p, hp⟩ * r) =
        r * (s * t ⟨p, hp⟩ ^ E ⟨p, hp⟩) by ring, mul_smul r, hc, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m)
    have h1 : (1 : A) • g • x ∈ Submodule.span A {m} := (Ideal.eq_top_iff_one I).1 hI
    rw [one_smul, Submodule.mem_span_singleton] at h1
    exact h1.imp fun c hc => hc.symm
  choose ψ hψ using hgen
  have hinj := smul_left_injective A hm
  let f : M →ₗ[A] A :=
    { toFun := ψ
      map_add' := fun x y => hinj (by simp only [← hψ, add_smul, smul_add])
      map_smul' := fun r x => hinj <| by
        simp only [← hψ, RingHom.id_apply, smul_eq_mul, mul_smul, smul_comm g] }
  have hf : Function.Injective f := fun x y h => smul_right_injective M hg <| by
    simp only [hψ]
    exact congrArg (· • m) h
  have : Module.Invertible A (LinearMap.range f) := invertible_ideal fun h => by
    have hfm : f m = 0 := by simpa using (h ▸ LinearMap.mem_range_self f m : f m ∈ (⊥ : Ideal A))
    exact hg (smul_left_injective A hm ((hψ m).trans (by
      rw [show ψ m = 0 from hfm])))
  exact .congr (LinearEquiv.ofInjective f hf).symm

end LanglandsTheory
