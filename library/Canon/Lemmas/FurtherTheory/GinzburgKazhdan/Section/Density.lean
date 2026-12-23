/-
The conjugates of a Kostant section are dense in the zeros of every invariant function.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Eigenvectors
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Submersion
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal

/-!
# Density of the conjugates of the slice

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group and
let `δ` be an invariant polynomial function other than zero.  A polynomial function that vanishes
at the conjugates of the points `e + s`, `⁅f, s⁆ = 0`, that are zeros of `δ`, vanishes at all zeros
of `δ`.

A prime factor of `δ` is constant along exponentials, since a factor of a constant polynomial is
constant; so it has a zero on the slice.  There the map from products of exponentials times the
slice to the Lie algebra has an invertible differential, and so the factor divides the function.

## Main results

* `FurtherTheory.KostantSection.apply_eq_zero_of_forall_slice`: the density.
-/

noncomputable section

open HopfAlgebra Module WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Exponential

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  {Γ : Type*} [Group Γ] {ρ : Representation k Γ L}

omit [CharZero k] in
/-- The exponential of zero. -/
theorem expAd_zero : expAd (k := k) (0 : L) = 1 := by
  rw [expAd_eq_sum (N := 1) (by simp)]
  simp

omit [CharZero k] in
/-- The exponential series of a multiple of a vector. -/
theorem sum_smul_ad_pow_eq_expAd {x : L} {N : ℕ} (hN : LieAlgebra.ad k L x ^ N = 0) (t : k) :
    ∑ n ∈ Finset.range N, ((n.factorial : k)⁻¹ * t ^ n) • LieAlgebra.ad k L x ^ n =
      expAd (k := k) (t • x) := by
  rw [expAd_eq_sum (N := N) (by rw [map_smul, smul_pow, hN, smul_zero])]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_pow, smul_smul]

omit [CharZero k] in
/-- An action with exponentials contains those of the multiples of an eigenvector. -/
theorem exists_eq_expAd_smul (hexp : LieAlgebra.HasExponentials ρ) {h x : L} {a : k} (ha : a ≠ 0)
    (hx : ⁅h, x⁆ = a • x) (t : k) : ∃ g, ρ g = expAd (k := k) (t • x) := by
  obtain ⟨N, hN, hg⟩ := hexp h x a ha hx
  obtain ⟨g, hg⟩ := hg t
  exact ⟨g, by rw [hg, sum_smul_ad_pow_eq_expAd hN]⟩

omit [CharZero k] in
/-- The exponential to second order. -/
theorem exists_expAd_smul_add_smul_eq {x : L} (hx : IsNilpotent (LieAlgebra.ad k L x)) (v n : L) :
    ∃ ψ : k → L, IsPolynomialMap k ψ ∧ ∀ t : k,
      expAd (k := k) (t • x) (v + t • n) = v + t • (n + ⁅x, v⁆) + t ^ 2 • ψ t := by
  let A := LieAlgebra.ad k L x
  refine ⟨fun t ↦ ⁅x, n⁆ + ∑ m ∈ Finset.range (finrank k L), (((2 + m).factorial : k)⁻¹) •
    (t ^ m • (A ^ (2 + m)) (v + t • n)), ?_, fun t ↦ ?_⟩
  · refine (isPolynomialMap_const _).add (IsPolynomialMap.sum _ fun m _ ↦ IsPolynomialMap.smul _ ?_)
    have h1 : IsPolynomialMap k fun t : k ↦ t ^ m := fun l ↦ by
      have h2 : (fun t : k ↦ l (t ^ m)) = (fun t ↦ t) ^ m * fun _ ↦ l 1 := funext fun t ↦ by
        rw [Pi.mul_apply, Pi.pow_apply, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      have h3 : (fun t : k ↦ t) ∈ polynomialFunctions k k :=
        isPolynomialMap_id (k := k) (LinearMap.id : Dual k k)
      rw [h2]
      exact mul_mem (pow_mem h3 m) (algebraMap_mem (polynomialFunctions k k) (l 1))
    exact h1.bilinear (LinearMap.lsmul k L) ((isPolynomialMap_linear (A ^ (2 + m))).comp
      ((isPolynomialMap_const v).add (isPolynomialMap_linear (LinearMap.toSpanSingleton k L n))))
  · have h2 : LieAlgebra.ad k L (t • x) ^ (2 + finrank k L) = 0 := by
      rw [map_smul, smul_pow, pow_add (LieAlgebra.ad k L x), ad_pow_finrank_eq_zero hx, mul_zero,
        smul_zero]
    have h3 : (∑ n ∈ Finset.range 2, ((n.factorial : k)⁻¹ • LieAlgebra.ad k L (t • x) ^ n))
        (v + t • n) = v + t • n + t • ⁅x, v⁆ + t ^ 2 • ⁅x, n⁆ := by
      simp [Finset.sum_range_succ, smul_smul, pow_two, add_assoc]
    rw [expAd_eq_sum h2, Finset.sum_range_add, LinearMap.add_apply, h3, LinearMap.sum_apply,
      smul_add (t ^ 2), Finset.smul_sum, smul_add t, ← add_assoc, ← add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, pow_add, smul_comm (t ^ 2),
      smul_smul (t ^ 2)]

omit [CharZero k] in
/-- A factor of an invariant function is constant along exponentials. -/
theorem apply_expAd_smul_eq [Infinite k] (hexp : LieAlgebra.HasExponentials ρ) {p q δ : L → k}
    (hp : p ∈ polynomialFunctions k L) (hq : q ∈ polynomialFunctions k L)
    (hpq : ∀ v, p v * q v = δ v) (hδ : δ ∈ ρ.polynomialInvariantFunctions) {w : L} (hw : δ w ≠ 0)
    {h x : L} {a : k} (ha : a ≠ 0) (hx : ⁅h, x⁆ = a • x) (t : k) (v : L) :
    p (expAd (k := k) (t • x) v) = p v := by
  refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero (k := k)
    (f := fun v ↦ p (expAd (k := k) (t • x) v) - p v) (g := δ) ?_ hδ.1 (fun v ↦ ?_) hw v)
  · exact sub_mem (((isPolynomialMap_linear (expAd (k := k) (t • x)))).comp_mem hp) hp
  by_cases hv : δ v = 0
  · rw [hv, mul_zero]
  have hmap : IsPolynomialMap k fun t : k ↦ expAd (k := k) (t • x) v :=
    isPolynomialMap_expAd (isPolynomialMap_linear (LinearMap.toSpanSingleton k L x))
      (isPolynomialMap_const v)
  obtain ⟨P, hP⟩ := exists_polynomial_eval_eq (hmap.comp_mem hp)
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_eq (hmap.comp_mem hq)
  have hPQ : P * Q = Polynomial.C (δ v) := Polynomial.funext fun t ↦ by
    obtain ⟨g, hg⟩ := exists_eq_expAd_smul hexp ha hx t
    rw [Polynomial.eval_mul, ← hP, ← hQ, hpq, ← hg, hδ.2, Polynomial.eval_C]
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (isUnit_of_mul_isUnit_left
    (hPQ ▸ Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hv)))
  have h1 : ∀ t, p (expAd (k := k) (t • x) v) = c := fun t ↦ by
    rw [hP, ← hc, Polynomial.eval_C]
  have h2 := h1 0
  rw [zero_smul, expAd_zero, Module.End.one_apply] at h2
  rw [h1, h2, sub_self, zero_mul]

/-- The elements of a group that fix a function on a representation. -/
def functionStabilizer (ρ : Representation k Γ L) (p : L → k) : Subgroup Γ where
  carrier := {g | ∀ v, p (ρ g v) = p v}
  one_mem' v := by rw [map_one, Module.End.one_apply]
  mul_mem' {g g'} hg hg' v := by rw [map_mul, Module.End.mul_apply, hg, hg']
  inv_mem' {g} hg v := by
    rw [← hg (ρ g⁻¹ v), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

/-- The product of the exponentials of multiples of given vectors, along a list, applied to a
vector that depends on the multiples. -/
def expProduct {β : Type*} (x : β → L) (v : (β → k) → L) (l : List β) (c : β → k) : L :=
  l.foldr (fun w u ↦ expAd (k := k) (c w • x w) u) (v c)

omit [CharZero k] in
/-- Only one factor counts on a coordinate axis. -/
theorem expProduct_single {β : Type*} [DecidableEq β] (x : β → L) (v : (β → k) → L) {l : List β}
    (hl : l.Nodup) (w : β) (t : k) : expProduct x v l (Pi.single w t) =
      if w ∈ l then expAd (k := k) (t • x w) (v (Pi.single w t)) else v (Pi.single w t) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hu, hl⟩ := List.nodup_cons.1 hl
    rw [expProduct, List.foldr_cons, ← expProduct, ih hl]
    by_cases hw : w = u
    · subst hw
      simp [hu]
    · simp [hw, Ne.symm hw, expAd_zero]

/-- **The conjugates of the slice near a point.**  A polynomial map whose values are conjugates of
points of the slice carries the coordinate vectors to a basis at a given point of the slice. -/
theorem exists_submersion (hexp : LieAlgebra.HasExponentials ρ) (htop : eigenvectorSpan k L = ⊤)
    {h e f : L} (t : IsSl2Triple h e f) {s₀ : L} (hs₀ : ⁅f, s₀⁆ = 0) :
    ∃ (N : ℕ) (B : Basis (Fin N) k L) (F : (Fin N → k) → L),
      IsPolynomialMap k F ∧ F 0 = e + s₀ ∧ (∀ c, ∃ g s, ⁅f, s⁆ = 0 ∧ F c = ρ g (e + s)) ∧
        ∀ w, ∃ ψ : k → L, IsPolynomialMap k ψ ∧
          ∀ t, F (Pi.single w t) = F 0 + t • B w + t ^ 2 • ψ t := by
  let E : Set L := {x | ∃ (h : L) (a : k), a ≠ 0 ∧ ⁅h, x⁆ = a • x}
  let S : Set L := {w | ∃ x ∈ E, ∃ n, ⁅f, n⁆ = 0 ∧ w = n + ⁅x, e + s₀⁆}
  have hE : (0 : L) ∈ E := ⟨0, 1, one_ne_zero, by simp⟩
  have hS : ⊤ ≤ Submodule.span k S := fun y _ ↦ by
    obtain ⟨n, x, hn, rfl⟩ := GinzburgKazhdan.exists_add_lie_lie k t hs₀ y
    refine add_mem (Submodule.subset_span ⟨0, hE, n, hn, by simp⟩) ?_
    rw [← lie_skew]
    refine neg_mem ?_
    have h1 : ⁅f, x⁆ ∈ eigenvectorSpan k L := htop.symm ▸ Submodule.mem_top
    generalize ⁅f, x⁆ = x at h1
    induction h1 using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, 0, lie_zero f, by simp⟩
    | zero => simp
    | add x y _ _ hx hy => exact add_lie x y (e + s₀) ▸ add_mem hx hy
    | smul a x _ hx => exact smul_lie a x (e + s₀) ▸ Submodule.smul_mem _ a hx
  obtain ⟨N, B, hB⟩ : ∃ (N : ℕ) (B : Basis (Fin N) k L), ∀ i, B i ∈ S := by
    have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan hS)
    refine ⟨_, (Basis.ofSpan hS).reindex (Fintype.equivFin _), fun i ↦ ?_⟩
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hS ⟨_, rfl⟩
  choose x hx n hn hBn using hB
  let v : (Fin N → k) → L := fun c ↦ e + s₀ + ∑ w, c w • n w
  have hline : ∀ (x : Fin N → L) w, IsPolynomialMap k fun c : Fin N → k ↦ c w • x w := fun x w ↦
    isPolynomialMap_linear ((LinearMap.proj w : (Fin N → k) →ₗ[k] k).smulRight (x w))
  have hv : IsPolynomialMap k v :=
    (isPolynomialMap_const _).add (IsPolynomialMap.sum _ fun w _ ↦ hline n w)
  have hpoly : ∀ l : List (Fin N), IsPolynomialMap k (expProduct x v l) := fun l ↦ by
    induction l with
    | nil => exact hv
    | cons w l ih => exact isPolynomialMap_expAd (hline x w) ih
  have hconj : ∀ (l : List (Fin N)) c, ∃ g, expProduct x v l c = ρ g (v c) := fun l c ↦ by
    induction l with
    | nil => exact ⟨1, by rw [map_one]; rfl⟩
    | cons w l ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨h, a, ha, hx⟩ := hx w
      obtain ⟨g', hg'⟩ := exists_eq_expAd_smul hexp ha hx (c w)
      exact ⟨g' * g, by rw [map_mul, Module.End.mul_apply, ← hg, hg']; rfl⟩
  have hsingle : ∀ w t, expProduct x v (List.finRange N) (Pi.single w t) =
      expAd (k := k) (t • x w) (e + s₀ + t • n w) := fun w t ↦ by
    rw [expProduct_single x v (List.nodup_finRange N), if_pos (List.mem_finRange w)]
    simp [v, Pi.single_apply]
  have hzero : ∀ l : List (Fin N), expProduct x v l 0 = e + s₀ := fun l ↦ by
    induction l with
    | nil => simp [expProduct, v]
    | cons w l ih => rw [expProduct, List.foldr_cons, ← expProduct, ih]; simp [expAd_zero]
  refine ⟨N, B, expProduct x v (List.finRange N), hpoly _, hzero _, fun c ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hconj (List.finRange N) c
    refine ⟨g, s₀ + ∑ w, c w • n w, ?_, by rw [hg, ← add_assoc]⟩
    rw [lie_add, hs₀, lie_sum, zero_add]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [lie_smul, hn, smul_zero]
  · obtain ⟨h, a, ha, hx⟩ := hx w
    obtain ⟨m, hm, -⟩ := hexp h (x w) a ha hx
    obtain ⟨ψ, hψ, h1⟩ := exists_expAd_smul_add_smul_eq ⟨m, hm⟩ (e + s₀) (n w)
    exact ⟨ψ, hψ, fun t ↦ by rw [hsingle, h1, hzero, hBn]⟩

end Exponential

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation k (AddMonoidAlgebra k X)} {e f : PointDerivation k H}

/-- **A prime factor of an invariant function has a zero on the slice.** -/
theorem IsPrincipalFrame.exists_slice_eq_zero (hF : IsPrincipalFrame F b y e)
    (t : IsSl2Triple (PointDerivation.map φ y) e f)
    {p : polynomialFunctions k (PointDerivation k H)} (hp : Prime p)
    {q δ : PointDerivation k H → k} (hq : q ∈ polynomialFunctions k (PointDerivation k H))
    (hpq : ∀ v, p.1 v * q v = δ v)
    (hδ : δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    {w : PointDerivation k H} (hw : δ w ≠ 0) : ∃ s, ⁅f, s⁆ = 0 ∧ p.1 (e + s) = 0 := by
  have hexp := hasExponentials_adjointRepresentation (k := k) (H := H)
  let Γ := functionStabilizer (lieAdjointRepresentation k H) p.1
  let ρ : Representation k Γ (PointDerivation k H) :=
    (lieAdjointRepresentation k H).comp Γ.subtype
  have hexp' : LieAlgebra.HasExponentials ρ := by
    intro h x a ha hx
    obtain ⟨N, hN, hg⟩ := hexp h x a ha hx
    refine ⟨N, hN, fun t ↦ ?_⟩
    obtain ⟨g, hg⟩ := hg t
    refine ⟨⟨g, fun v ↦ ?_⟩, hg⟩
    rw [hg, sum_smul_ad_pow_eq_expAd hN]
    exact apply_expAd_smul_eq hexp p.2 hq hpq hδ hw ha hx t v
  by_contra! hne
  have hconst : ∀ s, ⁅f, s⁆ = 0 → p.1 (e + s) = p.1 e := fun s hs ↦ by
    have hline : IsPolynomialMap k fun t : k ↦ e + t • s :=
      (isPolynomialMap_const e).add (isPolynomialMap_linear (LinearMap.toSpanSingleton k _ s))
    obtain ⟨P, hP⟩ := exists_polynomial_eval_eq (hline.comp_mem p.2)
    have hdeg : P.degree = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P h
      exact hne (t • s) (by rw [lie_smul, hs, smul_zero]) ((hP t).trans ht)
    have h0 := hP 0
    have h1 := hP 1
    rw [Polynomial.eq_C_of_degree_eq_zero hdeg, Polynomial.eval_C] at h0 h1
    rw [zero_smul, add_zero] at h0
    rw [one_smul] at h1
    rw [h1, h0]
  obtain ⟨σ, -, hσ⟩ := exists_retraction hF.iSup_weightPiece_eq_top t hexp'
  have hpinv : p.1 ∈ ρ.polynomialInvariantFunctions := ⟨p.2, fun g v ↦ g.2 v⟩
  have hzero : p.1 - (algebraMap k _ (p.1 e)) = 0 :=
    F.isRootSpanned.eq_zero_of_forall_eq_zero hexp' (sub_mem hpinv (algebraMap_mem _ _)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨h0, g, -, hg⟩ := hσ (PointDerivation.map φ x)
        (weightPiece_le_lowerPart _ le_rfl (map_mem_weightPiece_zero x))
      have h1 := hF.apply_e_add_map t hexp' hpinv x
      have h2 := hpinv.2 g (e + PointDerivation.map φ x)
      rw [hg, hconst _ h0, h1] at h2
      exact sub_eq_zero.2 h2.symm)
  have hc : p.1 e ≠ 0 := by simpa using hne 0 (lie_zero f)
  refine hp.not_isUnit ?_
  rw [show p = algebraMap k _ (p.1 e) from Subtype.ext (sub_eq_zero.1 hzero)]
  exact (isUnit_iff_ne_zero.2 hc).map (algebraMap k _)

variable [ConnectedSpace (PrimeSpectrum H)] [LieAlgebra.IsKilling k (PointDerivation k H)]
  {h : PointDerivation k H}

/-- **Density of the conjugates of the slice.** A polynomial function that vanishes at the
conjugates of the zeros of an invariant function on the slice vanishes at all its zeros. -/
theorem apply_eq_zero_of_forall_slice (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H)) {δ a : PointDerivation k H → k}
    (hδ : δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions) (hδ0 : δ ≠ 0)
    (ha : a ∈ polynomialFunctions k (PointDerivation k H))
    (H0 : ∀ g s, ⁅f, s⁆ = 0 → δ (e + s) = 0 → a (lieAdjointRepresentation k H g (e + s)) = 0)
    {y : PointDerivation k H} (hy : δ y = 0) : a y = 0 := by
  obtain ⟨X, _, _, _, φ, ι, _, R, _, F, b, z, rfl, hF⟩ := exists_isPrincipalFrame t he
  have hexp := hasExponentials_adjointRepresentation (k := k) (H := H)
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hδ0
  have := (finBasis k (PointDerivation k H)).polynomialFunctionEquiv.toMulEquiv
    |>.uniqueFactorizationMonoid inferInstance
  obtain ⟨P, hP, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors
    (⟨δ, hδ.1⟩ : polynomialFunctions k (PointDerivation k H)) (by
      exact fun h ↦ hδ0 (congrArg Subtype.val h))
  let ev : polynomialFunctions k (PointDerivation k H) →ₐ[k] k :=
    (Pi.evalAlgHom k (fun _ ↦ k) y).comp (polynomialFunctions k _).val
  have hPy : ev P.prod = 0 := by
    have h1 : ev P.prod * ev u = 0 := by rw [← map_mul, hu]; exact hy
    exact (mul_eq_zero.1 h1).resolve_right (u.isUnit.map ev).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hPy
  obtain ⟨p, hpP, hpy⟩ := hPy
  obtain ⟨q, hq⟩ := Multiset.dvd_prod hpP
  have hpq : ∀ v, p.1 v * (q * u).1 v = δ v := fun v ↦ by
    rw [hq, mul_assoc] at hu
    exact congrFun (congrArg Subtype.val hu) v
  obtain ⟨s₀, hs₀, h₀⟩ := hF.exists_slice_eq_zero t (hP p hpP) (q * u).2 hpq hδ hw
  obtain ⟨N, B, M, hM, hM0, hMc, hM1⟩ := exists_submersion hexp (eigenvectorSpan_eq_top F) t hs₀
  obtain ⟨r, hr⟩ := dvd_of_isPolynomialMap B hM hM1 (a := ⟨a, ha⟩) (hP p hpP) (hM0 ▸ h₀)
    fun c hc ↦ by
      obtain ⟨g, s, hs, h1⟩ := hMc c
      have h2 : δ (M c) = 0 := by rw [← hpq, hc, zero_mul]
      rw [h1] at h2 ⊢
      exact H0 g s hs (by rwa [hδ.2] at h2)
  have h3 : a y = p.1 y * r.1 y := congrFun (congrArg Subtype.val hr) y
  rw [h3, show p.1 y = 0 from hpy, zero_mul]

end FurtherTheory.KostantSection
