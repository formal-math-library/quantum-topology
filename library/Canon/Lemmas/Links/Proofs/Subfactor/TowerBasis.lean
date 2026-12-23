import Canon.Lemmas.SharedLemmasB.PimsnerPopaBasis
import Canon.Lemmas.Subfactor.JonesTowerOnSpace
import Canon.Lemmas.Subfactor.TowerRelativeCommutantIso

/-!
# Dual bases of the levels of a Jones tower and Pimsner–Popa bases

In a Jones tower `T 0 ⊆ T 1 ⊆ ⋯` with Jones projections `e`, the predicate
`Subfactor.Tower.IsBasisPairAt` says that two families `a`, `b` in `T (i + 1)` are dual bases over
`T i`: `∑ k, a k * e (i + 1) * b k = 1`. For factors `N ⊆ M` of type II₁ of finite index the
predicate `Subfactor.IsPimsnerPopaBasis` says that one family `b` in `M` is a basis over `N`:
`x = ∑ k, b k * E (star (b k) * x)` for every `x` in `M`.

Every two successive levels of a Jones tower are a copy of such an inclusion `N ⊆ M`. Across this
copy a pair `a`, `b` of families consists of dual bases exactly when `x = ∑ k, a k * E (b k * x)`
for every `x` in `M`. So Pimsner–Popa bases are the dual bases `a`, `b` with `b k = star (a k)`,
and there are dual bases that are not of this form.

## Main results

* `Published.Links.TowerBasis.exists_level`: two successive levels of a Jones tower are a copy of
  an inclusion of factors of type II₁ of finite index.
* `Published.Links.TowerBasis.isBasisPairAt_iff_forall_sum_eq`: dual bases by their expansion.
* `Published.Links.TowerBasis.isBasisPairAt_star_iff_isPimsnerPopaBasis`: the dual bases formed by
  a family and its adjoints are the Pimsner–Popa bases.
* `Published.Links.TowerBasis.exists_isBasisPairAt_ne_star`: dual bases that are not formed by a
  family and its adjoints.
-/

open Subfactor Subfactor.Tower

namespace Published.Links.TowerBasis

universe u w

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {i : ℕ}

/-- **Successive levels of a Jones tower.** In the Jones tower of an inclusion `N ⊆ M` of factors
on `H`, the levels `T i ⊆ T (i + 1)` are a copy of an inclusion `P ⊆ Q` of factors of type II₁ of
finite index on `H`, with the trace of `Q`, and the levels from `T i` on are the Jones tower of
`P ⊆ Q`. -/
theorem exists_level (hT : IsJonesTower N M T e tr) (i : ℕ) :
    ∃ (P Q : VonNeumannAlgebra H) (ι : Q.toStarSubalgebra ≃⋆ₐ[ℂ] T (i + 1)),
      IsJonesTower P Q (fun j => T (i + j)) (fun j => if j = 0 then 0 else e (i + j)) tr ∧
        (∀ x : Q.toStarSubalgebra, (ι x : B) ∈ T i ↔ (x : H →L[ℂ] H) ∈ P) ∧
          ∀ τ : (H →L[ℂ] H) → ℂ, Q.IsTrace τ → ∀ x : Q.toStarSubalgebra, tr (ι x) = τ x := by
  obtain ⟨L, e', tr', hL, -, -, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1
  obtain ⟨Ξ, hΞ, -, hΞtr⟩ := hL.exists_starAlgEquiv_iSup hT
  have hle : (L (i + 1)).toStarSubalgebra ≤ ⨆ k, (L k).toStarSubalgebra :=
    le_iSup (fun k => (L k).toStarSubalgebra) (i + 1)
  let g : (L (i + 1)).toStarSubalgebra →⋆ₐ[ℂ] B :=
    (StarSubalgebra.subtype (⨆ k, T k)).comp
      ((Ξ : _ →⋆ₐ[ℂ] (⨆ k, T k : StarSubalgebra ℂ B)).comp (StarSubalgebra.inclusion hle))
  let f : (L (i + 1)).toStarSubalgebra →⋆ₐ[ℂ] T (i + 1) :=
    g.codRestrict (T (i + 1)) fun x => (hΞ (i + 1) (StarSubalgebra.inclusion hle x)).2 x.2
  have hf : ∀ x : (L (i + 1)).toStarSubalgebra,
      (f x : B) = Ξ (StarSubalgebra.inclusion hle x) := fun _ => rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy => StarSubalgebra.inclusion_injective hle (Ξ.injective (Subtype.ext ?_)),
      fun y => ?_⟩
    · exact (hf x).symm.trans ((congrArg Subtype.val hxy).trans (hf y))
    · obtain ⟨x, hx⟩ := Ξ.surjective ⟨y, le_iSup T (i + 1) y.2⟩
      have hx' : (Ξ x : B) = y := congrArg Subtype.val hx
      exact ⟨⟨x, (hΞ (i + 1) x).1 (hx' ▸ y.2)⟩, Subtype.ext hx'⟩
  have hι : ∀ x : (L (i + 1)).toStarSubalgebra,
      (StarAlgEquiv.ofBijective f hbij x : B) ∈ T i ↔ (x : H →L[ℂ] H) ∈ L i := fun x => hΞ i _
  have hιtr : ∀ τ : (H →L[ℂ] H) → ℂ, (L (i + 1)).IsTrace τ →
      ∀ x : (L (i + 1)).toStarSubalgebra, tr (StarAlgEquiv.ofBijective f hbij x) = τ x :=
    fun τ hτ x => (hΞtr _).trans (hτ.eq_of_isFactor (hfac (i + 1)).1 (htr (i + 1)) x.2)
  refine ⟨L i, L (i + 1), StarAlgEquiv.ofBijective f hbij, ?_, hι, hιtr⟩
  refine isJonesTower_of_isAlgebraicJonesTower (hfac i) (hfac (i + 1)) (hL.isAlgebraic.mono i) ?_
    (hT.isAlgebraic.restart i) ⟨StarAlgEquiv.ofBijective f hbij, hι, hιtr⟩
  rw [hL.isAlgebraic.jonesIndex_level_eq (fun k => (hfac k).1) htr i]
  exact ENNReal.ofReal_ne_top

/-- **Dual bases by their expansion.** Let the levels `T i ⊆ T (i + 1) ⊆ ⋯` be the Jones tower of
an inclusion `N ⊆ M` of factors of type II₁ of finite index, by the isomorphism `ι` of `M` with
`T (i + 1)` that carries `N` to `T i` and the trace `τ` of `M` to `tr`, and let `E` be the
conditional expectation of `M` onto `N` that preserves `τ`. Families `a`, `b` in `M` go to dual
bases of `T (i + 1)` over `T i` exactly when `x = ∑ k, a k * E (b k * x)` for every `x` in `M`. -/
theorem isBasisPairAt_iff_forall_sum_eq {τ : (H →L[ℂ] H) → ℂ} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hT : IsJonesTower N M (fun j => T (i + j)) (fun j => if j = 0 then 0 else e (i + j)) tr)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T (i + 1))
    (hN : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T i ↔ (x : H →L[ℂ] H) ∈ N)
    (hτ : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) (hE : IsConditionalExpectation N M τ E)
    {n : ℕ} (a b : Fin n → M.toStarSubalgebra) :
    IsBasisPairAt T e i (fun k => (ι (a k) : B)) (fun k => (ι (b k) : B)) ↔
      ∀ x ∈ M, ∑ k, (a k : H →L[ℂ] H) * E (b k * x) = x := by
  obtain ⟨-, ⟨hNM, hEN, -, -, -, hEmul, -⟩, hEτ⟩ := id hE
  have h := hT.isAlgebraic
  let F : M.toStarSubalgebra → M.toStarSubalgebra := fun x => ⟨E x, hNM (hEN x x.2)⟩
  have hF : ∀ x : M.toStarSubalgebra, cexp (fun j => T (i + j)) tr 0 (ι x) = ι (F x) := fun x => by
    refine cexp_eq h (ι x).2 ((hN (F x)).2 (hEN x x.2)) fun z hz => ?_
    obtain ⟨y, hy⟩ := ι.surjective ⟨z, h.mono 0 hz⟩
    obtain rfl : (ι y : B) = z := congrArg Subtype.val hy
    have h1 : ∀ w : M.toStarSubalgebra, tr ((ι w : B) * ι y) = τ (w * y) := fun w => by
      rw [← MulMemClass.coe_mul, ← map_mul, hτ]
      rfl
    have h2 := hEmul 1 (one_mem N) x x.2 y ((hN y).1 hz)
    rw [one_mul, one_mul] at h2
    rw [h1, h1, ← hEτ _ (mul_mem x.2 y.2), h2]
  have hsum : ∀ x : M.toStarSubalgebra,
      ∑ k, (ι (a k) : B) * cexp (fun j => T (i + j)) tr 0 (ι (b k) * ι x) =
        ι (∑ k, a k * F (b k * x)) := fun x => by
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← MulMemClass.coe_mul, ← map_mul, hF, map_mul]
    rfl
  refine (SharedLemmasB.isBasisPairAt_iff_forall_sum_eq h (i := 0)).trans
    ⟨fun ⟨_, _, hx⟩ x hxM => ?_, fun hx => ⟨fun k => (ι (a k)).2, fun k => (ι (b k)).2, fun y hy =>
      ?_⟩⟩
  · have h1 := hx (ι ⟨x, hxM⟩) (ι ⟨x, hxM⟩).2
    rw [hsum] at h1
    have h2 := congrArg Subtype.val (ι.injective (Subtype.ext h1))
    rwa [AddSubmonoidClass.coe_finsetSum] at h2
  · obtain ⟨x, hxy⟩ := ι.surjective ⟨y, hy⟩
    obtain rfl : (ι x : B) = y := congrArg Subtype.val hxy
    rw [hsum]
    refine congrArg (fun z => (ι z : B)) (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hx x x.2

/-- **Pimsner–Popa bases are the dual bases formed by a family and its adjoints.** Let the levels
`T i ⊆ T (i + 1) ⊆ ⋯` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index, by the isomorphism `ι` of `M` with `T (i + 1)` that carries `N` to `T i` and the trace `τ` of
`M` to `tr`, and let `E` be the conditional expectation of `M` onto `N` that preserves `τ`. A family
`b` in `M` is a Pimsner–Popa basis `Subfactor.IsPimsnerPopaBasis` of `M` over `N` exactly when `b`
and its adjoints go to dual bases `Subfactor.Tower.IsBasisPairAt` of `T (i + 1)` over `T i`. By
`exists_level` this applies at every level of a Jones tower. -/
theorem isBasisPairAt_star_iff_isPimsnerPopaBasis {τ : (H →L[ℂ] H) → ℂ}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hT : IsJonesTower N M (fun j => T (i + j)) (fun j => if j = 0 then 0 else e (i + j)) tr)
    (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T (i + 1))
    (hN : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T i ↔ (x : H →L[ℂ] H) ∈ N)
    (hτ : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) (hE : IsConditionalExpectation N M τ E)
    {n : ℕ} (b : Fin n → M.toStarSubalgebra) :
    IsBasisPairAt T e i (fun k => (ι (b k) : B)) (fun k => (ι (star (b k)) : B)) ↔
      IsPimsnerPopaBasis N M τ E fun k => (b k : H →L[ℂ] H) :=
  (isBasisPairAt_iff_forall_sum_eq hT ι hN hτ hE b fun k => star (b k)).trans
    ⟨fun h => ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hE, fun k => (b k).2, h⟩,
      fun h => h.2.2.2.2.2.2⟩

/-- Every level of a Jones tower has dual bases `a`, `b` over the level below that are not formed by
a family and its adjoints, so that they do not come from a Pimsner–Popa basis. -/
theorem exists_isBasisPairAt_ne_star (hT : IsJonesTower N M T e tr) (i : ℕ) :
    ∃ (n : ℕ) (a b : Fin n → B), IsBasisPairAt T e i a b ∧ b ≠ fun k => star (a k) := by
  obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt hT.isAlgebraic i
  by_cases h : b = fun k => star (a k)
  · refine ⟨n, fun k => (2 : ℂ) • a k, fun k => (2 : ℂ)⁻¹ • b k,
      ⟨fun k => (T (i + 1)).smul_mem (hab.1 k) _, fun k => (T (i + 1)).smul_mem (hab.2.1 k) _, ?_⟩,
      fun h1 => ?_⟩
    · rw [← hab.2.2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ two_ne_zero,
        one_smul]
    · have h2 : ∀ k, b k = 0 := fun k => by
        have h3 : (2 : ℂ)⁻¹ • b k = star ((2 : ℂ) • a k) := congrFun h1 k
        rw [star_smul, ← congrFun h k, ← sub_eq_zero, ← sub_smul] at h3
        refine (smul_eq_zero.1 h3).resolve_left ?_
        norm_num
      have h4 := congrArg tr hab.2.2
      simp only [h2, mul_zero, Finset.sum_const_zero, map_zero, hT.isAlgebraic.tr_one] at h4
      exact zero_ne_one h4
  · exact ⟨n, a, b, hab, h⟩

end Published.Links.TowerBasis
