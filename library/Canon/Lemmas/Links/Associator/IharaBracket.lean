import Canon.Lemmas.Associator.PentagonDerivation
import Canon.Lemmas.Links.Associator.InfinitesimalSymmetry
import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# The Ihara bracket

A Lie polynomial `ψ(x, y)` gives the derivation `D` of the free Lie algebra on `x` and `y` with
`D x = 0` and `D y = ⁅y, ψ⁆`. The commutator of the derivations `D` of `ψ` and `E` of `φ` is the
derivation of `D φ - E ψ + ⁅ψ, φ⁆`, the Ihara bracket of `ψ` and `φ`. Over a commutative
`ℚ`-algebra the Ihara bracket of two elements of the Grothendieck–Teichmüller Lie algebra is an
element of it.

## Main statements

* `Published.Links.GrothendieckTeichmuller.lie_derivation_apply_of`: the commutator.
* `Published.Links.GrothendieckTeichmuller.ihara_mem_grtPart`: the solutions are closed under the
  Ihara bracket.
-/

open Published.Associator ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Links.GrothendieckTeichmuller

variable {R : Type*} [CommRing R] {M : Type*} [LieRing M] [LieAlgebra R M]

/-- Two derivations along a homomorphism out of a free Lie algebra that agree on the generators are
equal. -/
theorem eq_of_leibniz {X : Type*} (f : FreeLieAlgebra R X →ₗ⁅R⁆ M)
    {δ δ' : FreeLieAlgebra R X →ₗ[R] M} (hδ : ∀ a b, δ ⁅a, b⁆ = ⁅δ a, f b⁆ + ⁅f a, δ b⁆)
    (hδ' : ∀ a b, δ' ⁅a, b⁆ = ⁅δ' a, f b⁆ + ⁅f a, δ' b⁆)
    (h : ∀ x, δ (FreeLieAlgebra.of R x) = δ' (FreeLieAlgebra.of R x)) : δ = δ' := by
  let S : LieSubalgebra R (FreeLieAlgebra R X) :=
    { LinearMap.eqLocus δ δ' with
      lie_mem' := fun {a b} ha hb => by
        change δ a = δ' a at ha
        change δ b = δ' b at hb
        change δ ⁅a, b⁆ = δ' ⁅a, b⁆
        rw [hδ, hδ', ha, hb] }
  have hS : S = ⊤ := FreeLieAlgebra.eq_top_of_forall_of_mem h
  exact LinearMap.ext fun a => (hS ▸ LieSubalgebra.mem_top a : a ∈ S)

variable {D : LieDerivation R (FreeLieAlgebra R (Fin 2)) (FreeLieAlgebra R (Fin 2))}
  {ψ : FreeLieAlgebra R (Fin 2)}

/-- Let `D x = 0` and `D y = ⁅y, ψ⁆`. A derivation `θ` with `θ a = ⁅v, a⁆` and
`θ b = ⁅v - ψ(a, b), b⁆` sends `φ(a, b)` to `(D φ)(a, b) + ⁅v, φ(a, b)⁆`. -/
theorem map_lieValue_derivation (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆) {θ : M →ₗ[R] M}
    (hθ : ∀ u v, θ ⁅u, v⁆ = ⁅θ u, v⁆ + ⁅u, θ v⁆) {a b v : M} (ha : θ a = ⁅v, a⁆)
    (hb : θ b = ⁅v - lieValue R a b ψ, b⁆) (φ : FreeLieAlgebra R (Fin 2)) :
    θ (lieValue R a b φ) = lieValue R a b (D φ) + ⁅v, lieValue R a b φ⁆ := by
  have h := eq_of_leibniz (FreeLieAlgebra.lift R ![a, b]) (δ := θ ∘ₗ lieValue R a b)
    (δ' := lieValue R a b ∘ₗ (D : _ →ₗ[R] _) + (LieAlgebra.ad R M v : _ →ₗ[R] _) ∘ₗ lieValue R a b)
    (fun u w => ?_) (fun u w => ?_) fun i => ?_
  · exact LinearMap.congr_fun h φ
  · change θ (FreeLieAlgebra.lift R ![a, b] ⁅u, w⁆) = _
    rw [LieHom.map_lie, hθ]
    rfl
  · change FreeLieAlgebra.lift R ![a, b] (D ⁅u, w⁆) + ⁅v, FreeLieAlgebra.lift R ![a, b] ⁅u, w⁆⁆ =
      ⁅FreeLieAlgebra.lift R ![a, b] (D u) + ⁅v, FreeLieAlgebra.lift R ![a, b] u⁆, _⁆ +
        ⁅_, FreeLieAlgebra.lift R ![a, b] (D w) + ⁅v, FreeLieAlgebra.lift R ![a, b] w⁆⁆
    rw [LieDerivation.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie,
      leibniz_lie v, add_lie, lie_add]
    abel
  · change θ (FreeLieAlgebra.lift R ![a, b] (FreeLieAlgebra.of R i)) =
      FreeLieAlgebra.lift R ![a, b] (D (FreeLieAlgebra.of R i)) +
        ⁅v, FreeLieAlgebra.lift R ![a, b] (FreeLieAlgebra.of R i)⁆
    fin_cases i
    · simp [hx, ha]
    · have h : ⁅b, lieValue R a b ψ⁆ = -⁅lieValue R a b ψ, b⁆ := (lie_skew _ _).symm
      simp only [Fin.mk_one, hy, LieHom.map_lie, FreeLieAlgebra.lift_of_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hb, sub_lie]
      rw [sub_eq_neg_add, ← h]
      rfl

/-- The derivation of a Lie polynomial of degree `i` raises the degree by `i`. -/
theorem derivation_mem_gradedPart (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆) {i j : ℕ}
    (hψ : ψ ∈ FreeLieAlgebra.gradedPart R (Fin 2) i) {φ : FreeLieAlgebra R (Fin 2)}
    (hφ : φ ∈ FreeLieAlgebra.gradedPart R (Fin 2) j) :
    D φ ∈ FreeLieAlgebra.gradedPart R (Fin 2) (i + j) := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨m, rfl, rfl⟩ := hφ
    induction m using FreeMagma.recOnMul with
    | ih1 k =>
      change D (FreeLieAlgebra.of R k) ∈ FreeLieAlgebra.gradedPart R (Fin 2) (i + 1)
      fin_cases k
      · simp [hx]
      · rw [Fin.mk_one, hy, add_comm]
        exact FreeLieAlgebra.lie_mem_gradedPart (FreeLieAlgebra.of_mem_gradedPart_one 1) hψ
    | ih2 u w hu hw =>
      rw [FreeLieAlgebra.monomial_mul, LieDerivation.apply_lie_eq_add]
      change _ ∈ FreeLieAlgebra.gradedPart R (Fin 2) (i + (u.length + w.length))
      refine add_mem ?_ ?_
      · rw [add_left_comm]
        exact FreeLieAlgebra.lie_mem_gradedPart (FreeLieAlgebra.monomial_mem_gradedPart u) hw
      · rw [← add_assoc]
        exact FreeLieAlgebra.lie_mem_gradedPart hu (FreeLieAlgebra.monomial_mem_gradedPart w)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-! ### The two-cycle and hexagon relations -/

/-- The value at the variables is the Lie polynomial itself. -/
theorem lieValue_of (φ : FreeLieAlgebra R (Fin 2)) :
    lieValue R (FreeLieAlgebra.of R (0 : Fin 2)) (FreeLieAlgebra.of R 1) φ = φ := by
  have h : FreeLieAlgebra.lift R ![FreeLieAlgebra.of R (0 : Fin 2), FreeLieAlgebra.of R 1] =
      LieHom.id := FreeLieAlgebra.hom_ext fun i => by fin_cases i <;> simp
  exact DFunLike.congr_fun h φ

variable {i : ℕ}

/-- The derivation of a solution `ψ` and the exchange of the variables. -/
theorem lieValue_swap_derivation (hψ : ψ ∈ grtPart R i) (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    (φ : FreeLieAlgebra R (Fin 2)) :
    lieValue R (FreeLieAlgebra.of R (1 : Fin 2)) (FreeLieAlgebra.of R 0) (D φ) =
      D (lieValue R (FreeLieAlgebra.of R (1 : Fin 2)) (FreeLieAlgebra.of R 0) φ) +
        ⁅ψ, lieValue R (FreeLieAlgebra.of R (1 : Fin 2)) (FreeLieAlgebra.of R 0) φ⁆ := by
  have h := map_lieValue_derivation hx hy (θ := (D : _ →ₗ[R] _)) (v := -ψ)
    (a := FreeLieAlgebra.of R (1 : Fin 2)) (b := FreeLieAlgebra.of R 0)
    (fun u v => by
      rw [add_comm]
      exact D.apply_lie_eq_add u v)
    (hy.trans (by rw [neg_lie, lie_skew]))
    (hx.trans (by rw [lieValue_swap hψ, lieValue_of, neg_sub_neg, sub_self, zero_lie])) φ
  rw [neg_lie, ← sub_eq_add_neg, eq_sub_iff_add_eq] at h
  exact h.symm

variable [Algebra ℚ R] (hi : 2 ≤ i)

include hi in
/-- The relation with brackets in any Lie algebra. -/
theorem side_eq_zero' (hψ : ψ ∈ grtPart R i) (a b : M) : side ψ a b = 0 := by
  have h := congrArg (FreeLieAlgebra.lift R ![a, b]) (side_eq_zero hi hψ)
  rw [map_side, map_zero] at h
  simpa using h

include hi in
/-- The derivation of a solution `ψ` and the cyclic permutations of `x`, `y` and `z = -x - y`. -/
theorem lieValue_cyclic_derivation (hψ : ψ ∈ grtPart R i) (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    {x y z : FreeLieAlgebra R (Fin 2)} (ex : x = FreeLieAlgebra.of R 0)
    (ey : y = FreeLieAlgebra.of R 1) (ez : z = -x - y) (φ : FreeLieAlgebra R (Fin 2)) :
    lieValue R y z (D φ) = D (lieValue R y z φ) + ⁅ψ, lieValue R y z φ⁆ ∧
      lieValue R z x (D φ) = D (lieValue R z x φ) - ⁅lieValue R z x ψ, lieValue R z x φ⁆ := by
  rw [← ex] at hx
  rw [← ey] at hy
  have hθ : ∀ u v : FreeLieAlgebra R (Fin 2), D ⁅u, v⁆ = ⁅D u, v⁆ + ⁅u, D v⁆ :=
    fun u v => by rw [add_comm, D.apply_lie_eq_add]
  have hz : D z = ⁅lieValue R z x ψ, z⁆ := by
    have h := side_eq_zero' hi hψ y z
    have e : -y - z = x := by rw [ez]; abel
    rw [side, e, lieValue_swap hψ z x, ex, ey, lieValue_of, ← ey, ← ex, lie_neg, lie_skew] at h
    rw [ez, map_sub, map_neg, hx, hy, ← ez, neg_zero, zero_sub]
    exact (eq_neg_of_add_eq_zero_right h).symm
  have hhex : -ψ - lieValue R y z ψ = lieValue R z x ψ := by
    have h := LinearMap.mem_ker.1 hψ.1.2
    rw [← ex, ← ey, ← ez, LinearMap.add_apply, LinearMap.add_apply, ex, ey, lieValue_of, ← ex,
      ← ey] at h
    rw [← neg_add', neg_eq_iff_add_eq_zero]
    exact h
  constructor
  · have h := map_lieValue_derivation (ex ▸ hx) (ey ▸ hy) (θ := (D : _ →ₗ[R] _)) hθ (v := -ψ)
      (a := y) (b := z) (hy.trans (by rw [neg_lie, lie_skew])) (hz.trans (by rw [hhex])) φ
    rw [neg_lie, ← sub_eq_add_neg, eq_sub_iff_add_eq] at h
    exact h.symm
  · have h := map_lieValue_derivation (ex ▸ hx) (ey ▸ hy) (θ := (D : _ →ₗ[R] _)) hθ
      (v := lieValue R z x ψ) (a := z) (b := x) hz (hx.trans (by rw [sub_self, zero_lie])) φ
    exact eq_sub_of_add_eq h.symm

/-! ### The pentagon relation -/

omit [Algebra ℚ R] in
/-- The value of a Lie polynomial in an associative algebra is that of its noncommutative
polynomial. -/
theorem lieValue_eq_lift {S : Type*} [Ring S] [Algebra R S] (a b : S)
    (ψ : FreeLieAlgebra R (Fin 2)) :
    lieValue R a b ψ = FreeAlgebra.lift R ![a, b] (FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ) :=
  map_lieValue_eq_lift LieHom.id a b ψ

include hi in
/-- The derivation of a solution `ψ` and the values at the five pairs of the pentagon relation: a
derivation of the horizontal chord diagrams on four strands induces it up to inner derivations. -/
theorem exists_lieValue_pentagon_derivation (hψ : ψ ∈ grtPart R i)
    (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    {a b c d e : HorizontalAlgebra R 4}
    (ha : a = HorizontalAlgebra.chord R (0 : Fin 4) 1 (by decide))
    (hb : b = HorizontalAlgebra.chord R (1 : Fin 4) 2 (by decide))
    (hc : c = HorizontalAlgebra.chord R (0 : Fin 4) 2 (by decide))
    (hd : d = HorizontalAlgebra.chord R (2 : Fin 4) 3 (by decide))
    (he : e = HorizontalAlgebra.chord R (1 : Fin 4) 3 (by decide)) :
    ∃ θ : HorizontalAlgebra R 4 →ₗ[R] HorizontalAlgebra R 4, ∀ φ,
      θ (lieValue R a (b + e) φ) = lieValue R a (b + e) (D φ) +
        ⁅lieValue R a b ψ - lieValue R (c + b) d ψ, lieValue R a (b + e) φ⁆ ∧
      θ (lieValue R (c + b) d φ) = lieValue R (c + b) d (D φ) +
        ⁅lieValue R a b ψ, lieValue R (c + b) d φ⁆ ∧
      θ (lieValue R b d φ) = lieValue R b d (D φ) +
        ⁅-lieValue R (a + c) (e + d) ψ, lieValue R b d φ⁆ ∧
      θ (lieValue R (a + c) (e + d) φ) = lieValue R (a + c) (e + d) (D φ) ∧
      θ (lieValue R a b φ) = lieValue R a b (D φ) + ⁅lieValue R a b ψ, lieValue R a b φ⁆ := by
  obtain ⟨θ, hθ⟩ := (isInfinitesimalSymmetry_toFreeAlgebra_iff.2
    ⟨hi, hψ⟩).exists_pentagon_derivation
  obtain ⟨hmul, hpen, a₁, a₂, b₁, b₂, ac, cb, ed, d₁, d₂, be⟩ := hθ a b c d e ha hb hc hd he
    _ _ _ _ _ (lieValue_eq_lift a b ψ) (lieValue_eq_lift (a + c) (e + d) ψ)
    (lieValue_eq_lift b d ψ) (lieValue_eq_lift a (b + e) ψ) (lieValue_eq_lift (c + b) d ψ)
  have hl : ∀ u v, θ ⁅u, v⁆ = ⁅θ u, v⁆ + ⁅u, θ v⁆ := fun u v => by
    simp only [Ring.lie_def, map_sub, hmul]
    abel
  refine ⟨θ, fun φ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · refine map_lieValue_derivation hx hy hl a₂ (be.trans ?_) φ
    congr 1
    linear_combination (norm := module) hpen
  · exact map_lieValue_derivation hx hy hl cb d₂ φ
  · exact map_lieValue_derivation hx hy hl b₂ d₁ φ
  · have h := map_lieValue_derivation hx hy hl (v := 0) (ac.trans (zero_lie _).symm)
      (ed.trans (by rw [zero_sub])) φ
    rwa [zero_lie, add_zero] at h
  · refine map_lieValue_derivation hx hy hl a₁ (b₁.trans ?_) φ
    rw [sub_self, zero_lie]

/-- The identity of brackets behind the pentagon relation of the Ihara bracket. -/
theorem lie_pentagon_identity {S : Type*} [Ring S] {pa pb pc pl pr qa qb qc ql qr : S}
    (hp : pl + pr = pc + pb + pa) (hq : ql + qr = qc + qb + qa) :
    ⁅pl, ql⁆ + ⁅pr, qr⁆ - ⁅pc, qc⁆ - ⁅pb, qb⁆ - ⁅pa, qa⁆ =
      ⁅pa - pr, ql⁆ + ⁅pa, qr⁆ + ⁅pb, qc⁆ - ⁅pa, qa⁆ -
        (⁅qa - qr, pl⁆ + ⁅qa, pr⁆ + ⁅qb, pc⁆ - ⁅qa, pa⁆) := by
  obtain rfl := eq_sub_of_add_eq hp
  obtain rfl := eq_sub_of_add_eq hq
  simp only [Ring.lie_def]
  noncomm_ring

/-! ### The Ihara bracket -/

omit [Algebra ℚ R] in
/-- The value of a bracket. -/
theorem lieValue_lie (a b : M) (ψ φ : FreeLieAlgebra R (Fin 2)) :
    lieValue R a b ⁅ψ, φ⁆ = ⁅lieValue R a b ψ, lieValue R a b φ⁆ :=
  (FreeLieAlgebra.lift R ![a, b]).map_lie ψ φ

omit [Algebra ℚ R] in
/-- The derivation of the zero polynomial is zero. -/
theorem derivation_eq_zero (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = 0) (φ : FreeLieAlgebra R (Fin 2)) : D φ = 0 := by
  have h : (D : _ →ₗ[R] _) = 0 := eq_of_leibniz LieHom.id
    (fun u v => by rw [add_comm]; exact D.apply_lie_eq_add u v) (fun u v => by simp)
    fun k => by fin_cases k; exacts [hx, hy]
  exact LinearMap.congr_fun h φ

omit [Algebra ℚ R] in
/-- The commutator of the derivations of `ψ` and `φ` is the derivation of their Ihara bracket. -/
theorem lie_derivation_apply_of {φ : FreeLieAlgebra R (Fin 2)} (hDx : D (FreeLieAlgebra.of R 0) = 0)
    (hDy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    {E : LieDerivation R (FreeLieAlgebra R (Fin 2)) (FreeLieAlgebra R (Fin 2))}
    (hEx : E (FreeLieAlgebra.of R 0) = 0)
    (hEy : E (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), φ⁆) :
    ⁅D, E⁆ (FreeLieAlgebra.of R 0) = 0 ∧
      ⁅D, E⁆ (FreeLieAlgebra.of R 1) =
        ⁅FreeLieAlgebra.of R (1 : Fin 2), D φ - E ψ + ⁅ψ, φ⁆⁆ := by
  constructor
  · rw [LieDerivation.commutator_apply, hDx, hEx, map_zero, map_zero, sub_zero]
  · rw [LieDerivation.commutator_apply, hDy, hEy, D.apply_lie_eq_add, E.apply_lie_eq_add, hDy, hEy,
      lie_add, lie_sub, leibniz_lie (FreeLieAlgebra.of R (1 : Fin 2)) ψ φ,
      ← lie_skew ψ ⁅FreeLieAlgebra.of R (1 : Fin 2), φ⁆]
    abel

/-- Over a commutative `ℚ`-algebra the **Ihara bracket** `D φ - E ψ + ⁅ψ, φ⁆` of two solutions `ψ`
and `φ` of the two-cycle, hexagon and pentagon relations is a solution. -/
theorem ihara_mem_grtPart {j : ℕ} (hψ : ψ ∈ grtPart R i) {φ : FreeLieAlgebra R (Fin 2)}
    (hφ : φ ∈ grtPart R j) (hDx : D (FreeLieAlgebra.of R 0) = 0)
    (hDy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    {E : LieDerivation R (FreeLieAlgebra R (Fin 2)) (FreeLieAlgebra R (Fin 2))}
    (hEx : E (FreeLieAlgebra.of R 0) = 0)
    (hEy : E (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), φ⁆) :
    D φ - E ψ + ⁅ψ, φ⁆ ∈ grtPart R (i + j) := by
  rcases lt_or_ge i 2 with hi | hi
  · obtain rfl : ψ = 0 := by simpa [grtPart_eq_bot hi] using hψ
    rw [lie_zero] at hDy
    rw [derivation_eq_zero hDx hDy, map_zero, zero_lie, sub_zero, add_zero]
    exact zero_mem _
  rcases lt_or_ge j 2 with hj | hj
  · obtain rfl : φ = 0 := by simpa [grtPart_eq_bot hj] using hφ
    rw [lie_zero] at hEy
    rw [derivation_eq_zero hEx hEy, map_zero, lie_zero, sub_zero, add_zero]
    exact zero_mem _
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine add_mem (sub_mem (derivation_mem_gradedPart hDx hDy hψ.1.1.1 hφ.1.1.1) ?_)
      (FreeLieAlgebra.lie_mem_gradedPart hψ.1.1.1 hφ.1.1.1)
    rw [add_comm]
    exact derivation_mem_gradedPart hEx hEy hφ.1.1.1 hψ.1.1.1
  · refine LinearMap.mem_eqLocus.2 ?_
    rw [LinearMap.neg_apply, lieValue_of, map_add, map_sub, lieValue_lie,
      lieValue_swap_derivation hψ hDx hDy, lieValue_swap_derivation hφ hEx hEy,
      lieValue_swap hψ (FreeLieAlgebra.of R (0 : Fin 2)),
      lieValue_swap hφ (FreeLieAlgebra.of R (0 : Fin 2)), lieValue_of, lieValue_of, map_neg,
      map_neg, lie_neg, lie_neg, neg_lie, lie_neg, neg_neg, ← lie_skew φ ψ]
    abel
  · refine LinearMap.mem_ker.2 ?_
    obtain ⟨d₁, d₂⟩ := lieValue_cyclic_derivation hi hψ hDx hDy rfl rfl rfl φ
    obtain ⟨e₁, e₂⟩ := lieValue_cyclic_derivation hj hφ hEx hEy rfl rfl rfl ψ
    have h₁ := LinearMap.mem_ker.1 hψ.1.2
    have h₂ := LinearMap.mem_ker.1 hφ.1.2
    simp only [LinearMap.add_apply, lieValue_of] at h₁ h₂ ⊢
    have k₁ := congrArg D h₂
    have k₂ := congrArg E h₁
    have k₃ := congrArg₂ (⁅·, ·⁆) (eq_neg_of_add_eq_zero_right h₁) (eq_neg_of_add_eq_zero_right h₂)
    simp only [map_add, map_sub, map_zero, lieValue_lie, d₁, d₂, e₁, e₂, neg_lie, lie_neg, add_lie,
      lie_add] at k₁ k₂ k₃ ⊢
    rw [← lie_skew φ (lieValue R _ _ ψ), ← lie_skew (lieValue R _ _ φ) (lieValue R _ _ ψ)]
    linear_combination (norm := module) k₁ - k₂ - k₃
  · obtain ⟨θ, hθ⟩ := exists_lieValue_pentagon_derivation hi hψ hDx hDy rfl rfl rfl rfl rfl
    obtain ⟨η, hη⟩ := exists_lieValue_pentagon_derivation hj hφ hEx hEy rfl rfl rfl rfl rfl
    obtain ⟨t₁, t₂, t₃, t₄, t₅⟩ := hθ φ
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := hη ψ
    have hp := congrArg (toChords R 4) (LinearMap.mem_eqLocus.1 hψ.2)
    have hq := congrArg (toChords R 4) (LinearMap.mem_eqLocus.1 hφ.2)
    refine LinearMap.mem_eqLocus.2 (toChords_injective ?_)
    simp only [LinearMap.add_apply, map_add (toChords R 4), map_lieValue, toChords_gen] at hp hq ⊢
    have k₁ := congrArg θ hq
    have k₂ := congrArg η hp
    have k₃ := lie_pentagon_identity hp hq
    simp only [map_add θ, map_add η, t₁, t₂, t₃, t₄, t₅, s₁, s₂, s₃, s₄, s₅, neg_lie] at k₁ k₂
    simp only [map_add, map_sub, lieValue_lie]
    linear_combination (norm := module) k₁ - k₂ + k₃

end Published.Links.GrothendieckTeichmuller
