import Canon.Lemmas.KLR.TailCoset
import Canon.Lemmas.KLR.NilHeckeCentre
import Canon.Lemmas.GradedModule.SimpleCorner

/-!
# The corner of `R(ν' + n j)` at the idempotent `ι(1 ⊗ ψ(e_{j,n}))`

Let `f = ι(1 ⊗ ψ(e_{j,n}))`, the idempotent of `R(ν' + n j)` that cuts off the last `n` strands
of colour `j` by the idempotent `ψ(e_{j,n})` of the nilHecke ring `R(n j)`. On a graded simple
module `L` in which no sequence ending in `j^(n+1)` occurs, the corner ring `f R(ν' + n j) f`
acts on `f L` through `R(ν')`: for every `r` there is `a` in `R(ν')`, not depending on `L`,
with `f r x = ι(a ⊗ ψ(e_{j,n})) x` for the `x` of `f L` (`KLRAlgebra.exists_tailHom_smul_eq`).

The corner at `1_{ν',nj}` acts through `ι(R(ν') ⊗ R(n j))`; in `R(n j)` the corner at
`ψ(e_{j,n})` is the scalars plus central elements of positive degree, times `ψ(e_{j,n})`; and a
central element `z` of positive degree of `R(n j)` kills `f L`, because `ι(1 ⊗ z) f L` is stable
under the corner ring and `L` is graded simple over a ring that is bounded below.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

section Ring

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- `1 ⊗ z` is central in `R(ν) ⊗ R(ν')` when `z` is central in `R(ν')`. -/
theorem one_tmul_mul_comm {ν ν' : Multiset I} {z : KLRAlgebra Q ν'} (hz : ∀ y, z * y = y * z)
    (t : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    (1 ⊗ₜ[k] z) * t = t * (1 ⊗ₜ[k] z) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, hz]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

variable (ν' : Multiset I) (j : I) (n : ℕ)

/-- `ι(1 ⊗ ψ(e_{j,n}))` is an idempotent. -/
theorem tailHom_one_mul_self : tailHom Q ν' j n 1 * tailHom Q ν' j n 1 = tailHom Q ν' j n 1 := by
  rw [← map_mul, one_mul]

/-- The image of `a ↦ ι(a ⊗ ψ(e_{j,n}))` is fixed by `1_{ν',nj}` on the left. -/
theorem splitIdem_mul_tailHom (a : KLRAlgebra Q ν') :
    splitIdem Q ν' (n • ({j} : Multiset I)) * tailHom Q ν' j n a = tailHom Q ν' j n a :=
  splitIdem_mul_juxt Q _ _ _

/-- The image of `a ↦ ι(a ⊗ ψ(e_{j,n}))` is fixed by `1_{ν',nj}` on the right. -/
theorem tailHom_mul_splitIdem (a : KLRAlgebra Q ν') :
    tailHom Q ν' j n a * splitIdem Q ν' (n • ({j} : Multiset I)) = tailHom Q ν' j n a :=
  juxt_mul_splitIdem Q _ _ _

/-- Between two copies of `ι(1 ⊗ ψ(e_{j,n}))`, the element `ι(a ⊗ b)` becomes
`ι(a ⊗ ψ(e_{j,n}) b ψ(e_{j,n}))`. -/
theorem tailHom_one_mul_juxt_tmul_mul (a : KLRAlgebra Q ν')
    (b : KLRAlgebra Q (n • ({j} : Multiset I))) :
    tailHom Q ν' j n 1 * juxt Q ν' (n • ({j} : Multiset I)) (a ⊗ₜ[k] b) * tailHom Q ν' j n 1 =
      juxt Q ν' (n • ({j} : Multiset I))
        (a ⊗ₜ[k] (psi Q _ (nilIdem Q j n) * b * psi Q _ (nilIdem Q j n))) := by
  rw [tailHom_apply, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end Ring

section Graded

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- A central element `z` of positive degree of the nilHecke ring `R(n j)`, placed on the last
`n` strands, kills `ι(1 ⊗ ψ(e_{j,n})) L` for every graded simple module `L` over `R(ν' + n j)`
in which no sequence ending in `j^(n+1)` occurs. -/
theorem juxt_one_tmul_smul_eq_zero (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (ν' : Multiset I) (j : I) (n : ℕ) {z : KLRAlgebra Q (n • ({j} : Multiset I))} {d : ℤ}
    (hd : 0 < d) (hz : z ∈ grading c Q (n • ({j} : Multiset I)) d) (hzc : ∀ y, z * y = y * z)
    (L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I)))) (hL : L.IsSimple)
    (hmax : ∀ x : L, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0)
    (x : L) (hx : tailHom Q ν' j n 1 • x = x) :
    juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • x = 0 := by
  obtain ⟨m₀, hm₀, -⟩ := exists_grading_eq_bot_and_finite (ν := ν' + n • ({j} : Multiset I))
    Q c (fun i _ => hpos i)
  have hbdd : ∃ n₀ : ℤ, ∀ m < n₀, ∀ a ∈ grading c Q (ν' + n • ({j} : Multiset I)) m, a = 0 :=
    ⟨m₀, fun m hm a ha => by
      rw [hm₀ m hm] at ha
      exact (Submodule.mem_bot k).1 ha⟩
  have hf := tailHom_one_mul_self Q ν' j n
  have hf0 : tailHom Q ν' j n 1 ∈ grading c Q (ν' + n • ({j} : Multiset I)) 0 :=
    tailHom_mem_grading Q c hc ν' j n 0 1 (one_mem_grading c Q ν')
  have hZ : juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) ∈
      grading c Q (ν' + n • ({j} : Multiset I)) d := by
    have h := juxt_mem_grading Q c (one_mem_grading c Q ν') hz
    rwa [zero_add] at h
  have hzf : juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) * tailHom Q ν' j n 1 =
      tailHom Q ν' j n 1 * juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) := by
    rw [tailHom_apply, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hzc]
  refine GradedModuleCatB.IsSimple.corner_smul_eq_zero hL hbdd hf hf0 hd hZ hzf
    (fun r y hy => ?_) x hx
  obtain ⟨t, ht⟩ := exists_juxt_smul_eq_of_tail c Q ν' j n r
  refine ⟨tailHom Q ν' j n 1 • juxt Q ν' (n • ({j} : Multiset I)) t • y, ?_, ?_⟩
  · rw [← mul_smul, hf]
  · have hZy : splitIdem Q ν' (n • ({j} : Multiset I)) •
        juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y =
        juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y := by
      rw [← mul_smul, splitIdem_mul_juxt]
    have h1 := ht L hmax _ hZy
    calc (tailHom Q ν' j n 1 * r * tailHom Q ν' j n 1) •
          juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y
        = tailHom Q ν' j n 1 • r • (tailHom Q ν' j n 1 *
            juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z)) • y := by
          simp only [mul_smul]
      _ = tailHom Q ν' j n 1 • r • juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y := by
          rw [← hzf, mul_smul, hy]
      _ = (tailHom Q ν' j n 1 * splitIdem Q ν' (n • ({j} : Multiset I))) • r •
            juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y := by
          rw [tailHom_mul_splitIdem]
      _ = tailHom Q ν' j n 1 • juxt Q ν' (n • ({j} : Multiset I)) t •
            juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • y := by
          rw [mul_smul, h1]
      _ = tailHom Q ν' j n 1 • juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) •
            juxt Q ν' (n • ({j} : Multiset I)) t • y := by
          rw [← mul_smul (juxt Q ν' (n • ({j} : Multiset I)) t), ← map_mul,
            ← one_tmul_mul_comm Q hzc, map_mul, mul_smul]
      _ = juxt Q ν' (n • ({j} : Multiset I)) (1 ⊗ₜ[k] z) • tailHom Q ν' j n 1 •
            juxt Q ν' (n • ({j} : Multiset I)) t • y := by
          rw [← mul_smul (tailHom Q ν' j n 1), ← hzf, mul_smul]

/-- On a graded simple module `L` over `R(ν' + n j)` in which no sequence ending in `j^(n+1)`
occurs, the corner ring at `f = ι(1 ⊗ ψ(e_{j,n}))` acts on `f L` through `R(ν')`: for each `r`
there is `a` in `R(ν')`, which does not depend on `L`, with `f r x = ι(a ⊗ ψ(e_{j,n})) x` for
the `x` fixed by `f`. -/
theorem exists_tailHom_smul_eq (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (ν' : Multiset I) (j : I) (n : ℕ) (r : KLRAlgebra Q (ν' + n • ({j} : Multiset I))) :
    ∃ a : KLRAlgebra Q ν',
      ∀ L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))), L.IsSimple →
        (∀ x : L, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0) →
        ∀ x : L, tailHom Q ν' j n 1 • x = x →
          tailHom Q ν' j n 1 • (r • x) = tailHom Q ν' j n a • x := by
  have key : ∀ t : KLRAlgebra Q ν' ⊗[k] KLRAlgebra Q (n • ({j} : Multiset I)),
      ∃ a : KLRAlgebra Q ν',
        ∀ L : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))), L.IsSimple →
          (∀ x : L, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0) →
          ∀ x : L, tailHom Q ν' j n 1 • x = x →
            tailHom Q ν' j n 1 • juxt Q ν' (n • ({j} : Multiset I)) t • x =
              tailHom Q ν' j n a • x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      exact ⟨0, fun L _ _ x _ => by rw [map_zero, zero_smul, smul_zero, map_zero, zero_smul]⟩
    | tmul a b =>
      obtain ⟨α, m, z, d, hd, hz, hzc, hb⟩ := psi_nilIdem_mul_mul_psi_nilIdem c Q (hpos j) n b
      refine ⟨α • a, fun L hL hmax x hx => ?_⟩
      have h1 : tailHom Q ν' j n 1 • juxt Q ν' (n • ({j} : Multiset I)) (a ⊗ₜ[k] b) • x =
          juxt Q ν' (n • ({j} : Multiset I))
            (a ⊗ₜ[k] (psi Q _ (nilIdem Q j n) * b * psi Q _ (nilIdem Q j n))) • x := by
        conv_lhs => rw [← hx]
        rw [← mul_smul, ← mul_smul, tailHom_one_mul_juxt_tmul_mul]
      have h2 : juxt Q ν' (n • ({j} : Multiset I))
          (a ⊗ₜ[k] ((∑ t, z t) * psi Q _ (nilIdem Q j n))) • x = 0 := by
        rw [Finset.sum_mul, TensorProduct.tmul_sum, map_sum, Finset.sum_smul]
        refine Finset.sum_eq_zero fun t _ => ?_
        have h3 : a ⊗ₜ[k] (z t * psi Q _ (nilIdem Q j n)) =
            (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] z t) * (1 ⊗ₜ[k] psi Q _ (nilIdem Q j n)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            mul_one, one_mul]
        rw [h3, map_mul, map_mul, mul_smul, mul_smul, ← tailHom_apply, hx,
          juxt_one_tmul_smul_eq_zero c Q hc hpos ν' j n (hd t) (hz t) (hzc t) L hL hmax x hx,
          smul_zero]
      rw [h1, hb, TensorProduct.tmul_add, map_add, add_smul, h2, add_zero, tailHom_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨a₁, h₁⟩ := h₁
      obtain ⟨a₂, h₂⟩ := h₂
      exact ⟨a₁ + a₂, fun L hL hmax x hx => by
        rw [map_add, add_smul, smul_add, h₁ L hL hmax x hx, h₂ L hL hmax x hx, map_add,
          add_smul]⟩
  obtain ⟨t, ht⟩ := exists_juxt_smul_eq_of_tail c Q ν' j n r
  obtain ⟨a, ha⟩ := key t
  refine ⟨a, fun L hL hmax x hx => ?_⟩
  have hex : splitIdem Q ν' (n • ({j} : Multiset I)) • x = x := by
    rw [← hx, ← mul_smul, splitIdem_mul_tailHom]
  rw [← ha L hL hmax x hx, ← ht L hmax x hex,
    ← mul_smul (tailHom Q ν' j n 1) (splitIdem Q ν' (n • ({j} : Multiset I))),
    tailHom_mul_splitIdem]

end Graded

end KLRAlgebra
