/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily
import Canon.Lemmas.KTheory.TensorBasis
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Operators on a tensor product of Hilbert spaces

A bilinear map that multiplies inner products and has dense span identifies its target with the
Hilbert tensor product of the factors: the operators of each factor act on it, pairs of unitary
operators act unitarily and strongly continuously.  A Hilbert space of infinite dimension is a
tensor product of itself with itself.

## Main results

* `KTheory.exists_tensorOperators`: the operators `A ⊗ 1` and `1 ⊗ B`.
* `KTheory.exists_tensorUnitary`: the unitary operators `u ⊗ v`.
* `KTheory.exists_tensor_self`: an infinite dimensional space squares to itself.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace KTheory

variable {E₁ E₂ E : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace E] in
/-- A map that multiplies inner products multiplies norms. -/
theorem norm_tensor_eq {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') (v : E₁) (w : E₂) :
    ‖T v w‖ = ‖v‖ * ‖w‖ := by
  have h := hT v v w w
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
    (by rw [mul_pow]; exact_mod_cast h)

omit [CompleteSpace E] in
/-- **The operators of the first factor act on the product.** -/
theorem exists_tensorLeft {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E} [CompleteSpace E]
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ L : (E₁ →L[ℂ] E₁) →ₐ[ℂ] (E →L[ℂ] E), ∀ A v w, L A (T v w) = T (A v) w := by
  classical
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E₂
  let V : ∀ _ : s, E₁ →ₗᵢ[ℂ] E := fun n => ⟨T.flip (b n), fun v => by
    rw [LinearMap.flip_apply, norm_tensor_eq hT, b.orthonormal.1 n, mul_one]⟩
  have hV : OrthogonalFamily ℂ (fun _ : s => E₁) V := fun i j hij v v' => by
    change inner ℂ (T v (b i)) (T v' (b j)) = 0
    rw [hT, b.orthonormal.2 hij, mul_zero]
  have htot : ⊤ ≤ (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure := by
    rw [← hd]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨⟨v, w⟩, rfl⟩
    let F : E₂ →L[ℂ] E := (T v).mkContinuous ‖v‖ fun w => (norm_tensor_eq hT v w).le
    have hcl : IsClosed (F ⁻¹'
        ((⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure : Submodule ℂ E)) :=
      (Submodule.isClosed_topologicalClosure _).preimage F.continuous
    have hsub : Submodule.span ℂ (range b) ≤
        ((⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure).comap F.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨n, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n ⟨v, rfl⟩)
    have := Submodule.topologicalClosure_minimal _ hsub hcl
    rw [b.dense_span] at this
    exact this (Submodule.mem_top (x := w))
  let e := (IsHilbertSum.mk hV htot).linearIsometryEquiv
  let L : (E₁ →L[ℂ] E₁) → (E →L[ℂ] E) := fun A =>
    (e.symm.toContinuousLinearEquiv : lp (fun _ : s => E₁) 2 →L[ℂ] E).comp
      ((lp.mapCLM 2 (fun _ : s => A) (norm_nonneg A) fun _ => le_rfl).comp
        (e.toContinuousLinearEquiv : E →L[ℂ] lp (fun _ : s => E₁) 2))
  have hL : ∀ A x n, e (L A x) n = A (e x n) := fun A x n => by
    simp [L]
  have hext : ∀ x y : E, (∀ n, e x n = e y n) → x = y := fun x y h =>
    e.injective (lp.ext (funext h))
  refine ⟨AlgHom.ofLinearMap
    { toFun := L
      map_add' := fun A B => ContinuousLinearMap.ext fun x => hext _ _ fun n => by simp [hL]
      map_smul' := fun c A => ContinuousLinearMap.ext fun x => hext _ _ fun n => by simp [hL] }
    (ContinuousLinearMap.ext fun x => hext _ _ fun n => (hL 1 x n).trans (by simp))
    (fun A B => ContinuousLinearMap.ext fun x => hext _ _ fun n => by
      simp [hL, mul_apply_eq_comp]), fun A v w => ?_⟩
  change L A (T v w) = T (A v) w
  let F : ∀ v, E₂ →L[ℂ] E := fun v => (T v).mkContinuous ‖v‖ fun w => (norm_tensor_eq hT v w).le
  refine congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
    (f := (L A).comp (F v)) (g := F (A v))
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) ?_)) w
  rintro _ ⟨n, rfl⟩
  have hs : ∀ v : E₁, e (T v (b n)) = lp.single 2 n v := fun v => by
    rw [← e.apply_symm_apply (lp.single 2 n v)]
    exact congrArg e ((IsHilbertSum.mk hV htot).linearIsometryEquiv_symm_apply_single v).symm
  refine hext _ _ fun m => ?_
  change e (L A (T v (b n))) m = e (T (A v) (b n)) m
  rw [hL, hs, hs, lp.single_apply, lp.single_apply]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · simp [hmn]

/-- **The operators `A ⊗ 1` and `1 ⊗ B`.** -/
theorem exists_tensorOperators {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ (L : (E₁ →L[ℂ] E₁) →ₐ[ℂ] (E →L[ℂ] E)) (R : (E₂ →L[ℂ] E₂) →ₐ[ℂ] (E →L[ℂ] E)),
      (∀ A v w, L A (T v w) = T (A v) w) ∧ ∀ B v w, R B (T v w) = T v (B w) := by
  obtain ⟨L, hL⟩ := exists_tensorLeft hT hd
  obtain ⟨R, hR⟩ := exists_tensorLeft (T := T.flip)
    (fun v v' w w' => by rw [LinearMap.flip_apply, LinearMap.flip_apply, hT, mul_comm]) (by
      refine le_antisymm le_top (hd.ge.trans (Submodule.topologicalClosure_mono
        (Submodule.span_mono ?_)))
      rintro _ ⟨⟨v, w⟩, rfl⟩
      exact ⟨(w, v), rfl⟩)
  exact ⟨L, R, hL, fun B v w => by simpa using hR B w v⟩

/-- A family of unitary operators continuous at a set of vectors with dense span is strongly
continuous. -/
theorem isStrongOn_of_dense {X : Type*} [TopologicalSpace X] {u : X → unitary (E →L[ℂ] E)}
    {s : Set X} {S : Set E} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ v ∈ S, ContinuousOn (fun x => (u x : E →L[ℂ] E) v) s) : IsStrongOn u s := by
  let M : Submodule ℂ E :=
    { carrier := {v | ContinuousOn (fun x => (u x : E →L[ℂ] E) v) s}
      add_mem' := fun hv hw => (hv.add hw).congr fun x _ => by simp
      zero_mem' := by simp [continuousOn_const]
      smul_mem' := fun c v hv => (hv.const_smul c).congr fun x _ => by simp }
  have hM : IsClosed (M : Set E) := by
    refine isClosed_of_closure_subset fun v hv x₀ hx₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨v', hv', hvv⟩ := Metric.mem_closure_iff.1 hv (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 (hv' x₀ hx₀) (ε / 3) (by positivity)] with x hx
    have hd : ∀ y, dist ((u y : E →L[ℂ] E) v) ((u y : E →L[ℂ] E) v') < ε / 3 := fun y => by
      rwa [dist_eq_norm, ← map_sub, Unitary.norm_map, ← dist_eq_norm]
    linarith [dist_triangle ((u x : E →L[ℂ] E) v) ((u x : E →L[ℂ] E) v') ((u x₀ : E →L[ℂ] E) v),
      dist_triangle ((u x : E →L[ℂ] E) v') ((u x₀ : E →L[ℂ] E) v') ((u x₀ : E →L[ℂ] E) v), hd x,
      hd x₀, dist_comm ((u x₀ : E →L[ℂ] E) v) ((u x₀ : E →L[ℂ] E) v')]
  have := Submodule.topologicalClosure_minimal _ ((Submodule.span_le (p := M)).2 h) hM
  rw [hS] at this
  exact fun v => this (Submodule.mem_top (x := v))

/-- **The unitary operators `u ⊗ v`.** They multiply, carry phases to their sum and form strongly
continuous families. -/
theorem exists_tensorUnitary {T : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] E}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : E₁ × E₂ => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ θ : unitary (E₁ →L[ℂ] E₁) × unitary (E₂ →L[ℂ] E₂) →* unitary (E →L[ℂ] E),
      (∀ u v x y, (θ (u, v) : E →L[ℂ] E) (T x y) =
        T ((u : E₁ →L[ℂ] E₁) x) ((v : E₂ →L[ℂ] E₂) y)) ∧
      (∀ a b u v, θ (phase a * u, phase b * v) = phase (a + b) * θ (u, v)) ∧
      ∀ {X : Type} [TopologicalSpace X] (u : X → unitary (E₁ →L[ℂ] E₁))
        (v : X → unitary (E₂ →L[ℂ] E₂)) (s : Set X), IsStrongOn u s → IsStrongOn v s →
          IsStrongOn (fun x => θ (u x, v x)) s := by
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hext : ∀ {A B : E →L[ℂ] E}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => h q.1 q.2)
  have hext' : ∀ {A B : E →L[ℂ] E}, (∀ x y x' y', inner ℂ (A (T x y)) (T x' y') =
      inner ℂ (B (T x y)) (T x' y')) → A = B := fun {A B} h => hext fun x y =>
    ext_inner_right ℂ fun z => congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (A (T x y))) (g := innerSL ℂ (B (T x y))) hdense
      (forall_mem_range.2 fun q => h x y q.1 q.2))) z
  have hLs : ∀ A, L (star A) = star (L A) := fun A => hext' fun x y x' y' => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      hL, hT]
  have hRs : ∀ A, R (star A) = star (R A) := fun A => hext' fun x y x' y' => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      hR, hT]
  have hLu : ∀ u : unitary (E₁ →L[ℂ] E₁), L u ∈ unitary (E →L[ℂ] E) := fun u =>
    Unitary.mem_iff.2 ⟨by rw [← hLs, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← hLs, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩
  have hRu : ∀ u : unitary (E₂ →L[ℂ] E₂), R u ∈ unitary (E →L[ℂ] E) := fun u =>
    Unitary.mem_iff.2 ⟨by rw [← hRs, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one],
      by rw [← hRs, ← map_mul, Unitary.mul_star_self_of_mem u.2, map_one]⟩
  let θ : unitary (E₁ →L[ℂ] E₁) × unitary (E₂ →L[ℂ] E₂) →* unitary (E →L[ℂ] E) :=
    { toFun := fun p => ⟨L p.1, hLu p.1⟩ * ⟨R p.2, hRu p.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q => Subtype.ext (hext fun x y => by
        simp [mul_apply_eq_comp, hL, hR]) }
  have hθ : ∀ u v x y, (θ (u, v) : E →L[ℂ] E) (T x y) =
      T ((u : E₁ →L[ℂ] E₁) x) ((v : E₂ →L[ℂ] E₂) y) := fun u v x y => by
    simp [θ, mul_apply_eq_comp, hL, hR]
  refine ⟨θ, hθ, fun a b u v => Subtype.ext (hext fun x y => ?_), ?_⟩
  · simp [hθ, coe_phase, AddCircle.toCircle_add, smul_smul, mul_comm]
  intro X _ u v s hu hv
  refine isStrongOn_of_dense hd (forall_mem_range.2 fun q => ?_)
  simp only [hθ]
  exact ((T.mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact (norm_tensor_eq hT x y).le).continuous₂.comp_continuousOn ((hu q.1).prodMk (hv q.2)))

/-- **A Hilbert space of infinite dimension is its own tensor square.** -/
theorem exists_tensor_self (h : ¬ FiniteDimensional ℂ E) :
    ∃ T : E →ₗ[ℂ] E →ₗ[ℂ] E,
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : E × E => T q.1 q.2)).topologicalClosure = ⊤ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E
  have : Infinite s := by
    by_contra hs
    have : Finite s := not_infinite_iff_finite.1 hs
    have hd := b.dense_span
    have : FiniteDimensional ℂ (Submodule.span ℂ (range b)) :=
      FiniteDimensional.span_of_finite ℂ (finite_range b)
    rw [(Submodule.span ℂ (range b)).closed_of_finiteDimensional.submodule_topologicalClosure_eq]
      at hd
    exact h (LinearEquiv.finiteDimensional ((LinearEquiv.ofEq _ _ hd).trans Submodule.topEquiv))
  obtain ⟨e⟩ : Nonempty (s ≃ s × s) := Cardinal.eq.1 (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk s)])
  exact exists_tensor_of_hilbertBasis b b b e

end KTheory
