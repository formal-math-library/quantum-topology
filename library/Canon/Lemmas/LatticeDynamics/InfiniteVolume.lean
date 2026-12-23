/-
Limits of inner evolutions with unitary propagators.
-/
import Canon.Lemmas.LatticeDynamics.Propagator
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Limits of inner evolutions

Unitary propagators `U n` in a C⋆-algebra whose conjugations are uniformly Cauchy on a dense set
converge to a continuous cocycle of star automorphisms, and a weakly convergent family of bounded
functionals composed with the conjugations converges to the composite with the limit.

* `LatticeDynamics.exists_limit_automorphisms`: the limit evolution.
* `LatticeDynamics.star_mul_mul_eq_of_intertwines`: the transport of intertwined projections.
-/

open Set Filter
open scoped Topology

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A] {S : Set ℝ} {U : ℕ → ℝ → ℝ → A}

/-- A unitary intertwining two elements conjugates the second into the first. -/
theorem star_mul_mul_eq_of_intertwines {u p q : A} (hu : u ∈ unitary A) (h : q * u = u * p) :
    star u * q * u = p := by
  rw [mul_assoc, h, ← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]

/-- Conjugations that are uniformly Cauchy on a dense set are uniformly Cauchy on every
element. -/
theorem uniformCauchySeqOn_conj (hUu : ∀ n, ∀ s ∈ S, ∀ t ∈ S, U n s t ∈ unitary A) {D : Set A}
    (hD : Dense D) (hcauchy : ∀ a ∈ D, UniformCauchySeqOn
      (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2) atTop (S ×ˢ S)) (a : A) :
    UniformCauchySeqOn (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2) atTop
      (S ×ˢ S) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨b, hb, hab⟩ := Metric.dense_iff.1 hD a (ε / 3) (by positivity) |>.imp fun b h => h.symm
  rw [Metric.mem_ball, dist_eq_norm] at hab
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (hcauchy b hb) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  have hbd : ∀ k, ‖star (U k p.1 p.2) * a * U k p.1 p.2 - star (U k p.1 p.2) * b * U k p.1 p.2‖ ≤
      ‖b - a‖ := fun k => by
    rw [← sub_mul, ← mul_sub, norm_sub_rev b a]
    exact norm_star_mul_mul_le (hUu k _ hp.1 _ hp.2) _
  have h := hN m hm n hn p hp
  rw [dist_eq_norm] at h ⊢
  calc ‖star (U m p.1 p.2) * a * U m p.1 p.2 - star (U n p.1 p.2) * a * U n p.1 p.2‖
      = ‖(star (U m p.1 p.2) * a * U m p.1 p.2 - star (U m p.1 p.2) * b * U m p.1 p.2) +
          (star (U m p.1 p.2) * b * U m p.1 p.2 - star (U n p.1 p.2) * b * U n p.1 p.2) -
          (star (U n p.1 p.2) * a * U n p.1 p.2 - star (U n p.1 p.2) * b * U n p.1 p.2)‖ := by
        congr 1; abel
    _ ≤ ‖b - a‖ + ‖star (U m p.1 p.2) * b * U m p.1 p.2 - star (U n p.1 p.2) * b * U n p.1 p.2‖ +
          ‖b - a‖ :=
        (norm_sub_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add_left (hbd m) _)) (hbd n))
    _ < ε := by linarith

/-- **The limit evolution.** Conjugations by propagators that are uniformly Cauchy on a dense set
converge uniformly on every element to star automorphisms forming a continuous cocycle. -/
theorem exists_limit_automorphisms (hUu : ∀ n, ∀ s ∈ S, ∀ t ∈ S, U n s t ∈ unitary A)
    (hU1 : ∀ n, ∀ s ∈ S, U n s s = 1)
    (hUm : ∀ n, ∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, U n r t * U n s r = U n s t)
    (hUc : ∀ n, ContinuousOn (fun p : ℝ × ℝ => U n p.1 p.2) (S ×ˢ S)) {D : Set A} (hD : Dense D)
    (hcauchy : ∀ a ∈ D, UniformCauchySeqOn
      (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2) atTop (S ×ˢ S)) :
    ∃ α : ℝ → ℝ → (A ≃⋆ₐ[ℂ] A),
      (∀ a, TendstoUniformlyOn (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2)
        (fun p => α p.1 p.2 a) atTop (S ×ˢ S)) ∧
      (∀ s ∈ S, ∀ a, α s s a = a) ∧
      (∀ r ∈ S, ∀ s ∈ S, ∀ t ∈ S, ∀ a, α s t a = α s r (α r t a)) ∧
      ∀ a, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (S ×ˢ S) := by
  classical
  set c : ℕ → ℝ → ℝ → A → A := fun n s t a => star (U n s t) * a * U n s t
  set L : ℝ → ℝ → A → A := fun s t a => limUnder atTop fun n => c n s t a
  have hu := uniformCauchySeqOn_conj hUu hD hcauchy
  have hlim : ∀ {s t : ℝ}, s ∈ S → t ∈ S → ∀ a,
      Tendsto (fun n => c n s t a) atTop (𝓝 (L s t a)) := fun {s t} hs ht a =>
    tendsto_nhds_limUnder
      (cauchySeq_tendsto_of_complete ((hu a).cauchySeq (x := (s, t)) ⟨hs, ht⟩))
  have hunif : ∀ a, TendstoUniformlyOn (fun n (p : ℝ × ℝ) => c n p.1 p.2 a)
      (fun p => L p.1 p.2 a) atTop (S ×ˢ S) := fun a =>
    (hu a).tendstoUniformlyOn_of_tendsto fun p hp => hlim hp.1 hp.2 a
  have hid : ∀ s ∈ S, ∀ a, L s s a = a := fun s hs a =>
    tendsto_nhds_unique (hlim hs hs a) (by simp [c, hU1 _ s hs])
  have hcomp : ∀ {r s t : ℝ}, r ∈ S → s ∈ S → t ∈ S → ∀ a, L s t a = L s r (L r t a) := by
    intro r s t hr hs ht a
    refine tendsto_nhds_unique (hlim hs ht a) ?_
    have h1 : Tendsto (fun n => c n s r (c n r t a) - c n s r (L r t a)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.1 (hlim hr ht a))
      simp only [c, ← sub_mul, ← mul_sub]
      exact norm_star_mul_mul_le (hUu n s hs r hr) _
    have h2 := h1.add (hlim hs hr (L r t a))
    simp only [sub_add_cancel, zero_add] at h2
    refine h2.congr fun n => ?_
    simp only [c, ← hUm n r hr s hs t ht, star_mul, mul_assoc]
  let e : ∀ s t : ℝ, s ∈ S → t ∈ S → (A ≃⋆ₐ[ℂ] A) := fun s t hs ht =>
    { toFun := L s t
      invFun := L t s
      left_inv := fun a => by rw [← hcomp hs ht ht, hid t ht]
      right_inv := fun a => by rw [← hcomp ht hs hs, hid s hs]
      map_mul' := fun a b => tendsto_nhds_unique (hlim hs ht (a * b))
        (((hlim hs ht a).mul (hlim hs ht b)).congr fun n => by
          show star (U n s t) * a * U n s t * (star (U n s t) * b * U n s t) = _
          simp only [c, mul_assoc]
          rw [← mul_assoc (U n s t), Unitary.mul_star_self_of_mem (hUu n s hs t ht), one_mul])
      map_add' := fun a b => tendsto_nhds_unique (hlim hs ht (a + b))
        (((hlim hs ht a).add (hlim hs ht b)).congr fun n => by simp [c, mul_add, add_mul])
      map_star' := fun a => tendsto_nhds_unique (hlim hs ht (star a))
        ((hlim hs ht a).star.congr fun n => by simp [c, mul_assoc])
      map_smul' := fun z a => tendsto_nhds_unique (hlim hs ht (z • a))
        (((hlim hs ht a).const_smul z).congr fun n => by simp [c]) }
  set α : ℝ → ℝ → (A ≃⋆ₐ[ℂ] A) := fun s t =>
    if h : s ∈ S ∧ t ∈ S then e s t h.1 h.2 else StarAlgEquiv.refl ℂ A
  have hα : ∀ {s t : ℝ}, s ∈ S → t ∈ S → ∀ a, α s t a = L s t a := fun {s t} hs ht a => by
    simp only [α, dif_pos (And.intro hs ht)]
    rfl
  refine ⟨α, fun a => (hunif a).congr_right fun p hp => (hα hp.1 hp.2 a).symm,
    fun s hs a => by rw [hα hs hs, hid s hs],
    fun r hr s hs t ht a => by rw [hα hs ht, hα hs hr, hα hr ht, ← hcomp hr hs ht], fun a => ?_⟩
  refine ((hunif a).congr_right fun p hp => (hα hp.1 hp.2 a).symm).continuousOn
    (Frequently.of_forall fun n => ?_)
  exact ((hUc n).star.mul continuousOn_const).mul (hUc n)

/-- If bounded functionals `ω k` converge weakly to `ω₀` and elements `b k` converge in norm to
`b₀`, then `ω k (b k)` tends to `ω₀ b₀`. -/
theorem tendsto_functional_apply {ι : Type*} {l : Filter ι} {ω : ι → A →ₗ[ℂ] ℂ} {ω₀ : A → ℂ}
    {C : ℝ} (hC : ∀ k x, ‖ω k x‖ ≤ C * ‖x‖) (hω : ∀ x, Tendsto (fun k => ω k x) l (𝓝 (ω₀ x)))
    {b : ι → A} {b₀ : A} (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun k => ω k (b k)) l (𝓝 (ω₀ b₀)) := by
  have h : Tendsto (fun k => ω k (b k - b₀)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun k => hC k _) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hb).const_mul C
  simpa using h.add (hω b₀)

end LatticeDynamics
