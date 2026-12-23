/-
Degrees of the limits at the ends of a manifold and coherent signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Degrees of limits and coherent signs

Let the limits of operators at the ends of a manifold have degrees modulo two, such that the parity
of an operator over the cylinder is the sum of the degrees of its two limits.  Then the parity of an
operator over the manifold is the sum of the degrees of its limits, up to a constant.  There are
coherent signs for which a cylinder passes the ends on its side that stand before its own one, and
the manifold if it is joined to an outgoing end.

## Main definition

* `FurtherProofs.InstantonKnot.endSign ε r d a x k t`: the sign of a change of a limit.

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.isLocallyConstant`,
  `FurtherProofs.InstantonKnot.IsMoving.hasParity`: the parity does not depend on parameters.
* `FurtherProofs.InstantonKnot.exists_degree`: degrees of the limits over a cylinder.
* `FurtherProofs.InstantonKnot.HasEnds.exists_hasParity`: the parities over the manifold.
* `FurtherProofs.InstantonKnot.HasEnds.exists_orientsMoving_endSign`: **coherent signs exist**.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

section Factor

variable {κ R : Type*} {𝓛 : κ → Type*} [LinearOrder R] (ε : κ → ℝ) (r : κ → R)
  (d : ∀ k, 𝓛 k → ZMod 2)

/-- The sign of a change of the limit `x k` to `t` if the cylinder stands behind the manifold.  It
belongs to the order `r` of the ends on each side, to the degrees `d` of the limits and to the
parities `a` of the operators over the manifold. -/
noncomputable def endSign (a : (∀ k, 𝓛 k) → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) : ℤ :=
  (if ε k = 1 then (-1) ^ ((d k (x k) + d k t) * a x).val else 1) *
    (-1) ^ ((d k (x k) + d k t) * ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j)).val

private theorem neg_one_pow_add_val (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  revert a b
  decide

variable [Fintype κ]

/-- The end `k` passes the end `j`. -/
private noncomputable def passes (k j : κ) : ZMod 2 :=
  (if ε k = 1 then 1 else 0) + if ε j = ε k ∧ r j < r k then 1 else 0

private theorem endSign_eq (c : ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    endSign ε r d (fun x => c + ∑ j, d j (x j)) x k t = (-1) ^ ((d k (x k) + d k t) *
      ((if ε k = 1 then c else 0) + ∑ j, passes ε r k j * d j (x j))).val := by
  have h1 : ∑ᶠ (j) (_ : ε j = ε k ∧ r j < r k), d j (x j) =
      ∑ j, (if ε j = ε k ∧ r j < r k then 1 else 0) * d j (x j) := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => by rw [finsum_eq_if, ite_mul, one_mul, zero_mul]
  simp only [endSign, passes, add_mul, Finset.sum_add_distrib, h1]
  split_ifs
  · simp only [one_mul]
    rw [← neg_one_pow_add_val]
    ring_nf
  · simp

private theorem sum_update [DecidableEq κ] (c : κ → ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    ∑ j, c j * d j (update x k t j) = ∑ j, c j * d j (x j) + c k * (d k (x k) + d k t) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single k
    (fun j _ hj => by rw [update_of_ne hj, sub_self]) fun h => (h (Finset.mem_univ k)).elim,
    update_self, ← mul_sub, CharTwo.sub_eq_add, add_comm]

omit [Fintype κ] in
private theorem passes_self (k : κ) : passes ε r k k = if ε k = 1 then 1 else 0 := by
  simp [passes]

variable {ε r} in
omit [Fintype κ] in
/-- One of two ends passes the other one. -/
private theorem passes_add_passes (hε : ∀ k, ε k * ε k = 1)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) {j k : κ} (hjk : j ≠ k) :
    passes ε r k j + passes ε r j k = 1 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := rfl
  have h2 : (-1 : ℝ) ≠ 1 := by norm_num
  rcases mul_self_eq_one_iff.1 (hε j) with hj | hj <;>
    rcases mul_self_eq_one_iff.1 (hε k) with hk | hk
  · rcases lt_or_gt_of_ne fun h => hjk (hr j k (hj.trans hk.symm) h) with h | h <;>
      simp [passes, hj, hk, h, h.le, h1]
  · simp [passes, hj, hk, h2, h2.symm]
  · simp [passes, hj, hk, h2, h2.symm]
  · rcases lt_or_gt_of_ne fun h => hjk (hr j k (hj.trans hk.symm) h) with h | h <;>
      simp [passes, hj, hk, h, h.le, h2]

/-- The signs of changes of one limit. -/
private theorem endSign_update [DecidableEq κ] (c : ZMod 2) (x : ∀ k, 𝓛 k) (k : κ) (s t : 𝓛 k) :
    endSign ε r d (fun x => c + ∑ j, d j (x j)) (update x k s) k t *
        endSign ε r d (fun x => c + ∑ j, d j (x j)) x k s *
          endSign ε r d (fun x => c + ∑ j, d j (x j)) x k t =
      if ε k = 1 then (-1) ^ ((d k (x k) + d k s) * (d k s + d k t)).val else 1 := by
  have h (a b c p q : ZMod 2) : (-1 : ℤ) ^ ((b + c) * (p + q * (a + b))).val *
      (-1) ^ ((a + b) * p).val * (-1) ^ ((a + c) * p).val =
        (-1) ^ (q * ((a + b) * (b + c))).val := by
    revert a b c p q
    decide
  rw [endSign_eq, endSign_eq, endSign_eq, update_self, sum_update, ← add_assoc, h, passes_self]
  split_ifs <;> simp

variable {ε r} in
/-- The signs of changes of two limits. -/
private theorem endSign_update_comm [DecidableEq κ] (hε : ∀ k, ε k * ε k = 1)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (c : ZMod 2) (x : ∀ k, 𝓛 k) {j k : κ} (u : 𝓛 j)
    (t : 𝓛 k) (hjk : j ≠ k) :
    endSign ε r d (fun x => c + ∑ j, d j (x j)) (update x j u) k t *
        endSign ε r d (fun x => c + ∑ j, d j (x j)) x j u =
      (-1) ^ ((d j (x j) + d j u) * (d k (x k) + d k t)).val *
        (endSign ε r d (fun x => c + ∑ j, d j (x j)) (update x k t) j u *
          endSign ε r d (fun x => c + ∑ j, d j (x j)) x k t) := by
  have h (a b p q : ZMod 2) {v w : ZMod 2} (h : v + w = 1) :
      (-1 : ℤ) ^ (b * (p + v * a)).val * (-1) ^ (a * q).val =
        (-1) ^ (a * b).val * ((-1) ^ (a * (q + w * b)).val * (-1) ^ (b * p).val) := by
    revert a b p q v w
    decide
  simp only [endSign_eq, update_of_ne hjk, update_of_ne hjk.symm, sum_update, ← add_assoc]
  exact h _ _ _ _ (passes_add_passes hε hr hjk)

end Factor

variable {Z E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

omit [CompleteSpace F] in
/-- **The parity** of operators which move with a parameter is locally constant. -/
theorem IsMoving.isLocallyConstant {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟) {e : Z → ZMod 2}
    (he : ∀ z, HasParity (𝒟 z) (e z)) : IsLocallyConstant e :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass z).exists_isInvertible
    filter_upwards [(tendsto_moved h.continuous z S).eventually i.eventually_nhds] with z' i'
    exact (he z' (h.corner_moved_mem hS z') i').symm.trans (he z hS i)

/-- The parity does not change on a connected space of parameters. -/
theorem IsMoving.hasParity [PreconnectedSpace Z] {𝒟 : Z → Set (E →L[ℝ] F)} (h : IsMoving D 𝒟)
    {e : ZMod 2} {z₀ : Z} (he : HasParity (𝒟 z₀) e) (z : Z) : HasParity (𝒟 z) e := by
  choose f hf using fun z => (h.isOperatorClass z).exists_hasParity
  rw [he.unique (hf z₀) (h.isOperatorClass z₀),
    (h.isLocallyConstant hf).apply_eq_of_preconnectedSpace z₀ z]
  exact hf z

/-- **Degrees of limits** exist: the parity of the operators over a cylinder is the sum of the
degrees of their two limits. -/
theorem exists_degree {ι 𝓛 : Type*} {l : Filter ι} [l.NeBot] {Y : ι → Pieces E F (E × E) (F × F)}
    {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} (h : ∀ r s t, IsGlueing l Y (𝒟 r t) (𝒟 r s) (𝒟 s t))
    [TopologicalSpace 𝓛] {s₀ : 𝓛} {D : 𝓛 → E →L[ℝ] F} (hD : IsMoving D (𝒟 s₀)) :
    ∃ d : 𝓛 → ZMod 2, IsLocallyConstant d ∧ (∀ s t, HasParity (𝒟 s t) (d s + d t)) ∧
      ∀ s, HasParity (𝒟 s₀ s) 0 → d s = 0 := by
  choose d hd using fun s => (h s₀ s₀ s).second.exists_hasParity
  refine ⟨d, hD.isLocallyConstant hd, fun s t => ?_,
    fun s hs => (hd s).unique hs (h s₀ s₀ s).second⟩
  obtain ⟨e, he⟩ := (h s s t).second.exists_hasParity
  rwa [(hd t).unique ((h s₀ s t).hasParity (hd s) he) (h s₀ s₀ t).second, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {l : Filter ι} [l.NeBot] {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {𝓛 : κ → Type*}
  {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)} {d : ∀ k, 𝓛 k → ZMod 2}

/-- **The parities** of the operators over a manifold are the sums of the degrees of their limits,
up to a constant. -/
theorem HasEnds.exists_hasParity {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} (h : HasEnds l P Y 𝒟 𝒟₀)
    (hd : ∀ k s t, HasParity (𝒟₀ k s t) (d k s + d k t)) :
    ∃ c, ∀ x, HasParity (𝒟 x) (c + ∑ k, d k (x k)) := by
  rcases isEmpty_or_nonempty (∀ k, 𝓛 k) with _ | ⟨⟨y⟩⟩
  · exact ⟨0, isEmptyElim⟩
  choose f hf using fun x => (h.isOperatorClass x).exists_hasParity
  have h0 : (2 : ZMod 2) = 0 := rfl
  have h1 (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
      f (update x k t) + ∑ j, d j (update x k t j) = f x + ∑ j, d j (x j) := by
    have h2 := sum_update d 1 x k t
    simp only [Pi.one_apply, one_mul] at h2
    rw [(hf _).unique ((h.isGlueing x k t).hasParity (hf x) (hd k _ _)) (h.isOperatorClass _), h2]
    linear_combination (d k (x k) + d k t) * h0
  refine ⟨f y + ∑ k, d k (y k), fun x => ?_⟩
  have h2 : f y + ∑ k, d k (y k) + ∑ k, d k (x k) = f x := by
    linear_combination eq_of_update (f := fun x => f x + ∑ j, d j (x j)) h1 y x +
      (∑ k, d k (x k)) * h0
  exact h2 ▸ hf x

variable [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] [∀ k, CompleteSpace (E₀ k)]
  [∀ k, CompleteSpace (F₀ k)] {𝒟 : (∀ k, 𝓛 k) → Z → Set (E →L[ℝ] F)}
  {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {R : Type*} [LinearOrder R] {ε : κ → ℝ}
  {r : κ → R}

/-- **Coherent signs exist** for all parameters of a simply connected space, if the ends on each
side are ordered and if the signs over the cylinders multiply in the order of time. -/
theorem HasEnds.exists_orientsMoving_endSign (h : ∀ z, HasEnds l P Y (fun x => 𝒟 x z) 𝒟₀)
    (hD : ∀ x, IsMoving D (𝒟 x)) (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
    (hY : ∀ k r s t, ∃ᶠ a in l, Multiplies l (Y k a)
      (if ε k = 1 then (-1) ^ ((d k r + d k s) * (d k s + d k t)).val else 1) (𝒟₀ k r t)
      (σ₀ k r t) (𝒟₀ k r s) (σ₀ k r s) (𝒟₀ k s t) (σ₀ k s t))
    (hd : ∀ k s t, HasParity (𝒟₀ k s t) (d k s + d k t)) (hε : ∀ k, ε k * ε k = 1)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) :
    ∃ c, (∀ x z, HasParity (𝒟 x z) (c + ∑ k, d k (x k))) ∧
      ∃ σ : (∀ k, 𝓛 k) → Z → BorderFunction E F, (∀ x, OrientsMoving D (𝒟 x) (σ x)) ∧
        ∀ x k t z, Multiplies l (P k) (endSign ε r d (fun x => c + ∑ k, d k (x k)) x k t)
          (𝒟 (update x k t) z) (σ (update x k t) z) (𝒟 x z) (σ x z) (𝒟₀ k (x k) t)
          (σ₀ k (x k) t) := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨c, hc⟩ := (h z₀).exists_hasParity hd
  refine ⟨c, fun x => (hD x).hasParity (hc x), exists_orientsMoving h hD hσ₀ hY hd (fun x k t => ?_)
    (endSign_update ε r d c) fun x j k u t => endSign_update_comm d hε hr c x u t⟩
  rw [endSign_eq]
  exact neg_one_pow_mul_self _

end FurtherProofs.InstantonKnot
