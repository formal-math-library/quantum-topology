import Canon.Lemmas.QuantumGroup.ClusterRealisation.CoordinateRun
import Canon.Published3.Cluster.ArrowMatrix
import Canon.Skein.Cluster.FockGoncharov.Mutation

/-!
# Green mutations of tropical seeds

A tropical seed is a family `c` of vectors in a lattice with an integer form `ω`.  Its arrows are
those of the quiver with the matrix `ω / 2`, its green mutation is the mutation of lattice seeds,
and a run of green mutations is computed by the c-vectors.

## Main results

* `Published3.Links.GreenMutation.arrowMatrix_iff`: the arrows.
* `Published3.Links.GreenMutation.step_eq_mutate`: one mutation.
* `Published3.Links.GreenMutation.greenRun_eq`: a run of mutations.
-/

open Cluster

namespace Published3.Links.GreenMutation

variable {I L : Type*} [AddCommGroup L] {ω : L →+ L →+ ℤ} {c : I → L}

/-- **The arrows of a tropical seed** are those of the quiver without loops and 2-cycles whose
matrix is half the form, when the form is even on the vectors of the seed. -/
theorem arrowMatrix_iff (hω : ∀ a b, ω b a = -ω a b) (h2 : ∀ i j, Even (ω (c i) (c j)))
    (a : I → I → ℕ) :
    ((∀ i j, a i j = 0 ∨ a j i = 0) ∧ ∀ i j, 2 * arrowMatrix a i j = ω (c i) (c j)) ↔
      ∀ i j, (a i j : ℤ) = GreenRun.arrows ω c i j := by
  simp only [arrowMatrix, Matrix.of_apply, GreenRun.arrows]
  refine ⟨fun h i j => ?_, fun h => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have h₁ := h.1 i j
    have h₂ := h.2 i j
    omega
  all_goals
    have h₁ := h i j
    have h₂ := h j i
    have h₃ := hω (c i) (c j)
    obtain ⟨m, hm⟩ := h2 i j
    omega

/-- **The green mutation of a tropical seed is the mutation of lattice seeds**, when the vectors are
the basis of a lattice seed with multipliers `1` and `ω` is twice its form, the arguments
exchanged. -/
theorem step_eq_mutate [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
    (s : ClusterEnsemble.LatticeSeed I Λ) (hd : ∀ i, s.d i = 1) {ω : Λ →+ Λ →+ ℤ}
    (hω : ∀ x y, (ω x y : ℚ) = 2 * s.form y x) {k : I} (hk : k ∉ s.frozen) :
    GreenRun.step ω s.basis k = (s.mutate k hk).basis := by
  funext j
  obtain ⟨n, hn⟩ := s.integral j k fun h => hk h.2
  have hε : s.toSeed.ε j k = n := hn
  have h : ω (s.basis k) (s.basis j) = 2 * n := by
    have := hω (s.basis k) (s.basis j)
    rw [← mul_one (s.form _ _), ← Int.cast_one, ← hd k, hn] at this
    exact_mod_cast this
  refine Eq.trans ?_ (s.mutationAut_basis k j).symm
  rw [GreenRun.step, GreenRun.arrows, h, hε, Int.floor_intCast,
    show max 0 (2 * n) / 2 = max n 0 by omega]

variable [DecidableEq I] [Fintype I]

/-- One mutation of an exchange matrix with coefficients, at a nonnegative coefficient vector: the
principal part changes like the exchange matrix, and the coefficient vectors like a tropical
seed. -/
theorem mutateExchange_extension {ε : I → I → ℚ} {k : I} (hk : ∀ i, ∃ e : ℤ, ε k i = e)
    {C : I → I → ℤ} (hpos : 0 ≤ C k)
    (hC : ∀ i j, (ω (∑ x, C i x • c x) (∑ x, C j x • c x) : ℚ) = 2 * ε i j)
    {E : I ⊕ I → I ⊕ I → ℚ} (hl : ∀ a b, E (.inl a) (.inl b) = ε b a)
    (hr : ∀ a x, E (.inl a) (.inr x) = C a x) :
    ∃ C' : I → I → ℤ,
      (∀ a b, CoordinateSeed.mutateExchange E (.inl k) (.inl a) (.inl b) =
        CoordinateSeed.mutateExchange ε k b a) ∧
      (∀ a x, CoordinateSeed.mutateExchange E (.inl k) (.inl a) (.inr x) = C' a x) ∧
      GreenRun.step ω (fun a => ∑ x, C a x • c x) k = fun a => ∑ x, C' a x • c x := by
  choose e he using hk
  refine ⟨fun a x => if a = k then -C k x else C a x + max (e a) 0 * C k x, fun a b => ?_,
    fun a x => ?_, funext fun a => ?_⟩
  · simp only [CoordinateSeed.mutateExchange, hl, Sum.inl.injEq, mul_comm (ε k a), or_comm]
    split_ifs with h₁ h₂
    · rfl
    · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos ha, abs_of_pos hb, mul_comm]
      · rw [abs_of_neg ha, abs_of_neg hb, neg_mul_comm, mul_comm]
    · rfl
  · have h0 : (0 : ℚ) ≤ C k x := Int.cast_nonneg (hpos x)
    rcases eq_or_ne a k with rfl | ha
    · simp [CoordinateSeed.mutateExchange, hr]
    simp only [CoordinateSeed.mutateExchange, hl, hr, he, Sum.inl.injEq, reduceCtorEq, ha, or_self,
      if_false, Int.cast_add, Int.cast_mul, Int.cast_max, Int.cast_zero]
    rcases le_or_gt (e a : ℚ) 0 with h | h
    · rw [if_neg (mul_nonpos_of_nonpos_of_nonneg h h0).not_gt, max_eq_right h, zero_mul, add_zero]
    · rw [abs_of_pos h, max_eq_left h.le]
      refine ite_eq_left_iff.2 fun h' => ?_
      rw [le_antisymm (nonpos_of_mul_nonpos_right (not_lt.1 h') h) h0, mul_zero, add_zero]
  · rcases eq_or_ne a k with rfl | ha
    · simp
    have h := hC k a
    rw [he] at h
    have h' : ω (∑ x, C k x • c x) (∑ x, C a x • c x) = 2 * e a := by exact_mod_cast h
    rw [GreenRun.step_of_ne _ _ ha, GreenRun.arrows, h', show max 0 (2 * e a) / 2 = max (e a) 0 by
      omega]
    simp only [ha, if_false, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

/-- A run of green mutations, computed with an exchange matrix with coefficients. -/
theorem extension_mutations (hω : ∀ a b, ω b a = -ω a b) (ks : List I) {ε : I → I → ℚ}
    (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e) {C : I → I → ℤ}
    (hC : ∀ i j, (ω (∑ x, C i x • c x) (∑ x, C j x • c x) : ℚ) = 2 * ε i j)
    {E : I ⊕ I → I ⊕ I → ℚ} (hl : ∀ a b, E (.inl a) (.inl b) = ε b a)
    (hr : ∀ a x, E (.inl a) (.inr x) = C a x)
    (hpos : ∀ v ∈ ks.mapIdx fun j v x =>
      ⌊mutatedExchange E ((ks.take j).map Sum.inl) (.inl v) (.inr x)⌋, 0 ≤ v) :
    (∀ a, GreenRun.seedAfter ω (fun a => ∑ x, C a x • c x) ks a =
      ∑ x, ⌊mutatedExchange E (ks.map Sum.inl) (.inl a) (.inr x)⌋ • c x) ∧
    GreenRun.args ω (fun a => ∑ x, C a x • c x) ks = (ks.mapIdx fun j v x =>
      ⌊mutatedExchange E ((ks.take j).map Sum.inl) (.inl v) (.inr x)⌋).map
        fun v => ∑ x, v x • c x := by
  induction ks generalizing ε C E with
  | nil => exact ⟨fun a => by simp [mutatedExchange, hr], rfl⟩
  | cons k ks ih =>
    have hk := hint k (List.mem_cons_self ..)
    rw [List.mapIdx_cons, List.forall_mem_cons] at hpos
    obtain ⟨C', h₁, h₂, h₃⟩ := mutateExchange_extension hk (C := C)
      (by simpa [mutatedExchange, hr] using hpos.1) hC hl hr
    have hC' : ∀ i j, (ω (∑ x, C' i x • c x) (∑ x, C' j x • c x) : ℚ) =
        2 * CoordinateSeed.mutateExchange ε k i j := fun i j => by
      have hη : ∀ a b, (-ω) b a = ω a b := fun a b => by
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hω a b, neg_neg]
      have h := QuasiRFactorisation.form_greenStep (ω := -ω) (C := fun a => ∑ x, C a x • c x)
        (fun a b => by simp [hω a b]) (fun i j => by rw [hη]; exact hC j i) hk j i
      rwa [neg_neg, h₃, hη] at h
    obtain ⟨h₄, h₅⟩ := ih (fun w hw => QuasiRFactorisation.mutateExchange_integral_row
      {w | w ∈ k :: ks} hint (List.mem_cons_self ..) (List.mem_cons_of_mem _ hw)) hC' h₁ h₂
      (by simpa [mutatedExchange] using hpos.2)
    refine ⟨fun a => ?_, ?_⟩
    · rw [GreenRun.seedAfter_cons, h₃, h₄]
      rfl
    · rw [GreenRun.args_cons, h₃, h₅, List.mapIdx_cons, List.map_cons]
      simp [mutatedExchange, hr]

variable (ks : List I) {ε : I → I → ℚ} (hω : ∀ a b, ω b a = -ω a b)
  (hint : ∀ v ∈ ks, ∀ i, ∃ e : ℤ, ε v i = e) (hc : ∀ i j, (ω (c i) (c j) : ℚ) = 2 * ε i j)
  (hpos : ∀ v ∈ cVectorsAlong ε ks, 0 ≤ v)

include hω hint hc hpos

/-- **A run of green mutations is computed by the c-vectors**, if these are nonnegative at every
mutation: they are the coefficients of the final vectors, and of those at which the mutations take
place, in the vectors of the first seed. -/
theorem greenRun_eq :
    (∀ i, GreenRun.seedAfter ω c ks i = ∑ j, cVectors (fun a b => ε b a) ks i j • c j) ∧
      GreenRun.args ω c ks = (cVectorsAlong ε ks).map fun v => ∑ j, v j • c j := by
  have hc' : (fun a => ∑ x, (if a = x then 1 else 0 : ℤ) • c x) = c := by
    funext a
    simp
  have h := extension_mutations (c := c) hω ks hint (C := fun a x => if a = x then 1 else 0)
    (fun i j => by rw [congrFun hc' i, congrFun hc' j]; exact hc i j)
    (E := principalExtension fun a b => ε b a) (fun a b => rfl)
    (fun a x => by simp [principalExtension]) hpos
  rwa [hc'] at h

end Published3.Links.GreenMutation
