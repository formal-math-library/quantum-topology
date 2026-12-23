/-
The limits of the graphs of the multiples of a polynomial section are the normal cone of its zeros.
-/
import Canon.Lemmas.ComplementaryLemmas.NormalCone.Symbol
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity

/-!
# The normal cone of the zeros of a polynomial section

Let `s : ℂ ^ α → ℂ ^ β` be polynomial, and let `I` be the ideal of its components.  The normal cone
of the scheme `s = 0` is the spectrum of the associated graded ring `⨁ I ^ k / I ^ (k + 1)`, a
closed subscheme of `ℂ ^ α × ℂ ^ β` by the functions on `ℂ ^ α` and the classes of the components of
`s` in degree one.  Its points are the limits of the graphs of the multiples `c • s` for `c → ∞`:
the graphs and the cone are the fibres of the deformation to the normal cone, whose general part is
dense, for the topology of the complex numbers too.

## Main results

* `GromovWitten.exists_ringHom_of_mem_closure`: the limits are points of the normal cone.
* `GromovWitten.mem_closure_graph_iff`: the limits are exactly the points of the normal cone.
-/

noncomputable section

open MvPolynomial Topology Filter Ideal.AssociatedGradedRing

namespace GromovWitten

variable {α β : Type*} (s : β → MvPolynomial α ℂ)

/-- The ideal of the zeros of a polynomial section. -/
abbrev zeroIdeal : Ideal (MvPolynomial α ℂ) := Ideal.span (Set.range s)

/-- A component of the section lies in the first power of the ideal. -/
theorem mem_zeroIdeal (i : β) : s i ∈ zeroIdeal s ^ 1 := by
  rw [pow_one]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- The coordinates on the Rees algebra: those of the base and the components of the section in
degree one. -/
def reesCoordinates : MvPolynomial (α ⊕ β) ℂ →+* reesAlgebra (zeroIdeal s) :=
  eval₂Hom (algebraMap ℂ _) (Sum.elim (fun j => algebraMap (MvPolynomial α ℂ) _ (X j)) fun i =>
    ⟨Polynomial.monomial 1 (s i), reesAlgebra.monomial_mem.2 (mem_zeroIdeal s i)⟩)

/-- The values of the elements of the Rees algebra on the graph of a multiple of the section. -/
theorem eval_reesCoordinates (x : α → ℂ) (c : ℂ) (q : MvPolynomial (α ⊕ β) ℂ) :
    (reesCoordinates s q : Polynomial (MvPolynomial α ℂ)).eval₂ (eval x) c =
      eval (Sum.elim x fun i => c * eval x (s i)) q := by
  have : ((Polynomial.eval₂RingHom (eval x) c).comp (reesAlgebra (zeroIdeal s)).val.toRingHom).comp
      (reesCoordinates s) = eval (Sum.elim x fun i => c * eval x (s i)) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) fun v => ?_
    · simp [reesCoordinates]
    · obtain j | i := v
      · simp [reesCoordinates]
      · simp [reesCoordinates, mul_comm]
  exact congrArg (fun f => f q) this

/-- The functions on the base are coordinates on the Rees algebra. -/
theorem reesCoordinates_rename (p : MvPolynomial α ℂ) :
    reesCoordinates s (rename Sum.inl p) = algebraMap _ _ p := by
  have : (reesCoordinates s).comp (rename Sum.inl).toRingHom =
      algebraMap (MvPolynomial α ℂ) (reesAlgebra (zeroIdeal s)) := by
    refine MvPolynomial.ringHom_ext (fun z => ?_) fun v => ?_
    · simp [reesCoordinates]
      rfl
    · simp [reesCoordinates]
  exact congrArg (fun f => f p) this

/-- The coordinates generate the Rees algebra. -/
theorem surjective_reesCoordinates : Function.Surjective (reesCoordinates s) := by
  have h : ∀ q ∈ reesAlgebra (zeroIdeal s), ∃ g, (reesCoordinates s g : Polynomial _) = q := by
    intro q hq
    rw [← adjoin_monomial_eq_reesAlgebra] at hq
    induction hq using Algebra.adjoin_induction with
    | mem q hq =>
      obtain ⟨a, ha, rfl⟩ := hq
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨X (Sum.inr i), by simp [reesCoordinates]⟩
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨f, hf⟩ := ha
        obtain ⟨g, hg⟩ := hb
        exact ⟨f + g, by rw [map_add, map_add, ← hf, ← hg]; rfl⟩
      | smul r a _ ha =>
        obtain ⟨f, hf⟩ := ha
        refine ⟨rename Sum.inl r * f, ?_⟩
        rw [map_mul, reesCoordinates_rename, map_smul, ← hf, Algebra.smul_def]
        rfl
    | algebraMap r => exact ⟨rename Sum.inl r, by rw [reesCoordinates_rename]; rfl⟩
    | add p q _ _ hp hq =>
      obtain ⟨f, rfl⟩ := hp
      obtain ⟨g, rfl⟩ := hq
      exact ⟨f + g, by rw [map_add]; rfl⟩
    | mul p q _ _ hp hq =>
      obtain ⟨f, rfl⟩ := hp
      obtain ⟨g, rfl⟩ := hq
      exact ⟨f * g, by rw [map_mul]; rfl⟩
  exact fun q => (h q q.2).imp fun g hg => Subtype.ext hg

/-- An element of the Rees algebra whose coefficients lie in the next powers of the ideal vanishes
in the associated graded ring. -/
theorem mk_eq_zero_of_coeff_mem {R : Type*} [CommRing R] {I : Ideal R} (q : reesAlgebra I)
    (hq : ∀ k, (q : Polynomial R).coeff k ∈ I ^ (k + 1)) :
    (Ideal.Quotient.mk _ q : I.AssociatedGradedRing) = 0 := by
  have hsum : q = ∑ k ∈ (q : Polynomial R).support,
      (⟨Polynomial.monomial k ((q : Polynomial R).coeff k), reesAlgebra.monomial_mem.2 (q.2 k)⟩ :
        reesAlgebra I) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact Polynomial.as_sum_support _)
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero fun k _ => (ComplementaryLemmas.class_eq_zero_iff k ⟨_, q.2 k⟩).2 (hq k)

/-- A limit of the graphs of the multiples of a polynomial section is a point of the normal cone. -/
theorem exists_ringHom_of_mem_closure {x : α → ℂ} {y : β → ℂ} (h : ∀ r : ℝ, (x, y) ∈
      closure {p : (α → ℂ) × (β → ℂ) | ∃ c : ℂ, r ≤ ‖c‖ ∧ p.2 = fun i => c * eval p.1 (s i)}) :
    ∃ χ : (zeroIdeal s).AssociatedGradedRing →+* ℂ,
      (∀ p : MvPolynomial α ℂ, χ (algebraMap _ _ p) = eval x p) ∧
        ∀ i, χ (mk (zeroIdeal s) 1 ⟨s i, mem_zeroIdeal s i⟩) = y i := by
  have hker : ∀ q ∈ RingHom.ker (reesCoordinates s), eval (Sum.elim x y) q = 0 := by
    intro q hq
    set T := {p : (α → ℂ) × (β → ℂ) | eval (Sum.elim p.1 p.2) q = 0} with hT
    have hc : IsClosed T := by
      have h1 : Continuous fun p : (α → ℂ) × (β → ℂ) => Sum.elim p.1 p.2 :=
        continuous_pi fun v => by cases v <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
      have h2 : Continuous fun p : (α → ℂ) × (β → ℂ) => eval (Sum.elim p.1 p.2) q :=
        (MvPolynomial.continuous_eval q).comp h1
      exact isClosed_eq h2 continuous_const
    suffices hxy : (x, y) ∈ T from hxy
    refine closure_minimal (fun p hp => ?_) hc (h 0)
    obtain ⟨c, -, hp⟩ := hp
    rw [hT, Set.mem_ofPred_eq, hp, ← eval_reesCoordinates, RingHom.mem_ker.1 hq]
    simp
  have hzero : ∀ i, eval x (s i) = 0 := by
    intro i
    have h1 : ∀ r : ℝ, r * ‖eval x (s i)‖ ≤ ‖y i‖ := by
      intro r
      set T := {p : (α → ℂ) × (β → ℂ) | r * ‖eval p.1 (s i)‖ ≤ ‖p.2 i‖} with hT
      have hc : IsClosed T := isClosed_le (continuous_const.mul
          ((MvPolynomial.continuous_eval (s i)).comp continuous_fst).norm) (by fun_prop)
      suffices hxy : (x, y) ∈ T from hxy
      refine closure_minimal (fun p hp => ?_) hc (h r)
      obtain ⟨c, hc, hp⟩ := hp
      rw [hT, Set.mem_ofPred_eq, hp, norm_mul]
      gcongr
    by_contra h0
    have h2 := h1 ((‖y i‖ + 1) / ‖eval x (s i)‖)
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0)] at h2
    linarith
  -- the values of the coordinates give a character of the Rees algebra
  let ψ : reesAlgebra (zeroIdeal s) →+* ℂ :=
    (reesCoordinates s).liftOfSurjective (surjective_reesCoordinates s)
      ⟨eval (Sum.elim x y), hker⟩
  have hψ : ∀ q, ψ (reesCoordinates s q) = eval (Sum.elim x y) q :=
    RingHom.liftOfSurjective_comp_apply _ _ _
  have hψ' : ∀ p : MvPolynomial α ℂ, ψ (algebraMap _ _ p) = eval x p := fun p => by
    rw [← reesCoordinates_rename, hψ, eval_rename]
    rfl
  refine ⟨Ideal.Quotient.lift _ ψ fun a ha => ?_, fun p => hψ' p, fun i => ?_⟩
  · have hle : (zeroIdeal s).map (algebraMap _ (reesAlgebra (zeroIdeal s))) ≤ RingHom.ker ψ := by
      refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact (hψ' (s i)).trans (hzero i)
    exact hle ha
  · have hX : reesCoordinates s (X (Sum.inr i)) =
        ⟨Polynomial.monomial 1 (s i), reesAlgebra.monomial_mem.2 (mem_zeroIdeal s i)⟩ :=
      eval₂Hom_X' _ _ _
    exact (congrArg ψ hX).symm.trans ((hψ _).trans (eval_X _))

/-- Let a polynomial in one more variable vanish on the points `(t, a, t⁻¹ s a)`.  Then its constant
coefficient is zero in the associated graded ring. -/
theorem mk_reesCoordinates_coeff_zero {P : Polynomial (MvPolynomial (α ⊕ β) ℂ)}
    (hP : ∀ a, ∀ c : ℂ, c ≠ 0 → P.eval₂ (eval (Sum.elim a fun i => c * eval a (s i))) c⁻¹ = 0) :
    (Ideal.Quotient.mk _ (reesCoordinates s (P.coeff 0)) : (zeroIdeal s).AssociatedGradedRing) =
      0 := by
  set N := P.natDegree
  have hQ : ∑ j ∈ Finset.range (N + 1), (Polynomial.X ^ (N - j) *
      (reesCoordinates s (P.coeff j) : Polynomial (MvPolynomial α ℂ))) = 0 := by
    refine Polynomial.ext fun n => MvPolynomial.funext fun a => ?_
    rw [← Polynomial.coeff_map, Polynomial.eq_zero_of_infinite_isRoot (Polynomial.map _ _)
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun c hc => ?_)]
    · simp
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
      have hc : c ≠ 0 := hc
      have h := hP a c hc
      rw [Polynomial.eval₂_eq_sum_range] at h
      rw [← mul_zero (c ^ N), ← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, eval_reesCoordinates, pow_sub₀ c hc hj,
        inv_pow]
      ring
  refine mk_eq_zero_of_coeff_mem _ fun k => ?_
  have hcoeff (j : ℕ) (hj : j ≤ N) (q : Polynomial (MvPolynomial α ℂ)) :
      (Polynomial.X ^ (N - j) * q).coeff (N + k) = q.coeff (k + j) := by
    rw [show N + k = k + j + (N - j) by omega, Polynomial.coeff_X_pow_mul]
  have h := congrArg (fun q => q.coeff (N + k)) hQ
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h
  rw [Finset.sum_range_succ', hcoeff 0 N.zero_le, add_zero] at h
  rw [eq_neg_of_add_eq_zero_right h]
  refine neg_mem (sum_mem fun j hj => ?_)
  rw [hcoeff _ (Finset.mem_range.1 hj)]
  exact Ideal.pow_le_pow_right (by omega) ((reesCoordinates s (P.coeff (j + 1))).2 _)

/-- **The limits of the graphs of the multiples of a polynomial section are the points of the normal
cone of its zeros**: the homomorphisms from `⨁ I ^ k / I ^ (k + 1)` to the complex numbers, given by
a point `x` and by the values `y` on the classes of the components of the section. -/
theorem mem_closure_graph_iff [Finite α] [Finite β] {x : α → ℂ} {y : β → ℂ} :
    (∀ r : ℝ, (x, y) ∈
      closure {p : (α → ℂ) × (β → ℂ) | ∃ c : ℂ, r ≤ ‖c‖ ∧ p.2 = fun i => c * eval p.1 (s i)}) ↔
    ∃ χ : (zeroIdeal s).AssociatedGradedRing →+* ℂ,
      (∀ p : MvPolynomial α ℂ, χ (algebraMap _ _ p) = eval x p) ∧
        ∀ i, χ (mk (zeroIdeal s) 1 ⟨s i, mem_zeroIdeal s i⟩) = y i := by
  refine ⟨exists_ringHom_of_mem_closure s, fun ⟨χ, hx, hy⟩ r => ?_⟩
  have hχ : ∀ q, χ (Ideal.Quotient.mk _ (reesCoordinates s q)) = eval (Sum.elim x y) q := by
    intro q
    have hin (p : MvPolynomial α ℂ) :
        χ (Ideal.Quotient.mk _ (reesCoordinates s (rename Sum.inl p))) = eval x p := by
      rw [reesCoordinates_rename]
      exact hx p
    have : (χ.comp (Ideal.Quotient.mk _)).comp (reesCoordinates s) = eval (Sum.elim x y) := by
      refine MvPolynomial.ringHom_ext (fun z => ?_) fun v => ?_
      · have h := hin (C z)
        rw [rename_C, eval_C] at h
        rw [eval_C]
        exact h
      · obtain j | i := v
        · have h := hin (X j)
          rw [rename_X, eval_X] at h
          rw [eval_X]
          exact h
        · rw [eval_X]
          exact (congrArg (χ.comp (Ideal.Quotient.mk _)) (eval₂Hom_X' _ _ _)).trans (hy i)
    exact congrArg (fun f => f q) this
  set w : Option (α ⊕ β) → ℂ := fun o => o.elim 0 (Sum.elim x y) with hw
  have key : w ∈ closure {u : Option (α ⊕ β) → ℂ |
      (∀ q ∈ Set.range fun i => X none * X (some (Sum.inr i)) - rename (some ∘ Sum.inl) (s i),
        eval u q = 0) ∧
      ∃ q ∈ ({X none} : Set (MvPolynomial (Option (α ⊕ β)) ℂ)), eval u q ≠ 0} := by
    refine FurtherTheory.mem_closure_of_forall_eval_eq_zero fun p hp => ?_
    have hev (t : ℂ) (v : α ⊕ β → ℂ) : eval (fun o => o.elim t v) p =
        (optionEquivLeft ℂ (α ⊕ β) p).eval₂ (eval v) t := by
      have : (Polynomial.eval₂RingHom (eval v) t).comp
          (optionEquivLeft ℂ (α ⊕ β)).toAlgHom.toRingHom = eval fun o => o.elim t v := by
        refine MvPolynomial.ringHom_ext (fun z => ?_) fun o => ?_
        · simp
        · cases o <;> simp
      exact (congrArg (fun f => f p) this).symm
    rw [hw, hev, Polynomial.eval₂_at_zero, ← hχ, mk_reesCoordinates_coeff_zero, map_zero]
    intro a c hc
    rw [← hev]
    refine hp _ ?_ ⟨_, rfl, ?_⟩
    · rintro _ ⟨i, rfl⟩
      simp only [map_sub, map_mul, eval_X, Option.elim_none, Option.elim_some, Sum.elim_inr,
        eval_rename]
      rw [inv_mul_cancel_left₀ hc]
      exact sub_eq_zero.2 rfl
    · simpa using hc
  have hO : IsOpen {u : Option (α ⊕ β) → ℂ | |r| * ‖u none‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have h := hO.inter_closure ⟨by simp [hw], key⟩
  have hf : Continuous fun u : Option (α ⊕ β) → ℂ =>
      ((fun j => u (some (Sum.inl j)), fun i => u (some (Sum.inr i))) : (α → ℂ) × (β → ℂ)) := by
    fun_prop
  have h1 := map_mem_closure
    (t := {p : (α → ℂ) × (β → ℂ) | ∃ c : ℂ, r ≤ ‖c‖ ∧ p.2 = fun i => c * eval p.1 (s i)}) hf h
    fun u ⟨hu, hus, q, hq, hu0⟩ => ?_
  · exact h1
  · obtain rfl : q = X none := hq
    rw [eval_X] at hu0
    refine ⟨(u none)⁻¹, ?_, funext fun i => ?_⟩
    · rw [norm_inv, ← one_div, le_div_iff₀ (norm_pos_iff.2 hu0)]
      exact (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _)).trans (le_of_lt hu)
    · have h2 := hus _ ⟨i, rfl⟩
      simp only [map_sub, map_mul, eval_X, eval_rename] at h2
      exact (eq_inv_mul_iff_mul_eq₀ hu0).2 (sub_eq_zero.1 h2)

end GromovWitten
