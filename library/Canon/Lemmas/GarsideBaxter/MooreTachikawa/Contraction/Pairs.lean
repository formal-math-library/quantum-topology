/-
The diagonal actions of pairs of factors and the radical of their moment ideal.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Averaging
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Diagonal

/-!
# Pairs of factors

For distinct factors `i k`, `j k` of a Hamiltonian algebra the diagonal copies of the group act
by commuting Hamiltonian actions.  Their fixed functions are closed under the bracket and bracket
the radical of the moment ideal into itself, as a derivation over a field of characteristic zero
preserves the radical of an ideal it preserves.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_pairAveraging`: the projection onto the pair invariants.
* `GarsideBaxter.MooreTachikawa.fg_pairInvariants`: they are finitely generated.
* `GarsideBaxter.MooreTachikawa.bracket_mem_radical`: they preserve the radical.
-/

noncomputable section

open RightComodule

namespace GarsideBaxter.MooreTachikawa

/-- An algebra map that preserves an ideal preserves its radical. -/
theorem map_mem_radical {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {I : Ideal A}
    (f : A →ₐ[k] A) (hf : ∀ x ∈ I, f x ∈ I) {x : A} (hx : x ∈ I.radical) : f x ∈ I.radical := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, map_pow f x n ▸ hf _ hn⟩

/-- A derivation in characteristic zero that preserves an ideal preserves its radical. -/
theorem mem_radical_of_derivation {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {I : Ideal A} (D : Derivation k A A) (hD : ∀ x ∈ I, D x ∈ I) {x : A} (hx : x ∈ I.radical) :
    D x ∈ I.radical := by
  obtain ⟨n, hn⟩ := hx
  suffices ∀ m j, x ^ m * D x ^ j ∈ I → D x ^ (2 * m + j) ∈ I from
    ⟨2 * n, by simpa using this n 0 (by simpa using hn)⟩
  intro m
  induction m with
  | zero => intro j hj; simpa using hj
  | succ m ih =>
    intro j hj
    rw [show 2 * (m + 1) + j = 2 * m + (j + 2) by omega]
    refine ih (j + 2) ?_
    have h := I.mul_mem_left (D x) (hD _ hj)
    rw [D.leibniz, D.leibniz_pow, D.leibniz_pow, Nat.succ_sub_one] at h
    simp only [smul_eq_mul, nsmul_eq_mul] at h
    have hu : IsUnit ((m + 1 : ℕ) : A) := by
      rw [← map_natCast (algebraMap k A)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))).map _
    rcases j with _ | i
    · exact (Ideal.unit_mul_mem_iff_mem I hu).mp (by convert h using 1; push_cast; ring)
    · refine (Ideal.unit_mul_mem_iff_mem I hu).mp ?_
      have h' := I.mul_mem_left (((i + 1 : ℕ) : A) * D (D x)) hj
      simp only [add_tsub_cancel_right] at h
      convert sub_mem h h' using 1
      push_cast
      ring

variable {G : ComplexAlgebraicGroup} {α κ : Type} (X : HamiltonianAlgebra fun _ : α ↦ G)
  {i j : κ → α}

/-- The diagonal action of a pair. -/
theorem exists_pairAction [Algebra.Smooth ℂ G.functions] (hij : Function.Injective (Sum.elim i j))
    (k : κ) : ∃ d : HamiltonianAction X.poisson G, (∀ g, d.act g = pairAct X i j k g) ∧
      ∀ ξ, d.comoment ξ = (X.action (i k)).comoment ξ + (X.action (j k)).comoment ξ :=
  have h : i k ≠ j k := hij.ne (Sum.inl_ne_inr (a := k) (b := k))
  exists_diagonal (X.action (i k)) (X.action (j k)) (X.act_comm _ _ h) (X.act_comoment _ _ h)
    (X.act_comoment _ _ h.symm)

/-- A factor outside a pair commutes with the diagonal action of the pair. -/
theorem act_pairAct {a : α} {k : κ} (hi : a ≠ i k) (hj : a ≠ j k) (g h : G.Point)
    (x : X.carrier) :
    (X.action a).act g (pairAct X i j k h x) = pairAct X i j k h ((X.action a).act g x) := by
  simp only [pairAct, AlgHom.comp_apply, X.act_comm a _ hi, X.act_comm a _ hj]

/-- The diagonal actions of distinct pairs commute. -/
theorem pairAct_comm (hij : Function.Injective (Sum.elim i j)) {k l : κ} (hkl : k ≠ l)
    (g h : G.Point) (x : X.carrier) :
    pairAct X i j k g (pairAct X i j l h x) = pairAct X i j l h (pairAct X i j k g x) := by
  have hii : i k ≠ i l := hij.ne fun e : Sum.inl k = Sum.inl l ↦ hkl (Sum.inl_injective e)
  have hjj : j k ≠ j l := hij.ne fun e : Sum.inr k = Sum.inr l ↦ hkl (Sum.inr_injective e)
  have hijk : i k ≠ j l := hij.ne (Sum.inl_ne_inr (a := k) (b := l))
  have hjik : j k ≠ i l := hij.ne (Sum.inr_ne_inl (a := l) (b := k))
  show (X.action (i k)).act g ((X.action (j k)).act g _) = _
  rw [act_pairAct X hjik hjj, act_pairAct X hii hijk]
  rfl

variable {X}

/-- A projection onto the pair invariants. -/
theorem exists_pairAveraging [Finite κ] [Algebra.Smooth ℂ G.functions]
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hij : Function.Injective (Sum.elim i j)) :
    ∃ R : X.carrier →ₗ[ℂ] X.carrier, (∀ x, R x ∈ pairInvariants X i j) ∧
      (∀ s ∈ pairInvariants X i j, ∀ x, R (s * x) = s * R x) ∧
      (∀ W : Submodule ℂ X.carrier, (∀ k g, ∀ x ∈ W, pairAct X i j k g x ∈ W) →
        ∀ x ∈ W, R x ∈ W) ∧
      ∀ W : Submodule ℂ X.carrier, (∀ k g, ∀ x ∈ W, pairAct X i j k g x ∈ W) →
        ∀ x, (∀ k g, pairAct X i j k g x - x ∈ W) → R x - x ∈ W := by
  choose d hd _ using exists_pairAction X hij
  simp only [← hd]
  exact exists_averaging (fun _ ↦ hμ)
    (fun k l h g g' x ↦ by simpa only [hd] using pairAct_comm X hij h g g' x)
    fun x ↦ by simp only [mem_pairInvariants, hd]

/-- The pair invariants are finitely generated. -/
theorem fg_pairInvariants [Finite κ] [Algebra.Smooth ℂ G.functions]
    [Algebra.FiniteType ℂ X.carrier] {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ)
    (hij : Function.Injective (Sum.elim i j)) : (pairInvariants X i j).FG := by
  choose d hd _ using exists_pairAction X hij
  exact fg_fixed (d := d) hμ
    (fun k l h g g' x ↦ by simpa only [hd] using pairAct_comm X hij h g g' x)
    fun x ↦ by simp only [mem_pairInvariants, hd]

/-- The bracket of pair invariants is one. -/
theorem bracket_mem_pairInvariants {x y : X.carrier} (hx : x ∈ pairInvariants X i j)
    (hy : y ∈ pairInvariants X i j) : X.poisson.bracket x y ∈ pairInvariants X i j := by
  refine mem_pairInvariants.mpr fun k g ↦ ?_
  have hb : pairAct X i j k g (X.poisson.bracket x y) =
      X.poisson.bracket (pairAct X i j k g x) (pairAct X i j k g y) := by
    simp only [pairAct, AlgHom.comp_apply, HamiltonianAction.act_bracket_apply]
  rw [hb, mem_pairInvariants.mp hx k g, mem_pairInvariants.mp hy k g]

/-- A factor outside the pairs preserves their invariants. -/
theorem act_mem_pairInvariants {a : α} (ha : ∀ k, a ≠ i k ∧ a ≠ j k) (g : G.Point)
    {x : X.carrier} (hx : x ∈ pairInvariants X i j) :
    (X.action a).act g x ∈ pairInvariants X i j :=
  mem_pairInvariants.mpr fun k h ↦ by
    rw [← act_pairAct X (ha k).1 (ha k).2, mem_pairInvariants.mp hx k h]

/-- The comoment map of a factor outside the pairs is invariant. -/
theorem comoment_mem_pairInvariants {a : α} (ha : ∀ k, a ≠ i k ∧ a ≠ j k) (ξ : G.LieAlg) :
    (X.action a).comoment ξ ∈ pairInvariants X i j :=
  mem_pairInvariants.mpr fun k g ↦ by
    rw [pairAct, AlgHom.comp_apply, X.act_comoment _ _ (ha k).2.symm,
      X.act_comoment _ _ (ha k).1.symm]

/-- A factor outside the pairs preserves the radical of their moment ideal. -/
theorem act_mem_radical {a : α} (ha : ∀ k, a ≠ i k ∧ a ≠ j k) (g : G.Point) {x : X.carrier}
    (hx : x ∈ (pairIdeal X i j).radical) : (X.action a).act g x ∈ (pairIdeal X i j).radical := by
  refine map_mem_radical _ (fun y hy ↦ ?_) hx
  have : pairIdeal X i j ≤ (pairIdeal X i j).comap ((X.action a).act g) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨k, ξ⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_add, X.act_comoment _ _ (ha k).1,
      X.act_comoment _ _ (ha k).2]
    exact Ideal.subset_span ⟨(k, ξ), rfl⟩
  exact this hy

/-- The diagonal actions preserve the moment ideal. -/
theorem pairAct_mem_pairIdeal (hij : Function.Injective (Sum.elim i j)) (k : κ) (g : G.Point)
    {x : X.carrier} (hx : x ∈ pairIdeal X i j) : pairAct X i j k g x ∈ pairIdeal X i j := by
  have : pairIdeal X i j ≤ (pairIdeal X i j).comap (pairAct X i j k g) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨l, ξ⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have h : i k ≠ j k := hij.ne (Sum.inl_ne_inr (a := k) (b := k))
    rcases eq_or_ne k l with rfl | hkl
    · rw [pairAct, AlgHom.comp_apply, map_add, X.act_comoment _ _ h.symm,
        HamiltonianAction.act_comoment_adjoint, map_add, HamiltonianAction.act_comoment_adjoint,
        X.act_comoment _ _ h]
      exact Ideal.subset_span ⟨(k, _), rfl⟩
    · have hii : i k ≠ i l := hij.ne fun e : Sum.inl k = Sum.inl l ↦ hkl (Sum.inl_injective e)
      have hjj : j k ≠ j l := hij.ne fun e : Sum.inr k = Sum.inr l ↦ hkl (Sum.inr_injective e)
      have hij' : i k ≠ j l := hij.ne (Sum.inl_ne_inr (a := k) (b := l))
      have hji' : j k ≠ i l := hij.ne (Sum.inr_ne_inl (a := l) (b := k))
      rw [pairAct, AlgHom.comp_apply, map_add, X.act_comoment _ _ hji', X.act_comoment _ _ hjj,
        map_add, X.act_comoment _ _ hii, X.act_comoment _ _ hij']
      exact Ideal.subset_span ⟨(l, ξ), rfl⟩
  exact this hx

/-- The diagonal actions preserve the radical of the moment ideal. -/
theorem pairAct_mem_radical (hij : Function.Injective (Sum.elim i j)) (k : κ) (g : G.Point)
    {x : X.carrier} (hx : x ∈ (pairIdeal X i j).radical) :
    pairAct X i j k g x ∈ (pairIdeal X i j).radical :=
  map_mem_radical _ (fun _ hy ↦ pairAct_mem_pairIdeal hij k g hy) hx

/-- A pair invariant brackets the radical of the moment ideal into itself. -/
theorem bracket_mem_radical [Algebra.Smooth ℂ G.functions]
    (hij : Function.Injective (Sum.elim i j)) {f : X.carrier} (hf : f ∈ pairInvariants X i j)
    {x : X.carrier} (hx : x ∈ (pairIdeal X i j).radical) :
    X.poisson.bracket f x ∈ (pairIdeal X i j).radical := by
  refine mem_radical_of_derivation (Derivation.mk' (X.poisson.bracket f) fun a b ↦ by
    rw [X.poisson.leibniz, smul_eq_mul, smul_eq_mul]; ring) (fun y hy ↦ ?_) hx
  refine X.poisson.bracket_mem_span ?_ hy
  rintro _ ⟨⟨k, ξ⟩, rfl⟩
  obtain ⟨d, hd, hdm⟩ := exists_pairAction X hij k
  show X.poisson.bracket f ((X.action (i k)).comoment ξ + (X.action (j k)).comoment ξ) ∈ _
  rw [← hdm, X.poisson.bracket_swap, d.bracket_comoment_eq_infinitesimal,
    infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
      (d.mem_invariants fun g ↦ by rw [hd]; exact mem_pairInvariants.mp hf k g), neg_zero]
  exact Ideal.zero_mem _

end GarsideBaxter.MooreTachikawa
