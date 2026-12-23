import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Minors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MatrixStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport

/-!
# Substacks with matrices of constant rank

Let a quotient stack have maps to stacks of square matrices. On an open part of every nonempty
closed substack, these matrices have constant ranks.

## Main definitions

* `WebsterWilliamson.matrixStack.rankPart m k a`: the open substack of the matrices whose rank is at
  least `a`.

## Main results

* `WebsterWilliamson.QuotientStack.OpenPart.exists_iInter`: finite intersections of open substacks.
* `WebsterWilliamson.exists_rank_eq`: constant ranks.
-/

open Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

/-- The intersection of finitely many open substacks is an open substack. -/
theorem QuotientStack.OpenPart.exists_iInter {k : Type} [CommRing k] {S : QuotientStack k}
    {ι : Type*} [Finite ι] (c : ι → OpenPart S) : ∃ W : OpenPart S,
      ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ W.1 A ↔ ∀ t, x ∈ (c t).1 A := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ W : OpenPart S, ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : S.Points A), x ∈ W.1 A ↔ ∀ t ∈ s, x ∈ (c t).1 A by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨⟨fun A _ _ ↦ ⊤, fun A _ _ x ↦ ⟨⊤, fun B _ _ f ↦ iff_of_true trivial (Ideal.map_top f)⟩⟩,
      fun A _ _ x ↦ iff_of_true trivial (by simp)⟩
  | insert t s _ ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨W', hW'⟩ := OpenPart.exists_inter (c t) W
    exact ⟨W', by simp [hW, hW']⟩

namespace matrixStack

variable {m : ℕ} {k : Type} [CommRing k]

theorem rank_points_smul {L : Type} [Field L] [Algebra k L] (g : (matrixStack m k).Group L)
    (x : (matrixStack m k).Points L) : (points L (g • x)).rank = (points L x).rank := by
  rw [points_smul, rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1
    ((group L g).2⁻¹).isUnit), rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1
      (group L g).1.isUnit)]

/-- The ideal of the minors of a matrix whose size is at least `a`. -/
def minorIdeal {A : Type*} [CommRing A] (M : Matrix (Fin m) (Fin m) A) (a : ℕ) : Ideal A :=
  .span {c | ∃ b ≥ a, ∃ r s : Fin b → Fin m, (M.submatrix r s).det = c}

theorem le_rank_map_iff {A L : Type*} [CommRing A] [Field L] (M : Matrix (Fin m) (Fin m) A) (a : ℕ)
    (f : A →+* L) : a ≤ (M.map f).rank ↔ ¬ minorIdeal M a ≤ RingHom.ker f := by
  have h {b : ℕ} (r s : Fin b → Fin m) : ((M.map f).submatrix r s).det = f (M.submatrix r s).det :=
    (f.map_det _).symm
  rw [minorIdeal, Ideal.span_le]
  constructor
  · intro hM h'
    obtain ⟨r, s, hrs⟩ := exists_isUnit_submatrix (rfl : (M.map f).rank = _)
    rw [isUnit_iff_isUnit_det, h] at hrs
    exact hrs.ne_zero (h' ⟨_, hM, r, s, rfl⟩)
  · intro h'
    by_contra hM
    refine h' ?_
    rintro _ ⟨b, hb, r, s, rfl⟩
    by_contra h₁
    have h₂ : IsUnit ((M.map f).submatrix r s) :=
      (isUnit_iff_isUnit_det _).2 (h r s ▸ isUnit_iff_ne_zero.2 h₁)
    have h₃ := (M.map f).rank_submatrix_le r s
    rw [rank_of_isUnit _ h₂, Fintype.card_fin] at h₃
    exact hM (hb.trans h₃)

variable (m k) in
/-- The matrices whose rank is at least `a`. -/
def rankPart (a : ℕ) : OpenPart (matrixStack m k) :=
  ⟨fun A _ _ ↦ ⟨{x | ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L),
    a ≤ (points L (mapPoint f x)).rank}, fun g x hx L _ _ f ↦ by
      rw [mapPoint_smul, rank_points_smul]
      exact hx L f⟩, fun A _ _ x ↦ by
    refine ⟨minorIdeal (points A x) a, fun B _ _ f ↦ ⟨fun h ↦ ?_, fun h L _ _ g ↦ ?_⟩⟩
    · by_contra hf
      obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ hf
      let := Ideal.Quotient.field M
      refine (le_rank_map_iff _ a ((Ideal.Quotient.mk M).comp f.toRingHom)).1
        (h (B ⧸ M) (Ideal.Quotient.mkₐ k M)) fun a ha ↦ ?_
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hM' (Ideal.mem_map_of_mem f ha))
    · refine (le_rank_map_iff (points A x) a (g.toRingHom.comp f.toRingHom)).2 fun h' ↦ ?_
      have h₁ : (minorIdeal (points A x) a).map f ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.2 h'
      exact RingHom.ker_ne_top g (top_le_iff.1 (h ▸ h₁))⟩

theorem mem_rankPart_iff {a : ℕ} {L : Type} [Field L] [Algebra k L]
    {x : (matrixStack m k).Points L} : x ∈ (rankPart m k a).1 L ↔ a ≤ (points L x).rank := by
  refine ⟨fun h ↦ by simpa using h L (.id k L), fun h L' _ _ f ↦ ?_⟩
  have h₁ := (le_rank_map_iff (points L x) a (.id L)).1 (by simpa using h)
  refine (le_rank_map_iff (points L x) a f.toRingHom).2 fun h' ↦ h₁ (h'.trans ?_)
  rw [(RingHom.injective_iff_ker_eq_bot _).1 f.toRingHom.injective]
  exact bot_le

end matrixStack

/-- Some square matrices have constant ranks on an open part of every closed substack. -/
theorem exists_rank_eq {k : Type} [CommRing k] {S : QuotientStack k} {ι : Type*} [Finite ι]
    {m : ι → ℕ} (φ : ∀ t, QuotientStack.Map S (matrixStack (m t) k)) {U : OpenPart S}
    (hU : U.1 ≠ ⊤) : ∃ (V : OpenPart S) (a : ι → ℕ), ¬ V.1 ≤ U.1 ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ V.1 L → x ∉ U.1 L →
        ∀ t, (matrixStack.points L ((φ t).onPoints x)).rank = a t := by
  classical
  have := Fintype.ofFinite ι
  let r {L : Type} [Field L] [Algebra k L] (x : S.Points L) (t : ι) : ℕ :=
    (matrixStack.points L ((φ t).onPoints x)).rank
  let P (n : ℕ) : Prop := ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (x : S.Points L),
    x ∉ U.1 L ∧ ∑ t, r x t = n
  obtain ⟨n, hn⟩ : ∃ n, P n := by
    by_contra! h
    exact hU (top_le_iff.1 fun A _ _ x _ ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ by
      by_contra hx
      exact h _ ⟨L, _, _, _, hx, rfl⟩)
  have h₂ {n : ℕ} (h : P n) : n ≤ ∑ t, m t := by
    obtain ⟨L, _, _, x, -, rfl⟩ := h
    exact Finset.sum_le_sum fun t _ ↦ rank_le_width _
  obtain ⟨L, _, _, x, hx, hx'⟩ := Nat.findGreatest_spec (h₂ hn) hn
  obtain ⟨V, hV⟩ := OpenPart.exists_iInter fun t ↦
    FurtherNotions.WebsterWilliamson.openPreimage (φ t) (matrixStack.rankPart (m t) k (r x t))
  refine ⟨V, r x, fun h ↦ hx (h _ _ _ ((hV _ _).2 fun t ↦ matrixStack.mem_rankPart_iff.2 le_rfl)),
    fun L' _ _ y hy hy' ↦ ?_⟩
  have h₃ (t) (_ : t ∈ Finset.univ) : r x t ≤ r y t :=
    matrixStack.mem_rankPart_iff.1 ((hV _ _).1 hy t)
  have h₄ : P (∑ t, r y t) := ⟨L', _, _, y, hy', rfl⟩
  have h₅ := ((Nat.le_findGreatest (h₂ h₄) h₄).trans_eq hx'.symm).antisymm (Finset.sum_le_sum h₃)
  exact fun t ↦ ((Finset.sum_eq_sum_iff_of_le h₃).1 h₅.symm t (Finset.mem_univ t)).symm

end WebsterWilliamson
